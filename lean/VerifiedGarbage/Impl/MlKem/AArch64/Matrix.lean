module

public import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy

/-!
# ML-KEM on AArch64: key generation keeping the matrix after the key

`vg_mlkem768_keygen_matrix` (`Spec/MlKem/Matrix.lean`) takes `dk` followed by
room for the matrix `Â` and a flag, a 64-bit word. Key generation with
16-bit polynomials (`Kem16P.keyGen`) keeps `Â` there: once the keys are
written, and before the epilogue, where every `SampleNTT` succeeded (`x24` is
1) it copies each entry of `Â`, 512 bytes in the first half of its 1024-byte
slot of `scratch`, to the bytes after the key, and sets the flag
(`keepMat`).

`vg_mlkem768_decaps_matrix` reads `Â` from there where the flag is set
(`decapsMat`): decapsulation without the matrix's pairs. The PRF outputs the
pairs would have computed are computed two at a time, in the two states of a
pair, while the third state absorbs one of the first blocks of `z ‖ c`, by
one call of the three-state permutation each (`jPrf`); the rest of
`J(z ‖ c)` is the single-state permutation's (`jTopFrom`). Then `Â` is
copied from `dk` into `scratch` (`copyMat`) before the re-encryption, which
is `Kem16P.decaps`'s.
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.Kem16P

open VG VG.AArch64 VG.Impl.MlKem.AArch64

/-- Where `x24` is not zero, the `k²` entries of `Â` from `scratch` to after
the key in `dk`, and the flag, after them, set to `x24`. -/
def keepMat (L : KemLay) : Prog isa :=
  .ite (.zero .x .x24) (.block [])
    (.seq (seqs ((List.range (L.k * L.k)).map fun e =>
        Impl.MlDsa.AArch64.PreparedKey.copy (.x27, L.dkLen + 512 * e) (.x28, KG.AH + 1024 * e) 512))
      (.block [.str .x .x24 .x27 (L.dkLen + 512 * L.k * L.k)]))

/-- `keyGen`, keeping `Â` after the key (`keepMat`) before the epilogue. -/
def keyGenM (sha3 : Bool) (hash : FixedHashCallers.HashFn) (c : Impl.Sha3.AArch64.Callee) (L : KemLay)
    (via : Bool := false) : Prog isa :=
  .seq (keyGenWith sha3 hash L (Kem16.kgTailWith c L [.block (Kem16.kgFin L)]) via)
    (.seq (keepMat L) (.block (Kem16.kgEpi L)))

/-! ## Decapsulation with `Â` from `dk` -/

/-- Block `b` of `S` into the third state: a full block by the shared
function, called directly (`decapsMat` keeps the link register, saved in its
prologue, nowhere else), the last one inline. -/
def absorbTop (S : Hybrid.HSrc) (b : Nat) : Prog isa :=
  if 136 * b + 136 ≤ S.len then
    .seq (.block (ptrTo .x1 S.r (S.base + 136 * b))) (.call "vg_mlkem_absorb_136" (.block (Hybrid.absorbWords .x1 0 17)))
  else .block (Hybrid.absorbBlock S b)

/-- `PRF₂(r, N)` and `PRF₂(r, N + 1)` into the pair's two states at `x0`
(`r` at `x1`, `N` and its suffix in `x2`), a full block of `z ‖ c` at `x3`
into the third state, one `x3` permutation of the three, and the first 128
bytes of each of the pair's states to the buffer at `x4` and the one 168 bytes
after it, `x19`, `x20` and `x21` kept in the pair's working space as its
functions keep them. -/
def jPrfBody (sha3 : Bool) (via : Bool := false) : Prog isa :=
  seqs [.block (([.str .x .x19 .x0 1800, .str .x .x20 .x0 1808, .str .x .x21 .x0 1816,
        mov .x19 .x0, .addImm .x .x20 .x4 0, .addImm .x .x21 .x4 168] : List Instr) ++
      (List.range 25).flatMap (prfWordBy .x1 0 (mov .x9 .x2) .x19 (fun w => 0 + 16 * w)) ++
      (List.range 25).flatMap (prfWordBy .x1 0 (.addImm .x .x9 .x2 1) .x19 (fun w => 8 + 16 * w)) ++
      ([mov .x1 .x3] : List Instr)),
    Paired.linked "vg_mlkem_absorb_136" (.block (Hybrid.absorbWords .x1 0 17)),
    Hybrid.x3call (via := via) sha3,
    .block (Impl.Sha3.AArch64.Neon.X2.squeeze 16 .x19 .x20 .x21 ++
      ([.ldr .x .x21 .x19 1816, .ldr .x .x20 .x19 1808, .ldr .x .x19 .x19 1800] : List Instr))]

/-- `jPrfBody`'s arguments for block `b`: the pair, `r`, `N = 2b` with its
suffix, the block and the first buffer. -/
def jArgs (L : KemLay) (b : Nat) : List Instr :=
  ptrTo .x0 .x28 KEM.SS ++ ptrTo .x1 .x28 KEM.RB ++ [.movz .x .x2 (BitVec.ofNat 16 (2 * b + 0x1f00)) 0] ++
    ptrTo .x3 .x28 (KEM.CB L - 32 + 136 * b) ++ ptrTo .x4 .x28 (bufOff (KEM.TP L) (2 * b))

/-- Block `b` of `z ‖ c` and `PRF₂(r, 2b)`, `PRF₂(r, 2b + 1)` into their
buffers, by `jPrfBody`, one function for every block. -/
def jPrf (sha3 : Bool) (L : KemLay) (b : Nat) (via : Bool := false) : Prog isa :=
  .seq (.block (jArgs L b)) (.call "vg_mlkem_jprf2" (jPrfBody (via := via) sha3))

/-- The rest of `J(z ‖ c)`, from block `j`, by the single-state permutation `c`. -/
def jTopFrom (c : Impl.Sha3.AArch64.Callee) (L : KemLay) (j : Nat) : Prog isa :=
  seqs ((List.range (Hybrid.blocks (Kem16.jSrc L) - j)).map fun i =>
    .seq (absorbTop (Kem16.jSrc L) (j + i)) (Kem16.kgPerm c))

/-- The `k²` entries of `Â`, from after the key in `dk` to the first half of
their slots of `scratch`, where the matrix's pairs would have sampled them. -/
def copyMat (L : KemLay) : Prog isa :=
  seqs ((List.range (L.k * L.k)).map fun e =>
    Impl.MlDsa.AArch64.PreparedKey.copy (.x28, KEM.AH + 1024 * e) (.x25, L.dkLen + 512 * e) 512)

/-- The decapsulation with `Â` after the key: `m'`, `G` and `z ‖ c` to
`scratch` (as `decaps`), the PRF outputs the matrix's pairs compute in
`decaps` with `J(z ‖ c)` (`jPrf`, `jTopFrom`), `J(z ‖ c)` to `JB`, `Â` from
`dk` (`copyMat`), then `decaps`'s re-encryption and selection. -/
def decapsMat (sha3 : Bool) (hash : FixedHashCallers.HashFn) (prf : Nat → Nat → Prog isa)
    (c : Impl.Sha3.AArch64.Callee) (L : KemLay) (via : Bool := false) : Prog isa :=
  let n := placed L (Hybrid.hashPairs (Kem16.jSrc L))
  seqs [FixedHashDecaps.deStartUsing hash L, .block (Kem16.startJ L),
    seqs ((List.range (n / 2)).map (jPrf (via := via) sha3 L)), jTopFrom c L (n / 2), .block Kem16.tailJ,
    copyMat L, deRestP prf L n]

/-- `vg_mlkem768_decaps_matrix`'s body: the flag after `Â` into `x9`, then
`decaps` where it is zero, out of line, and `decapsMat` where it is not. -/
def decapsM (sha3 : Bool) (hash : FixedHashCallers.HashFn) (prf : Nat → Nat → Prog isa)
    (c : Impl.Sha3.AArch64.Callee) (L : KemLay) (via : Bool := false) : Prog isa :=
  .seq (.block [.ldr .x .x9 .x0 (L.dkLen + 512 * (L.k * L.k))])
    (Code.iteCold (.zero .x .x9) (decaps sha3 hash prf L via) (decapsMat (via := via) sha3 hash prf c L))

end VG.Impl.MlKem.AArch64.Kem16P
