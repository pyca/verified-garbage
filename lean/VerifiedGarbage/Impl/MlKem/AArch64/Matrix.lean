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
(`decapsMat`): decapsulation without the matrix's pairs, `J(z ‖ c)` by the
single-state permutation (`jTop`), the PRF outputs the pairs would have
computed each by one more (`prfTop`), and `Â` copied from `dk` into
`scratch` (`copyMat`) before the re-encryption, which is `Kem16P.decaps`'s.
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

/-- `J(z ‖ c)` in the third state: each block of `z ‖ c` absorbed, then the
single-state permutation `c`. -/
def jTop (c : Impl.Sha3.AArch64.Callee) (L : KemLay) : Prog isa :=
  seqs ((List.range (Hybrid.blocks (Kem16.jSrc L))).map fun b => .seq (absorbTop (Kem16.jSrc L) b) (Kem16.kgPerm c))

/-- `PRF₂(r, N)` into buffer `N`: its padded block into the third state, the
single-state permutation `c`, and its first 128 bytes to the buffer, by the
functions the pairs call. -/
def prfTop (c : Impl.Sha3.AArch64.Callee) (L : KemLay) (N : Nat) : Prog isa :=
  seqs [.block (ptrTo .x1 .x28 KEM.RB ++ [.movz .x .x2 (BitVec.ofNat 16 (N + 0x1f00)) 0]),
    .call "vg_mlkem_prf_block" (.block prfBlock), Kem16.kgPerm c,
    .block (ptrTo .x2 .x28 (bufOff (KEM.TP L) N)), .call "vg_mlkem_prf_out" (.block prfOut)]

/-- The `k²` entries of `Â`, from after the key in `dk` to the first half of
their slots of `scratch`, where the matrix's pairs would have sampled them. -/
def copyMat (L : KemLay) : Prog isa :=
  seqs ((List.range (L.k * L.k)).map fun e =>
    Impl.MlDsa.AArch64.PreparedKey.copy (.x28, KEM.AH + 1024 * e) (.x25, L.dkLen + 512 * e) 512)

/-- The decapsulation with `Â` after the key: `m'`, `G` and `z ‖ c` to
`scratch` (as `decaps`), `J(z ‖ c)` to `JB`, the PRF outputs the matrix's
pairs compute in `decaps` (`prfTop`), `Â` from `dk` (`copyMat`), then
`decaps`'s re-encryption and selection. -/
def decapsMat (hash : FixedHashCallers.HashFn) (prf : Nat → Nat → Prog isa) (c : Impl.Sha3.AArch64.Callee)
    (L : KemLay) : Prog isa :=
  seqs [FixedHashDecaps.deStartUsing hash L, .block (Kem16.startJ L), jTop c L, .block Kem16.tailJ,
    seqs ((List.range (placed L (Hybrid.hashPairs (Kem16.jSrc L)))).map (prfTop c L)), copyMat L,
    deRestP prf L (placed L (Hybrid.hashPairs (Kem16.jSrc L)))]

/-- `vg_mlkem768_decaps_matrix`'s body: the flag after `Â` into `x9`, then
`decaps` where it is zero, out of line, and `decapsMat` where it is not. -/
def decapsM (sha3 : Bool) (hash : FixedHashCallers.HashFn) (prf : Nat → Nat → Prog isa)
    (c : Impl.Sha3.AArch64.Callee) (L : KemLay) (via : Bool := false) : Prog isa :=
  .seq (.block [.ldr .x .x9 .x0 (L.dkLen + 512 * (L.k * L.k))])
    (Code.iteCold (.zero .x .x9) (decaps sha3 hash prf L via) (decapsMat hash prf c L))

end VG.Impl.MlKem.AArch64.Kem16P
