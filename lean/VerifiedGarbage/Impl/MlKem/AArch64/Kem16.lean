module

public import VerifiedGarbage.Impl.MlKem.AArch64.Hybrid
public import VerifiedGarbage.Impl.Sha3.AArch64.ViaD8
public import VerifiedGarbage.Impl.MlKem.AArch64.FixedHashDecaps
public import VerifiedGarbage.Impl.MlKem.AArch64.Ops16
public import VerifiedGarbage.Impl.MlKem.AArch64.Decaps
public import VerifiedGarbage.Impl.MlKem.AArch64.NoiseWith
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy
import VerifiedGarbage.Impl.MlKem.AArch64.Kem

/-! # AArch64 ML-KEM with 16-bit coefficients

The paired whole-KEM functions, with the hashing of `FixedHashCallers` and
`FixedHashDecaps` and the `Hybrid` matrix (hashing `ek` in encapsulation,
`z ‖ c`, copied to `scratch`, in decapsulation), with the matrix,
the noise and the products stored with 16-bit coefficients, in the first 512
bytes of each 544-byte slot of `scratch`: the sampler and the CBD write halfwords, the transforms are
`Ntt16.Readonly.nttAtWithW` and `nttInvAtWithW`, the dot products `DotW.rowDot`
and the sums `AddSubW.addW`. Keys and ciphertexts are encoded and decoded by the
functions of `VecCodec`, which read and write halfwords: a row of `u` is
compressed with `e₁[i]` added on the way (`addCeAt`), as `v` is with `e₂` and
the message. Decapsulation's decryption (`Optimized.decryptM`) is 16-bit too.
The pieces of key generation (`Kem16P.keyGen`): each row of `t̂` (`kgRow`)
as soon as the matrix has sampled it, the pairs absorbing `ek` into the third
state of the matrix's `vg_keccak_f1600_x3` calls as the rows encode it
(`kgPair`), and the single-state permutations for the blocks of the last
rows (`kgTail`).
-/

@[expose] public section
namespace VG.Impl.MlKem.AArch64.Kem16
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM
open VG.Impl.MlKem.AArch64.Noise (noiseOff)
open VG.Impl.MlKem.AArch64.Ntt16.Readonly (nttAtWithW nttInvAtWithW)

/-- Where the rows of `u` read `Â`: in the first halves of its slots of
`scratch`, where the matrix samples it, or after the key (`key`), each entry
512 bytes, from `ek`'s pointer, `x19`, which starts the key's last
`384 k + 96` bytes. -/
inductive MatAt where
  | scratch
  | key

/-- The register `Â`'s offsets are from. -/
def MatAt.base : MatAt → Reg
  | .scratch => .x27
  | .key => .x19

/-- The offset of `Â[i, j]` from `base`. -/
def MatAt.off (L : KemLay) : MatAt → Nat → Nat → Nat
  | .scratch, i, j => aOff L i j
  | .key, i, j => 384 * L.k + 96 + 512 * (L.k * i + j)

/-- The bytes between `Â[j, i]` and `Â[j + 1, i]` in `M`. -/
def MatAt.stride (L : KemLay) : MatAt → Nat
  | .scratch => 544 * L.k
  | .key => 512 * L.k

/-- What the names of functions that read `Â` from `M` end in. -/
def MatAt.tag : MatAt → String
  | .scratch => ""
  | .key => "_dk"

/-- Row `i` of `u`: `NTT⁻¹(Σⱼ Âⱼᵢ ∘ ŷⱼ) + e₁[i]`, compressed and encoded, `Â` read from `M`. -/
def uRow (L : KemLay) (M : MatAt) (ct : Reg) (co i : Nat) : Prog isa :=
  seqs [DotW.rowDot .x27 M.base .x27 (TP L) (M.off L 0 i) (yOff L 0) L.k (M.stride L) 544
      ((List.range L.k).map fun j => (M.off L j i, yOff L j)),
    nttInvAtWithW (TP L) NS, addCeAt (TP L) (noiseOff L i) L.du ct (co + 32 * L.du * i)]

/-- Copy the `n` words at `sb + so` to `db + do`. -/
def copyN (n : Nat) (sb : Reg) (so : Nat) (db : Reg) (dO : Nat) : List Instr :=
  (List.range n).flatMap fun k => [.ldr .x .x9 sb (so + 8 * k), .str .x .x9 db (dO + 8 * k)]

/-- `J`'s message `z ‖ c`, copied to `scratch` just below `c'`'s buffer (`CB`),
absorbed with SHAKE256's suffix `0x1f` by the matrix's first pairs. -/
def jSrc (L : KemLay) : Hybrid.HSrc := ⟨.x27, CB L - 32, 32 + L.ctLen, 0x1f⟩

/-- The all-zero third state, `z` (from `dk`) and `c` to `scratch`. -/
def startJ (L : KemLay) : List Instr :=
  zeroState .x27 ST ++ copy32 .x25 (768 * L.k + 64) .x27 (CB L - 32) ++
    copyN (L.ctLen / 8) .x26 0 .x27 (CB L)

/-- `K̄ = J(z ‖ c)`, the first 32 bytes of the third state, into `JB`. -/
def tailJ : List Instr := copy32 .x27 ST .x27 JB

/-- Row `i` of `t̂ = Â ∘ ŝ + ê`, encoded into the public key. -/
def kgRowFront (L : KemLay) (i : Nat) : Prog isa :=
  seqs [DotW.rowDot .x27 .x27 .x27 (KG.TP L) (KG.aOff L i 0) (KG.sOff L 0) L.k 544 544
      ((List.range L.k).map fun j => (KG.aOff L i j, KG.sOff L j)),
    addWAt (KG.TP L) (noiseOff L i), enc12WAt (KG.TP L) .x26 (384 * i)]

/-- The 384 bytes at `x26 + so` (in `ek`), copied to `o` bytes past the pointer kept at `slot` of
`scratch` (`dk`). -/
def copyDk (slot so o : Nat) : Prog isa :=
  .seq (.block [.ldr .x .x1 .x27 slot]) (Impl.MlDsa.AArch64.PreparedKey.copy (.x1, o) (.x26, so) 384)

/-- Row `i` of `t̂ = Â ∘ ŝ + ê`, encoded into the public key and copied from there into the
private key. -/
def kgRow (L : KemLay) (i : Nat) : Prog isa :=
  .seq (kgRowFront L i) (copyDk (KG.DK L) (384 * i) (384 * L.k + 384 * i))

/-- `ek`, absorbed into the third state for `H(ek)` (SHA3-256) in key generation. -/
def kgSrc (L : KemLay) : Hybrid.HSrc := ⟨.x26, 0, L.ekLen, 6⟩

/-- The rows of `Â` the first `p` pairs complete. -/
def rowsBy (L : KemLay) (p : Nat) : Nat := min L.k (2 * p / L.k)

/-- The blocks of `pad(ek)` absorbed before pair `p`: each pair absorbs the next
blocks the rows before it have encoded, up to one per main squeeze. -/
def hashedBy (L : KemLay) : Nat → Nat
  | 0 => 0
  | p + 1 => hashedBy L p + min 3 (384 * rowsBy L p / 136 - hashedBy L p)

/-- Pair `p` of the matrix, absorbing the blocks of `ek` it can. -/
def kgPair (sha3 : Sha3.AArch64.PairKernel) (L : KemLay) (p : Nat) (via : Bool := false) : Prog isa :=
  Hybrid.pairM (via := via) sha3 KG.SB KG.SS KG.AH L (kgSrc L) (2 * p) (hashedBy L p)
    (hashedBy L (p + 1) - hashedBy L p)

/-- Rows `a` to `b - 1` of `t̂`. -/
def kgRows (L : KemLay) (a b : Nat) : List (Prog isa) := (List.range' a (b - a)).map (kgRow L)

/-- The single-state permutation of the third state, at `ST`, with its working space at `WK`. -/
def kgPerm (c : Impl.Sha3.AArch64.Callee) : Prog isa :=
  .seq (.block (ptrTo .x0 .x27 KG.ST ++ ptrTo .x1 .x27 KG.WK)) c.viaD8

/-- `H(ek)` and `z` into `dk`. -/
def kgFin (L : KemLay) : List Instr :=
  copy32 .x27 KG.ST .x10 (768 * L.k + 32) ++ copy32 .x25 32 .x10 (768 * L.k + 64)

/-- `dk`, kept in `scratch` (`DK`), into `x10`. -/
def dkTo10 (L : KemLay) : Prog isa := .block [.ldr .x .x10 .x27 (KG.DK L)]

/-- The epilogue: the result from `x24`, and our caller's registers back. -/
def kgEpi (L : KemLay) : List Instr :=
  [mov .x0 .x24, .ldr .x .x30 .x27 (KG.SV L + 32), .ldr .x .x24 .x27 (KG.SV L),
    .ldr .x .x25 .x27 (KG.SV L + 8), .ldr .x .x26 .x27 (KG.SV L + 16),
    .ldr .x .x27 .x27 (KG.SV L + 24)]

/-- `ρ` into both keys, the blocks of `pad(ek)` the matrix did not absorb, each
followed by the permutation `c`, then `fin`. -/
def kgTailWith (c : Impl.Sha3.AArch64.Callee) (L : KemLay) (fin : List (Prog isa)) : Prog isa :=
  seqs ([dkTo10 L, .block (copy32 .x27 KG.SB .x26 (384 * L.k) ++ copy32 .x27 KG.SB .x10 (768 * L.k))] ++
    ((List.range' (hashedBy L (L.k * L.k / 2)) (Hybrid.blocks (kgSrc L) - hashedBy L (L.k * L.k / 2))).map
      fun b => .seq (.block (Hybrid.absorbBlock (kgSrc L) b)) (kgPerm c)) ++ fin)

/-- `ρ` into both keys, the blocks of `pad(ek)` the matrix did not absorb, each
followed by the permutation `c`, `H(ek)` and `z` into `dk`, and the epilogue. -/
def kgTail (c : Impl.Sha3.AArch64.Callee) (L : KemLay) : Prog isa :=
  kgTailWith c L [dkTo10 L, .block (kgFin L ++ kgEpi L)]

end VG.Impl.MlKem.AArch64.Kem16
