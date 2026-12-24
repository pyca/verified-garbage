module

public import VerifiedGarbage.Impl.MlKem.AArch64.Top
public import VerifiedGarbage.Impl.MlKem.AArch64.Ntt

/-!
# ML-KEM on AArch64: what a parameter set's top-level functions depend on

`vg_mlkem768_*` and `vg_mlkem1024_*` are the same code for different
parameters (`KemLay`): `k`, the widths `d_u` and `d_v` of the ciphertext,
and the part of `scratch` they use. The buffers in `scratch`
(`KG`, `KEM`) follow from `k` and the ciphertext's length, and the code
unrolls its loops over `k` with `seqs`.
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64

open VG.AArch64

/-- `c₁; c₂; …; cₙ`, nested to the right (one program for one element). -/
def seqs : List (Prog isa) → Prog isa
  | [] => .block []
  | [c] => c
  | c :: cs => .seq c (seqs cs)

/-- A parameter set of ML-KEM on AArch64. -/
structure KemLay where
  /-- The rank of the module (FIPS 203 Table 2). -/
  k : Nat
  /-- The width of `u`'s coefficients in the ciphertext. -/
  du : Nat
  /-- The width of `v`'s coefficients in the ciphertext. -/
  dv : Nat
  /-- The size of the part of `scratch` the code uses, its first bytes. -/
  scl : Nat

namespace KemLay

/-- The length of a ciphertext, `32 (d_u k + d_v)` bytes. -/
abbrev ctLen (L : KemLay) : Nat := 32 * (L.du * L.k + L.dv)

/-- The length of an encapsulation key, `384 k + 32` bytes. -/
abbrev ekLen (L : KemLay) : Nat := 384 * L.k + 32

/-- The length of a decapsulation key, `768 k + 96` bytes. -/
abbrev dkLen (L : KemLay) : Nat := 768 * L.k + 96

end KemLay

/-- ML-KEM-768: `k = 3`, `d_u = 10`, `d_v = 4`, the first 15360 bytes of `scratch`. -/
def lay768 : KemLay where
  k := 3
  du := 10
  dv := 4
  scl := 15360

end VG.Impl.MlKem.AArch64
