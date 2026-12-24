module

public import VerifiedGarbage.Proof.MlKem.AArch64.Common
public import VerifiedGarbage.Proof.MlKem.CoeffW
public import VerifiedGarbage.Proof.MlKem.KPke
public import VerifiedGarbage.Proof.MlKem.AArch64.Wp
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.Framework.Contract

/-!
# ML-KEM on AArch64: the coefficients `SampleNTT`'s loop stores

The coefficients the loop of `SampleNTT` has accepted, as it stores them, 16
bits apart (`cvW`), and the polynomial they are, which is reduced
(`cv_toPoly`, `reduced_of_coeffs`).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Sample

open VG VG.AArch64 VG.Proof.MlKem.AArch64
open VG.Spec.MlKem

/-- Coefficient `i` of the list `L`, as stored. -/
def cvW (L : List Zq) (i : Nat) : BitVec (cw true) := BitVec.ofNat (cw true) (L.getD i 0).val

theorem cv_toPoly {L : List Zq} {i : Nat} (hi : i < 256) :
    cvW L i = BitVec.ofNat (cw true) ((toPoly L)[i]!).val := by
  simp [cvW, toPoly, hi]

theorem reduced_of_coeffs {m : Mem} {p : Addr} {L : List Zq}
    (h : CoeffsUpToW true m p L.length (cvW L) fun _ => 0) : ReducedW (cw true) m p := fun i hi => by
  rw [h i hi]
  split
  · simp only [cvW, BitVec.toNat_ofNat]
    have := val_lt (L.getD i 0)
    have hq : q = 3329 := rfl
    simp only [cw, ite_true] <;> omega_arith
  · show (0 : BitVec (cw true)).toNat < q
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by rfl)) (by decide : 0 < q)

end VG.Proof.MlKem.AArch64.Sample
