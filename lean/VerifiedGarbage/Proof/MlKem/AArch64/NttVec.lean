module

public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
public import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.Framework.Contract

/-!
# ML-KEM on AArch64: polynomials in vectors

Four coefficients of a polynomial loaded into a vector (`lanes_load`) and a
vector stored into it (`coeffAt_write16`, `CoeffsUpTo.write16`). The butterflies of a block of the
NTT and its inverse some at a time are in `Proof/MlKem/Ntt.lean`
(`nttBlockN_add`, `nttBlockN_get'`).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64

open VG VG.AArch64
open VG.Spec.MlKem

theorem coeffAddr_off (p : Addr) (j k : Nat) :
    coeffAddr p j + BitVec.ofNat 64 (4 * k) = coeffAddr p (j + k) := by
  rw [coeffAddr, coeffAddr, ptr_add, Nat.mul_add]

/-- The lanes of four coefficients, from their values. -/
theorem lanes_coeffs {m : Mem} {p : Addr} {j : Nat} {A : Nat → Nat}
    (h : ∀ e < 4, (coeffAt m p (j + e)).toNat = A e) : Lanes (m.read (coeffAddr p j) 16) A :=
  fun e he => by
    rw [read16, vword_ofVWords _ _ _ _ he]
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega_using [he]) with rfl | rfl | rfl | rfl <;>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;>
      rw [coeffAddr_off, ← coeffAt_eq] <;> exact h _ (by decide)

end VG.Proof.MlKem.AArch64
