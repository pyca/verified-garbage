module

public import VerifiedGarbage.Impl.X448.AArch64.Wide
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.X448.AArch64.Mem
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Impl.X448.AArch64.Tail
public import VerifiedGarbage.Proof.X448.Wide.Pass
import VerifiedGarbage.Proof.X448.Wide.Fold
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.X448.Wide.Limbs
public import VerifiedGarbage.Proof.X448.Limbs
import VerifiedGarbage.Proof.Framework.Omega

/-! ### `X448.Wide.Bridge`, which only this module used -/

section

/-! Untrusted: the exact-value bridge between the old and wide limb layouts. -/

@[expose] public section

namespace VG.Proof.X448.Wide

/-- Combine two neighboring 28-bit limbs. -/
def paired (f : Nat → Nat) (i : Nat) : Nat :=
  f (2 * i) + VG.Proof.X448.radix * f (2 * i + 1)

theorem radix_pair : VG.Proof.X448.radix ^ 2 = radix := by decide

theorem paired_val (f : Nat → Nat) (n : Nat) :
    valN (paired f) n = VG.Proof.X448.valN f (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega_using [],
      VG.Proof.X448.valN_succ, VG.Proof.X448.valN_succ, valN_succ, ih, paired,
      Nat.pow_succ, Nat.pow_mul, radix_pair, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

/-- Split a normalized wide limb back into the existing field-slot layout. -/
def unpacked (f : Nat → Nat) (i : Nat) : Nat :=
  if i % 2 = 0 then f (i / 2) % VG.Proof.X448.radix else f (i / 2) / VG.Proof.X448.radix

theorem paired_unpacked (f : Nat → Nat) (i : Nat) : paired (unpacked f) i = f i := by
  simp only [paired, unpacked, show (2 * i) % 2 = 0 by omega_using [],
    show (2 * i + 1) % 2 = 1 by omega_using [], show (2 * i) / 2 = i by omega_using [],
    show (2 * i + 1) / 2 = i by omega_using [], ite_true, ite_false, Nat.one_ne_zero]
  exact Nat.mod_add_div _ _

theorem unpacked_val (f : Nat → Nat) :
    VG.Proof.X448.valN (unpacked f) 16 = valN f 8 := by
  rw [← paired_val (unpacked f) 8]
  exact valN_congr (fun i _ => paired_unpacked f i)

theorem unpacked_bound {f : Nat → Nat} (h : ∀ i < 8, f i < radix) :
    ∀ i < 16, unpacked f i < VG.Proof.X448.radix := by
  intro i hi
  have hf := h (i / 2) (by omega_using [hi])
  simp only [unpacked]
  split
  · exact Nat.mod_lt _ (by decide)
  · simp only [radix] at hf
    simp only [VG.Proof.X448.radix]
    omega_using [hf]

end VG.Proof.X448.Wide

end

end

/-! ### `X448.Wide.TailNormalize`, which the modules that import this one used -/

section

/-! ### `X448.Wide.Encoded`, which the modules that import this one used -/

section

/-! Untrusted: interpreting the normalized wide output in the original slots. -/

@[expose] public section

end

end

/-! Untrusted: normalize wide coefficients and restore the field-slot interface. -/

@[expose] public section

end

end

/-! Untrusted: staging normalized 28-bit field slots for the wide kernel. -/

@[expose] public section
