module

public import VerifiedGarbage.Proof.MillerRabin.AArch64.Backend
public import VerifiedGarbage.Proof.Bignum.AArch64.Mont
public import VerifiedGarbage.Proof.Bignum.AArch64.MulFixedCallMont
import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# The baseline shared round: the variant's code and proofs

The variant `VG.Variants.MillerRabin.AArch64.Base.variant`
(`Variants/MillerRabin/AArch64/Base.lean`), with the proofs its interface asks
for.
-/

@[expose] public section

namespace VG.Proof.Variants.MillerRabin.AArch64.Base

open VG.Proof.MillerRabin.AArch64 VG.Proof.Bignum.AArch64

/-- What holds of the products with their pieces called, for any arrays: the
instructions that name the arrays are few, so the kernel evaluates it once
for each of their shapes. -/
theorem squareEightCall_cases {P : VG.Prog VG.AArch64.isa → Prop}
    (h6 : P (VG.Impl.Bignum.AArch64.SquareEightCall.mm 6 6 6)) (h4 : P (VG.Impl.Bignum.AArch64.SquareEightCall.mm 4 4 4))
    (hb : ∀ o a b, P (VG.Impl.Bignum.AArch64.ProductCalls.blockedMm o a b)) (o a b : Nat) :
    P (VG.Impl.Bignum.AArch64.SquareEightCall.mm o a b) := by
  by_cases h : o = a ∧ a = b ∧ (o = 4 ∨ o = 6)
  · obtain ⟨rfl, rfl, rfl | rfl⟩ := h
    · exact h4
    · exact h6
  · have e : VG.Impl.Bignum.AArch64.SquareEightCall.mm o a b = VG.Impl.Bignum.AArch64.ProductCalls.blockedMm o a b := by
      unfold VG.Impl.Bignum.AArch64.SquareEightCall.mm VG.Impl.Bignum.AArch64.SquareCall.mm
      rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1, .inr h'.2.2⟩), ite_eq_right h]
    rw [e]
    exact hb o a b

open VG VG.AArch64 VG.Impl.Bignum.AArch64 VG.Impl.Bignum.AArch64.ProductCalls in
/-- What holds of the products of any arrays, from their three shapes. -/
theorem blockedMm_cases {P : Prog isa → Prop}
    (h1 : ∀ o a, P (linked .v30 (.seq (.block guard) (.ite (.nonzero .x .x3) (.ite (.zero .x .x4) (blockedSquare o a)
      (.seq (.block Square.guard) (.ite (.nonzero .x .x3) (square o a) (basic o a a))))
      (.seq (.block Square.guard) (.ite (.nonzero .x .x3) (square o a) (basic o a a))))) 1))
    (h2 : ∀ o a, P (linked .v30 (.seq (.block Square.guard) (.ite (.nonzero .x .x3) (square o a) (basic o a a))) 1))
    (h3 : ∀ o a b, P (linked .v30 (basic o a b) 1)) (o a b : Nat) : P (blockedMm o a b) := by
  unfold blockedMm blocked wordsMm
  by_cases h : a = b
  · subst h
    by_cases h' : o = VG.Impl.Bignum.Public.aN
    · simp only [h', ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      exact h2 _ _
    · simp only [h', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact h1 _ _
  · simp only [h, false_and, ↓reduceIte]
    exact h3 _ _ _

/-- The shared squares and the baseline products have no frames. -/
theorem squareEightCall_noFrames (o a b : Nat) :
    (VG.Impl.Bignum.AArch64.SquareEightCall.mm o a b).noFrames = true :=
  squareEightCall_cases (P := fun c => c.noFrames = true) (by decide +kernel) (by decide +kernel)
    (blockedMm_cases (P := fun c => c.noFrames = true) (by intro o a; kernel_rfl) (by intro o a; kernel_rfl)
      (by intro o a b; kernel_rfl)) o a b

/-- The Montgomery multiplication never touches PSTATE.DIT. -/
theorem squareEightCall_noDit (o a b : Nat) :
    (VG.Impl.Bignum.AArch64.SquareEightCall.mm o a b).all (fun i => !i.touchesDit) = true :=
  squareEightCall_cases (P := fun c => c.all (fun i => !i.touchesDit) = true) (by lit_decide) (by lit_decide)
    (blockedMm_cases (P := fun c => c.all (fun i => !i.touchesDit) = true) (by intro o a; kernel_rfl)
      (by intro o a; kernel_rfl) (by intro o a b; kernel_rfl)) o a b

/-- Nor does it write PSTATE.DIT or call anything indirectly. -/
theorem squareEightCall_side (o a b : Nat) :
    AArch64.Scrub.sideAll (fun i => !i.writesDit) (VG.Impl.Bignum.AArch64.SquareEightCall.mm o a b) = true :=
  squareEightCall_cases (P := fun c => AArch64.Scrub.sideAll (fun i => !i.writesDit) c = true) (by lit_decide)
    (by lit_decide)
    (blockedMm_cases (P := fun c => AArch64.Scrub.sideAll (fun i => !i.writesDit) c = true) (by intro o a; kernel_rfl)
      (by intro o a; kernel_rfl) (by intro o a b; kernel_rfl)) o a b

theorem product_noFrames (o a b : Nat) :
    (VG.Impl.Bignum.AArch64.ProductDispatch.mm o a b).noFrames = true := by
  unfold VG.Impl.Bignum.AArch64.ProductDispatch.mm VG.Impl.Bignum.AArch64.ProductDispatch.guarded
  have h := squareEightCall_noFrames o a b
  split
  · exact Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, h⟩, h⟩⟩
  · exact h

theorem calledProduct_noFrames (o a b : Nat) :
    (VG.Impl.Bignum.AArch64.MulFixedCall.mm o a b).noFrames = true := by
  unfold VG.Impl.Bignum.AArch64.MulFixedCall.mm VG.Impl.Bignum.AArch64.SquareCall.call
  have h := product_noFrames o a b
  split
  · exact Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, Bool.and_eq_true_iff.mpr ⟨h, by kernel_rfl⟩⟩
  · exact h

theorem product_noDit (o a b : Nat) :
    (VG.Impl.Bignum.AArch64.ProductDispatch.mm o a b).all (fun i => !i.touchesDit) = true := by
  unfold VG.Impl.Bignum.AArch64.ProductDispatch.mm VG.Impl.Bignum.AArch64.ProductDispatch.guarded
  have h := squareEightCall_noDit o a b
  split
  · exact Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, h⟩, h⟩⟩
  · exact h

theorem calledProduct_noDit (o a b : Nat) :
    (VG.Impl.Bignum.AArch64.MulFixedCall.mm o a b).all (fun i => !i.touchesDit) = true := by
  unfold VG.Impl.Bignum.AArch64.MulFixedCall.mm VG.Impl.Bignum.AArch64.SquareCall.call
  have h := product_noDit o a b
  split
  · exact Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, Bool.and_eq_true_iff.mpr ⟨h, by kernel_rfl⟩⟩
  · exact h

theorem product_side (o a b : Nat) :
    AArch64.Scrub.sideAll (fun i => !i.writesDit) (VG.Impl.Bignum.AArch64.ProductDispatch.mm o a b) = true := by
  unfold VG.Impl.Bignum.AArch64.ProductDispatch.mm VG.Impl.Bignum.AArch64.ProductDispatch.guarded
  have h := squareEightCall_side o a b
  split
  · exact Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, h⟩, h⟩⟩
  · exact h

theorem calledProduct_side (o a b : Nat) :
    AArch64.Scrub.sideAll (fun i => !i.writesDit) (VG.Impl.Bignum.AArch64.MulFixedCall.mm o a b) = true := by
  unfold VG.Impl.Bignum.AArch64.MulFixedCall.mm VG.Impl.Bignum.AArch64.SquareCall.call
  have h := product_side o a b
  split
  · exact Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, Bool.and_eq_true_iff.mpr ⟨h, by kernel_rfl⟩⟩
  · exact h

/-- What a frame record in the functions that call it needs of code, and in those it calls. -/
def recordChecks (c : VG.Prog VG.AArch64.isa) : Bool :=
  VG.Impl.Frame.AArch64.plain c && VG.AArch64.CallsFramed.recFramed false 1 true c

theorem squareEightCall_framed (o a b : Nat) : recordChecks (VG.Impl.Bignum.AArch64.SquareEightCall.mm o a b) = true :=
  squareEightCall_cases (P := fun c => recordChecks c = true) (by kernel_rfl) (by kernel_rfl)
    (blockedMm_cases (P := fun c => recordChecks c = true) (by intro o a; kernel_rfl) (by intro o a; kernel_rfl)
      (by intro o a b; kernel_rfl)) o a b

theorem product_framed (o a b : Nat) : recordChecks (VG.Impl.Bignum.AArch64.ProductDispatch.mm o a b) = true := by
  unfold VG.Impl.Bignum.AArch64.ProductDispatch.mm VG.Impl.Bignum.AArch64.ProductDispatch.guarded
  have h := squareEightCall_framed o a b
  split
  · have h := Bool.and_eq_true_iff.mp h
    have m : recordChecks (VG.Impl.Bignum.AArch64.ProductCalls.multiplyMm o a b) = true := by kernel_rfl
    have m := Bool.and_eq_true_iff.mp m
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, m.1⟩, h.1⟩⟩, h.1⟩⟩,
      Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨m.2, h.2⟩, h.2⟩⟩⟩
  · exact h

/-- The helpers the products share, evaluated one by one. -/
theorem shared_framed : VG.Impl.Bignum.AArch64.MulFixedCall.shared.all (fun t => recordChecks
    (VG.Impl.Bignum.AArch64.MulFixedCall.mm t.1 t.2.1 t.2.2)) = true := by kernel_rfl

theorem calledProduct_framed (o a b : Nat) : recordChecks (VG.Impl.Bignum.AArch64.MulFixedCall.mm o a b) = true := by
  by_cases h : (o, a, b) ∈ VG.Impl.Bignum.AArch64.MulFixedCall.shared
  · exact List.all_eq_true.mp shared_framed _ h
  · unfold VG.Impl.Bignum.AArch64.MulFixedCall.mm
    rw [ite_eq_right h]
    exact product_framed o a b

/-- What the frame records of the functions that multiply need of the products. -/
theorem calledProduct_within (o a b : Nat) :
    AArch64.CallsFramed.Within (VG.Proof.Bignum.AArch64.Mont.calledProductEight.mm o a b) false 1 :=
  ⟨(Bool.and_eq_true_iff.mp (calledProduct_framed o a b)).2⟩

theorem calledProduct_plain (o a b : Nat) :
    AArch64.CallsFramed.Plain (VG.Proof.Bignum.AArch64.Mont.calledProductEight.mm o a b) .rust false :=
  ⟨(Bool.and_eq_true_iff.mp (calledProduct_framed o a b)).1⟩

def variant : RoundImpl where
  mont := Mont.calledProductEight
  roundMont := Mont.calledProductEight
  noFrames := by decide +kernel
  mmNoFrames := calledProduct_noFrames
  noDit := by lit_decide
  mmNoDit := calledProduct_noDit
  side := by lit_decide
  mmSide := calledProduct_side
  mmF := calledProduct_within
  mmFP := calledProduct_plain
  roundMmF := calledProduct_within
  roundMmFP := calledProduct_plain
  suffix := ""
  features := []

end VG.Proof.Variants.MillerRabin.AArch64.Base
