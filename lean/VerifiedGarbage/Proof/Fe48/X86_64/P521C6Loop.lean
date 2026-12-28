module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521DuoChain
public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Math
public import VerifiedGarbage.Proof.Weierstrass.Step5r4
import Mathlib.Tactic.Ring

/-!
# P-521 on x86-64 with AVX512_IFMA: the six-base comb's 87 columns on points

After `D` columns the chain's state (`P521Duo.CS6`) is `acc e D` times `P` at some scale (`QC`): `qstep_pts` is one
column, `qs_pts` all of them, as `P521Duo.chainCode_ok` asks for.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open VG.Proof.Fe48.X86_64.P384Chain (afx_zmul_ne)
open Fin.CommRing

variable {C : Curve}

/-- The chain's state after `D` columns: `acc e D` times `P` at some scale, with the next column's `x` at that
scale. -/
def QC (S : Fe C) (P : Point C) (e : Nat → Nat → Int) (Ex En : Nat → Fe C) (D : Nat) (U X e₁ z K u : Fe C) : Prop :=
  U = Ex (87 - D) * z ∧ ∃ t, ColSt S t 0 (En (87 - D)) (K * u) e₁ X z (zmul (acc e D) P)

/-- The chain's first state: `R = 2 P` at the table's scale (`t = 1`). -/
theorem qc_start {S x y : Fe C} {P : Point C} {e : Nat → Nat → Int} {Ex En : Nat → Fe C} (hR : Sc S x y (zmul 2 P))
    (h0 : En 87 = 0) : QC S P e Ex En 0 (Ex 87) x 1 1 2 y := by
  obtain ⟨hz, x', y', hR, rfl, rfl⟩ := hR
  refine ⟨(mul_one _).symm, 1, fun h => hz (by rw [← mul_one S, h, mul_zero]), by ring, by ring, x', y', hR, by ring, ?_⟩
  rw [show 87 - 0 = 87 from rfl, h0]; ring

/-- A column on points: with entries that are the columns' multiples `col e c` of `P`, it takes the chain from
`acc e D` to `acc e (D + 1)`. -/
theorem qstep_pts (hC : Law C) (hO : PrimeOrder C) (h2 : (2 : Fe C) ≠ 0) {P : Point C} (hP : onCurve C P = true)
    (hP0 : P ≠ .infinity) {e : Nat → Nat → Int} (he : SgnOk e) (hno : C.n % 2 = 1) (hn : MM < C.n)
    (hK : ¬ (C.n : Int) ∣ acc e 87) {S : Fe C} (hS : S ≠ 0) {Ex En : Nat → Fe C}
    (hE : ∀ c < 87, TEnt S (Ex (c + 1)) (En c) (zmul (col e c) P)) {D : Nat} (hD : D < 87)
    {U X e₁ z K u U' X' e' z' K' u' : Fe C} {I N1 G rr Sv d u1 EE f dk' Nn EEE w2 X1' : Fe C}
    (hq : QC S P e Ex En D U X e₁ z K u)
    (hp : VG.Proof.Weierstrass.Step5r4.Prods 0 (En (87 - D)) z (K * u) e₁ X U (Ex (87 - D)) (En (86 - D)) (Ex (86 - D)) I N1 G rr Sv d u1 EE f dk' Nn EEE
      z' w2 e' X1' U') (hW : K' * u' = 2 * w2) (hX : X' = X1' + 4 * dk') :
    QC S P e Ex En (D + 1) U' X' e' z' K' u' := by
  obtain ⟨hU, t, hR⟩ := hq
  obtain ⟨x1, x2, x3, x4, x5⟩ := step_exc he hno hn hK hD
  have hT := hE (86 - D) (by omega)
  rw [show 86 - D + 1 = 87 - D by omega] at hT
  have hRT := afx_zmul_ne hC hO hP hP0 x1 x2 x3 x4
  have hQ : afx (add (zmul (acc e D) P) (zmul (col e (86 - D)) P)) ≠ afx (zmul (acc e D) P) := by
    rw [hC.add_zmul hP]
    exact afx_zmul_ne hC hO hP hP0 x4 x1 (by rwa [show acc e D + col e (86 - D) - acc e D = col e (86 - D) by omega])
      (by rwa [show acc e D + col e (86 - D) + acc e D = 2 * acc e D + col e (86 - D) by omega])
  have hp' : VG.Proof.Weierstrass.Step5r4.Prods 0 (En (87 - D)) z (K * u) e₁ X U (Ex (87 - D)) (En (86 - D)) (0 * S ^ 2) I N1 G rr Sv d u1 EE f dk' Nn EEE
      z' w2 e' X1' (0 * S ^ 2 * z') := { hp with p35 := rfl }
  obtain ⟨⟨a1, a2, a3, xR, yR, a4, a5, a6⟩, -⟩ := col_pt hC h2 hS hR hT (T' := .affine 0 0) (n' := 2 * 0 * S ^ 3) ⟨0, 0, rfl, rfl, rfl⟩ hU hRT hQ hp'
  rw [hC.add_zmul hP, hC.add_zmul hP, show acc e D + col e (86 - D) + acc e D = acc e (D + 1) by
    simp only [acc]; omega] at a4
  unfold QC
  rw [show 87 - (D + 1) = 86 - D by omega]
  exact ⟨hp.p35, _, a1, a2, a3, xR, yR, a4, by rw [hX, ← a5]; ring, by rw [hW]; exact a6⟩

end VG.Proof.Fe48.X86_64.P521C6
