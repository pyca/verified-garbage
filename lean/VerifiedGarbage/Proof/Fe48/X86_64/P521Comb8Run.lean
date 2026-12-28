module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb8Out
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb8Res

/-!
# The P-521 comb of eight lanes: the whole comb

The halves' and the tail's atoms are their statements' values (`half_res`, `tail_atom`), which give `[k]G`
(`res8_ok`, from `P521Digits.comb8_result`); and the whole code, from the front to the conversion (`comb8_ok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Comb8

open VG VG.X86_64 VG.Impl.Fe48.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.P521.HComb (lv leaf_pt)
open VG.Proof.Fe48.X86_64.P521 (Cv)
open VG.Spec.P521 (p)

section Result
attribute [local irreducible] VG.Spec.P521.p

/-- Half `h`'s statements' variables: atom `4 v + k`. -/
def EH (xy : Nat → Nat → Fin p × Fin p) (B h v k : Nat) : Fin p := Eh xy B h (4 * v + k)

theorem half_vals (xy : Nat → Nat → Fin p × Fin p) (B h : Nat) : ∀ k < 4,
    P384Tree.run (EH xy B h) P521Tree8.halfProg.1 P521Tree8.halfProg.2.1.x k =
      (P521Tree8.HV.D (EH xy B h) 0 k).1 ∧
    P384Tree.run (EH xy B h) P521Tree8.halfProg.1 P521Tree8.halfProg.2.1.n k =
      (P521Tree8.HV.D (EH xy B h) 0 k).2 ∧
    P384Tree.run (EH xy B h) P521Tree8.halfProg.1 P521Tree8.halfProg.2.2 k = P521Tree8.HV.G4 (EH xy B h) k := by
  intro k hk
  have hv : ∀ v < 22, P384Tree.Val (EH xy B h) { next := 22 } v (EH xy B h v) := fun v hv => ⟨hv, fun _ _ => rfl⟩
  have hw := (P521Tree8.half_wp hv).2
  unfold P521Tree8.halfProg
  generalize VG.Impl.Fe48.X86_64.P521Tree8.half.run { next := 22 } = c at hw
  exact ⟨hw.1.val k hk, hw.2.1.val k hk, hw.2.2.val k hk⟩

theorem tail_vals {m : Nat} [NeZero m] (E₀ : Nat → Nat → Fin m) : ∀ k < 4,
    P384Tree.run E₀ P521Tree8.tailProg.1 P521Tree8.tailProg.2 k = P521Tree8.Tl.fin E₀ k := by
  intro k hk
  have hv : ∀ v < 6, P384Tree.Val E₀ { next := 6 } v (E₀ v) := fun v hv => ⟨hv, fun _ _ => rfl⟩
  have hw := (P521Tree8.tail_wp hv).2
  unfold P521Tree8.tailProg
  generalize VG.Impl.Fe48.X86_64.P521Tree8.tail.run { next := 6 } = c at hw
  exact hw.val k hk

open VG.Proof.Fe48.X86_64.P521Half (hS12 resI) in
/-- The halves' results: `x`, `n` and the scale of each lane's sum. -/
theorem half_res {xy : Nat → Nat → Fin p × Fin p} {B h : Nat} : ∀ i < 12,
    evF (Eh xy B h) (hS12.getD (resI.getD i 0) []) =
      [(P521Tree8.HV.D (EH xy B h) 0 (i % 4)).1, (P521Tree8.HV.D (EH xy B h) 0 (i % 4)).2,
        P521Tree8.HV.G4 (EH xy B h) (i % 4)].getD (i / 4) 0 := by
  intro i hi
  have hZ : ∀ a, P521Half.zAt a = true → Eh xy B h a = 0 := fun a ha => by
    have : a = 88 ∨ a = 89 ∨ a = 90 := by simp only [P521Half.zAt, Bool.or_eq_true, beq_iff_eq] at ha; omega
    rw [Eh_low (by omega)]
    simp only [E0h, show ¬ a < 88 by omega, show a ≠ 91 by omega, ↓reduceIte]
  rw [P521Half.fin_eq hZ (envO_ok _ 92 _ P521Half.hO_ok) i hi]
  obtain ⟨vx, vn, vg⟩ := half_vals xy B h (i % 4) (by omega)
  rcases (by omega : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2) with e | e | e <;>
    simp only [e, P521Half.resV, List.getD_cons_zero, List.getD_cons_succ]
  · exact vx
  · exact vn
  · exact vg

/-- The tail's variables before its statements: the halves' results. -/
theorem tail_atom {xy : Nat → Nat → Fin p × Fin p} {B v l : Nat} (hv : v < 6) (hl : l < 4) :
    EtO xy B (4 * v + l) = [(P521Tree8.HV.D (EH xy B (v / 3)) 0 l).1, (P521Tree8.HV.D (EH xy B (v / 3)) 0 l).2,
      P521Tree8.HV.G4 (EH xy B (v / 3)) l].getD (v % 3) 0 := by
  rw [EtO, envO_low _ 28 _ P521Tail.hO_ok _ (by omega)]
  simp only [Et, show 4 * v + l < 24 by omega, ↓reduceIte]
  rw [show (4 * v + l) / 12 = v / 3 by omega, show (4 * v + l) / 4 % 3 = v % 3 by omega,
    show (4 * v + l) % 4 = l by omega, half_res _ (by omega),
    show (4 * (v % 3) + l) % 4 = l by omega, show (4 * (v % 3) + l) / 4 = v % 3 by omega]

/-- Half `h`'s leaves are the digits of round `h`. -/
theorem half_leaves {xy : Nat → Nat → Fin p × Fin p} {P : Point Cv} (hL : Law Cv)
    (hent : ∀ c < 44, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P)) {B h : Nat} (hh : h < 2) :
    ∀ l < 4, ∀ t < 11, P521Tree.LP (P521Tree8.HV.o (EH xy B h)) l t =
      zmul (Terms.wsum B (P521Digits.W.leaf l h t)) P := by
  intro l hl t ht
  simp only [P521Tree.LP, P521Tree8.HV.o, EH]
  rw [Eh_low (by omega), Eh_low (by omega)]
  simp only [E0h, show 4 * (2 * t) + l < 88 by omega, show 4 * (2 * t + 1) + l < 88 by omega, ↓reduceIte]
  rw [show 44 * h + 4 * ((4 * (2 * t) + l) / 8) + (4 * (2 * t) + l) % 4 = 44 * h + (l + 4 * t) by omega,
    show 44 * h + 4 * ((4 * (2 * t + 1) + l) / 8) + (4 * (2 * t + 1) + l) % 4 = 44 * h + (l + 4 * t) by omega,
    show (4 * (2 * t) + l) / 4 % 2 = 0 by omega, show (4 * (2 * t + 1) + l) / 4 % 2 = 1 by omega,
    P521Digits.wsum_leaf]
  exact (leaf_pt hL hent (by omega)).symm

/-- The comb's atoms give `[k]G` at a nonzero scale `W`. -/
theorem res8_ok {xy : Nat → Nat → Fin p × Fin p} {P : Point Cv} (h : Terms.Half Cv P)
    (hordP : mul Cv.n P = .infinity) (ha : AM3 Cv)
    (hent : ∀ c < 44, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P))
    {k : Nat} (hk0 : 0 < k) (hk : k < Cv.n) :
    ∃ W : Fe Cv, W ≠ 0 ∧ (∀ i < 3, evF (EtO xy (k + VG.Proof.P521.hc0)) (P521Tail.hS8.getD i []) =
      [afx (mul k (G Cv)) * W, afy (mul k (G Cv)) * W, W].getD i 0) ∧
      mul k (G Cv) = .affine (afx (mul k (G Cv))) (afy (mul k (G Cv))) := by
  have hZ : ∀ a, P521Tail.zAt a = true → EtO xy (k + VG.Proof.P521.hc0) a = 0 := fun a ha => by
    have : a = 24 ∨ a = 25 ∨ a = 26 := by simp only [P521Tail.zAt, Bool.or_eq_true, beq_iff_eq] at ha; omega
    rw [EtO, envO_low _ 28 _ P521Tail.hO_ok _ (by omega)]
    simp only [Et, show ¬ a < 24 by omega, show a ≠ 27 by omega, ↓reduceIte]
  have hfin := P521Tail.fin_eq hZ (envO_ok _ 28 _ P521Tail.hO_ok)
  have h2 : (2 : Fe Cv) ≠ 0 := fun h => absurd (congrArg Fin.val h) (by decide +kernel)
  have hn : Spec.P521.curve.n = Cv.n := rfl
  have r0 := P521Digits.comb8_result (C := Cv) h
  have r1 := @r0 hordP ha h2 hn k hk0 hk
  have r2 := r1 (E₀ := EH xy (k + VG.Proof.P521.hc0) 0) (E₁ := EH xy (k + VG.Proof.P521.hc0) 1)
  have r4 := r2 (Et := fun v l => EtO xy (k + VG.Proof.P521.hc0) (4 * v + l))
    (half_leaves h.law hent (by decide)) (half_leaves h.law hent (by decide))
  have r5 := r4 (fun l hl => ⟨tail_atom (v := 0) (by decide) hl, tail_atom (v := 1) (by decide) hl,
      tail_atom (v := 2) (by decide) hl⟩)
    (fun l hl => ⟨tail_atom (v := 3) (by decide) hl, tail_atom (v := 4) (by decide) hl,
      tail_atom (v := 5) (by decide) hl⟩)
  refine Exists.elim r5 fun W hWa => ?_
  refine ⟨W, hWa.1, fun i hi => ?_, hWa.2.2⟩
  exact (hfin i (by omega)).trans ((tail_vals _ i (by omega)).trans (hWa.2.1 i hi))

end Result

end VG.Proof.Fe48.X86_64.P521Comb8
