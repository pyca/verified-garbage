module

public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Framework.Omega

/-!
# What the generators by Hamburg's comb share on every target

`hamb_final_mod`: the comb's result for `B = k' + c₀` is `[k]G` for any `k'`
congruent to `k`, so that a target may reduce `k` first; `unch_runs`: a
range of memory as the slots it is made of, for a frame that lists slots.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open VG VG.Proof.Mont

section
open Spec.Weierstrass

/-- `hamb_final` for any `k'` with `k' + c₀ < 2^N` and `k' ≡ k (mod n)`:
`[2 B + 1 - 2^N]P = [k]G` for `B = k' + (2^N - 1 - n) / 2`. -/
theorem hamb_final_mod {C : Spec.Weierstrass.Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n P = .infinity) {k k' N : Nat}
    (hB : k' + (2 ^ N - 1 - C.n) / 2 < 2 ^ N) (hN : C.n ≤ 2 ^ N) (hN1 : 1 ≤ N) (hodd : C.n % 2 = 1)
    (hkk : k' % C.n = k % C.n) :
    zmul (2 * (((k' + (2 ^ N - 1 - C.n) / 2) % 2 ^ N : Nat) : Int) + 1 - 2 ^ N) P = mul k (G C) := by
  have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
  rw [Nat.mod_eq_of_lt hB]
  have e : 2 * ((k' + (2 ^ N - 1 - C.n) / 2 : Nat) : Int) + 1 - 2 ^ N = 2 * (k' : Int) - C.n := by
    have e0 : 2 * (k' + (2 ^ N - 1 - C.n) / 2) + 1 + C.n = 2 * k' + 2 ^ N := by omega_using [hN, hodd, hpow]
    generalize k' + (2 ^ N - 1 - C.n) / 2 = B at e0 ⊢
    have e1 := congrArg (fun x : Nat => (x : Int)) e0
    push_cast at e1
    omega_using [e1]
  rw [e]
  obtain ⟨A, _, f, hf⟩ := hC.group
  have hG : onCurve C (G C) = true := by rw [← h2]; exact hC.onCurve_add hP hP
  refine hf.inj (hC.onCurve_zmul hP _) (hC.onCurve_mul hG k) ?_
  have hO : f .infinity = 0 := by
    have := hf.mul hP 0
    rw [show mul 0 P = .infinity by rw [Spec.Weierstrass.mul]; simp, Int.natCast_zero,
      Lean.Grind.IntModule.zero_zsmul] at this
    exact this
  have fn : (C.n : Int) • f P = 0 := by rw [← hf.mul hP, hn, hO]
  have smod : ∀ m : Nat, (m : Int) • f P = ((m % C.n : Nat) : Int) • f P := fun m => by
    conv => lhs; rw [← Nat.div_add_mod m C.n]
    rw [Int.natCast_add, Int.natCast_mul, Lean.Grind.IntModule.add_zsmul, Int.mul_comm,
      Lean.Grind.IntModule.mul_zsmul, fn, Lean.Grind.IntModule.zsmul_zero, Lean.Grind.AddCommMonoid.zero_add]
  have fG : f (G C) = f P + f P := by rw [← h2, hf.add hP hP]
  rw [hC.group_zmul hf hP, hf.mul hG, fG, Int.sub_eq_add_neg, Lean.Grind.IntModule.add_zsmul,
    Lean.Grind.IntModule.neg_zsmul, fn]
  rw [show (2 * (k' : Int)) = (k' : Int) + k' by omega_using [], Lean.Grind.IntModule.add_zsmul,
    Lean.Grind.IntModule.zsmul_add, Lean.Grind.AddCommGroup.neg_zero, Lean.Grind.AddCommMonoid.add_zero,
    smod k', smod k, hkk]

end

/-- A run of `k` ranges of `l` bytes from `a` in place of the range of `l k`. -/
theorem unch_runs {base : Addr} {V W : List (Nat × Nat)} {m m' : Mem} {a l k : Nat}
    (h : Unch base (V ++ (a, l * k) :: W) m m') :
    Unch base (V ++ (List.range k).map (fun i => (a + l * i, l)) ++ W) m m' := by
  intro x hx
  apply h x
  intro w hw
  simp only [List.mem_append, List.mem_cons] at hw
  rcases hw with hw | rfl | hw
  · exact hx w (List.mem_append_left _ (List.mem_append_left _ hw))
  · have key : ∀ j ≤ k, ofs base x < a ∨ a + l * j ≤ ofs base x := by
      intro j hj
      induction j with
      | zero => omega_using []
      | succ j ih =>
        have h1 := ih (by omega_using [hj])
        have h2 := hx (a + l * j, l) (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega_using [hj]), rfl⟩)))
        dsimp only at h2
        rw [Nat.mul_succ]
        omega_using [h1, h2]
    exact key k (Nat.le_refl _)
  · exact hx w (List.mem_append_right _ hw)

end VG.Proof.Weierstrass
