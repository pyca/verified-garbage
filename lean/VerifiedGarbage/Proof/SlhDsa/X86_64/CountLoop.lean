module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: rules about loops alone, for proofs with nothing else in common.

/-!
# SLH-DSA on x86-64: counting loops

A loop on `jne` whose passes count to `N`, in one run (`count_wp`) and in two
(`count_rel`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64

open VG VG.X86_64

theorem eval_ne_of {s : State} {b : Bool} (h : s.zf = some b) : isa.eval .ne s = some (!b) := by
  show s.zf.map (!·) = _; rw [h]; rfl

/-- A loop that counts to `N`, from an invariant at `n < N`. -/
theorem count_wp {body : Prog isa} {I : Nat → State → Prop} {N : Nat}
    (h : ∀ n < N, ∀ s, I n s → WP isa body s fun s' => I (n + 1) s' ∧ s'.zf = some (decide (n + 1 = N))) {n : Nat} (hn : n < N) {s : State}
    (hs : I n s) : WP isa (.loop body .ne) s (I N) := by
  refine WP.loop (M := isa) (Inv := fun (m : Nat) (u : State) => 1 ≤ m ∧ m ≤ N ∧ I (N - m) u) (fun m u hu => ?_) (N - n) s
    ⟨by omega_using [hn], Nat.sub_le _ _, by rw [show N - (N - n) = n by omega_using [hn]]; exact hs⟩
  obtain ⟨h₁, h₂, hu⟩ := hu
  refine WP.mono (h _ (by omega_using [h₁, h₂]) u hu) fun u' ⟨hu', z⟩ => ?_
  by_cases c : m = 1
  · subst c
    rw [show N - 1 + 1 = N by omega_using [h₂]] at hu' z
    exact Or.inl ⟨by rw [eval_ne_of z, decide_eq_true rfl]; rfl, hu'⟩
  · refine Or.inr ⟨by rw [eval_ne_of z, decide_eq_false (by omega_using [c, h₁, h₂])]; rfl, m - 1, by omega_using [h₁],
      ⟨by omega_using [c, h₁], by omega_using [h₂], ?_⟩⟩
    rw [show N - (m - 1) = N - m + 1 by omega_using [c, h₁, h₂]]; exact hu'

/-- Such a loop in two runs. -/
theorem count_rel {body : Prog isa} {I₁ I₂ : Nat → State → Prop} {N : Nat}
    (hct : ∀ n < N, RelCT isa (fun a b => I₁ n a ∧ I₂ n b) body fun _ _ => True)
    (h₁ : ∀ n < N, ∀ s, I₁ n s → WP isa body s fun s' => I₁ (n + 1) s' ∧ s'.zf = some (decide (n + 1 = N)))
    (h₂ : ∀ n < N, ∀ s, I₂ n s → WP isa body s fun s' => I₂ (n + 1) s' ∧ s'.zf = some (decide (n + 1 = N))) {n : Nat} (hn : n < N) :
    RelCT isa (fun a b => I₁ n a ∧ I₂ n b) (.loop body .ne) fun _ _ => True := by
  refine RelCT.mono (RelCT.loop (fun m a b => 1 ≤ m ∧ m ≤ N ∧ I₁ (N - m) a ∧ I₂ (N - m) b) (fun m => ?_) (N - n))
    (fun _ _ h => ⟨by omega_using [hn], Nat.sub_le _ _, by rw [show N - (N - n) = n by omega_using [hn]]; exact h⟩) fun _ _ h => h
  by_cases hm : 1 ≤ m ∧ m ≤ N
  swap
  · exact RelCT.of_false fun _ _ h => hm ⟨h.1, h.2.1⟩
  have hl : N - m < N := by omega_using [hm]
  refine RelCT.mono (RelCT.wp (hct _ hl) fun a b h => ⟨h₁ _ hl a h.1, h₂ _ hl b h.2⟩) (fun _ _ h => h.2.2)
    fun a b ⟨_, ⟨ha, za⟩, ⟨hb, zb⟩⟩ => ⟨by rw [eval_ne_of za, eval_ne_of zb], fun _ => trivial, fun ht => ?_⟩
  rw [eval_ne_of za] at ht
  have c : ¬ N - m + 1 = N := fun c => by rw [decide_eq_true c] at ht; cases ht
  refine ⟨m - 1, by omega_using [hm], by omega_using [hm, c], by omega_using [hm], ?_⟩
  rw [show N - (m - 1) = N - m + 1 by omega_using [hm, c]]; exact ⟨ha, hb⟩

end VG.Proof.SlhDsa.X86_64
