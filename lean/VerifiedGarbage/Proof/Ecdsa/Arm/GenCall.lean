module

public import VerifiedGarbage.Proof.Ecdsa.Arm.HComb
import VerifiedGarbage.Proof.X25519.Arm.Instr
import VerifiedGarbage.Proof.Weierstrass.Arm.Saves
import VerifiedGarbage.Proof.Weierstrass.Arm.TCombCorrect
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Omega

/-!
# `[k]G` by a call of `vg_<curve>_mul_g` on 32-bit ARM

The comb (`Cfg.hGenA`, `hGenC`, `hGenWC`) as a function of its own,
`genFnOf` (`Impl/Ecdsa/Arm/HComb.lean`), which signing, the public key and
the verification call (`callGen`) rather than each holding a copy of it.

`genFnOf_ok`: the function, from the working space at `r0`, keeps the
callee-saved registers in `o`'s 36 bytes (`r10` in `lr`, which the comb's own
calls keep) and does what its body does, if the body changes neither those
bytes nor `lr`, `r12` and `sp`. `callGen_ok`: its call gives what the body
gives in place (`GeneratorPost`), the working space at `r12` again and `lr`
back from `r10`, for a body that writes only `W` (`GeneratorPostW`), apart
from `o`'s bytes, both of which lie within what the generator may write.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Arm

open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass
open VG.Impl.Ecdsa.Arm
open VG.Proof.Mont.Arm VG.Proof.Mont VG.Proof.Weierstrass.Arm VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.X25519.Arm (Rest Upd wp_mov op2_reg)
open VG.Proof.Weierstrass.Arm.TComb (TableMem)

variable {c : Cfg}

theorem genSaved_eq (o : Nat) : genSaved o = [(.r4, o), (.r5, o + 4), (.r6, o + 8),
    (.r7, o + 12), (.r8, o + 16), (.r9, o + 20), (.r11, o + 28), (.lr, o + 32)] := rfl

theorem genSaved_bounds {o : Nat} (ho : o + 36 ≤ 4096) : ∀ p ∈ genSaved o, p.2 + 4 ≤ size := by
  have hsz : size = 4096 := rfl
  rw [genSaved_eq]; intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_using [ho, hsz]

theorem genSaved_pairwise (o : Nat) :
    (genSaved o).Pairwise (fun p q => p.2 + 4 ≤ q.2 ∨ q.2 + 4 ≤ p.2) := by
  rw [genSaved_eq]; simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
  omega_using []

theorem genSaved_regs (o : Nat) : ((genSaved o).map Prod.fst).Nodup ∧ ∀ p ∈ genSaved o, p.1 ≠ .r12 := by
  rw [genSaved_eq]
  refine ⟨by simp only [List.map_cons, List.map_nil]; decide, fun p hp => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The registers' words lie in `o`'s 36 bytes. -/
theorem genSaved_in (o : Nat) : ∀ p ∈ genSaved o, o ≤ p.2 ∧ p.2 + 4 ≤ o + 36 := by
  rw [genSaved_eq]; intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_using []

/-- `vg_<curve>_mul_g` (`genFnOf o body`), from the working space at `r0`
(`base`), its `8192` bytes the only memory it may write: it returns with the
callee-saved registers and `sp` kept and `r12 = ws`, having changed only `o`'s
36 bytes and what the body changes, with what the body leaves (`Q`, of the
memory), for a body that keeps `lr`, `r12`, `sp` and `o`'s bytes. -/
theorem genFnOf_ok {o : Nat} {W : List (Nat × Nat)} {body : Prog isa} {Q : State → Prop}
    (ho : o + 36 ≤ 4096) (hoW : ∀ w ∈ W, o + 36 ≤ w.1 ∨ w.1 + w.2 ≤ o)
    (hQ : ∀ {t t' : State}, t'.mem = t.mem → Q t → Q t')
    {s : State} {base : Addr} (hb : State.addr (s.gpr .r0) = base) (hf : Far s base 8192)
    (hB : ∀ {s₂ : State}, Scr s₂ base size → Far s₂ base 8192 → s₂.rd = s.rd → s₂.wr = s.wr →
      s₂.syms = s.syms → Unch base [(o, 36)] s.mem s₂.mem →
      WP isa body s₂ fun t => Rest powClob s₂ t ∧ Unch base W s₂.mem t.mem ∧ Q t) :
    WP isa (genFnOf o body) s fun s' => abiPreserved s s' ∧ s'.gpr .r12 = s.gpr .r0 ∧ s'.rd = s.rd ∧
      s'.wr = s.wr ∧ Unch base ((o, 36) :: W) s.mem s'.mem ∧ Q s' := by
  have hsz : size = 4096 := rfl
  have hfit := hf.nowrap
  obtain hs₁ : ∀ {s₁ : State}, Upd s s₁ wb (s.gpr .r0) → Scr s₁ base size := fun u₁ =>
    ⟨by rw [u₁.gpr]; exact hb, ⟨8192, by decide, by decide, by rw [u₁.wr]; exact hf.wr⟩,
      by omega_using [hfit, hsz], by decide⟩
  rw [genFnOf]
  refine WP.seq (WP.mono_syms (Q := fun s₂₀ => ∃ s₁, Upd s s₁ wb (s.gpr .r0) ∧ Rest [] s₁ s₂₀ ∧
      Outs base ((genSaved o).map fun p => (p.2, 4)) s₁.mem s₂₀.mem ∧
      ∀ p ∈ genSaved o, s₂₀.mem.readW (off base p.2) 32 = s₁.gpr p.1)
    (wp_mov (op2_reg _ _) fun s₁ u₁ => WP.mono (strs_ok (hs₁ u₁) (genSaved o) (genSaved_bounds ho)
      (genSaved_pairwise o)) fun s₂₀ h => ⟨s₁, u₁, h⟩)
    fun s₂₀ ⟨s₁, u₁, K₂₀, O₂₀, V₂₀⟩ sy₂₀ => ?_)
  obtain hf₁ : Far s₁ base 8192 := ⟨by rw [u₁.wr]; exact hf.wr, hfit⟩
  refine WP.seq (WP.mono_syms (Q := fun s₂ => Upd s₂₀ s₂ .lr (s₂₀.gpr .r10))
    (wp_mov (op2_reg _ _) fun s₂ u₂ => WP.block_nil u₂) fun s₂ u₂ sy₂ => ?_)
  obtain K₂ : Rest [.lr] s₁ s₂ := (K₂₀.mono fun _ h => absurd h List.not_mem_nil).trans (u₂.rest (by simp))
  obtain O₂ : Outs base ((genSaved o).map fun p => (p.2, 4)) s₁.mem s₂.mem := by rw [u₂.mem]; exact O₂₀
  obtain V₂ : ∀ p ∈ genSaved o, s₂.mem.readW (off base p.2) 32 = s₁.gpr p.1 := fun p hp => by
    rw [u₂.mem]; exact V₂₀ p hp
  obtain l₂ : s₂.gpr .lr = s.gpr .r10 := by rw [u₂.gpr, K₂₀.gpr _ (by simp), u₁.other _ (by decide)]
  obtain hs₂ := (hs₁ u₁).of_rest K₂ (by decide)
  obtain hf₂ := hf₁.of_rest K₂
  obtain U₂ : Unch base [(o, 36)] s.mem s₂.mem := by
    rw [← u₁.mem]
    exact (VG.Proof.Weierstrass.Arm.Outs.unch O₂).cover fun w hw => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      exact ⟨(o, 36), List.mem_singleton_self _, (genSaved_in o p hp).1, (genSaved_in o p hp).2⟩
  refine WP.seq (WP.mono (hB hs₂ hf₂ (by rw [K₂.rd, u₁.rd]) (by rw [K₂.wr, u₁.wr])
    (by rw [sy₂, sy₂₀]) U₂) fun s₃₀ ⟨K₃, U₃₀, Q₃₀⟩ => ?_)
  refine WP.seq (wp_mov (op2_reg _ _) fun s₃ u₃ => WP.block_nil ?_)
  obtain l₃ : s₃.gpr .r10 = s.gpr .r10 := by rw [u₃.gpr, K₃.gpr _ (by decide), l₂]
  obtain U₃ : Unch base W s₂.mem s₃.mem := by rw [u₃.mem]; exact U₃₀
  obtain hs₃ := (hs₂.of_rest K₃ (by decide)).of_rest (u₃.rest (ws := [.r10]) (by simp)) (by decide)
  refine WP.mono (ldrs_ok hs₃ (genSaved o) (genSaved_bounds ho) (genSaved_regs o).1 (genSaved_regs o).2)
    fun s₄ ⟨M₄, K₄, V₄⟩ => ?_
  obtain kept : ∀ p ∈ genSaved o, s₃.mem.readW (off base p.2) 32 = s₂.mem.readW (off base p.2) 32 := by
    intro p hp
    refine VG.Proof.Weierstrass.Arm.Unch.readW32 U₃ (fun w hw => ?_)
      (by have := genSaved_bounds ho p hp; omega_arith)
    obtain ⟨h1, h2⟩ := genSaved_in o p hp
    rcases hoW w hw with h | h <;> [exact .inl (by omega_arith); exact .inr (by omega_arith)]
  refine ⟨⟨fun r hr => ?_, by rw [K₄.sp, u₃.sp, K₃.sp, K₂.sp, u₁.sp]⟩, ?_,
    by rw [K₄.rd, u₃.rd, K₃.rd, K₂.rd, u₁.rd], by rw [K₄.wr, u₃.wr, K₃.wr, K₂.wr, u₁.wr], ?_,
    hQ (by rw [M₄, u₃.mem]) Q₃₀⟩
  · by_cases h10 : r = .r10
    · subst h10
      rw [K₄.gpr _ (by simp only [genSaved_eq, List.map_cons, List.map_nil]; decide), l₃]
    obtain hp : ∃ d, (r, d) ∈ genSaved o := by
      simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [genSaved_eq]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl h10 |
        exact ⟨_, by repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)⟩
    obtain ⟨d, hd⟩ := hp
    rw [V₄ _ hd, kept _ hd, V₂ _ hd, u₁.other _ (by
      intro h; subst h; simp [preserved] at hr)]
  · rw [K₄.gpr _ (by simp only [genSaved_eq, List.map_cons, List.map_nil]; decide), u₃.other _ (by decide),
      K₃.gpr _ (by decide), K₂.gpr _ (by decide), u₁.gpr]
  · rw [M₄]
    exact U₂.trans U₃

end VG.Proof.Ecdsa.Arm
