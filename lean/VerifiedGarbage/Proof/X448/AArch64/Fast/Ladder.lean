module

public import VerifiedGarbage.Proof.X448.AArch64.Fast.Bounds
public import VerifiedGarbage.Proof.X448.AArch64.Fast.Chain
public import VerifiedGarbage.Proof.X448.AArch64.Fast.Phases
public import VerifiedGarbage.Proof.X448.AArch64.Weak.Counters
public import VerifiedGarbage.Proof.X448.AArch64.Weak.FinalSwap
public import VerifiedGarbage.Proof.X448.AArch64.Weak.Iter
import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# X448 on AArch64: the Montgomery ladder's iterations

Untrusted: everything here is checked by Lean. Each iteration consumes one
scalar bit and updates the five ladder slots according to `ladderStep`.
-/

@[expose] public section

namespace VG.Proof.X448.AArch64.Fast

open VG VG.AArch64
open VG.Impl.X448.AArch64 (ld st slot X1 X2 Z2 X3 Z3 A B C D AA BB E DA CB T0 T1 T2 T3 T4 T5 T6 T7 SWAP BITS ACC TMP)
open VG.Proof.X448.AArch64 (Keeps Scr word off Outside Outside2 limbs FieldMem ofs Slot mask writeW_outside)
open VG.Proof.X448.AArch64.Weak (Index Env cswap_fst cswap_snd counter_zero ofs_off')
open VG.Proof.Curve448.AArch64.Fast (Mb Ib)
open VG.Proof.X448 (ladderAfter ladderStep_eq ladderAfter_step bit bit_le ladderAfter_swap_le)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

def stepEnvF (sw : Bool) (e : Env) : Env := stepOpsEnv (bflyEnv sw e)

theorem stepEnvF_eval (e : Env) (st : Spec.X448.Ladder) (k : Nat) (u : Spec.X448.Fe) (t : Nat)
    (h0 : e 0 = u) (h1 : e 1 = st.x2) (h2 : e 2 = st.z2) (h3 : e 3 = st.x3) (h4 : e 4 = st.z3) :
    stepEnvF (decide (st.swap ^^^ bit k t = 1)) e 0 = u ∧
    stepEnvF (decide (st.swap ^^^ bit k t = 1)) e 1 = (Spec.X448.ladderStep k u st t).x2 ∧
    stepEnvF (decide (st.swap ^^^ bit k t = 1)) e 2 = (Spec.X448.ladderStep k u st t).z2 ∧
    stepEnvF (decide (st.swap ^^^ bit k t = 1)) e 3 = (Spec.X448.ladderStep k u st t).x3 ∧
    stepEnvF (decide (st.swap ^^^ bit k t = 1)) e 4 = (Spec.X448.ladderStep k u st t).z3 := by
  rw [ladderStep_eq]
  cases hsw : decide (st.swap ^^^ bit k t = 1)
  all_goals
    simp (config := {decide := true}) only [stepEnvF, stepOpsEnv, bflyEnv, swp, Fun.update_apply,
      cswap_fst, cswap_snd, hsw, h0, h1, h2, h3, h4, ite_true, ite_false, Bool.false_eq_true]

/-- The ladder's loop invariant. -/
structure LInv (base : Addr) (k : Nat) (u : Spec.X448.Fe) (s₀ s : State) (n : Nat) : Prop where
  scr : Scr s base
  env : BEnv s.mem base
  red : ∀ i : Index, i.val ∈ [0, 1, 2, 3, 4] → Bnd Mb s.mem base (slot i.val)
  regs : Keeps (.x19 :: fclob) s₀ s
  x19 : s.gpr .x19 = BitVec.ofNat 64 n
  mem : Outside2 base 16 2864 ACC 1152 s₀.mem s.mem
  x1 : EV s.mem base 0 = u
  x2 : EV s.mem base 1 = (ladderAfter k u n).x2
  z2 : EV s.mem base 2 = (ladderAfter k u n).z2
  x3 : EV s.mem base 3 = (ladderAfter k u n).x3
  z3 : EV s.mem base 4 = (ladderAfter k u n).z3
  swap : word s.mem base SWAP = BitVec.ofNat 64 (ladderAfter k u n).swap

theorem step_ok {s₀ s : State} {base : Addr} {k : Nat} {u : Spec.X448.Fe} {n : Nat} (hn : n < 448)
    (hbits : ∀ t < 448, s₀.mem (off base (BITS + t)) = BitVec.ofNat 8 (bit k t))
    (hi : LInv base k u s₀ s (n + 1)) :
    WP isa Impl.X448.AArch64.Fast.step s fun t => LInv base k u s₀ t n ∧ (t.gpr .x19 == 0) = decide (n = 0) := by
  have hs := hi.scr
  have bitval : s.mem (off base (BITS + n)) = BitVec.ofNat 8 (bit k n) := by
    rw [hi.mem _ (by rw [ofs_off' base (by simp only [BITS]; omega_using [hn])]; simp only [BITS]; omega_using [])
      (by rw [ofs_off' base (by simp only [BITS]; omega_using [hn])]; simp only [BITS, ACC]; omega_using [hn])]
    exact hbits n hn
  rw [Impl.X448.AArch64.Fast.step, WP.seq_iff, WP.block_append_iff]
  refine WP.mono (VG.Proof.X448.AArch64.Weak.stepPre_ok hs hn hi.x19 (by have := bit_le k n; omega_using [this])
    (by have := ladderAfter_swap_le k u (n := n + 1) (by omega_using [hn]); omega_using [this]) bitval hi.swap)
    fun s₁ ⟨b₁, c₁, g₁, rd₁, wr₁, m₁⟩ => ?_
  have hs₁ : Scr s₁ base := ⟨(g₁ _ (by decide)).trans hs.x3, (g₁ _ (by decide)).trans hs.mask, wr₁ ▸ hs.wr,
    hs.nowrap⟩
  have out₁ : Outside base SWAP 8 s.mem s₁.mem := by
    rw [m₁]; exact writeW_outside _ _ _ (by decide)
  have l₁ : ∀ i : Index, ∀ j < 8, limbs s₁.mem base (slot i.val) j = limbs s.mem base (slot i.val) j := by
    intro i j hj
    exact out₁.limbs (Or.inr (by simp only [slot, SWAP]; omega_using []))
      (Nat.le_trans (VG.Proof.X448.AArch64.Weak.slot_bound i) (by decide)) (by omega_using [hj])
  have same₁ : Same base [] s.mem s₁.mem := fun i _ j hj => l₁ i j hj
  have e₁ : EV s₁.mem base = EV s.mem base := funext fun i => same₁.env (by simp)
  refine WP.mono (bflyE hs₁ (fun i => same₁.bnd (by simp) (hi.env i))
    (fun i hi' => same₁.bnd (by simp) (hi.red i (by simp at hi' ⊢; omega_using [hi']))) c₁) fun s₂ ⟨k₂, b₂, sm₂, e₂⟩ => ?_
  have hs₂ := k₂.scr hs₁
  have r₂ : Bnd Mb s₂.mem base (slot (0 : Index).val) :=
    sm₂.bnd (by decide) (same₁.bnd (by simp) (hi.red 0 (by decide)))
  refine WP.mono (stepOps_ok hs₂ b₂ r₂) fun s₃ ⟨k₃, b₃, r₃, e₃⟩ => ?_
  have core := k₂.trans k₃
  have b₃' : s₃.gpr .x19 = BitVec.ofNat 64 n := (core.regs.1 _ (by decide)).trans b₁
  have vals := stepEnvF_eval (EV s.mem base) (ladderAfter k u (n + 1)) k u n
    hi.x1 hi.x2 hi.z2 hi.x3 hi.z3
  have e₄ : EV s₃.mem base = stepEnvF (decide ((ladderAfter k u (n + 1)).swap ^^^ bit k n = 1))
      (EV s.mem base) := by rw [e₃, e₂, e₁]; rfl
  rw [← ladderAfter_step k u hn, ← e₄] at vals
  refine ⟨⟨core.scr hs₁, b₃, r₃, ?_, b₃', ?_, vals.1, vals.2.1, vals.2.2.1, vals.2.2.2.1, vals.2.2.2.2, ?_⟩,
    counter_zero (by omega_using [hn]) b₃'⟩
  · refine hi.regs.trans ⟨?_, core.regs.2.1.trans rd₁, core.regs.2.2.trans wr₁⟩
    intro r hr
    have hwork : r ∉ fclob := fun h => hr (List.mem_cons_of_mem _ h)
    have hpre : r ∉ [Reg.x19, .x4, .x5, .x6, .x11] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun h => hr (by subst r; decide), fun h => hwork (by subst r; decide),
        fun h => hwork (by subst r; decide), fun h => hwork (by subst r; decide),
        fun h => hwork (by subst r; decide)⟩
    rw [core.regs.1 r hwork, g₁ r hpre]
  · refine hi.mem.trans ?_
    intro p hp hq
    rw [core.mem p (by omega_using [hp]) hq, out₁ p (by simp only [SWAP]; omega_using [hp])]
  · rw [core.mem.word (by simp only [SWAP]; omega_using []) (by simp only [SWAP, ACC]; omega_using []) (by decide),
      m₁, ladderAfter_step k u hn]
    exact Mem.readW_writeW_self64 _ _ _

end VG.Proof.X448.AArch64.Fast

end

/-!
# X448 on AArch64: all 448 ladder iterations, and the final swap

Untrusted: everything here is checked by Lean.
-/

@[expose] public section

namespace VG.Proof.X448.AArch64.Fast

open VG VG.AArch64
open VG.Impl.X448.AArch64 (ld st slot X1 X2 Z2 X3 Z3 A B C D AA BB E DA CB T0 T1 T2 T3 T4 T5 T6 T7 SWAP BITS ACC TMP)
open VG.Proof.X448.AArch64 (Keeps Scr word off Outside Outside2 limbs FieldMem ofs Slot mask)
open VG.Proof.X448.AArch64.Weak (Index Env setCounter_ok opSwap swapMask_ok)
open VG.Proof.Curve448.AArch64.Fast (Mb Ib)
open VG.Proof.X448 (bit)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

theorem loop_ok {s₀ : State} {base : Addr} {k : Nat} {u : Spec.X448.Fe}
    (hbits : ∀ t < 448, s₀.mem (off base (BITS + t)) = BitVec.ofNat 8 (bit k t)) :
    ∀ n, ∀ s, 1 ≤ n → n ≤ 448 → LInv base k u s₀ s n →
      WP isa (.loop Impl.X448.AArch64.Fast.step (.nonzero .x .x19)) s fun s' => LInv base k u s₀ s' 0 := by
  intro n s h1 h2 hi
  refine WP.loop (M := isa) (body := Impl.X448.AArch64.Fast.step) (c := .nonzero .x .x19)
    (Q := fun s' => LInv base k u s₀ s' 0)
    (fun m (s : State) => 1 ≤ m ∧ m ≤ 448 ∧ LInv base k u s₀ s m) ?_ n s ⟨h1, h2, hi⟩
  intro m s ⟨h1, h2, hi⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega_using [h1]⟩
  refine WP.mono (step_ok (by omega_using [h2]) hbits hi) fun s' ⟨hi', hz⟩ => ?_
  simp only [eval, State.read, BitVec.setWidth_eq, bne, hz]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact .inl ⟨rfl, hi'⟩
  · refine .inr ⟨by simp only [decide_eq_false (by omega_using [hm] : ¬m = 0), Bool.not_false], m, by omega_using [],
      by omega_using [hm], by omega_using [h2], hi'⟩

theorem ladder_ok {s₀ s : State} {base : Addr} {k : Nat} {u : Spec.X448.Fe}
    (hbits : ∀ t < 448, s₀.mem (off base (BITS + t)) = BitVec.ofNat 8 (bit k t))
    (hi : ∀ s', s'.gpr .x19 = BitVec.ofNat 64 448 → (∀ r, r ≠ .x19 → s'.gpr r = s.gpr r) →
      s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → LInv base k u s₀ s' 448) :
    WP isa Impl.X448.AArch64.Fast.ladder s fun s' => LInv base k u s₀ s' 0 :=
  WP.seq (WP.mono (setCounter_ok s 448 (by decide))
    fun s' ⟨h1, h2, h3, h4, h5⟩ => loop_ok hbits 448 s' (by omega_using []) (by omega_using []) (hi s' h1 h2 h3 h4 h5))

theorem lastSwap_ok {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base)
    {sw : Nat} (hsw : sw < 2) (hw : word s.mem base SWAP = BitVec.ofNat 64 sw) :
    WP isa (.block Impl.X448.AArch64.Weak.lastSwap) s fun t => FKeep base s t ∧ BEnv t.mem base ∧
      EV t.mem base = opSwap 2 4 (decide (sw = 1)) (opSwap 1 3 (decide (sw = 1)) (EV s.mem base)) := by
  rw [Impl.X448.AArch64.Weak.lastSwap, List.append_assoc, WP.block_append_iff]
  refine WP.mono (swapMask_ok hs hsw hw) fun t ⟨tc, tm, tk⟩ => ?_
  have kt : FKeep base s t := ⟨tk.mono (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide), tm ▸ Outside2.refl _ _ _ _ _ _⟩
  have ts := kt.scr hs
  rw [WP.block_append_iff]
  refine WP.mono (cswapE ts (tm ▸ hb) 1 3 (by decide) tc) fun u ⟨ku, bu, cu, _, _, _, eu⟩ => ?_
  refine WP.mono (cswapE (ku.scr ts) bu 2 4 (by decide) (cu.trans tc)) fun v ⟨kv, bv, _, _, _, _, ev⟩ =>
    ⟨kt.trans (ku.trans kv), bv, by rw [ev, eu, tm]⟩

end VG.Proof.X448.AArch64.Fast
