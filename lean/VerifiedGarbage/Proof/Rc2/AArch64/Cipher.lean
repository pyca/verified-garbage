module

public import VerifiedGarbage.Proof.Rc2.AArch64.Rounds
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint

/-! # Composition of RC2's sixteen rounds -/

@[expose] public section

namespace VG.Proof.Rc2.AArch64

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.Rc2.AArch64

theorem foldWords_ok (code : Nat → List Instr)
    (step : Spec.Rc2.Schedule → Nat → Spec.Rc2.State → Spec.Rc2.State) (is : List Nat)
    {r : Nat}
    (correct : ∀ i ∈ is, ∀ (s : State) (v : Spec.Rc2.State), Words s v →
      s.gpr .x10 = s.gpr .x0 + BitVec.ofNat 64 (8 * r) →
      (InRegions (s.rd ++ s.wr) (s.gpr .x0) 128) →
      WP isa (.block (code i)) s (fun s' =>
        Words s' (step (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) i v) ∧ Keep roundWrites s s'))
    (s : State) (v : Spec.Rc2.State) (hv : Words s v)
    (ptr : s.gpr .x10 = s.gpr .x0 + BitVec.ofNat 64 (8 * r))
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x0) 128) :
    WP isa (.block (is.flatMap code)) s (fun s' =>
      Words s' (is.foldl (fun v i => step (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) i v) v) ∧
      Keep roundWrites s s') := by
  induction is generalizing s v with
  | nil =>
    apply WP.block_nil
    exact ⟨hv, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩
  | cons i is ih =>
    rw [List.flatMap_cons, WP.block_append_iff]
    apply WP.mono (correct i (by simp) s v hv ptr readable)
    intro s₁ h₁
    have ptr₁ := h₁.2.reg .x0 (by decide)
    have read₁ : InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .x0) 128 := by
      rw [h₁.2.rd, h₁.2.wr, ptr₁]; exact readable
    apply WP.mono (ih (fun j hj => correct j (List.mem_cons_of_mem _ hj)) s₁ _ h₁.1
      (by rw [ptr₁, h₁.2.reg .x10 (by decide), ptr]) read₁)
    intro s₂ h₂
    refine ⟨?_, h₁.2.trans h₂.2⟩
    rw [h₁.2.mem, ptr₁] at h₂
    exact h₂.1

theorem mixRound_ok (s : State) (v : Spec.Rc2.State) (hv : Words s v)
    (j : Nat) (hj : j < 16) (ptr : s.gpr .x10 = s.gpr .x0 + BitVec.ofNat 64 (8 * j))
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x0) 128) :
    WP isa (.block ([0, 1, 2, 3].flatMap (fun i => mix i i))) s (fun s' =>
      Words s' (Spec.Rc2.mixRound (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) j v) ∧
      Keep roundWrites s s') := by
  apply foldWords_ok (step := fun k i v => Spec.Rc2.mix k (4 * j + i) i v) _ _ _ s v hv ptr readable
  intro i hi s v hv ptr readable
  have bound : i < 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega_using [hi]
  apply WP.mono (mix_ok s v hv i j i bound (by omega_using [hj, bound]) ptr readable)
  exact fun _ h => ⟨h.1, h.2.round⟩

theorem reverseMixRound_ok (s : State) (v : Spec.Rc2.State) (hv : Words s v)
    (j : Nat) (hj : j < 16) (ptr : s.gpr .x10 = s.gpr .x0 + BitVec.ofNat 64 (8 * j))
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x0) 128) :
    WP isa (.block ([3, 2, 1, 0].flatMap (fun i => reverseMix i i))) s (fun s' =>
      Words s' (Spec.Rc2.reverseMixRound (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) j v) ∧
      Keep roundWrites s s') := by
  apply foldWords_ok (step := fun k i v => Spec.Rc2.reverseMix k (4 * j + i) i v) _ _ _ s v hv ptr readable
  intro i hi s v hv ptr readable
  have bound : i < 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega_using [hi]
  apply WP.mono (reverseMix_ok s v hv i j i bound (by omega_using [hj, bound]) ptr readable)
  exact fun _ h => ⟨h.1, h.2.round⟩

def mashRoundSpec (d : Spec.Rc2.Direction) (k : Spec.Rc2.Schedule)
    (v : Spec.Rc2.State) : Spec.Rc2.State :=
  match d with
  | .encrypt => Spec.Rc2.mashRound k v
  | .decrypt => Spec.Rc2.reverseMashRound k v

theorem mashRound_ok (d : Spec.Rc2.Direction) (s : State) (v : Spec.Rc2.State) (hv : Words s v)
    {r : Nat} (ptr : s.gpr .x10 = s.gpr .x0 + BitVec.ofNat 64 (8 * r))
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x0) 128) :
    WP isa (.block ((order d).flatMap (mash d))) s (fun s' =>
      Words s' (mashRoundSpec d (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) v) ∧
      Keep roundWrites s s') := by
  have he (k : Spec.Rc2.Schedule) : mashRoundSpec d k v =
      (order d).foldl (fun v i => mashSpec d k i v) v := by cases d <;> rfl
  simp only [he]
  apply foldWords_ok (step := fun k i v => mashSpec d k i v) _ _ _ s v hv ptr readable
  intro i hi s v hv ptr readable
  have bound : i < 4 := by
    cases d <;>
    · simp only [order, List.mem_cons, List.not_mem_nil, or_false] at hi
      omega_using [hi]
  apply WP.mono (mash_ok d s v hv i bound readable)
  exact fun _ h => ⟨h.1, h.2.round⟩

def roundSpec (d : Spec.Rc2.Direction) (k : Spec.Rc2.Schedule) (j : Nat)
    (v : Spec.Rc2.State) : Spec.Rc2.State :=
  let v := match d with
    | .encrypt => Spec.Rc2.mixRound k j v
    | .decrypt => Spec.Rc2.reverseMixRound k (15 - j) v
  if j = 4 ∨ j = 10 then mashRoundSpec d k v else v

/-- The key words' row of round `j`. -/
def keyRow : Spec.Rc2.Direction → Nat → Nat
  | .encrypt, j => j
  | .decrypt, j => 15 - j

/-- The registers the rounds write. -/
def loopWrites : List Reg := .x10 :: .x11 :: roundWrites

/-- The bits of the rounds from `j` on. -/
def bitsFrom (j : Nat) : BitVec 64 := BitVec.ofNat 64 (mashBits / 2 ^ j)

theorem bits_low : ∀ j < 16, (bitsFrom j &&& 1 != 0) = decide (j = 4 ∨ j = 10) := by decide
theorem bits_next : ∀ j < 16, bitsFrom j >>> 1 = bitsFrom (j + 1) := by decide
theorem bits_end : ∀ j < 16, (bitsFrom (j + 1) - 1 != 0) = decide (j + 1 < 16) := by decide

theorem bitStep_run (s : State) :
    runBlock isa [imm .x4 1, .logic .and .x .x4 .x11 .x4, .lsr .x .x11 .x11 1] s =
      some (((s.write .x .x4 1).write .x .x4 (s.gpr .x11 &&& 1)).write .x .x11 (s.gpr .x11 >>> 1)) := by
  simp only [reduceCtorEq, ↓reduceIte, Nat.reduceLT, Nat.reduceMul, imm, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
    gpr_write, BitVec.setWidth_eq]
  rfl

theorem mix_decomp (d : Spec.Rc2.Direction) (s : State) (v : Spec.Rc2.State) (hv : Words s v)
    (j : Nat) (hj : j < 16) (ptr : s.gpr .x10 = s.gpr .x0 + BitVec.ofNat 64 (8 * keyRow d j))
    (hb : s.gpr .x11 = bitsFrom j) (readable : InRegions (s.rd ++ s.wr) (s.gpr .x0) 128) :
    WP isa (.block (mixRound d)) s fun s' =>
      Words s' (match d with
        | .encrypt => Spec.Rc2.mixRound (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) j v
        | .decrypt => Spec.Rc2.reverseMixRound (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) (15 - j) v) ∧
      (j + 1 < 16 → s'.gpr .x10 = s'.gpr .x0 + BitVec.ofNat 64 (8 * keyRow d (j + 1))) ∧
      s'.gpr .x11 = bitsFrom (j + 1) ∧ s'.gpr .x4 = bitsFrom j &&& 1 ∧ Keep loopWrites s s' := by
  have tail (x : BitVec 64) (i : Instr) (s₁ : State) (hi : exec i s₁ = some (s₁.write .x .x10 x))
      (w : Spec.Rc2.State) (hw : Words s₁ w) (hk : Keep roundWrites s s₁) :
      WP isa (.block ([i] ++ [imm .x4 1, .logic .and .x .x4 .x11 .x4, .lsr .x .x11 .x11 1])) s₁ fun s' =>
        Words s' w ∧ s'.gpr .x10 = x ∧ s'.gpr .x0 = s.gpr .x0 ∧
        s'.gpr .x11 = bitsFrom (j + 1) ∧ s'.gpr .x4 = bitsFrom j &&& 1 ∧ Keep loopWrites s s' := by
    have b₁ : s₁.gpr .x11 = bitsFrom j := (hk.reg .x11 (by decide)).trans hb
    rw [WP.block_append_iff]
    refine WP.of_runBlock ⟨s₁.write .x .x10 x, by rw [runBlock_cons, hi, runStep_some, runBlock_nil], ?_⟩
    refine WP.of_runBlock ⟨_, bitStep_run _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun i hi => ?_, ?_⟩
      · have h := wordReg_separate i
        simp only [gpr_write, h.2.2.2.2.2.1, wordReg_ne10 i, wordReg_ne11 i, ite_false]
        exact hw.1 i hi
      · simp only [reduceCtorEq, gpr_write, ite_false]
        exact hw.2
    · simp only [reduceCtorEq, gpr_write, ite_false, ite_true, BitVec.setWidth_eq]
    · simp only [reduceCtorEq, gpr_write, ite_false]
      exact hk.reg .x0 (by decide)
    · simp only [reduceCtorEq, gpr_write, ite_false, ite_true, BitVec.setWidth_eq, b₁, bits_next j hj]
    · simp only [reduceCtorEq, gpr_write, ite_false, ite_true, BitVec.setWidth_eq, b₁]
    · refine ⟨fun r hr => ?_, hk.mem, hk.rd, hk.wr⟩
      have h10 : r ≠ .x10 := fun h => hr (by rw [h]; decide)
      have h11 : r ≠ .x11 := fun h => hr (by rw [h]; decide)
      have h4 : r ≠ .x4 := fun h => hr (by rw [h]; decide)
      simp only [gpr_write, h10, h11, h4, ite_false]
      exact hk.reg r fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  cases d with
  | encrypt =>
    rw [mixRound, List.append_assoc, WP.block_append_iff]
    refine WP.mono (mixRound_ok s v hv j hj ptr readable) fun s₁ h₁ => ?_
    refine WP.mono (tail (s₁.gpr .x10 + BitVec.ofNat 64 8) _ s₁ (exec_addImm_x (by decide)) _ h₁.1 h₁.2)
      fun s₂ ⟨hw, h10, h0, h11, h4, hk⟩ => ⟨hw, fun _ => ?_, h11, h4, hk⟩
    rw [h10, h0, h₁.2.reg .x10 (by decide), ptr, Offset.add_add]
    simp only [keyRow, show 8 * j + 8 = 8 * (j + 1) by omega_using []]
  | decrypt =>
    rw [mixRound, List.append_assoc, WP.block_append_iff]
    refine WP.mono (reverseMixRound_ok s v hv (15 - j) (by omega_using []) ptr readable) fun s₁ h₁ => ?_
    refine WP.mono (tail (s₁.gpr .x10 - BitVec.ofNat 64 8) _ s₁ (exec_subImm_x (by decide)) _ h₁.1 h₁.2)
      fun s₂ ⟨hw, h10, h0, h11, h4, hk⟩ => ⟨hw, fun hlt => ?_, h11, h4, hk⟩
    rw [h10, h0, h₁.2.reg .x10 (by decide), ptr]
    simp only [keyRow]
    rw [Offset.add_ofNat_sub _ (by omega_using [hlt])]
    congr 2
    omega_using [hlt]

theorem round_ok (d : Spec.Rc2.Direction) (s : State) (v : Spec.Rc2.State) (hv : Words s v)
    (j : Nat) (hj : j < 16) (ptr : s.gpr .x10 = s.gpr .x0 + BitVec.ofNat 64 (8 * keyRow d j))
    (hb : s.gpr .x11 = bitsFrom j) (readable : InRegions (s.rd ++ s.wr) (s.gpr .x0) 128) :
    WP isa (round d) s fun s' =>
      Words s' (roundSpec d (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) j v) ∧
      (j + 1 < 16 → s'.gpr .x10 = s'.gpr .x0 + BitVec.ofNat 64 (8 * keyRow d (j + 1))) ∧
      s'.gpr .x11 = bitsFrom (j + 1) ∧ s'.gpr .x4 = bitsFrom (j + 1) - 1 ∧ Keep loopWrites s s' := by
  unfold round
  refine WP.seq (WP.mono (mix_decomp d s v hv j hj ptr hb readable) fun s₁ ⟨w₁, p₁, b₁, t₁, k₁⟩ => ?_)
  have ptr₁ : s₁.gpr .x0 = s.gpr .x0 := k₁.reg .x0 (by decide)
  have read₁ : InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .x0) 128 := by rw [k₁.rd, k₁.wr, ptr₁]; exact readable
  have he : isa.eval (.nonzero .x .x4) s₁ = some (decide (j = 4 ∨ j = 10)) := by
    show some (s₁.gpr .x4 != 0) = _
    rw [t₁, bits_low j hj]
  refine WP.seq (WP.mono (Q := fun s₂ => Words s₂ (roundSpec d (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) j v) ∧
    Keep roundWrites s₁ s₂) (WP.ite _ he (fun h => ?_) (fun h => ?_)) fun s₂ ⟨w₂, k₂⟩ => ?_)
  · have h := of_decide_eq_true h
    obtain ⟨r, hr⟩ : ∃ r, s₁.gpr .x10 = s₁.gpr .x0 + BitVec.ofNat 64 (8 * r) :=
      ⟨_, p₁ (by rcases h with h | h <;> omega_using [h])⟩
    refine WP.mono (mashRound_ok d s₁ _ w₁ hr read₁) fun s₂ h₂ => ⟨?_, h₂.2⟩
    have h₂ := h₂.1
    rw [k₁.mem, ptr₁] at h₂
    cases d <;> simpa only [roundSpec, ite_eq_left h] using h₂
  · have h := of_decide_eq_false h
    refine WP.block_nil ⟨?_, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩
    cases d <;> simpa only [roundSpec, ite_eq_right h] using w₁
  have k : Keep loopWrites s s₂ := k₁.trans (k₂.weaken fun _ hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  have b₂ : s₂.gpr .x11 = bitsFrom (j + 1) := (k₂.reg .x11 (by decide)).trans b₁
  refine WP.of_runBlock ⟨s₂.write .x .x4 (s₂.gpr .x11 - BitVec.ofNat 64 1), by
    rw [runBlock_cons, exec_subImm_x (by decide), runStep_some, runBlock_nil]; rfl, ?_, fun hlt => ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i hi => ?_, ?_⟩
    · rw [gpr_write_of_ne _ _ _ (wordReg_separate i).2.2.2.2.2.1]; exact w₂.1 i hi
    · rw [gpr_write_of_ne _ _ _ (by decide)]; exact w₂.2
  · rw [gpr_write_of_ne _ _ _ (by decide), gpr_write_of_ne _ _ _ (by decide), k₂.reg .x10 (by decide),
      k₂.reg .x0 (by decide)]
    exact p₁ hlt
  · rw [gpr_write_of_ne _ _ _ (by decide), b₂]
  · rw [gpr_write_self, BitVec.setWidth_eq, b₂]; rfl
  · exact k.trans ⟨fun r hr => gpr_write_of_ne _ _ _ fun h => hr (by rw [h]; decide), rfl, rfl, rfl⟩

theorem rounds_ok (d : Spec.Rc2.Direction) (s : State) (v : Spec.Rc2.State) (hv : Words s v)
    (ptr : s.gpr .x10 = s.gpr .x0 + BitVec.ofNat 64 (8 * keyRow d 0)) (hb : s.gpr .x11 = bitsFrom 0)
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x0) 128) :
    WP isa (.loop (round d) (.nonzero .x .x4)) s (fun s' =>
      Words s' ((List.range 16).foldl (fun v j => roundSpec d
        (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) j v) v) ∧ Keep loopWrites s s') := by
  refine WP.loop (M := isa) (fun n u => ∃ j, n = 16 - j ∧ j < 16 ∧
    Words u ((List.range j).foldl (fun v j => roundSpec d (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) j v) v) ∧
    u.gpr .x10 = u.gpr .x0 + BitVec.ofNat 64 (8 * keyRow d j) ∧ u.gpr .x11 = bitsFrom j ∧ Keep loopWrites s u)
    (fun n u hu => ?_) 16 s ⟨0, rfl, by decide, hv, ptr, hb, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨j, rfl, hj, hw, hp, hb, hk⟩ := hu
  have x0 : u.gpr .x0 = s.gpr .x0 := hk.reg .x0 (by decide)
  refine WP.mono (round_ok d u _ hw j hj hp hb (by rw [hk.rd, hk.wr, x0]; exact readable)) ?_
  rintro w ⟨w₁, p₁, b₁, t₁, k₁⟩
  rw [hk.mem, x0] at w₁
  have w₂ : Words w ((List.range (j + 1)).foldl
      (fun v j => roundSpec d (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) j v) v) := by
    rw [List.range_succ, List.foldl_append]; exact w₁
  have he : isa.eval (.nonzero .x .x4) w = some (decide (j + 1 < 16)) := by
    show some (w.gpr .x4 != 0) = _
    rw [t₁, bits_end j hj]
  by_cases h : j + 1 < 16
  · exact .inr ⟨by rw [he, decide_eq_true h], 16 - (j + 1), by omega_using [h], j + 1, rfl, h, w₂, p₁ h, b₁, hk.trans k₁⟩
  · refine .inl ⟨by rw [he, decide_eq_false h], ?_, hk.trans k₁⟩
    rw [show 16 = j + 1 by omega_using [h, hj]]; exact w₂

/-- The rounds' pointer and bits. -/
theorem roundSetup_ok (d : Spec.Rc2.Direction) (s : State) (v : Spec.Rc2.State) (hv : Words s v) :
    WP isa (.block (roundSetup d)) s fun u => Words u v ∧
      u.gpr .x10 = u.gpr .x0 + BitVec.ofNat 64 (8 * keyRow d 0) ∧ u.gpr .x11 = bitsFrom 0 ∧
      Keep [.x10, .x11] s u := by
  have run (x : BitVec 64) (i : Instr) (hi : exec i s = some (s.write .x .x10 x))
      (hx : x = s.gpr .x0 + BitVec.ofNat 64 (8 * keyRow d 0)) :
      WP isa (.block [i, imm .x11 (mashBits % 65536), .movk .x .x11 1 1]) s fun u => Words u v ∧
        u.gpr .x10 = u.gpr .x0 + BitVec.ofNat 64 (8 * keyRow d 0) ∧ u.gpr .x11 = bitsFrom 0 ∧
        Keep [.x10, .x11] s u := by
    refine WP.of_runBlock ⟨((s.write .x .x10 x).write .x .x11 (BitVec.ofNat 64 (mashBits % 65536))).write .x .x11
      (bitsFrom 0), ?_, ⟨fun i hi => ?_, ?_⟩, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · rw [runBlock_cons, hi, runStep_some]
      simp only [↓reduceIte, Nat.reduceLT, Nat.reduceMul, imm, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
        gpr_write, BitVec.setWidth_eq]
      rfl
    · rw [gpr_write_of_ne _ _ _ (wordReg_ne11 i), gpr_write_of_ne _ _ _ (wordReg_ne11 i),
        gpr_write_of_ne _ _ _ (wordReg_ne10 i)]
      exact hv.1 i hi
    · rw [gpr_write_of_ne _ _ _ (by decide), gpr_write_of_ne _ _ _ (by decide), gpr_write_of_ne _ _ _ (by decide)]
      exact hv.2
    · simp only [reduceCtorEq, gpr_write, ite_false, ite_true, BitVec.setWidth_eq]
      exact hx
    · rw [gpr_write_self, BitVec.setWidth_eq]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [gpr_write_of_ne _ _ _ hr.2, gpr_write_of_ne _ _ _ hr.2, gpr_write_of_ne _ _ _ hr.1]
  cases d with
  | encrypt => exact run _ _ (exec_addImm_x (by decide)) rfl
  | decrypt => exact run _ _ (exec_addImm_x (by decide)) rfl

end VG.Proof.Rc2.AArch64
