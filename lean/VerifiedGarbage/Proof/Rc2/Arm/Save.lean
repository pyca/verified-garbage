module

public import VerifiedGarbage.Impl.Rc2.Arm.Block
public import VerifiedGarbage.Proof.Rc2.Arm.Lookup
public import VerifiedGarbage.Proof.Rc2.Memory32
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Rc2.Select32
import VerifiedGarbage.Proof.Rc2.Word32

/-! # RC2 mixing and mashing in Arm registers -/

@[expose] public section

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Arm.RegUpd VG.Impl.Rc2.Arm VG.Proof.Rc2.Word32

/-- State words never alias the temporaries or argument registers. -/
theorem wordReg_separate (i : Nat) :
    wordReg i ≠ .r12 ∧ wordReg i ≠ .r3 ∧ wordReg i ≠ .r2 ∧ wordReg i ≠ .r0 ∧
    wordReg i ≠ .r1 ∧ wordReg i ≠ .r8 ∧ wordReg i ≠ .r9 ∧
    wordReg i ≠ .r10 := by
  have h : ∀ j < 4,
      wordReg j ≠ .r12 ∧ wordReg j ≠ .r3 ∧ wordReg j ≠ .r2 ∧ wordReg j ≠ .r0 ∧
      wordReg j ≠ .r1 ∧ wordReg j ≠ .r8 ∧ wordReg j ≠ .r9 ∧
      wordReg j ≠ .r10 := by decide
  simpa only [wordReg, Nat.mod_mod] using h (i % 4) (Nat.mod_lt _ (by decide))

theorem wordReg_ne_lr (i : Nat) : wordReg i ≠ .lr := by
  have h : ∀ j < 4, wordReg j ≠ .lr := by decide
  simpa only [wordReg, Nat.mod_mod] using h (i % 4) (Nat.mod_lt _ (by decide))

theorem wordReg_injective : ∀ i < 4, ∀ j < 4, wordReg i = wordReg j ↔ i = j := by decide

theorem rotation_bounds (i : Nat) : 1 ≤ Spec.Rc2.rotation i ∧ Spec.Rc2.rotation i < 16 := by
  have h : ∀ j < 4, 1 ≤ Spec.Rc2.rotation j ∧ Spec.Rc2.rotation j < 16 := by decide
  simpa only [Spec.Rc2.rotation, Nat.mod_mod] using h (i % 4) (Nat.mod_lt _ (by decide))

theorem rotate16_ok (s : State) (r : Reg) (hr : r ≠ .r12)
    (x : BitVec 16) (hx : s.gpr r = x.setWidth 32)
    (n : Nat) (hn : 1 ≤ n) (hn' : n < 16) :
    ∃ s', runBlock isa (rotate16 r n) s = some s' ∧
      s'.gpr r = (x.rotateLeft n).setWidth 32 ∧ Keep [r, .r12] s s' := by
  have hleft : 1 ≤ 32 - n ∧ 32 - n ≤ 31 := by omega_using [hn, hn']
  have hright : 1 ≤ 16 - n ∧ 16 - n ≤ 31 := by omega_using [hn']
  refine ⟨_, by
    simp only [rotate16, mask, rr, List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some, and_self, Nat.reduceSub, hleft, hright, show 1 ≤ 16 ∧ 16 ≤ 31 by decide, ite_true, hr, Ne.symm hr,
       gpr_setReg,
      ite_false]
    rfl, ?_⟩
  constructor
  · simp only [gpr_setReg, ite_true,
      hr, ite_false]
    rw [hx]
    rw [maskBits _ 16 (by decide), ← maskWord]
    exact rotateWord x n hn hn'
  · constructor
    · intro r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
      simp only [gpr_setReg, hr'.1, hr'.2, ite_false]
    · simp only [mem_setReg]
    · simp only [rd_setReg]
    · simp only [wr_setReg]

theorem mixInputs_ok (s : State) (i j : Nat) (hj : j < 64)
    (fit : (s.gpr .r0).toNat + 128 ≤ 2 ^ 32)
    (readable : InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r0)) 128) :
    ∃ s', runBlock isa (mixInputs j i) s = some s' ∧
      s'.gpr .r10 = (s.gpr (wordReg (i + 3)) &&& s.gpr (wordReg (i + 2))) +
        (~~~(s.gpr (wordReg (i + 3))) &&& s.gpr (wordReg (i + 1))) ∧
      s'.gpr .r8 = ((Spec.Rc2.scheduleAt s.mem (State.addr (s.gpr .r0))).getD j 0).setWidth 32 ∧
      Keep [.r3, .r8, .r9, .r10] s s' := by
  have h₁ := wordReg_separate (i + 1)
  have h₂ := wordReg_separate (i + 2)
  have h₃ := wordReg_separate (i + 3)
  have lo : InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r0 + BitVec.ofNat 32 (2 * j))) 1 := by
    rw [addr_add (by omega_using [hj, fit])]; exact key_in readable (by omega_using [hj])
  have hi : InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r0 + BitVec.ofNat 32 (2 * j + 1))) 1 := by
    rw [addr_add (by omega_using [hj, fit])]; exact key_in readable (by omega_using [hj])
  have loOff : 2 * j < 4096 := by omega_using [hj]
  have hiOff : 2 * j + 1 < 4096 := by omega_using [hj]
  refine ⟨_, by
    simp (config := {decide := true}) only [mixInputs, loadKey, imm,
      List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil,
      exec, Op2.eval, State.load8,
      Option.map_some,
       gpr_setReg,
      mem_setReg, rd_setReg,
      wr_setReg, loOff, hiOff, lo, hi, ite_true, ite_false,
      h₁.2.1, h₁.2.2.2.2.2.2.2, h₃.2.1, h₃.2.2.2.2.2.2.2]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [gpr_setReg, reduceCtorEq, ite_true,
      ite_false]
    simp only [BitVec.setWidth_zero]
    have comp (x : BitVec 32) : 0#32 - x - 1 = ~~~x := by bv_omega
    rw [comp]
  · simp only [gpr_setReg, reduceCtorEq, ite_true, ite_false]
    rw [joinBytes, scheduleAt_getD _ _ _ hj]
    rw [addr_add (by omega_using [fit, hj]), addr_add (by omega_using [fit, hj])]
  · constructor
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [gpr_setReg,
        hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_false]
    · simp only [mem_setReg]
    · simp only [rd_setReg]
    · simp only [wr_setReg]

/-- Current RC2 words in the four dedicated registers. -/
def Words (s : State) (v : Spec.Rc2.State) : Prop :=
  ∀ i < 4, s.gpr (wordReg i) = (v.getD i 0).setWidth 32

def temps : List Reg := [.r12, .r3, .r8, .r9, .r10, .lr]
def roundWrites : List Reg := temps ++ [.r4, .r5, .r6, .r7]

theorem wordReg_not_temps (i : Nat) : wordReg i ∉ temps := by
  have h := wordReg_separate i
  simp only [temps, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨h.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2, wordReg_ne_lr i⟩

theorem wordReg_mem_roundWrites (i : Nat) : wordReg i ∈ roundWrites := by
  have h : ∀ j < 4, wordReg j ∈ roundWrites := by decide
  simpa only [wordReg, Nat.mod_mod] using h (i % 4) (Nat.mod_lt _ (by decide))

theorem vector_getD {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (hi : i < n) (d : α) :
    v.getD i d = v[i] := by
  simp [Vector.getD, hi]

theorem Words.update {s s' : State} {v : Spec.Rc2.State} (h : Words s v)
    (i : Nat) (hi : i < 4) (x : BitVec 16)
    (out : s'.gpr (wordReg i) = x.setWidth 32)
    (keep : Keep (wordReg i :: temps) s s') : Words s' (v.set! i x) := by
  intro j hj
  by_cases he : j = i
  · subst j
    simpa [Vector.getD, hi] using out
  · have hr : wordReg j ∉ wordReg i :: temps := by
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => he ((wordReg_injective j hj i hi).mp e), wordReg_not_temps j⟩
    rw [keep.reg _ hr, h j hj]
    rw [vector_getD _ j hj, vector_getD _ j hj, Vector.getElem_set!_ne hj (Ne.symm he)]

theorem Words.preserve {s s' : State} {v : Spec.Rc2.State} (h : Words s v)
    (keep : Keep temps s s') : Words s' v := by
  intro i hi
  exact (keep.reg _ (wordReg_not_temps i)).trans (h i hi)

theorem Keep.round {s s' : State} {i : Nat}
    (h : Keep (wordReg i :: temps) s s') : Keep roundWrites s s' :=
  h.weaken (by
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with he | hm
    · subst r; exact wordReg_mem_roundWrites i
    · exact List.mem_append_left _ hm)

theorem addInputs_ok (s : State) (r : Reg) (h6 : r ≠ .r10) :
    ∃ s', runBlock isa (addInputs r) s = some s' ∧
      s'.gpr r = (s.gpr r + s.gpr .r8 + s.gpr .r10) &&& 65535 ∧ Keep [r] s s' := by
  refine ⟨_, by
    simp only [↓reduceIte, Nat.reduceLeDiff, Nat.reduceSub, and_self, addInputs, mask, List.cons_append, List.nil_append,
      runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some,
      gpr_setReg, Ne.symm h6]
    rfl, ?_⟩
  constructor
  · simp only [gpr_setReg_self]
    rw [maskBits _ 16 (by decide), maskWord]
  · constructor
    · intro r' hr
      simp only [List.mem_singleton] at hr
      simp only [gpr_setReg, hr, ite_false]
    · rfl
    · rfl
    · rfl

theorem subInputs_ok (s : State) (r : Reg) (h6 : r ≠ .r10) :
    ∃ s', runBlock isa (subInputs r) s = some s' ∧
      s'.gpr r = (s.gpr r - s.gpr .r8 - s.gpr .r10) &&& 65535 ∧ Keep [r] s s' := by
  refine ⟨_, by
    simp (config := {decide := true}) only [subInputs, mask, List.cons_append, List.nil_append,
      runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some,
      gpr_setReg, Ne.symm h6, ite_true, ite_false]
    rfl, ?_⟩
  constructor
  · simp only [gpr_setReg_self]
    rw [maskBits _ 16 (by decide), maskWord]
  · constructor
    · intro r' hr
      simp only [List.mem_singleton] at hr
      simp only [gpr_setReg, hr, ite_false]
    · rfl
    · rfl
    · rfl

theorem mix_ok (s : State) (v : Spec.Rc2.State) (hv : Words s v)
    (i j : Nat) (hi : i < 4) (hj : j < 64)
    (fit : (s.gpr .r0).toNat + 128 ≤ 2 ^ 32)
    (readable : InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r0)) 128) :
    WP isa (.block (mix j i)) s (fun s' =>
      Words s' (Spec.Rc2.mix (Spec.Rc2.scheduleAt s.mem (State.addr (s.gpr .r0))) j i v) ∧
      Keep (wordReg i :: temps) s s') := by
  rw [mix, List.append_assoc, WP.block_append_iff]
  obtain ⟨s₁, run₁, composite₁, key₁, keep₁⟩ := mixInputs_ok s i j hj fit readable
  refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
  rw [WP.block_append_iff]
  have sep := wordReg_separate i
  obtain ⟨s₂, run₂, out₂, keep₂⟩ := addInputs_ok s₁ (wordReg i)
    sep.2.2.2.2.2.2.2
  refine WP.of_runBlock ⟨s₂, run₂, ?_⟩
  let x := v.getD i 0 + (Spec.Rc2.scheduleAt s.mem (State.addr (s.gpr .r0))).getD j 0 +
    (v.getD ((i + 3) % 4) 0 &&& v.getD ((i + 2) % 4) 0) +
    (~~~(v.getD ((i + 3) % 4) 0) &&& v.getD ((i + 1) % 4) 0)
  have wordmod (j : Nat) : wordReg j = wordReg (j % 4) := by simp [wordReg]
  have value₂ : s₂.gpr (wordReg i) = x.setWidth 32 := by
    rw [out₂, key₁, composite₁, keep₁.reg (wordReg i) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨sep.2.1, sep.2.2.2.2.2.1, sep.2.2.2.2.2.2.1,
        sep.2.2.2.2.2.2.2⟩), hv i hi,
      wordmod (i + 3), wordmod (i + 2), wordmod (i + 1),
      hv _ (Nat.mod_lt _ (by decide)), hv _ (Nat.mod_lt _ (by decide)),
      hv _ (Nat.mod_lt _ (by decide))]
    exact mixWord _ _ _ _ _
  have hn := rotation_bounds i
  obtain ⟨s₃, run₃, out₃, keep₃⟩ := rotate16_ok s₂ (wordReg i) sep.1 x value₂ _ hn.1 hn.2
  refine WP.of_runBlock ⟨s₃, run₃, ?_⟩
  have k₁ : Keep (wordReg i :: temps) s s₁ := keep₁.weaken (by
    intro r hr
    apply List.mem_cons_of_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h <;> subst r <;> decide)
  have k₂ : Keep (wordReg i :: temps) s₁ s₂ := keep₂.weaken (by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r; exact List.mem_cons_self)
  have k₃ : Keep (wordReg i :: temps) s₂ s₃ := keep₃.weaken (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h
    · subst r; exact List.mem_cons_self
    · subst r; exact List.mem_cons_of_mem _ (by decide))
  have keep := (k₁.trans k₂).trans k₃
  exact ⟨hv.update i hi (x.rotateLeft _) out₃ keep, keep⟩

theorem wordReg_mod (i : Nat) : wordReg i = wordReg (i % 4) := by simp [wordReg]

theorem wordReg_offset_ne (i : Nat) (hi : i < 4) (d : Nat) (hd : 1 ≤ d) (hd' : d < 4) :
    wordReg (i + d) ≠ wordReg i := by
  rw [wordReg_mod (i + d)]
  intro he
  have := (wordReg_injective _ (Nat.mod_lt _ (by decide)) i hi).mp he
  omega_using [hd, hd', this]

theorem keep_inputs {s s' : State} (h : Keep [.r3, .r8, .r9, .r10] s s') (i : Nat) :
    Keep (wordReg i :: temps) s s' := h.weaken (by
  intro r hr
  apply List.mem_cons_of_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h <;> subst r <;> decide)

theorem keep_rotate {i : Nat} {s s' : State} (h : Keep [wordReg i, .r12] s s') :
    Keep (wordReg i :: temps) s s' := h.weaken (by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h
  · subst r; exact List.mem_cons_self
  · subst r; exact List.mem_cons_of_mem _ (by decide))

theorem keep_word {i : Nat} {s s' : State} (h : Keep [wordReg i] s s') :
    Keep (wordReg i :: temps) s s' := h.weaken (by
  intro r hr
  simp only [List.mem_singleton] at hr
  subst r; exact List.mem_cons_self)

theorem reverseMix_ok (s : State) (v : Spec.Rc2.State) (hv : Words s v)
    (i j : Nat) (hi : i < 4) (hj : j < 64)
    (fit : (s.gpr .r0).toNat + 128 ≤ 2 ^ 32)
    (readable : InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r0)) 128) :
    WP isa (.block (reverseMix j i)) s (fun s' =>
      Words s' (Spec.Rc2.reverseMix (Spec.Rc2.scheduleAt s.mem (State.addr (s.gpr .r0))) j i v) ∧
      Keep (wordReg i :: temps) s s') := by
  rw [reverseMix, List.append_assoc, WP.block_append_iff]
  have sep := wordReg_separate i
  have hn := rotation_bounds i
  obtain ⟨s₁, run₁, out₁, keep₁⟩ := rotate16_ok s (wordReg i) sep.1 (v.getD i 0)
    (hv i hi) (16 - Spec.Rc2.rotation i) (by omega_using [hn]) (by omega_using [hn])
  rw [rotateLeft_reverse _ _ hn.1 hn.2] at out₁
  refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
  rw [WP.block_append_iff]
  have ptr₁ : s₁.gpr .r0 = s.gpr .r0 := keep₁.reg _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨Ne.symm sep.2.2.2.1, by decide⟩)
  have read₁ : InRegions (s₁.rd ++ s₁.wr) (State.addr (s₁.gpr .r0)) 128 := by
    rw [keep₁.rd, keep₁.wr, ptr₁]; exact readable
  obtain ⟨s₂, run₂, composite₂, key₂, keep₂⟩ := mixInputs_ok s₁ i j hj (by rw [ptr₁]; exact fit) read₁
  refine WP.of_runBlock ⟨s₂, run₂, ?_⟩
  obtain ⟨s₃, run₃, out₃, keep₃⟩ := subInputs_ok s₂ (wordReg i) sep.2.2.2.2.2.2.2
  refine WP.of_runBlock ⟨s₃, run₃, ?_⟩
  have other (d : Nat) (hd : 1 ≤ d) (hd' : d < 4) :
      s₁.gpr (wordReg (i + d)) = (v.getD ((i + d) % 4) 0).setWidth 32 := by
    rw [keep₁.reg _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨wordReg_offset_ne i hi d hd hd', (wordReg_separate _).1⟩),
      wordReg_mod (i + d)]
    exact hv _ (Nat.mod_lt _ (by decide))
  have keptWord := keep₂.reg (wordReg i) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨sep.2.1, sep.2.2.2.2.2.1, sep.2.2.2.2.2.2.1,
      sep.2.2.2.2.2.2.2⟩)
  have value₃ : s₃.gpr (wordReg i) =
      ((v.getD i 0).rotateRight (Spec.Rc2.rotation i) -
        (Spec.Rc2.scheduleAt s.mem (State.addr (s.gpr .r0))).getD j 0 -
        (v.getD ((i + 3) % 4) 0 &&& v.getD ((i + 2) % 4) 0) -
        (~~~(v.getD ((i + 3) % 4) 0) &&& v.getD ((i + 1) % 4) 0)).setWidth 32 := by
    rw [out₃, keptWord, out₁, key₂, composite₂, keep₁.mem, ptr₁,
      other 3 (by decide) (by decide), other 2 (by decide) (by decide),
      other 1 (by decide) (by decide)]
    exact reverseMixWord _ _ _ _ _
  have keep := ((keep_rotate keep₁).trans (keep_inputs keep₂ i)).trans (keep_word keep₃)
  exact ⟨hv.update i hi _ value₃ keep, keep⟩

theorem adjust_ok (s : State) (r : Reg) (sub : Bool) :
    ∃ s', runBlock isa (adjust sub r) s = some s' ∧
      s'.gpr r = (if sub then s.gpr r - s.gpr .r12 else s.gpr r + s.gpr .r12) &&& 65535 ∧
      Keep [r] s s' := by
  cases sub <;> refine ⟨_, by
    simp only [reduceCtorEq, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceSub, and_self, adjust, mask, List.cons_append, List.nil_append,
      runBlock_cons, runStep_some,
      runBlock_nil, exec, Op2.eval, Option.map_some, gpr_setReg]
    rfl, ?_⟩
  all_goals
    constructor
    · simp only [gpr_setReg_self, Bool.false_eq_true,
        ite_false, ite_true]
      rw [maskBits _ 16 (by decide), maskWord]
    · constructor
      · intro r' hr
        simp only [List.mem_singleton] at hr
        simp only [gpr_setReg, hr, ite_false]
      · rfl
      · rfl
      · rfl

theorem indexWord (x : BitVec 16) :
    ((x.setWidth 32).setWidth 6).toNat = (x &&& 63).toNat := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
  change x.toNat % 4294967296 % 64 = x.toNat &&& (2 ^ 6 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show x.toNat < 4294967296 by have := x.isLt; omega_using [])]

def mashSpec (direction : Spec.Rc2.Direction) (k : Spec.Rc2.Schedule)
    (i : Nat) (v : Spec.Rc2.State) : Spec.Rc2.State :=
  match direction with
  | .encrypt => Spec.Rc2.mash k i v
  | .decrypt => Spec.Rc2.reverseMash k i v

theorem mash_ok (direction : Spec.Rc2.Direction) (s : State)
    (v : Spec.Rc2.State) (hv : Words s v) (i : Nat) (hi : i < 4)
    (fit : (s.gpr .r0).toNat + 128 ≤ 2 ^ 32)
    (readable : InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r0)) 128) :
    WP isa (mash direction i) s (fun s' =>
      Words s' (mashSpec direction (Spec.Rc2.scheduleAt s.mem (State.addr (s.gpr .r0))) i v) ∧
      Keep (wordReg i :: temps) s s') := by
  unfold mash
  let s₁ := s.setReg .r12 (s.gpr (wordReg (i + 3)))
  refine WP.seq (WP.of_runBlock ⟨s₁, ?_, ?_⟩)
  · simp only [rr, runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some]
    rfl
  refine WP.seq ?_
  have keep₁ : Keep temps s s₁ := by
    constructor
    · intro r hr
      exact gpr_setReg_of_ne _ _ (fun he => hr (he ▸ List.mem_cons_self))
    · exact mem_setReg _ _ _
    · exact rd_setReg _ _ _
    · exact wr_setReg _ _ _
  have ptr₁ := keep₁.reg .r0 (by decide)
  have read₁ : InRegions (s₁.rd ++ s₁.wr) (State.addr (s₁.gpr .r0)) 128 := by
    rw [keep₁.rd, keep₁.wr, ptr₁]; exact readable
  have small (j : Nat) (hj : j < 4) : (s₁.gpr (wordReg j)).toNat < 2 ^ 16 := by
    rw [hv.preserve keep₁ j hj, BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
  apply WP.mono (keyLookup_ok s₁ (by rw [ptr₁]; exact fit) read₁ (small 0 (by decide)) (small 1 (by decide)))
  intro s₂ h₂
  let k := Spec.Rc2.scheduleAt s.mem (State.addr (s.gpr .r0))
  let key := k.getD ((v.getD ((i + 3) % 4) 0 &&& 63).toNat) 0
  have out₂ : s₂.gpr .r12 = key.setWidth 32 := by
    rw [h₂.1, keep₁.mem, ptr₁]
    change (k.getD (((s.gpr (wordReg (i + 3))).setWidth 6).toNat) 0).setWidth 32 = _
    rw [wordReg_mod (i + 3), hv _ (Nat.mod_lt _ (by decide)), indexWord]
  have keep₂ : Keep temps s₁ s₂ := h₂.2
  have value₂ := ((hv.preserve keep₁).preserve keep₂) i hi
  obtain ⟨s₃, run₃, out₃, keep₃⟩ := adjust_ok s₂ (wordReg i) (direction == .decrypt)
  refine WP.of_runBlock ⟨s₃, run₃, ?_⟩
  have keep : Keep (wordReg i :: temps) s s₃ :=
    ((keep₁.trans keep₂).weaken (fun _ hr => List.mem_cons_of_mem _ hr)).trans (keep_word keep₃)
  have out₃' : s₃.gpr (wordReg i) =
      (if direction == .decrypt then v.getD i 0 - key else v.getD i 0 + key).setWidth 32 := by
    rw [out₃, value₂, out₂]
    cases direction <;>
      simp [maskWord_lit, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_neg_of_le]
  constructor
  · cases direction <;> exact hv.update i hi _ out₃' keep
  · exact keep

end VG.Proof.Rc2.Arm

end

@[expose] public section

section

/-! # Composition of RC2's sixteen rounds -/

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Impl.Rc2.Arm

/-- What a step of the rounds needs of its state: the key schedule at `r0`,
readable and within the address space. -/
def KeyAt (s : State) : Prop :=
  (s.gpr .r0).toNat + 128 ≤ 2 ^ 32 ∧ InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r0)) 128

theorem KeyAt.keep {s s' : State} (h : KeyAt s) (k : Keep roundWrites s s') : KeyAt s' := by
  have ptr := k.reg .r0 (by decide)
  refine ⟨by rw [ptr]; exact h.1, ?_⟩
  rw [k.rd, k.wr, ptr]; exact h.2

/-- A step of the rounds, from any state with words `v`: the words of `step`
on `v`, with the key schedule in memory. -/
def RoundStep (c : Prog isa) (step : Spec.Rc2.Schedule → Spec.Rc2.State → Spec.Rc2.State) : Prop :=
  ∀ (s : State) (v : Spec.Rc2.State), Words s v → KeyAt s →
    WP isa c s (fun s' =>
      Words s' (step (Spec.Rc2.scheduleAt s.mem (State.addr (s.gpr .r0))) v) ∧ Keep roundWrites s s')

theorem RoundStep.seq {c₁ c₂ : Prog isa} {f g : Spec.Rc2.Schedule → Spec.Rc2.State → Spec.Rc2.State}
    (h₁ : RoundStep c₁ f) (h₂ : RoundStep c₂ g) : RoundStep (.seq c₁ c₂) (fun k v => g k (f k v)) := by
  intro s v hv key
  refine WP.seq (WP.mono (h₁ s v hv key) fun s₁ r₁ => WP.mono (h₂ s₁ _ r₁.1 (key.keep r₁.2)) fun s₂ r₂ => ?_)
  have ptr₁ := r₁.2.reg .r0 (by decide)
  rw [r₁.2.mem, ptr₁] at r₂
  exact ⟨r₂.1, r₁.2.trans r₂.2⟩

theorem RoundStep.nil : RoundStep (.block []) (fun _ v => v) :=
  fun _ _ hv _ => WP.block_nil ⟨hv, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩

theorem RoundStep.block_append {l₁ l₂ : List Instr}
    {f g : Spec.Rc2.Schedule → Spec.Rc2.State → Spec.Rc2.State}
    (h₁ : RoundStep (.block l₁) f) (h₂ : RoundStep (.block l₂) g) :
    RoundStep (.block (l₁ ++ l₂)) (fun k v => g k (f k v)) := by
  intro s v hv key
  rw [WP.block_append_iff]
  exact (h₁.seq h₂ s v hv key).elim fun t ⟨s', he, hq⟩ => by
    cases he with
    | seq e₁ e₂ => exact ⟨_, _, e₁, _, _, e₂, hq⟩

theorem RoundStep.flatMap (code : Nat → List Instr)
    (step : Spec.Rc2.Schedule → Nat → Spec.Rc2.State → Spec.Rc2.State) (is : List Nat)
    (correct : ∀ i ∈ is, RoundStep (.block (code i)) (fun k v => step k i v)) :
    RoundStep (.block (is.flatMap code)) (fun k v => is.foldl (fun v i => step k i v) v) := by
  induction is with
  | nil => exact RoundStep.nil
  | cons i is ih =>
    rw [List.flatMap_cons]
    exact RoundStep.block_append (f := fun k v => step k i v)
      (g := fun k v => is.foldl (fun v i => step k i v) v)
      (correct i List.mem_cons_self) (ih fun j hj => correct j (List.mem_cons_of_mem _ hj))

theorem RoundStep.foldr (code : Nat → Prog isa)
    (step : Spec.Rc2.Schedule → Nat → Spec.Rc2.State → Spec.Rc2.State) (is : List Nat)
    (correct : ∀ i ∈ is, RoundStep (code i) (fun k v => step k i v)) :
    RoundStep (is.foldr (fun i rest => .seq (code i) rest) (.block []))
      (fun k v => is.foldl (fun v i => step k i v) v) := by
  induction is with
  | nil => exact RoundStep.nil
  | cons i is ih =>
    exact RoundStep.seq (f := fun k v => step k i v)
      (g := fun k v => is.foldl (fun v i => step k i v) v)
      (correct i List.mem_cons_self) (ih fun j hj => correct j (List.mem_cons_of_mem _ hj))

theorem mixRound_ok (j : Nat) (hj : j < 16) :
    RoundStep (.block ((List.range 4).flatMap (fun i => mix (4 * j + i) i)))
      (fun k v => Spec.Rc2.mixRound k j v) := by
  apply RoundStep.flatMap _ (fun k i v => Spec.Rc2.mix k (4 * j + i) i v)
  intro i hi s v hv key
  have bound := List.mem_range.mp hi
  apply WP.mono (mix_ok s v hv i (4 * j + i) bound (by omega_using [hj, bound]) key.1 key.2)
  exact fun _ h => ⟨h.1, h.2.round⟩

theorem reverseMixRound_ok (j : Nat) (hj : j < 16) :
    RoundStep (.block ([3, 2, 1, 0].flatMap (fun i => reverseMix (4 * j + i) i)))
      (fun k v => Spec.Rc2.reverseMixRound k j v) := by
  apply RoundStep.flatMap _ (fun k i v => Spec.Rc2.reverseMix k (4 * j + i) i v)
  intro i hi s v hv key
  have bound : i < 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega_using [hi]
  apply WP.mono (reverseMix_ok s v hv i (4 * j + i) bound (by omega_using [hj, bound]) key.1 key.2)
  exact fun _ h => ⟨h.1, h.2.round⟩

def mashRoundSpec (d : Spec.Rc2.Direction) (k : Spec.Rc2.Schedule)
    (v : Spec.Rc2.State) : Spec.Rc2.State :=
  match d with
  | .encrypt => Spec.Rc2.mashRound k v
  | .decrypt => Spec.Rc2.reverseMashRound k v

theorem mashRound_ok (d : Spec.Rc2.Direction) :
    RoundStep (mashRound d) (mashRoundSpec d) := by
  have he : mashRoundSpec d = fun k v => (mashOrder d).foldl (fun v i => mashSpec d k i v) v := by
    cases d <;> rfl
  rw [he]
  apply RoundStep.foldr _ (fun k i v => mashSpec d k i v)
  intro i hi s v hv key
  have bound : i < 4 := by
    cases d with
    | encrypt => exact List.mem_range.mp hi
    | decrypt =>
      simp only [mashOrder, List.mem_cons, List.not_mem_nil, or_false] at hi
      omega_using [hi]
  apply WP.mono (mash_ok d s v hv i bound key.1 key.2)
  exact fun _ h => ⟨h.1, h.2.round⟩

def roundSpec (d : Spec.Rc2.Direction) (k : Spec.Rc2.Schedule) (j : Nat)
    (v : Spec.Rc2.State) : Spec.Rc2.State :=
  let v := match d with
    | .encrypt => Spec.Rc2.mixRound k j v
    | .decrypt => Spec.Rc2.reverseMixRound k (15 - j) v
  if j = 4 ∨ j = 10 then mashRoundSpec d k v else v

def mixSpec (d : Spec.Rc2.Direction) (k : Spec.Rc2.Schedule) (j : Nat)
    (v : Spec.Rc2.State) : Spec.Rc2.State :=
  match d with
  | .encrypt => Spec.Rc2.mixRound k j v
  | .decrypt => Spec.Rc2.reverseMixRound k (15 - j) v

theorem roundSpec_eq (d : Spec.Rc2.Direction) (k : Spec.Rc2.Schedule) (j : Nat) (v : Spec.Rc2.State) :
    roundSpec d k j v =
      if j = 4 ∨ j = 10 then mashRoundSpec d k (mixSpec d k j v) else mixSpec d k j v := rfl

theorem round_ok (d : Spec.Rc2.Direction) (j : Nat) (hj : j < 16) :
    RoundStep (round d j) (fun k v => roundSpec d k j v) := by
  have mixes : RoundStep (.block (mixRound d j)) (fun k v => mixSpec d k j v) := by
    cases d with
    | encrypt => exact mixRound_ok j hj
    | decrypt => exact reverseMixRound_ok (15 - j) (by omega_using [])
  by_cases h : j = 4 ∨ j = 10
  · have hr : round d j = .seq (.block (mixRound d j)) (mashRound d) := by
      rw [round, ite_eq_left h]
    have hs : (fun k v => roundSpec d k j v) = fun k v => mashRoundSpec d k (mixSpec d k j v) := by
      funext k v; rw [roundSpec_eq, ite_eq_left h]
    rw [hr, hs]
    exact RoundStep.seq (f := fun k v => mixSpec d k j v) (g := mashRoundSpec d) mixes (mashRound_ok d)
  · have hr : round d j = .seq (.block (mixRound d j)) (.block []) := by
      rw [round, ite_eq_right h]
    have hs : (fun k v => roundSpec d k j v) = fun k v => mixSpec d k j v := by
      funext k v; rw [roundSpec_eq, ite_eq_right h]
    rw [hr, hs]
    exact RoundStep.seq (f := fun k v => mixSpec d k j v) (g := fun _ v => v) mixes RoundStep.nil

theorem rounds_ok (d : Spec.Rc2.Direction) :
    RoundStep (rounds d) (fun k v => (List.range 16).foldl (fun v j => roundSpec d k j v) v) :=
  RoundStep.foldr _ (fun k j v => roundSpec d k j v) _ fun j hj => round_ok d j (List.mem_range.mp hj)

end VG.Proof.Rc2.Arm

end

section

section

/-! # Byte loads and stores for RC2 on ARMv7 -/

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Arm.RegUpd VG.Impl.Rc2.Arm

theorem decode_word (m : Mem) (p : Addr) (i : Nat) (hi : i < 4) :
    (Spec.Rc2.decodeBlock (Spec.Rc2.blockAt m p)).getD i 0 =
      (m (p + BitVec.ofNat 64 (2 * i))).setWidth 16 |||
        (m (p + BitVec.ofNat 64 (2 * i + 1))).setWidth 16 <<< 8 := by
  rw [Spec.Rc2.decodeBlock, getD_ofFn _ i hi]
  change ((Spec.Rc2.blockAt m p).getD (2 * i) 0).setWidth 16 |||
    ((Spec.Rc2.blockAt m p).getD (2 * i + 1) 0).setWidth 16 <<< 8 = _
  rw [Spec.Rc2.blockAt, getD_ofFn _ _ (by omega_using [hi]), getD_ofFn _ _ (by omega_using [hi])]

theorem loadWord_ok (s : State) (i : Nat) (hi : i < 4)
    (fit : (s.gpr .r1).toNat + 8 ≤ 2 ^ 32)
    (readable : ∀ j < 8, InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r1) + BitVec.ofNat 64 j) 1) :
    ∃ s', runBlock isa (loadWord i) s = some s' ∧
      s'.gpr (wordReg i) =
        ((Spec.Rc2.decodeBlock (Spec.Rc2.blockAt s.mem (State.addr (s.gpr .r1)))).getD i 0).setWidth 32 ∧
      Keep [wordReg i, .r12] s s' := by
  have sep := wordReg_separate i
  have lo := readable (2 * i) (by omega_using [hi])
  have high := readable (2 * i + 1) (by omega_using [hi])
  have a := addr_add (a := s.gpr .r1) (k := 2 * i) (by omega_using [hi, fit])
  have b := addr_add (a := s.gpr .r1) (k := 2 * i + 1) (by omega_using [hi, fit])
  have loOff : 2 * i < 4096 := by omega_using [hi]
  have hiOff : 2 * i + 1 < 4096 := by omega_using [hi]
  refine ⟨_, by
    simp only [↓reduceIte, Nat.reduceLeDiff, and_self, loadWord, runBlock_cons, runStep_some, runBlock_nil,
      exec, Op2.eval, State.load8, loOff, hiOff, a, b, lo, high, 
      Option.map_some, gpr_setReg, mem_setReg, rd_setReg, wr_setReg,
      Ne.symm sep.2.2.2.2.1, sep.1]
    rfl, ?_⟩
  constructor
  · simp only [gpr_setReg, sep.1, ite_false, ite_true]
    rw [decode_word _ _ i hi]
    exact Word32.joinBytes_shift _ _
  · constructor
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [gpr_setReg, hr.1, hr.2, ite_false]
    · rfl
    · rfl
    · rfl

theorem loadWords_ok (is : List Nat) (hi : ∀ i ∈ is, i < 4) (s : State)
    (fit : (s.gpr .r1).toNat + 8 ≤ 2 ^ 32)
    (readable : ∀ j < 8, InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r1) + BitVec.ofNat 64 j) 1) :
    WP isa (.block (is.flatMap loadWord)) s (fun s' =>
      (∀ i ∈ is, s'.gpr (wordReg i) =
        ((Spec.Rc2.decodeBlock (Spec.Rc2.blockAt s.mem (State.addr (s.gpr .r1)))).getD i 0).setWidth 32) ∧
      Keep (is.map wordReg ++ ([.r12] : List Reg)) s s') := by
  induction is generalizing s with
  | nil =>
    apply WP.block_nil
    exact ⟨by simp, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩
  | cons i is ih =>
    rw [List.flatMap_cons, WP.block_append_iff]
    obtain ⟨s₁, run₁, out₁, keep₁⟩ := loadWord_ok s i (hi i (by simp)) fit readable
    refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
    have ptr₁ := keep₁.reg .r1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm (wordReg_separate i).2.2.2.2.1, by decide⟩)
    apply WP.mono (ih (fun j hj => hi j (List.mem_cons_of_mem _ hj)) s₁
      (by rw [ptr₁]; exact fit) (by rw [keep₁.rd, keep₁.wr, ptr₁]; exact readable))
    intro s₂ h₂
    constructor
    · intro j hj
      rw [List.mem_cons] at hj
      by_cases hm : j ∈ is
      · rw [h₂.1 j hm, keep₁.mem, ptr₁]
      · have he : j = i := hj.resolve_right hm
        subst j
        rw [h₂.2.reg _ (by
          simp only [List.mem_append, List.mem_singleton, not_or]
          refine ⟨?_, (wordReg_separate i).1⟩
          intro hm'
          obtain ⟨j, hj, he⟩ := List.mem_map.mp hm'
          have je := (wordReg_injective j (hi j (List.mem_cons_of_mem _ hj)) i (hi i (by simp))).mp he
          exact hm (je ▸ hj)), out₁]
    · apply (keep₁.weaken (fun r hr => ?_)).trans (h₂.2.weaken (fun r hr => ?_))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h
        · subst r; simp
        · subst r; simp
      · exact List.mem_cons_of_mem _ hr

theorem blockLoad_ok (s : State) (fit : (s.gpr .r1).toNat + 8 ≤ 2 ^ 32)
    (readable : ∀ j < 8, InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r1) + BitVec.ofNat 64 j) 1) :
    WP isa (.block blockLoad) s (fun s' =>
      Words s' (Spec.Rc2.decodeBlock (Spec.Rc2.blockAt s.mem (State.addr (s.gpr .r1)))) ∧
      Keep roundWrites s s') := by
  apply WP.mono (loadWords_ok (List.range 4) (fun i hi => List.mem_range.mp hi) s fit readable)
  intro s' h
  refine ⟨fun i hi => h.1 i (List.mem_range.mpr hi), h.2.weaken ?_⟩
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨i, _, he⟩ := List.mem_map.mp hr
    subst r; exact wordReg_mem_roundWrites i
  · simp only [List.mem_singleton] at hr
    subst r; decide

end VG.Proof.Rc2.Arm

end

/-! # Writing the four RC2 words as little-endian bytes -/

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Arm.RegUpd VG.Impl.Rc2.Arm VG.WriteBytes VG.Proof.Rc2.Word32

theorem storeWord_ok (s : State) (i : Nat) (hi : i < 4) (v : BitVec 16)
    (value : s.gpr (wordReg i) = v.setWidth 32)
    (fit : (s.gpr .r1).toNat + 8 ≤ 2 ^ 32)
    (writable : ∀ j < 8, InRegions s.wr (State.addr (s.gpr .r1) + BitVec.ofNat 64 j) 1) :
    ∃ s', runBlock isa (storeWord i) s = some s' ∧
      Keep [.r12] {s with
        mem := (s.mem.writeW (State.addr (s.gpr .r1) + BitVec.ofNat 64 (2 * i)) (v.setWidth 8)).writeW
          (State.addr (s.gpr .r1) + BitVec.ofNat 64 (2 * i + 1)) ((v >>> 8).setWidth 8)} s' := by
  have sep := wordReg_separate i
  have lo := writable (2 * i) (by omega_using [hi])
  have high := writable (2 * i + 1) (by omega_using [hi])
  have a := addr_add (a := s.gpr .r1) (k := 2 * i) (by omega_using [hi, fit])
  have b := addr_add (a := s.gpr .r1) (k := 2 * i + 1) (by omega_using [hi, fit])
  have loOff : 2 * i < 4096 := by omega_using [hi]
  have hiOff : 2 * i + 1 < 4096 := by omega_using [hi]
  refine ⟨_, by
    simp only [reduceCtorEq, ↓reduceIte, Nat.reduceLeDiff, and_self, storeWord, runBlock_cons, runStep_some, runBlock_nil,
      exec, Op2.eval, State.store8, loOff, hiOff, a, b, lo, high, 
      Option.map_some, gpr_setReg, mem_setReg, rd_setReg, wr_setReg,
      ]
    rfl, ?_⟩
  constructor
  · intro r hr
    simp only [List.mem_singleton] at hr
    exact gpr_setReg_of_ne _ _ hr
  · rw [value]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)]
    have byte : ((v.setWidth 32) >>> 8).setWidth 8 = (v >>> 8).setWidth 8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj,
        show 8 + j < 32 by omega_using [hj], decide_true, Bool.true_and]
    rw [byte]
  · rfl
  · rfl

theorem storeWords_ok (n : Nat) (hn : n ≤ 4) (s : State) (v : Spec.Rc2.State) (hv : Words s v)
    (fit : (s.gpr .r1).toNat + 8 ≤ 2 ^ 32)
    (writable : ∀ j < 8, InRegions s.wr (State.addr (s.gpr .r1) + BitVec.ofNat 64 j) 1) :
    WP isa (.block ((List.range n).flatMap storeWord)) s (fun s' =>
      Keep [.r12] {s with mem := writeBytes s.mem (State.addr (s.gpr .r1)) (outputBytes v n)} s') := by
  induction n generalizing s with
  | zero =>
    apply WP.block_nil
    exact ⟨fun _ _ => rfl, (writeBytes_nil s.mem (State.addr (s.gpr .r1))).symm, rfl, rfl⟩
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    apply WP.mono (ih (by omega_using [hn]) s hv fit writable)
    intro s₁ keep₁
    have ptr₁ := keep₁.reg .r1 (by decide)
    have val₁ : s₁.gpr (wordReg n) = (v.getD n 0).setWidth 32 :=
      (keep₁.reg _ (by simpa using (wordReg_separate n).1)).trans (hv n (by omega_using [hn]))
    obtain ⟨s₂, run₂, keep₂⟩ := storeWord_ok s₁ n (by omega_using [hn]) _ val₁
      (by rw [ptr₁]; exact fit) (by rw [keep₁.wr, ptr₁]; exact writable)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.of_runBlock ⟨s₂, run₂, ?_⟩
    refine ⟨fun r hr => (keep₂.reg r hr).trans (keep₁.reg r hr), ?_,
      keep₂.rd.trans keep₁.rd, keep₂.wr.trans keep₁.wr⟩
    rw [keep₂.mem, keep₁.mem, ptr₁, outputBytes_write _ _ _ n (by omega_using [hn])]

theorem blockStore_ok (s : State) (v : Spec.Rc2.State) (hv : Words s v)
    (fit : (s.gpr .r1).toNat + 8 ≤ 2 ^ 32)
    (writable : ∀ j < 8, InRegions s.wr (State.addr (s.gpr .r1) + BitVec.ofNat 64 j) 1) :
    WP isa (.block blockStore) s (fun s' =>
      Keep [.r12] {s with mem := s.mem.writeW (State.addr (s.gpr .r1)) (pack v)} s') := by
  apply WP.mono (storeWords_ok 4 (by decide) s v hv fit writable)
  intro s' h
  rw [outputBytes_pack] at h
  exact h

end VG.Proof.Rc2.Arm

end

section

namespace VG.Proof.Rc2.Arm

open VG VG.Arm

theorem exec_ldr (s : State) (t n : Reg) (off : Nat) (ho : off < 4096)
    (fit : (s.gpr n).toNat + off < 2 ^ 32)
    (h : InRegions (s.rd ++ s.wr) (State.addr (s.gpr n) + BitVec.ofNat 64 off) 4) :
    exec (.ldr t n off) s =
      some (s.setReg t (s.mem.readW (State.addr (s.gpr n) + BitVec.ofNat 64 off) 32)) := by
  simp only [exec, ho, ite_true, State.load32, addr_add fit, h, Option.map_some]

theorem exec_str (s : State) (t n : Reg) (off : Nat) (ho : off < 4096)
    (fit : (s.gpr n).toNat + off < 2 ^ 32)
    (h : InRegions s.wr (State.addr (s.gpr n) + BitVec.ofNat 64 off) 4) :
    exec (.str t n off) s =
      some {s with mem := s.mem.writeW (State.addr (s.gpr n) + BitVec.ofNat 64 off) (s.gpr t)} := by
  simp only [exec, ho, ite_true, State.store32, addr_add fit, h]

end VG.Proof.Rc2.Arm

end

/-! # Where RC2 (and TDEA) save their callee-saved registers in scratch

The `i`th register of a list at byte `4 * i`; the saving and restoring are
`VG.Arm.Spill`'s. -/

namespace VG.Proof.Rc2.Arm

open VG VG.Arm

/-- Each register of `regs`, the `i`th at byte `4 * i`. -/
def slotsOf (regs : List Reg) : List (Reg × Nat) := regs.zipIdx.map fun (r, i) => (r, 4 * i)

end VG.Proof.Rc2.Arm
