module

public import VerifiedGarbage.Impl.Rc2.AArch64.Block
public import VerifiedGarbage.Proof.Rc2.AArch64.Lookup
import VerifiedGarbage.Proof.Rc2.Word
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Rc2.Select
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-! # RC2 mixing and mashing in AArch64 registers -/

@[expose] public section

namespace VG.Proof.Rc2.AArch64

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.Rc2.AArch64

/-- State words never alias the temporaries or argument registers. -/
theorem wordReg_separate (i : Nat) :
    wordReg i ≠ .x8 ∧ wordReg i ≠ .x3 ∧ wordReg i ≠ .x2 ∧ wordReg i ≠ .x0 ∧
    wordReg i ≠ .x1 ∧ wordReg i ≠ .x4 ∧ wordReg i ≠ .x5 ∧
    wordReg i ≠ .x6 ∧ wordReg i ≠ .x7 := by
  have h : ∀ j < 4,
      wordReg j ≠ .x8 ∧ wordReg j ≠ .x3 ∧ wordReg j ≠ .x2 ∧ wordReg j ≠ .x0 ∧
      wordReg j ≠ .x1 ∧ wordReg j ≠ .x4 ∧ wordReg j ≠ .x5 ∧
      wordReg j ≠ .x6 ∧ wordReg j ≠ .x7 := by decide
  simpa only [wordReg, Nat.mod_mod] using h (i % 4) (Nat.mod_lt _ (by decide))

theorem wordReg_injective : ∀ i < 4, ∀ j < 4, wordReg i = wordReg j ↔ i = j := by decide

theorem rotation_bounds (i : Nat) : 1 ≤ Spec.Rc2.rotation i ∧ Spec.Rc2.rotation i < 16 := by
  have h : ∀ j < 4, 1 ≤ Spec.Rc2.rotation j ∧ Spec.Rc2.rotation j < 16 := by decide
  simpa only [Spec.Rc2.rotation, Nat.mod_mod] using h (i % 4) (Nat.mod_lt _ (by decide))

theorem wordReg_ne9 (i : Nat) : wordReg i ≠ .x9 := by
  have h : ∀ j < 4, wordReg j ≠ .x9 := by decide
  simpa only [wordReg, Nat.mod_mod] using h (i % 4) (Nat.mod_lt _ (by decide))

theorem wordReg_ne10 (i : Nat) : wordReg i ≠ .x10 := by
  have h : ∀ j < 4, wordReg j ≠ .x10 := by decide
  simpa only [wordReg, Nat.mod_mod] using h (i % 4) (Nat.mod_lt _ (by decide))

theorem wordReg_ne11 (i : Nat) : wordReg i ≠ .x11 := by
  have h : ∀ j < 4, wordReg j ≠ .x11 := by decide
  simpa only [wordReg, Nat.mod_mod] using h (i % 4) (Nat.mod_lt _ (by decide))

/-- A zero-extended word rotated left by two shifts and a mask. -/
theorem rotWord (x : BitVec 16) (n : Nat) (hn : 1 ≤ n) (hn' : n < 16) :
    ((x.setWidth 64 >>> (16 - n)) ||| (x.setWidth 64 <<< n)) &&& 65535 =
      (x.rotateLeft n).setWidth 64 := by
  rw [maskWord]
  apply congrArg (BitVec.setWidth 64)
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hn']
  by_cases h : j < n
  · simp (disch := omega) [h, hj, show j + (16 - n) < 64 by omega_using [hj], Nat.add_comm]
  · simp (disch := omega) [h, hj, show j < 64 by omega_using [hj], show j - n < 64 by omega_using [hj],
      show 16 - n + j < 64 by omega_using [hj], BitVec.getLsbD_of_ge]

theorem mixWord2 (x k a b c : BitVec 16) :
    (x.setWidth 64 + k.setWidth 64 + (a.setWidth 64 &&& b.setWidth 64) +
      (c.setWidth 64 &&& ~~~(a.setWidth 64))) &&& 65535 =
      (x + k + (a &&& b) + (~~~a &&& c)).setWidth 64 := by
  rw [maskWord]
  apply congrArg (BitVec.setWidth 64)
  simp [BitVec.setWidth_add, BitVec.setWidth_not, BitVec.and_comm]

theorem reverseMixWord2 (x k a b c : BitVec 16) :
    (x.setWidth 64 - k.setWidth 64 - (a.setWidth 64 &&& b.setWidth 64) -
      (c.setWidth 64 &&& ~~~(a.setWidth 64))) &&& 65535 =
      (x - k - (a &&& b) - (~~~a &&& c)).setWidth 64 := by
  rw [maskWord]
  apply congrArg (BitVec.setWidth 64)
  simp [BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_neg_of_le,
    BitVec.setWidth_not, BitVec.and_comm]

theorem rotate16_ok (s : State) (r : Reg) (hr : r ≠ .x8) (hr9 : r ≠ .x9)
    (hm : s.gpr .x9 = 65535)
    (x : BitVec 16) (hx : s.gpr r = x.setWidth 64)
    (n : Nat) (hn : 1 ≤ n) (hn' : n < 16) :
    ∃ s', runBlock isa (rotate16 r n) s = some s' ∧
      s'.gpr r = (x.rotateLeft n).setWidth 64 ∧ Keep [r, .x8] s s' := by
  have hleft : n < 64 := by omega_using [hn']
  have hright : 16 - n < 64 := by omega_using []
  refine ⟨_, by
    simp only [rotate16, runBlock_cons, runStep_some,
      runBlock_nil, exec, State.read, BitVec.setWidth_eq, hleft, hright, ite_true]
    rfl, ?_⟩
  constructor
  · simp only [gpr_write, BitVec.setWidth_eq, ite_true, hr, Ne.symm hr, Ne.symm hr9, ite_false,
      show (Reg.x9 = Reg.x8) = False by decide, hm]
    rw [hx]
    exact rotWord x n hn hn'
  · constructor
    · intro r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
      simp only [gpr_write, BitVec.setWidth_eq, hr'.1, hr'.2, ite_false]
    · simp only [mem_write]
    · simp only [rd_write]
    · simp only [wr_write]

theorem rotateRight_zero64 (x : BitVec 64) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem mixInputs_ok (s : State) (i r j : Nat) (hj : 4 * r + j < 64)
    (ptr : s.gpr .x10 = s.gpr .x0 + BitVec.ofNat 64 (8 * r))
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x0) 128) :
    ∃ s', runBlock isa (mixInputs j i) s = some s' ∧
      s'.gpr .x6 = s.gpr (wordReg (i + 3)) &&& s.gpr (wordReg (i + 2)) ∧
      s'.gpr .x7 = s.gpr (wordReg (i + 1)) &&& ~~~(s.gpr (wordReg (i + 3))) ∧
      s'.gpr .x4 = ((Spec.Rc2.scheduleAt s.mem (s.gpr .x0)).getD (4 * r + j) 0).setWidth 64 ∧
      Keep [.x4, .x5, .x6, .x7] s s' := by
  have h₁ := wordReg_separate (i + 1)
  have h₂ := wordReg_separate (i + 2)
  have h₃ := wordReg_separate (i + 3)
  have lo := CallLay.inRegions_sub readable (off := 2 * (4 * r + j)) (l := 1) (by omega_using [hj]) (by decide)
  have hi := CallLay.inRegions_sub readable (off := 2 * (4 * r + j) + 1) (l := 1) (by omega_using [hj]) (by decide)
  have a₀ : s.gpr .x10 + BitVec.ofNat 64 (2 * j) = s.gpr .x0 + BitVec.ofNat 64 (2 * (4 * r + j)) := by
    rw [ptr, Offset.add_add, show 8 * r + 2 * j = 2 * (4 * r + j) by omega_using []]
  have a₁ : s.gpr .x10 + BitVec.ofNat 64 (2 * j + 1) = s.gpr .x0 + BitVec.ofNat 64 (2 * (4 * r + j) + 1) := by
    rw [ptr, Offset.add_add, show 8 * r + (2 * j + 1) = 2 * (4 * r + j) + 1 by omega_using []]
  have loOff : 2 * j < 4096 := by omega_using [hj]
  have hiOff : 2 * j + 1 < 4096 := by omega_using [hj]
  refine ⟨_, by
    simp (config := {decide := true}) only [mixInputs, loadKey,
      List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil,
      exec, State.read, addr, State.load, Mem.read, Nat.mod_one, Nat.mul_one,
      Option.bind_some, Option.map_some,
       gpr_write, BitVec.setWidth_eq,
      mem_write, rd_write,
      wr_write, loOff, hiOff, a₀, a₁, lo, hi, ite_true, ite_false,
      h₁.2.2.2.2.2.2.2.1, h₃.2.2.2.2.2.2.2.1]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gpr_write, BitVec.setWidth_eq, reduceCtorEq, ite_true, ite_false]
  · simp only [gpr_write, BitVec.setWidth_eq, reduceCtorEq, ite_true, ite_false, rotateRight_zero64]
  · simp only [gpr_write, BitVec.setWidth_eq, reduceCtorEq, ite_true, ite_false]
    change (((0#0 ++ s.mem (s.gpr .x0 + BitVec.ofNat 64 (2 * (4 * r + j)))).setWidth 32).setWidth 64 |||
      (((0#0 ++ s.mem (s.gpr .x0 + BitVec.ofNat 64 (2 * (4 * r + j) + 1))).setWidth 32).setWidth 64).rotateRight 56) = _
    simp only [BitVec.zero_width_append, BitVec.cast_eq, BitVec.setWidth_setWidth (by decide : ¬(32 < 8 ∧ 32 < 64))]
    rw [joinBytes, scheduleAt_getD _ _ _ hj]
  · constructor
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [gpr_write, BitVec.setWidth_eq,
        hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_false]
    · simp only [mem_write]
    · simp only [rd_write]
    · simp only [wr_write]

/-- Current RC2 words in the four dedicated registers. -/
def Words (s : State) (v : Spec.Rc2.State) : Prop :=
  (∀ i < 4, s.gpr (wordReg i) = (v.getD i 0).setWidth 64) ∧ s.gpr .x9 = 65535

def temps : List Reg := [.x8, .x3, .x4, .x5, .x6, .x7]
def roundWrites : List Reg := temps ++ [.x19, .x20, .x21, .x22]

theorem wordReg_not_temps (i : Nat) : wordReg i ∉ temps := by
  have h := wordReg_separate i
  simp only [temps, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨h.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

theorem wordReg_mem_roundWrites (i : Nat) : wordReg i ∈ roundWrites := by
  have h : ∀ j < 4, wordReg j ∈ roundWrites := by decide
  simpa only [wordReg, Nat.mod_mod] using h (i % 4) (Nat.mod_lt _ (by decide))

theorem vector_getD {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (hi : i < n) (d : α) :
    v.getD i d = v[i] := by
  simp [Vector.getD, hi]

theorem Words.update {s s' : State} {v : Spec.Rc2.State} (h : Words s v)
    (i : Nat) (hi : i < 4) (x : BitVec 16)
    (out : s'.gpr (wordReg i) = x.setWidth 64)
    (keep : Keep (wordReg i :: temps) s s') : Words s' (v.set! i x) := by
  refine ⟨fun j hj => ?_, (keep.reg .x9 (by simp [temps, Ne.symm (wordReg_ne9 i)])).trans h.2⟩
  by_cases he : j = i
  · subst j
    simpa [Vector.getD, hi] using out
  · have hr : wordReg j ∉ wordReg i :: temps := by
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => he ((wordReg_injective j hj i hi).mp e), wordReg_not_temps j⟩
    rw [keep.reg _ hr, h.1 j hj]
    rw [vector_getD _ j hj, vector_getD _ j hj, Vector.getElem_set!_ne hj (Ne.symm he)]

theorem Words.preserve {s s' : State} {v : Spec.Rc2.State} (h : Words s v)
    (keep : Keep temps s s') : Words s' v :=
  ⟨fun i hi => (keep.reg _ (wordReg_not_temps i)).trans (h.1 i hi),
    (keep.reg .x9 (by simp [temps])).trans h.2⟩

theorem Keep.round {s s' : State} {i : Nat}
    (h : Keep (wordReg i :: temps) s s') : Keep roundWrites s s' :=
  h.weaken (by
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with he | hm
    · subst r; exact wordReg_mem_roundWrites i
    · exact List.mem_append_left _ hm)


theorem addInputs_ok (s : State) (r : Reg) (h6 : r ≠ .x6) (h7 : r ≠ .x7)
    (h9 : r ≠ .x9) (hm : s.gpr .x9 = 65535) :
    ∃ s', runBlock isa (addInputs r) s = some s' ∧
      s'.gpr r = (s.gpr r + s.gpr .x4 + s.gpr .x6 + s.gpr .x7) &&& 65535 ∧ Keep [r] s s' := by
  refine ⟨_, by
    simp (config := {decide := true}) only [addInputs,
      runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
      gpr_write, BitVec.setWidth_eq, Ne.symm h6, Ne.symm h7, Ne.symm h9, ite_true,
      ite_false]
    rfl, ?_⟩
  constructor
  · simp only [gpr_write_self, BitVec.setWidth_eq, hm]
  · constructor
    · intro r' hr
      simp only [List.mem_singleton] at hr
      simp only [gpr_write, BitVec.setWidth_eq, hr, ite_false]
    · rfl
    · rfl
    · rfl

theorem subInputs_ok (s : State) (r : Reg) (h6 : r ≠ .x6) (h7 : r ≠ .x7)
    (h9 : r ≠ .x9) (hm : s.gpr .x9 = 65535) :
    ∃ s', runBlock isa (subInputs r) s = some s' ∧
      s'.gpr r = (s.gpr r - s.gpr .x4 - s.gpr .x6 - s.gpr .x7) &&& 65535 ∧ Keep [r] s s' := by
  refine ⟨_, by
    simp (config := {decide := true}) only [subInputs,
      runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
      gpr_write, BitVec.setWidth_eq, Ne.symm h6, Ne.symm h7, Ne.symm h9, ite_true,
      ite_false]
    rfl, ?_⟩
  constructor
  · simp only [gpr_write_self, BitVec.setWidth_eq, hm]
  · constructor
    · intro r' hr
      simp only [List.mem_singleton] at hr
      simp only [gpr_write, BitVec.setWidth_eq, hr, ite_false]
    · rfl
    · rfl
    · rfl

theorem mix_ok (s : State) (v : Spec.Rc2.State) (hv : Words s v)
    (i r j : Nat) (hi : i < 4) (hj : 4 * r + j < 64)
    (ptr : s.gpr .x10 = s.gpr .x0 + BitVec.ofNat 64 (8 * r))
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x0) 128) :
    WP isa (.block (mix j i)) s (fun s' =>
      Words s' (Spec.Rc2.mix (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) (4 * r + j) i v) ∧
      Keep (wordReg i :: temps) s s') := by
  rw [mix, List.append_assoc, WP.block_append_iff]
  obtain ⟨s₁, run₁, and₁, bic₁, key₁, keep₁⟩ := mixInputs_ok s i r j hj ptr readable
  refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
  rw [WP.block_append_iff]
  have sep := wordReg_separate i
  have hm₁ : s₁.gpr .x9 = 65535 := (keep₁.reg .x9 (by decide)).trans hv.2
  obtain ⟨s₂, run₂, out₂, keep₂⟩ := addInputs_ok s₁ (wordReg i)
    sep.2.2.2.2.2.2.2.1 sep.2.2.2.2.2.2.2.2 (wordReg_ne9 i) hm₁
  refine WP.of_runBlock ⟨s₂, run₂, ?_⟩
  let x := v.getD i 0 + (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)).getD (4 * r + j) 0 +
    (v.getD ((i + 3) % 4) 0 &&& v.getD ((i + 2) % 4) 0) +
    (~~~(v.getD ((i + 3) % 4) 0) &&& v.getD ((i + 1) % 4) 0)
  have wordmod (j : Nat) : wordReg j = wordReg (j % 4) := by simp [wordReg]
  have value₂ : s₂.gpr (wordReg i) = x.setWidth 64 := by
    rw [out₂, key₁, and₁, bic₁, keep₁.reg (wordReg i) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨sep.2.2.2.2.2.1, sep.2.2.2.2.2.2.1,
        sep.2.2.2.2.2.2.2.1, sep.2.2.2.2.2.2.2.2⟩), hv.1 i hi,
      wordmod (i + 3), wordmod (i + 2), wordmod (i + 1),
      hv.1 _ (Nat.mod_lt _ (by decide)), hv.1 _ (Nat.mod_lt _ (by decide)),
      hv.1 _ (Nat.mod_lt _ (by decide))]
    exact mixWord2 _ _ _ _ _
  have hn := rotation_bounds i
  have hm₂ : s₂.gpr .x9 = 65535 :=
    (keep₂.reg .x9 (by simp [Ne.symm (wordReg_ne9 i)])).trans hm₁
  obtain ⟨s₃, run₃, out₃, keep₃⟩ := rotate16_ok s₂ (wordReg i) sep.1 (wordReg_ne9 i) hm₂ x value₂ _
    hn.1 hn.2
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

theorem keep_inputs {s s' : State} (h : Keep [.x4, .x5, .x6, .x7] s s') (i : Nat) :
    Keep (wordReg i :: temps) s s' := h.weaken (by
  intro r hr
  apply List.mem_cons_of_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h <;> subst r <;> decide)

theorem keep_rotate {i : Nat} {s s' : State} (h : Keep [wordReg i, .x8] s s') :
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
    (i r j : Nat) (hi : i < 4) (hj : 4 * r + j < 64)
    (ptr : s.gpr .x10 = s.gpr .x0 + BitVec.ofNat 64 (8 * r))
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x0) 128) :
    WP isa (.block (reverseMix j i)) s (fun s' =>
      Words s' (Spec.Rc2.reverseMix (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) (4 * r + j) i v) ∧
      Keep (wordReg i :: temps) s s') := by
  rw [reverseMix, List.append_assoc, WP.block_append_iff]
  have sep := wordReg_separate i
  have hn := rotation_bounds i
  obtain ⟨s₁, run₁, out₁, keep₁⟩ := rotate16_ok s (wordReg i) sep.1 (wordReg_ne9 i) hv.2 (v.getD i 0)
    (hv.1 i hi) (16 - Spec.Rc2.rotation i) (by omega_using [hn]) (by omega_using [hn])
  rw [rotateLeft_reverse _ _ hn.1 hn.2] at out₁
  refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
  rw [WP.block_append_iff]
  have ptr₁ : s₁.gpr .x0 = s.gpr .x0 := keep₁.reg _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨Ne.symm sep.2.2.2.1, by decide⟩)
  have ptr₁' : s₁.gpr .x10 = s₁.gpr .x0 + BitVec.ofNat 64 (8 * r) := by
    rw [ptr₁, keep₁.reg .x10 (by simp [Ne.symm (wordReg_ne10 i)]), ptr]
  have read₁ : InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .x0) 128 := by
    rw [keep₁.rd, keep₁.wr, ptr₁]; exact readable
  have hm₁ : s₁.gpr .x9 = 65535 :=
    (keep₁.reg .x9 (by simp [Ne.symm (wordReg_ne9 i)])).trans hv.2
  obtain ⟨s₂, run₂, and₂, bic₂, key₂, keep₂⟩ := mixInputs_ok s₁ i r j hj ptr₁' read₁
  refine WP.of_runBlock ⟨s₂, run₂, ?_⟩
  have hm₂ : s₂.gpr .x9 = 65535 := (keep₂.reg .x9 (by decide)).trans hm₁
  obtain ⟨s₃, run₃, out₃, keep₃⟩ := subInputs_ok s₂ (wordReg i)
    sep.2.2.2.2.2.2.2.1 sep.2.2.2.2.2.2.2.2 (wordReg_ne9 i) hm₂
  refine WP.of_runBlock ⟨s₃, run₃, ?_⟩
  have other (d : Nat) (hd : 1 ≤ d) (hd' : d < 4) :
      s₁.gpr (wordReg (i + d)) = (v.getD ((i + d) % 4) 0).setWidth 64 := by
    rw [keep₁.reg _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨wordReg_offset_ne i hi d hd hd', (wordReg_separate _).1⟩),
      wordReg_mod (i + d)]
    exact hv.1 _ (Nat.mod_lt _ (by decide))
  have keptWord := keep₂.reg (wordReg i) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨sep.2.2.2.2.2.1, sep.2.2.2.2.2.2.1,
      sep.2.2.2.2.2.2.2.1, sep.2.2.2.2.2.2.2.2⟩)
  have value₃ : s₃.gpr (wordReg i) =
      ((v.getD i 0).rotateRight (Spec.Rc2.rotation i) -
        (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)).getD (4 * r + j) 0 -
        (v.getD ((i + 3) % 4) 0 &&& v.getD ((i + 2) % 4) 0) -
        (~~~(v.getD ((i + 3) % 4) 0) &&& v.getD ((i + 1) % 4) 0)).setWidth 64 := by
    rw [out₃, keptWord, out₁, key₂, and₂, bic₂, keep₁.mem, ptr₁,
      other 3 (by decide) (by decide), other 2 (by decide) (by decide),
      other 1 (by decide) (by decide)]
    exact reverseMixWord2 _ _ _ _ _
  have keep := ((keep_rotate keep₁).trans (keep_inputs keep₂ i)).trans (keep_word keep₃)
  exact ⟨hv.update i hi _ value₃ keep, keep⟩

theorem adjust_ok (s : State) (r : Reg) (sub : Bool) (h9 : r ≠ .x9)
    (hm : s.gpr .x9 = 65535) :
    ∃ s', runBlock isa (adjust sub r) s = some s' ∧
      s'.gpr r = (if sub then s.gpr r - s.gpr .x8 else s.gpr r + s.gpr .x8) &&& 65535 ∧
      Keep [r] s s' := by
  cases sub <;> refine ⟨_, by
    simp (config := {decide := true}) only [adjust,
      ite_false, ite_true, runBlock_cons, runStep_some,
      runBlock_nil, exec, State.read, gpr_write, BitVec.setWidth_eq]
    rfl, ?_⟩
  all_goals
    constructor
    · simp only [gpr_write_self, BitVec.setWidth_eq, Bool.false_eq_true,
        ite_false, ite_true, Ne.symm h9, hm]
    · constructor
      · intro r' hr
        simp only [List.mem_singleton] at hr
        simp only [gpr_write, BitVec.setWidth_eq, hr, ite_false]
      · rfl
      · rfl
      · rfl

theorem indexWord (x : BitVec 16) :
    ((x.setWidth 64).setWidth 6).toNat = (x &&& 63).toNat := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
  change x.toNat % 18446744073709551616 % 64 = x.toNat &&& (2 ^ 6 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show x.toNat < 18446744073709551616 by have := x.isLt; omega_using [])]

def mashSpec (direction : Spec.Rc2.Direction) (k : Spec.Rc2.Schedule)
    (i : Nat) (v : Spec.Rc2.State) : Spec.Rc2.State :=
  match direction with
  | .encrypt => Spec.Rc2.mash k i v
  | .decrypt => Spec.Rc2.reverseMash k i v

theorem mash_ok (direction : Spec.Rc2.Direction) (s : State)
    (v : Spec.Rc2.State) (hv : Words s v) (i : Nat) (hi : i < 4)
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x0) 128) :
    WP isa (.block (mash direction i)) s (fun s' =>
      Words s' (mashSpec direction (Spec.Rc2.scheduleAt s.mem (s.gpr .x0)) i v) ∧
      Keep (wordReg i :: temps) s s') := by
  rw [mash, List.append_assoc, WP.block_append_iff]
  let s₁ := s.write .x .x8 (s.gpr (wordReg (i + 3)))
  refine WP.of_runBlock ⟨s₁, ?_, ?_⟩
  · simp only [rr, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, BitVec.setWidth_eq, BitVec.add_zero, show 0 < 4096 by decide, ite_true]
    rfl
  rw [WP.block_append_iff]
  have keep₁ : Keep temps s s₁ := by
    constructor
    · intro r hr
      exact gpr_write_of_ne _ _ _ (fun he => hr (he ▸ List.mem_cons_self))
    · exact mem_write _ _ _ _
    · exact rd_write _ _ _ _
    · exact wr_write _ _ _ _
  have ptr₁ := keep₁.reg .x0 (by decide)
  have read₁ : InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .x0) 128 := by
    rw [keep₁.rd, keep₁.wr, ptr₁]; exact readable
  apply WP.mono (keyLookup_ok s₁ read₁)
  intro s₂ h₂
  let k := Spec.Rc2.scheduleAt s.mem (s.gpr .x0)
  let key := k.getD ((v.getD ((i + 3) % 4) 0 &&& 63).toNat) 0
  have out₂ : s₂.gpr .x8 = key.setWidth 64 := by
    rw [h₂.1, keep₁.mem, ptr₁]
    change (k.getD (((s.gpr (wordReg (i + 3))).setWidth 6).toNat) 0).setWidth 64 = _
    rw [wordReg_mod (i + 3), hv.1 _ (Nat.mod_lt _ (by decide)), indexWord]
  have keep₂ : Keep temps s₁ s₂ := h₂.2
  have value₂ := ((hv.preserve keep₁).preserve keep₂).1 i hi
  obtain ⟨s₃, run₃, out₃, keep₃⟩ := adjust_ok s₂ (wordReg i) (direction == .decrypt)
    (wordReg_ne9 i) ((hv.preserve keep₁).preserve keep₂).2
  refine WP.of_runBlock ⟨s₃, run₃, ?_⟩
  have keep : Keep (wordReg i :: temps) s s₃ :=
    ((keep₁.trans keep₂).weaken (fun _ hr => List.mem_cons_of_mem _ hr)).trans (keep_word keep₃)
  have out₃' : s₃.gpr (wordReg i) =
      (if direction == .decrypt then v.getD i 0 - key else v.getD i 0 + key).setWidth 64 := by
    rw [out₃, value₂, out₂]
    cases direction <;>
      simp [maskWord_lit, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_neg_of_le]
  constructor
  · cases direction <;> exact hv.update i hi _ out₃' keep
  · exact keep


end VG.Proof.Rc2.AArch64
