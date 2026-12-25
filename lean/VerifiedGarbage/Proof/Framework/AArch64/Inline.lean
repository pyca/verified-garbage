module

public import VerifiedGarbage.Proof.Framework.Inline
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
public import VerifiedGarbage.Proof.Framework.AArch64.Taint
public import VerifiedGarbage.TCB.AArch64.Target
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Inlining verified code (AArch64)

The inlining theory (`Proof/Framework/Inline.lean`) for AArch64 states
(`regionModel`): running code from a state that permits more memory gives
the same result (`Exec.widen`), code never writes outside the regions its
state permits (`Exec.regions`) and never changes the stack pointer
(`Exec.sp`), and `WP.inline` combines these with the correctness part of the
inlined function's `Verified` proof.
-/

@[expose] public section

namespace VG.AArch64

/-- `s`, permitted to read `rd` and write `wr` instead. -/
def State.withRegions (s : State) (rd wr : List Region) : State := { s with rd := rd, wr := wr }

@[simp] theorem State.withRegions_gpr (s : State) (rd wr) : (s.withRegions rd wr).gpr = s.gpr := rfl
@[simp] theorem State.withRegions_sp (s : State) (rd wr) : (s.withRegions rd wr).sp = s.sp := rfl
@[simp] theorem State.withRegions_dit (s : State) (rd wr) : (s.withRegions rd wr).dit = s.dit := rfl
@[simp] theorem State.withRegions_mem (s : State) (rd wr) : (s.withRegions rd wr).mem = s.mem := rfl
@[simp] theorem State.withRegions_rd (s : State) (rd wr) : (s.withRegions rd wr).rd = rd := rfl
@[simp] theorem State.withRegions_wr (s : State) (rd wr) : (s.withRegions rd wr).wr = wr := rfl
@[simp] theorem State.withRegions_self (s : State) : s.withRegions s.rd s.wr = s := rfl
@[simp] theorem State.withRegions_withRegions (s : State) (rd wr rd' wr') :
    (s.withRegions rd wr).withRegions rd' wr' = s.withRegions rd' wr' := rfl

theorem clobbers_iff {i : Instr} {r : Reg} : clobbers i r = true ↔ r ∈ dsts i := by
  unfold clobbers dsts
  split
  · simp
  · simp
  · simp
  · simp
  · simp [or_assoc]
  cases dstOf i with
  | none => simp
  | some d =>
    simp only [Option.toList_some, List.mem_singleton]
    exact ⟨fun h => (Option.some.inj (eq_of_beq h)).symm, fun h => h ▸ beq_self_eq_true _⟩

theorem clobbers_eq_false {i : Instr} {r : Reg} (h : r ∉ dsts i) : clobbers i r = false := by
  cases hc : clobbers i r
  · rfl
  · exact absurd (clobbers_iff.mp hc) h

/-- No register of `dsts i` is one of which `p` is false, so `i` does not write one. -/
theorem clobbers_eq_false_of_all {i : Instr} {r : Reg} {p : Reg → Bool} (h : (dsts i).all p = true)
    (hr : p r = false) : clobbers i r = false :=
  clobbers_eq_false fun hm => by simp [List.all_eq_true.mp h r hm] at hr

theorem clobbers_eq_false_of_isEmpty {i : Instr} {r : Reg} (h : (dsts i).isEmpty = true) :
    clobbers i r = false :=
  clobbers_eq_false fun hm => by simp [List.isEmpty_iff.mp h] at hm

theorem clobbers_of_dstOf {i : Instr} {r : Reg} (h : dstOf i = some r) : clobbers i r = true :=
  clobbers_iff.mpr (by
    unfold dsts
    split
    · simp [dstOf] at h
    · simp [dstOf] at h
    · simp [dstOf] at h
    · simp [dstOf] at h
    · simp [dstOf] at h
    · simp [h])

theorem dstOf_ne_of_clobbers {i : Instr} {r : Reg} (h : clobbers i r = false) : dstOf i ≠ some r :=
  fun e => by simp [clobbers_of_dstOf e] at h

section
variable {s s' : State} {rd wr : List Region}

theorem load_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) {a : Addr} {n : Nat} {v : BitVec (8 * n)}
    (h : s.load a n = some v) : (s.withRegions rd wr).load a n = some v := by
  simp only [State.load] at h
  split at h <;> [rename_i hi; cases h]
  simp only [State.load, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem, hc _ _ hi,
    ite_true]
  exact h

theorem store_widen (hc : Covers s.wr wr) {a : Addr} {n : Nat} {v : BitVec (8 * n)}
    (h : s.store a n v = some s') : (s.withRegions rd wr).store a n v = some (s'.withRegions rd wr) := by
  simp only [State.store] at h
  split at h <;> [rename_i hi; cases h]
  cases h
  simp only [State.store, State.withRegions_wr, hc _ _ hi, ite_true]; rfl

/-- A store changes memory in the writable regions, and nothing else. -/
theorem store_regions {s s' : State} {a : Addr} {n : Nat} {v : BitVec (8 * n)} (h : s.store a n v = some s') :
    s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ ∀ {m : Mem}, Frame s.wr m s.mem → Frame s.wr m s'.mem := by
  simp only [State.store] at h
  split at h <;> cases h
  rename_i hi; obtain ⟨r, hr, hc⟩ := hi
  exact ⟨rfl, rfl, rfl, fun f => f.write hr _ hc⟩

theorem holds_withRegions (c : CondCode) : c.holds (s.withRegions rd wr) = c.holds s := by
  cases c <;> rfl

theorem exec_widen (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) (hw : Covers s.wr wr) {i : Instr}
    (h : exec i s = some s') : exec i (s.withRegions rd wr) = some (s'.withRegions rd wr) := by
  cases i with
  | ldr sz t n off =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, v, hv, rfl⟩ := h
    exact ⟨a, ha, v, load_widen hc hv, rfl⟩
  | ldrb t n off | ldrh t n off | ldrsh t n off =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, v, hv, rfl⟩ := h
    exact ⟨a, ha, v, load_widen hc hv, rfl⟩
  | str sz t n off | strz n off =>
    simp only [exec, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, hs⟩ := h
    exact ⟨a, ha, store_widen hw hs⟩
  | ld1Post t n | ldurh t n imm9 | ldurq t n imm9 | ldur ms t n imm9 | ldrR ms t n m sc | ldrshR t n m | ldrdR t n m sc | ld1 t n | ld1PostR t n m | ld1rPost t n =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨v, load_widen hc hv, rfl⟩
  | strb t n off | strh t n off =>
    simp only [exec, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, hs⟩ := h
    exact ⟨a, ha, store_widen hw hs⟩
  | stur ms t n imm9 | strR ms t n m sc | sturq t n imm9 | strdR t n m sc | strdZr t n | st1 t n => exact store_widen hw h
  | strPost ms t n off =>
    obtain ⟨hh, h⟩ := Option.ite_none_right_eq_some.mp h
    obtain ⟨s₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (ite_eq_left hh).trans (Option.map_eq_some_iff.mpr ⟨_, store_widen hw h₁, rfl⟩)
  | st1Post t n | st1PostR t n m =>
    obtain ⟨s₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨_, store_widen hw h₁, rfl⟩
  | ld1x4 t n | ld1x4Post t n =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v₀, h₀, v₁, h₁, v₂, h₂, v₃, h₃, rfl⟩ := h
    simp only [exec, State.withRegions_gpr, load_widen hc h₀, load_widen hc h₁, load_widen hc h₂, load_widen hc h₃,
      Option.bind_some, Option.map_some]
    rfl
  | st1x4 t n =>
    simp only [exec, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨s₁, h₁, s₂, h₂, s₃, h₃, h₄⟩ := h
    have e₁ := store_regions h₁; have e₂ := store_regions h₂; have e₃ := store_regions h₃
    have w₁ := e₁.2.1; have w₂ := e₂.2.1.trans w₁; have w₃ := e₃.2.1.trans w₂
    exact ⟨_, store_widen hw h₁, _, store_widen (w₁ ▸ hw) h₂, _, store_widen (w₂ ▸ hw) h₃, store_widen (w₃ ▸ hw) h₄⟩
  | st1x4Post t n =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨s₁, h₁, s₂, h₂, s₃, h₃, s₄, h₄, rfl⟩ := h
    have e₁ := store_regions h₁; have e₂ := store_regions h₂; have e₃ := store_regions h₃
    have w₁ := e₁.2.1; have w₂ := e₂.2.1.trans w₁; have w₃ := e₃.2.1.trans w₂
    exact ⟨_, store_widen hw h₁, _, store_widen (w₁ ▸ hw) h₂, _, store_widen (w₂ ▸ hw) h₃, _, store_widen (w₃ ▸ hw) h₄, rfl⟩
  | ldrPost ms t n off | ldrdPost t n off =>
    obtain ⟨hh, h⟩ := Option.ite_none_right_eq_some.mp h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [exec, hh, ne_eq, not_false_eq_true, and_self, ite_true, State.withRegions_gpr,
      load_widen hc hv, Option.map_some]
    rfl
  | strSp t off | strbSp t off | strSp32 t off =>
    simp only [exec] at h ⊢
    split at h <;> [rename_i ho; cases h]
    simp only [ho, and_self, ite_true]
    exact store_widen hw h
  | ldrq t n off | ldrd t n off =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, v, hv, rfl⟩ := h
    exact ⟨a, ha, v, load_widen hc hv, rfl⟩
  | ldrqTbl t n off name ws =>
    simp only [exec] at h ⊢
    split at h <;> [rename_i hk; cases h]
    cases h
    have e₁ : (s.withRegions rd wr).gpr = s.gpr := rfl
    have e₂ : (s.withRegions rd wr).syms = s.syms := rfl
    simp only [e₁, e₂, ite_eq_left hk]
    rfl
  | strq t n off =>
    simp only [exec, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, hs⟩ := h
    exact ⟨a, ha, store_widen hw hs⟩
  | ldp t1 t2 n off | ldpSp t1 t2 off | ldpPost t1 t2 n off =>
    obtain ⟨hh, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := h
    simp only [exec, hh, ne_eq, not_false_eq_true, and_self, ite_true, State.withRegions_gpr, State.withRegions_sp,
      load_widen hc hv₁, load_widen hc hv₂, Option.bind_some, Option.map_some]
    rfl
  | stp t1 t2 n off | stpz n off =>
    obtain ⟨hh, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    have e : s₁.wr = s.wr := by
      simp only [State.store] at h₁; split at h₁ <;> cases h₁; rfl
    simp only [exec, hh, and_self, ite_true, Option.bind_eq_some_iff]
    exact ⟨s₁.withRegions rd wr, store_widen hw h₁, store_widen (e ▸ hw) h₂⟩
  | ldpq t1 t2 n off | ldpqPost t1 t2 n off =>
    obtain ⟨hh, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := h
    simp only [exec, hh, ne_eq, not_false_eq_true, and_self, ite_true, State.withRegions_gpr,
      load_widen hc hv₁, load_widen hc hv₂, Option.bind_some, Option.map_some]
    rfl
  | stpq t1 t2 n off =>
    obtain ⟨hh, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    have e : s₁.wr = s.wr := by
      simp only [State.store] at h₁; split at h₁ <;> cases h₁; rfl
    simp only [exec, hh, and_self, ite_true, Option.bind_eq_some_iff]
    exact ⟨s₁.withRegions rd wr, store_widen hw h₁, store_widen (e ▸ hw) h₂⟩
  | stpqPost t1 t2 n off =>
    obtain ⟨hh, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨s₁, h₁, s₂, h₂, rfl⟩ := h
    have e : s₁.wr = s.wr := by
      simp only [State.store] at h₁; split at h₁ <;> cases h₁; rfl
    simp only [exec, hh, and_self, ite_true, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    exact ⟨s₁.withRegions rd wr, store_widen hw h₁, s₂.withRegions rd wr, store_widen (e ▸ hw) h₂, rfl⟩
  | vop op =>
    simp only [exec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨⟨d, x⟩, he, rfl⟩ := h
    exact ⟨(d, x), he, rfl⟩
  | ccmp sz n imm nzcv cond =>
    simp only [exec] at h ⊢
    split at h <;> [rename_i hh; cases h]
    simp only [hh, and_self, ite_true, Option.some.injEq, holds_withRegions] at h ⊢; subst h
    split <;> rfl
  | ccmpR sz n m nzcv cond =>
    simp only [exec] at h ⊢
    split at h <;> [rename_i hh; cases h]
    simp only [hh, ite_true, Option.some.injEq, holds_withRegions] at h ⊢; subst h
    split <;> rfl
  | ldrSp t off | ldrbSp t off | ldrSp32 t off =>
    simp only [exec] at h ⊢
    split at h <;> [rename_i ho; cases h]
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [ho, and_self, ite_true, State.withRegions_sp, load_widen hc hv, Option.map_some]
    rfl
  | push _ | pop _ | pushPair _ _ _ | popPair _ _ _ | strLrPre _ | ldrLrPost _ | sturFp | ldurFp | alloc _ | free _ | allocDyn _ _ _ | freeDyn _
  | blr _ => simp only [exec, reduceCtorEq] at h
  | logicRor _ _ _ _ _ _ | bicRor _ _ _ _ _ | extr _ _ _ _ _ | addSp _ _ | subSp _ _ | addImm _ _ _ _ | andImm _ _ _ _ _ | tstImm _ _ _ _ | cmpImm _ _ | cmnImm _ _ | subsImm _ _ _
  | movBitmask _ _ _ _
  | addImm12 _ _ _ _ | subImm12 _ _ _ _ | subsImm32 _ _ _ | subsImm12 _ _ _ _ | addShift _ _ _ _ _ _ | subShift _ _ _ _ _ _ | addsShift _ _ _ _ _ _
  | logicShift _ _ _ _ _ _ _ | andImm32 _ _ _ _ | orrImm32 _ _ _ _ | eorImm32 _ _ _ _ | andsImm _ _ _ _ _ | orrImm _ _ _ _ _ | eorImm _ _ _ _ _ | asr _ _ _ _ | ubfx _ _ _ _ | bfxil _ _ _ _
  | cmpImm32 _ _ | cmpImm12 _ _ _ | cmpShift _ _ _ _ _
  | subImm _ _ _ _ | ror _ _ _ _ | lsr _ _ _ _ | lsl _ _ _ _ | movz _ _ _ _ | movn _ _ _ _ | movk _ _ _ _
  | umov _ _ _ _ | umovH _ _ _ | umovB _ _ _ | subsShift _ _ _ _ _ _ | ldrTbl _ _ _ _ _ _ =>
    obtain ⟨hh, h⟩ := Option.ite_none_right_eq_some.mp h; obtain rfl := Option.some.inj h
    exact ite_eq_left hh
  | _ => obtain rfl := Option.some.inj h; rfl

theorem addrs_withRegions (i : Instr) (s : State) (rd wr : List Region) :
    addrs i (s.withRegions rd wr) = addrs i s := by
  cases i <;> rfl

theorem exec_regions {i : Instr} (h : exec i s = some s') :
    s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ Frame s.wr s.mem s'.mem := by
  cases i with
  | str sz t n off | strz n off =>
    simp only [exec, Option.bind_eq_some_iff, State.store] at h
    obtain ⟨a, -, h⟩ := h
    split at h <;> cases h
    rename_i hi; obtain ⟨r, hr, hc⟩ := hi
    exact ⟨rfl, rfl, rfl, (Frame.refl _ _).write hr _ hc⟩
  | strb t n off | strh t n off =>
    simp only [exec, Option.bind_eq_some_iff, State.store] at h
    obtain ⟨a, -, h⟩ := h
    split at h <;> cases h
    rename_i hi; obtain ⟨r, hr, hc⟩ := hi
    exact ⟨rfl, rfl, rfl, (Frame.refl _ _).write hr _ hc⟩
  | stur ms t n imm9 | strR ms t n m sc | sturq t n imm9 | strdR t n m sc | strdZr t n | st1 t n =>
    simp only [exec, State.store] at h
    split at h <;> cases h
    rename_i hi; obtain ⟨r, hr, hc⟩ := hi
    exact ⟨rfl, rfl, rfl, (Frame.refl _ _).write hr _ hc⟩
  | ldrPost ms t n off =>
    obtain ⟨-, _, rfl⟩ := exec_ldrPost_eq h
    exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | ldpqPost t1 t2 n off =>
    obtain ⟨_, _, rfl⟩ := exec_ldpqPost_eq h
    exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | stpqPost t1 t2 n off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, State.store] at h
    obtain ⟨_, h₁, _, h₂, rfl⟩ := h
    split at h₁ <;> cases h₁
    rename_i hi₁; obtain ⟨r₁, hr₁, hc₁⟩ := hi₁
    split at h₂ <;> cases h₂
    rename_i hi₂; obtain ⟨r₂, hr₂, hc₂⟩ := hi₂
    exact ⟨rfl, rfl, rfl, ((Frame.refl _ _).write hr₁ _ hc₁).write hr₂ _ hc₂⟩
  | strPost ms t n off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    obtain ⟨_, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r₁, w₁, p₁, f₁⟩ := store_regions h₁
    exact ⟨r₁, w₁, p₁, f₁ (Frame.refl _ _)⟩
  | st1Post t n | st1PostR t n m =>
    obtain ⟨_, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r₁, w₁, p₁, f₁⟩ := store_regions h₁
    exact ⟨r₁, w₁, p₁, f₁ (Frame.refl _ _)⟩
  | st1x4 t n | st1x4Post t n =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, h₁, _, h₂, _, h₃, h⟩ := h
    obtain ⟨r₁, w₁, p₁, f₁⟩ := store_regions h₁
    obtain ⟨r₂, w₂, p₂, f₂⟩ := store_regions h₂
    obtain ⟨r₃, w₃, p₃, f₃⟩ := store_regions h₃
    have f := f₁ (Frame.refl _ _)
    rw [← w₁] at f; replace f := f₂ f
    rw [← w₂] at f; replace f := f₃ f
    rw [← w₃] at f
    first
    | obtain ⟨r₄, w₄, p₄, f₄⟩ := store_regions h
      exact ⟨r₄.trans (r₃.trans (r₂.trans r₁)), w₄.trans (w₃.trans (w₂.trans w₁)), p₄.trans (p₃.trans (p₂.trans p₁)),
        w₁ ▸ w₂ ▸ w₃ ▸ f₄ f⟩
    | obtain ⟨_, h₄, rfl⟩ := h
      obtain ⟨r₄, w₄, p₄, f₄⟩ := store_regions h₄
      exact ⟨r₄.trans (r₃.trans (r₂.trans r₁)), w₄.trans (w₃.trans (w₂.trans w₁)), p₄.trans (p₃.trans (p₂.trans p₁)),
        w₁ ▸ w₂ ▸ w₃ ▸ f₄ f⟩
  | ldrdPost t n off => obtain ⟨_, rfl⟩ := exec_ldrdPost_eq h; exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | ld1x4 t n => obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4_eq h; exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | ld1x4Post t n => obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4Post_eq h; exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | strSp t off | strbSp t off | strSp32 t off =>
    simp only [exec] at h
    split at h <;> [skip; cases h]
    simp only [State.store] at h
    split at h <;> cases h
    rename_i hi; obtain ⟨r, hr, hc⟩ := hi
    exact ⟨rfl, rfl, rfl, (Frame.refl _ _).write hr _ hc⟩
  | ldr sz t n off =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | ld1Post t n | ldurh t n imm9 | ldurq t n imm9 | ldur ms t n imm9 | ldrR ms t n m sc | ldrshR t n m | ldrdR t n m sc | ld1 t n | ld1PostR t n m | ld1rPost t n =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | ldrb t n off | ldrh t n off | ldrsh t n off =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | strq t n off =>
    simp only [exec, Option.bind_eq_some_iff, State.store] at h
    obtain ⟨a, -, h⟩ := h
    split at h <;> cases h
    rename_i hi; obtain ⟨r, hr, hc⟩ := hi
    exact ⟨rfl, rfl, rfl, (Frame.refl _ _).write hr _ hc⟩
  | ldrq t n off | ldrd t n off =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | ldrqTbl t n off name ws =>
    simp only [exec] at h; split at h <;> cases h; exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | ldpq t1 t2 n off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, -, _, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | stpq t1 t2 n off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, State.store] at h
    obtain ⟨_, h₁, h₂⟩ := h
    split at h₁ <;> cases h₁
    rename_i hi₁; obtain ⟨r₁, hr₁, hc₁⟩ := hi₁
    split at h₂ <;> cases h₂
    rename_i hi₂; obtain ⟨r₂, hr₂, hc₂⟩ := hi₂
    exact ⟨rfl, rfl, rfl, ((Frame.refl _ _).write hr₁ _ hc₁).write hr₂ _ hc₂⟩
  | ldp t1 t2 n off | ldpSp t1 t2 off | ldpPost t1 t2 n off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, -, _, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | stp t1 t2 n off | stpz n off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, State.store] at h
    obtain ⟨_, h₁, h₂⟩ := h
    split at h₁ <;> cases h₁
    rename_i hi₁; obtain ⟨r₁, hr₁, hc₁⟩ := hi₁
    split at h₂ <;> cases h₂
    rename_i hi₂; obtain ⟨r₂, hr₂, hc₂⟩ := hi₂
    exact ⟨rfl, rfl, rfl, ((Frame.refl _ _).write hr₁ _ hc₁).write hr₂ _ hc₂⟩
  | vop op =>
    simp only [exec, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | ldrSp t off | ldrbSp t off | ldrSp32 t off =>
    simp only [exec] at h
    split at h <;> [skip; cases h]
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | ccmp sz n imm nzcv cond | ccmpR sz n m nzcv cond =>
    simp only [exec] at h
    split at h <;> [skip; cases h]
    simp only [Option.some.injEq] at h; subst h
    split <;> exact ⟨rfl, rfl, rfl, Frame.refl _ _⟩
  | push _ | pop _ | pushPair _ _ _ | popPair _ _ _ | strLrPre _ | ldrLrPost _ | sturFp | ldurFp | alloc _ | free _ | allocDyn _ _ _ | freeDyn _
  | blr _ => simp only [exec, reduceCtorEq] at h
  | logicRor _ _ _ _ _ _ | bicRor _ _ _ _ _ | extr _ _ _ _ _ | addSp _ _ | subSp _ _ | addImm _ _ _ _ | andImm _ _ _ _ _ | tstImm _ _ _ _ | cmpImm _ _ | cmnImm _ _ | subsImm _ _ _
  | movBitmask _ _ _ _
  | addImm12 _ _ _ _ | subImm12 _ _ _ _ | subsImm32 _ _ _ | subsImm12 _ _ _ _ | addShift _ _ _ _ _ _ | subShift _ _ _ _ _ _ | addsShift _ _ _ _ _ _
  | logicShift _ _ _ _ _ _ _ | andImm32 _ _ _ _ | orrImm32 _ _ _ _ | eorImm32 _ _ _ _ | andsImm _ _ _ _ _ | orrImm _ _ _ _ _ | eorImm _ _ _ _ _ | asr _ _ _ _ | ubfx _ _ _ _ | bfxil _ _ _ _
  | cmpImm32 _ _ | cmpImm12 _ _ _ | cmpShift _ _ _ _ _
  | subImm _ _ _ _ | ror _ _ _ _ | lsr _ _ _ _ | lsl _ _ _ _ | movz _ _ _ _ | movn _ _ _ _ | movk _ _ _ _
  | umov _ _ _ _ | umovH _ _ _ | umovB _ _ _ | subsShift _ _ _ _ _ _ | ldrTbl _ _ _ _ _ _ =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h; obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl, rfl, Frame.refl s.wr s.mem⟩
  | _ => obtain rfl := Option.some.inj h; exact ⟨rfl, rfl, rfl, Frame.refl s.wr s.mem⟩

theorem exec_gpr {i : Instr} {r : Reg} (hi : clobbers i r = false) (h : exec i s = some s') :
    s'.gpr r = s.gpr r := by
  have hcl := hi
  replace hi := dstOf_ne_of_clobbers hi
  have hw : ∀ (t : State) sz (d : Reg) (v : BitVec sz.bits), d ≠ r → (t.write sz d v).gpr r = t.gpr r :=
    fun t sz d v hd => by simp [State.write, Ne.symm hd]
  cases i with
  | str sz t n off | strz n off =>
    simp only [exec, Option.bind_eq_some_iff, State.store] at h
    obtain ⟨a, -, h⟩ := h
    split at h <;> cases h; rfl
  | strb t n off | strh t n off =>
    simp only [exec, Option.bind_eq_some_iff, State.store] at h
    obtain ⟨a, -, h⟩ := h
    split at h <;> cases h; rfl
  | stur ms t n imm9 | strR ms t n m sc | sturq t n imm9 | strdR t n m sc | strdZr t n | st1 t n =>
    simp only [exec, State.store] at h
    split at h <;> cases h; rfl
  | ldrPost ms t n off =>
    obtain ⟨-, _, rfl⟩ := exec_ldrPost_eq h
    simp only [clobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hcl
    exact (hw _ _ _ _ fun e => hcl.2 e.symm).trans (hw _ _ _ _ fun e => hcl.1 e.symm)
  | ldpqPost t1 t2 n off =>
    obtain ⟨_, _, rfl⟩ := exec_ldpqPost_eq h
    exact hw _ _ _ _ fun e => hi (by simp [dstOf, e])
  | stpqPost t1 t2 n off =>
    obtain ⟨_, rfl⟩ := exec_stpqPost_eq h
    exact hw _ _ _ _ fun e => hi (by simp [dstOf, e])
  | strPost ms t n off => obtain ⟨_, rfl⟩ := exec_strPost_eq h; exact hw _ _ _ _ fun e => hi (by simp [dstOf, e])
  | ldrdPost t n off => obtain ⟨_, rfl⟩ := exec_ldrdPost_eq h; exact hw _ _ _ _ fun e => hi (by simp [dstOf, e])
  | ld1x4Post t n => obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4Post_eq h; exact hw _ _ _ _ fun e => hi (by simp [dstOf, e])
  | st1Post t n => obtain ⟨_, rfl⟩ := exec_st1Post_eq h; exact hw _ _ _ _ fun e => hi (by simp [dstOf, e])
  | st1PostR t n m => obtain ⟨_, rfl⟩ := exec_st1PostR_eq h; exact hw _ _ _ _ fun e => hi (by simp [dstOf, e])
  | st1x4Post t n => obtain ⟨_, rfl⟩ := exec_st1x4Post_eq h; exact hw _ _ _ _ fun e => hi (by simp [dstOf, e])
  | ld1x4 t n => obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4_eq h; rfl
  | st1x4 t n => obtain ⟨_, rfl⟩ := exec_st1x4_eq h; rfl
  | strSp t off | strbSp t off | strSp32 t off =>
    simp only [exec] at h
    split at h <;> [skip; cases h]
    simp only [State.store] at h
    split at h <;> cases h; rfl
  | ldr sz t n off =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h
    exact hw _ _ _ _ fun e => hi (by simp [dstOf, e])
  | ld1Post t n | ldurh t n imm9 | ldur ms t n imm9 | ldrR ms t n m sc | ldrshR t n m | ld1PostR t n m | ld1rPost t n =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hw _ _ _ _ fun e => hi (by simp [dstOf, e])
  | ldurq t n imm9 | ldrdR t n m sc | ld1 t n => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | ldrb t n off | ldrh t n off | ldrsh t n off =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h
    exact hw _ _ _ _ fun e => hi (by simp [dstOf, e])
  | strq t n off =>
    simp only [exec, Option.bind_eq_some_iff, State.store] at h
    obtain ⟨a, -, h⟩ := h
    split at h <;> cases h; rfl
  | ldrq t n off | ldrd t n off =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h
    rfl
  | ldrqTbl t n off name ws => simp only [exec] at h; split at h <;> cases h; rfl
  | ldpPost t1 t2 n off =>
    obtain ⟨_, _, rfl⟩ := exec_ldpPost_eq h
    simp only [clobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hcl
    exact (hw _ _ _ _ fun e => hcl.2 e.symm).trans
      ((hw _ _ _ _ fun e => hcl.1.2 e.symm).trans (hw _ _ _ _ fun e => hcl.1.1 e.symm))
  | ldp t1 t2 n off | ldpSp t1 t2 off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, -, _, -, rfl⟩ := h
    simp only [clobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hcl
    exact (hw _ _ _ _ fun e => hcl.2 e.symm).trans (hw _ _ _ _ fun e => hcl.1 e.symm)
  | ldpq t1 t2 n off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, -, _, -, rfl⟩ := h
    rfl
  | stp t1 t2 n off | stpq t1 t2 n off | stpz n off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, State.store] at h
    obtain ⟨_, h₁, h₂⟩ := h
    split at h₁ <;> cases h₁
    split at h₂ <;> cases h₂
    rfl
  | vop op =>
    simp only [exec, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, -, rfl⟩ := h
    rfl
  | ldrSp t off | ldrbSp t off | ldrSp32 t off =>
    simp only [exec] at h
    split at h <;> [skip; cases h]
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hw _ _ _ _ fun e => hi (by simp [dstOf, e])
  | tst sz n m | cmp n m | cmp32 n m =>
    simp only [exec, Option.some.injEq] at h; subst h; rfl
  | tstImm n bitN immr imms | cmpImm n imm | cmnImm n imm | cmpImm32 n imm | cmpImm12 sz n imm | cmpShift st sz n m sh =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h; obtain rfl := Option.some.inj h; rfl
  | ccmp sz n imm nzcv cond | ccmpR sz n m nzcv cond =>
    simp only [exec] at h
    split at h <;> [skip; cases h]
    simp only [Option.some.injEq] at h; subst h
    split <;> rfl
  | push _ | pop _ | pushPair _ _ _ | popPair _ _ _ | strLrPre _ | ldrLrPost _ | sturFp | ldurFp | alloc _ | free _ | allocDyn _ _ _ | freeDyn _
  | blr _ => simp only [exec, reduceCtorEq] at h
  | logicRor _ _ _ _ _ _ | bicRor _ _ _ _ _ | extr _ _ _ _ _ | addSp _ _ | subSp _ _ | addImm _ _ _ _ | andImm _ _ _ _ _ | subsImm _ _ _
  | movBitmask _ _ _ _
  | addImm12 _ _ _ _ | subImm12 _ _ _ _ | subsImm32 _ _ _ | subsImm12 _ _ _ _ | addShift _ _ _ _ _ _ | subShift _ _ _ _ _ _ | addsShift _ _ _ _ _ _
  | logicShift _ _ _ _ _ _ _ | andImm32 _ _ _ _ | orrImm32 _ _ _ _ | eorImm32 _ _ _ _ | andsImm _ _ _ _ _ | orrImm _ _ _ _ _ | eorImm _ _ _ _ _ | asr _ _ _ _ | ubfx _ _ _ _ | bfxil _ _ _ _
  | subImm _ _ _ _ | ror _ _ _ _ | lsr _ _ _ _ | lsl _ _ _ _ | movz _ _ _ _ | movn _ _ _ _ | movk _ _ _ _
  | umov _ _ _ _ | umovH _ _ _ | umovB _ _ _ | subsShift _ _ _ _ _ _ | ldrTbl _ _ _ _ _ _ =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h; obtain rfl := Option.some.inj h
    exact hw _ _ _ _ fun e => hi (by simp [dstOf, e])
  | align _ => obtain rfl := Option.some.inj h; rfl
  | msrDitImm _ | fmovDX _ _ | fmovSW _ _ => obtain rfl := Option.some.inj h; rfl
  | barrier _ => obtain rfl := Option.some.inj h; rfl
  | _ => obtain rfl := Option.some.inj h; exact hw _ _ _ _ fun e => hi (by simp [dstOf, e])

theorem eval_withRegions (c : Cond) (s : State) (rd wr : List Region) :
    eval c (s.withRegions rd wr) = eval c s := by
  cases c <;> rfl

end

/-- Calls change only `linkRegs`. -/
theorem call_eq {s s' : State} (h : isa.call s = some s') :
    s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ s'.mem = s.mem ∧
      ∀ r, r ∉ linkRegs → s'.gpr r = s.gpr r := by
  simp only [isa, call, Option.some.injEq] at h; subst h
  refine ⟨rfl, rfl, rfl, rfl, fun r hr => ?_⟩
  simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr.1, hr.2.1, hr.2.2, ite_false]

theorem ret_eq {s₁ s₂ s' : State} (h : isa.ret s₁ s₂ = some s') : s' = s₂ := by
  simp only [isa, ret] at h; split at h <;> cases h; rfl

/-- A frame's push adds its region at the head of `wr`, changes only the
register it writes (`allocDyn` its scratch register), and moves `sp`. -/
theorem push_eq {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) :
    ∃ f, s₁.rd = s.rd ∧ s₁.wr = f :: s.wr ∧ (∀ r, clobbers i r = false → s₁.gpr r = s.gpr r) ∧
      ∃ k, s₁.sp = s.sp - BitVec.ofNat 64 k := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  all_goals split at h <;> cases h
  case allocDyn r tmp max _ =>
    refine ⟨_, rfl, rfl, fun q hq => ?_, _, rfl⟩
    have hq' := dstOf_ne_of_clobbers hq
    simp only [dstOf, ne_eq, Option.some.injEq] at hq'
    simp [State.flagsAdd, State.write, Ne.symm hq']
  case push => exact ⟨_, rfl, rfl, fun _ _ => rfl, 16, rfl⟩
  case sturFp => exact ⟨_, rfl, rfl, fun _ _ => rfl, 0, (BitVec.sub_zero _).symm⟩
  all_goals exact ⟨_, rfl, rfl, fun _ _ => rfl, _, rfl⟩

/-- A frame's pop removes the region at the head of `wr`, and changes only
its register. -/
theorem pop_eq {j : Instr} {s₁ s₂ s' : State} (h : isa.pop j s₁ s₂ = some s') :
    s₂.wr = s₁.wr ∧ s'.rd = s₂.rd ∧ s'.wr = s₂.wr.tail ∧
      (∀ r, clobbers j r = false → s'.gpr r = s₂.gpr r) ∧ s₂.sp = s₁.sp ∧
      ∃ k, s'.sp = s₂.sp + BitVec.ofNat 64 k := by
  cases j <;> simp only [isa, pop, reduceCtorEq] at h
  case freeDyn tmp =>
    split at h
    · rename_i b v hd
      split at h <;> cases h
      rename_i hc
      refine ⟨hc.2.2.1, rfl, rfl, fun r' hr => ?_, hc.2.1, _, rfl⟩
      simp only [clobbers, dstOf, beq_eq_false_iff_ne, ne_eq, Option.some.injEq] at hr
      simp [State.write, Ne.symm hr]
    · cases h
  all_goals split at h <;> cases h
  case pop r hc =>
    refine ⟨hc.2.1, rfl, rfl, fun r' hr => ?_, hc.1, 16, rfl⟩
    simp only [clobbers, dstOf, beq_eq_false_iff_ne, ne_eq, Option.some.injEq] at hr
    simp [State.write, Ne.symm hr]
  case free bytes hc =>
    exact ⟨hc.2.2.2.2.1, rfl, rfl, fun _ _ => rfl, hc.2.2.2.1, _, rfl⟩
  case ldrLrPost bytes hc =>
    refine ⟨hc.2.2.2.2.1, rfl, rfl, fun r' hr => ?_, hc.2.2.2.1, _, rfl⟩
    simp only [clobbers, dstOf, beq_eq_false_iff_ne, ne_eq, Option.some.injEq] at hr
    simp [State.write, Ne.symm hr]
  case ldurFp hc =>
    refine ⟨hc.2.1, rfl, rfl, fun r' hr => ?_, hc.1, 0, (BitVec.add_zero _).symm⟩
    simp only [clobbers, dstOf, beq_eq_false_iff_ne, ne_eq, Option.some.injEq] at hr
    simp [State.write, Ne.symm hr]
  case popPair t1 t2 bytes hc =>
    refine ⟨hc.2.2.2.2.2.1, rfl, rfl, fun r' hr => ?_, hc.2.2.2.2.1, _, rfl⟩
    simp only [clobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hr
    simp [State.write, hr.1, hr.2]


theorem push_widen {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) :
    ∃ f, s₁.rd = s.rd ∧ s₁.wr = f :: s.wr ∧ ∀ rd wr,
      isa.push i (s.withRegions rd wr) = some (s₁.withRegions rd (f :: wr)) := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  all_goals
    split at h <;> cases h
    rename_i hc
    exact ⟨_, rfl, rfl, fun rd wr => by
      simp only [isa, push, State.withRegions_sp, State.withRegions_gpr, hc, ne_eq, not_false_eq_true,
        and_self, ite_true]
      rfl⟩

theorem pop_widen {j : Instr} {s₁ s₂ s' : State} (h : isa.pop j s₁ s₂ = some s') (rd : List Region)
    {wr : List Region} (hw : wr.head? = s₁.wr.head?) :
    isa.pop j (s₁.withRegions rd wr) (s₂.withRegions rd wr) = some (s'.withRegions rd wr.tail) := by
  cases j <;> simp only [isa, pop, reduceCtorEq] at h
  case freeDyn tmp =>
    split at h
    · rename_i b v hd
      split at h <;> cases h
      rename_i hc
      simp only [isa, pop, State.withRegions_sp, State.withRegions_wr, State.withRegions_mem, hw, hd]
      split <;> [rfl; (rename_i hn; exact absurd ⟨hc.1, hc.2.1, trivial, hc.2.2.2⟩ hn)]
    · cases h
  all_goals split at h <;> cases h
  case pop r hc =>
    simp only [isa, pop, State.withRegions_sp, State.withRegions_wr, hw, hc.1, hc.2.2, and_self,
      ite_true]
    rfl
  case free bytes hc =>
    simp only [isa, pop, State.withRegions_sp, State.withRegions_wr, hw,
      hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2, and_self, ite_true]
    rfl
  case ldrLrPost bytes hc =>
    simp only [isa, pop, State.withRegions_sp, State.withRegions_wr, hw,
      hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2, and_self, ite_true]
    rfl
  case ldurFp hc =>
    simp only [isa, pop, State.withRegions_sp, State.withRegions_wr, hw, hc.1, hc.2.2, and_self, ite_true]
    rfl
  case popPair t1 t2 bytes hc =>
    simp only [isa, pop, State.withRegions_sp, State.withRegions_wr, State.withRegions_mem, hw,
      hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2, ne_eq, not_false_eq_true,
      and_self, ite_true]
    rfl

/-- The permissions of AArch64 states, for the inlining theory
(`Proof/Framework/Inline.lean`). -/
def regionModel : RegionModel isa where
  rd := State.rd
  wr := State.wr
  mem := State.mem
  withRegions := State.withRegions
  rd_with _ _ _ := rfl
  wr_with _ _ _ := rfl
  mem_with _ _ _ := rfl
  with_self _ := rfl
  with_with _ _ _ _ _ := rfl
  exec_regions h := ⟨(exec_regions h).1, (exec_regions h).2.1, (exec_regions h).2.2.2⟩
  exec_widen hc hw h := exec_widen hc hw h
  addrs_with := addrs_withRegions
  eval_with := eval_withRegions
  callAddrs_with _ _ _ := rfl
  retAddrs_with _ _ _ := rfl
  call_widen h := by
    simp only [isa, call, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  ret_widen h := by
    simp only [isa, ret] at h; split at h <;> cases h; rename_i hc
    exact ⟨rfl, rfl, fun _ _ => (ite_eq_left hc).trans rfl⟩
  push_widen := push_widen
  pop_widen h := ⟨(pop_eq h).1, (pop_eq h).2.1, (pop_eq h).2.2.1, fun _ _ hw => pop_widen h _ hw⟩
  icall_widen {i} _ _ _ _ _ h := by cases i <;> exact h
/-- Calls change no memory, and returns nothing. -/
theorem callsKeepMem : regionModel.CallsKeepMem := fun _ _ _ _ hc hr =>
  ⟨(call_eq hc).2.2.2.1, by rw [ret_eq hr]⟩

theorem execBlock_regions {is : List Instr} {s s' : State} {t : List Leak}
    (h : execBlock isa is s = some (s', t)) :
    s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ Frame s.wr s.mem s'.mem :=
  let ⟨r, w, f⟩ := regionModel.execBlock_regions h
  ⟨r, w, execBlock_sp h, f⟩

/-- Code never changes its permissions or the stack pointer. -/
theorem Exec.rdwr {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp :=
  ⟨(regionModel.rdwr h).1, (regionModel.rdwr h).2, Exec.sp h⟩

/-- Code without frames changes memory only within the regions it may write
(a call stores nothing; a frame's push stores below the stack pointer). -/
theorem Exec.regions {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s')
    (hn : c.noFrames = true) : s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ Frame s.wr s.mem s'.mem :=
  let ⟨r, w, f⟩ := regionModel.regions h hn (.inr callsKeepMem)
  ⟨r, w, Exec.sp h, f⟩

/-- Running from a state that permits more memory. -/
theorem Exec.widen {c : Prog isa} {s s' : State} {t : List Leak} {rd wr : List Region}
    (h : Exec isa c s t s') (hc : Covers (s.rd ++ s.wr) (rd ++ wr)) (hw : Covers s.wr wr) :
    Exec isa c (s.withRegions rd wr) t (s'.withRegions rd wr) :=
  regionModel.widen h hc hw

/-- A register that no instruction writes keeps its value, unless it is
one of `linkRegs` and the code calls a function. -/
theorem Exec.gpr {c : Prog isa} {r : Reg} (hc : ∀ i ∈ instrs c, clobbers i r = false)
    {s s' : State} {t : List Leak} (h : Exec isa c s t s')
    (hn : c.noCalls = true ∨ r ∉ linkRegs :=
      by first | exact .inr (by decide) | exact .inl (by decide +kernel)) :
    s'.gpr r = s.gpr r := by
  refine Exec.keepFrames (fun s : State => s.gpr r) exec_gpr (fun hi hj hp hq hb => ?_) hc
    (hn.imp id fun hl _ _ _ _ hc hr hb => ?_) h
  · obtain ⟨-, -, -, hg, -⟩ := push_eq hp
    rw [(pop_eq hq).2.2.2.1 r hj, hb, hg r hi]
  · rw [ret_eq hr, hb, (call_eq hc).2.2.2.2 r hl]

theorem Reg.isFp_iff {r : Reg} : r.isFp = true ↔ r = .x29 := by cases r <;> decide

theorem clobbers_fp {i : Instr} (h : i.usesFp = false) : clobbers i .x29 = false := by
  have hn {r : Reg} (hr : r.isFp = false) : (Reg.x29 == r) = false := by revert hr; cases r <;> decide
  cases i <;> first
    | rfl
    | (cases h; done)
    | (simp only [Instr.usesFp, Bool.or_eq_false_iff] at h
       simp only [clobbers, hn h.1, hn h.2, Bool.or_self])
    | (simp only [Instr.usesFp, Bool.or_eq_false_iff] at h
       simp only [clobbers, hn h.1.1, hn h.1.2, hn h.2, Bool.or_self])
    | (simp only [Instr.usesFp, dstOf] at h
       simp only [clobbers, dstOf, beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
       rintro rfl; cases h)

/-- An instruction that does not use the frame pointer leaves it as it was. -/
theorem keepsFp {i : Instr} (h : i.usesFp = false) : isa.KeepsFp i where
  exec _ _ := exec_gpr (clobbers_fp h)
  push _ _ hp := let ⟨_, _, _, hg, _⟩ := push_eq hp; hg _ (clobbers_fp h)
  pop _ _ _ hp := (pop_eq hp).2.2.2.1 _ (clobbers_fp h)

theorem savesFp_eq {i : Instr} (h : i.usesFp = false) : isa.savesFp i = false := by
  cases i <;> first
    | rfl
    | (cases h; done)
    | (rename_i t1 t2 _
       simp only [Instr.usesFp, Bool.or_eq_false_iff] at h
       revert h; cases t1 <;> first | exact fun _ => rfl | exact fun h => nomatch h.1)

/-- Code that never uses the frame pointer returns with it as it was. -/
theorem Exec.fp {c : Prog isa} (hc : ∀ i ∈ instrs c, i.usesFp = false) {s s' : State} {t : List Leak}
    (h : Exec isa c s t s') : s'.gpr .x29 = s.gpr .x29 :=
  Exec.gpr (fun i hi => clobbers_fp (hc i hi)) h

/-- Code that never uses the frame pointer meets `FpSafe`. -/
theorem fpSafe_of_instrs {c : Prog isa} {k : Contract isa} (h : ∀ i ∈ instrs c, i.usesFp = false) :
    FpSafe isa c k where
  sets := Code.fpSafe_of_instrs fun i hi => ⟨keepsFp (h i hi), savesFp_eq (h i hi)⟩
  kept _ _ _ _ e := Exec.fp h e

/-- Code that never uses the frame pointer meets `FpSafe`, as the kernel
checks by evaluation. -/
theorem fpSafe_of_allInstrs {c : Prog isa} {k : Contract isa}
    (h : c.allInstrs (fun i => !i.usesFp) = true) : FpSafe isa c k := by
  rw [Code.allInstrs_eq] at h
  exact fpSafe_of_instrs fun i hi => by simpa using List.all_eq_true.mp h i hi

/-- A register that no instruction writes keeps its value, as a
postcondition. -/
theorem WP.gpr {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s Q) {r : Reg}
    (hc : ∀ i ∈ instrs c, clobbers i r = false)
    (hn : c.noCalls = true ∨ r ∉ linkRegs :=
      by first | exact .inr (by decide) | exact .inl (by decide +kernel)) :
    WP isa c s fun s' => Q s' ∧ s'.gpr r = s.gpr r := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, hq, Exec.gpr hc he hn⟩

/-- The registers `rs`, which no instruction of the code (without calls) writes,
are preserved: checked for all of them at once, by evaluation. -/
theorem WP.gprs {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s Q) {rs : List Reg}
    (hc : c.allInstrs (fun i => rs.all fun r => !clobbers i r) = true)
    (hn : c.noCalls = true) :
    WP isa c s fun s' => Q s' ∧ ∀ r ∈ rs, s'.gpr r = s.gpr r := by
  obtain ⟨t, s', he, hq⟩ := h
  rw [Code.allInstrs_eq] at hc
  refine ⟨t, s', he, hq, fun r hr => Exec.gpr (fun i hi => ?_) he (.inl hn)⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp hc i hi) r hr
  simpa using this

/-- Instruction `i` writes none of the registers `rs`: `rs.all fun r => !clobbers i r`
(`keeps_ofList`), with one lookup in a `RegSet` instead of a comparison of
`dstOf i` with every register of `rs`, which the kernel evaluates several
times faster. -/
def keeps (rs : RegSet Reg) (i : Instr) : Bool :=
  match i with
  | .ldp t1 t2 _ _ | .ldpSp t1 t2 _ | .popPair t1 t2 _ | .ldrPost _ t1 t2 _ => !rs.mem t1 && !rs.mem t2
  | .ldpPost t1 t2 n _ => !rs.mem t1 && !rs.mem t2 && !rs.mem n
  | _ =>
    match dstOf i with
    | none => true
    | some d => !rs.mem d

theorem keeps_ofList (rs : List Reg) (i : Instr) :
    keeps (RegSet.ofList rs) i = rs.all fun r => !clobbers i r := by
  unfold keeps clobbers
  split
  · rename_i t1 t2 _ _
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', List.all_eq_true]
    have m : ∀ t, (RegSet.ofList rs).mem t = false ↔ t ∉ rs := fun t => by
      rw [← RegSet.mem_ofList]
      show _ ↔ ¬((RegSet.ofList rs).mem t = true)
      simp
    rw [m, m]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨fun h r hr => ⟨fun e => h.1 (e ▸ hr), fun e => h.2 (e ▸ hr)⟩,
      fun h => ⟨fun hd => (h t1 hd).1 rfl, fun hd => (h t2 hd).2 rfl⟩⟩
  case h_2 t1 t2 _ | h_3 t1 t2 _ =>
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', List.all_eq_true]
    have m : ∀ t, (RegSet.ofList rs).mem t = false ↔ t ∉ rs := fun t => by
      rw [← RegSet.mem_ofList]
      show _ ↔ ¬((RegSet.ofList rs).mem t = true)
      simp
    rw [m, m]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨fun h r hr => ⟨fun e => h.1 (e ▸ hr), fun e => h.2 (e ▸ hr)⟩,
      fun h => ⟨fun hd => (h t1 hd).1 rfl, fun hd => (h t2 hd).2 rfl⟩⟩
  · rename_i _ t1 t2 _
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', List.all_eq_true]
    have m : ∀ t, (RegSet.ofList rs).mem t = false ↔ t ∉ rs := fun t => by
      rw [← RegSet.mem_ofList]
      show _ ↔ ¬((RegSet.ofList rs).mem t = true)
      simp
    rw [m, m]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨fun h r hr => ⟨fun e => h.1 (e ▸ hr), fun e => h.2 (e ▸ hr)⟩,
      fun h => ⟨fun hd => (h t1 hd).1 rfl, fun hd => (h t2 hd).2 rfl⟩⟩
  · rename_i t1 t2 n _
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.not_eq_true',
      List.all_eq_true]
    have m : ∀ t, (RegSet.ofList rs).mem t = false ↔ t ∉ rs := fun t => by
      rw [← RegSet.mem_ofList]
      show _ ↔ ¬((RegSet.ofList rs).mem t = true)
      simp
    rw [m, m, m]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨fun h r hr => ⟨⟨fun e => h.1.1 (e ▸ hr), fun e => h.1.2 (e ▸ hr)⟩, fun e => h.2 (e ▸ hr)⟩,
      fun h => ⟨⟨fun hd => (h t1 hd).1.1 rfl, fun hd => (h t2 hd).1.2 rfl⟩, fun hd => (h n hd).2 rfl⟩⟩
  cases dstOf i with
  | none => simp
  | some d =>
    rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true]
    show ¬d ∈ RegSet.ofList rs ↔ _
    simp only [RegSet.mem_ofList, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq,
      Option.some.injEq]
    exact ⟨fun h r hr e => h (e ▸ hr), fun h hd => h d hd rfl⟩

/-- No instruction of `c` writes any of the registers `rs`, checked by evaluating
`keeps` on every instruction (`decide +kernel`). -/
theorem instrs_keeps {c : Prog isa} {rs : List Reg} (h : c.allInstrs (keeps (RegSet.ofList rs)) = true) :
    ((instrs c).all fun i => rs.all fun r => !clobbers i r) = true := by
  rwa [← Code.allInstrs_eq, ← funext (keeps_ofList rs)]

/-- Inlining verified code: from a state `s` in which the code's precondition
holds once its permissions are narrowed to `rd` and `wr`, the code
terminates in a state satisfying its postcondition and calling-convention
obligations (both on the narrowed states), which has the permissions of `s`,
differs from it in memory only within `wr`, and keeps every register that no
instruction writes. -/
theorem WP.inline {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    {s : State} {rd wr : List Region} (hpre : k.pre (s.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → abiPreserved s s' → Frame wr s.mem s'.mem →
      (∀ r, (∀ i ∈ instrs c, clobbers i r = false) → s'.gpr r = s.gpr r) →
      k.post (s.withRegions rd wr) (s'.withRegions rd wr) → Q s')
    (hn : c.noCalls = true := by decide +kernel) : WP isa c s Q :=
  regionModel.wp_narrow (hv _ hpre) hc hw (Code.noFrames_of_noCalls hn) (.inl hn)
    fun _ _ he hr hw hf hp => hQ _ hr hw hp.1 hf (fun _ h => Exec.gpr h he (.inl hn)) hp.2

/-- Widening writable regions: code verified against `k` is verified against
a contract `k'` whose states permit writing regions that extend (same bases,
at least as long) the ones `k` permits (`wr s`), reading the same ones, if
`k'` asks nothing more. The code runs as it does from the narrowed state,
with the same trace and result. -/
theorem Verified.widen {c : Prog isa} {k k' : Contract isa} (h : Verified target c k)
    (wr : State → List Region)
    (hpre : ∀ s, k'.pre s → k.pre (s.withRegions s.rd (wr s)))
    (hwr : ∀ s, k'.pre s → List.Forall₂ Region.Prefix (wr s) s.wr)
    (hpost : ∀ s s', k'.pre s →
      k.post (s.withRegions s.rd (wr s)) (s'.withRegions s.rd (wr s)) → k'.post s s')
    (hpub : ∀ s₁ s₂, k'.pre s₁ → k'.pre s₂ → k'.pub s₁ s₂ →
      k.pub (s₁.withRegions s₁.rd (wr s₁)) (s₂.withRegions s₂.rd (wr s₂)))
    (hsat : ∃ s, k'.pre s) : Verified target c k' :=
  regionModel.verified_widen (T := target) (fun _ _ _ _ h => h) h wr hpre hwr hpost hpub hsat

/-- The bytes a frame loses when it is released differ only within the frame. -/
theorem lose_frame (m : Mem) (a : Addr) (n : Nat) (u : Nat → BitVec 64) :
    Frame [⟨a, n⟩] m (lose m a n u) := fun x hx => by
  have h : ¬ (x - a).toNat < n := fun h =>
    hx ⟨a, n⟩ (List.mem_singleton_self _) (by simp only [Region.Contains]; omega_using [h])
  simp only [lose, h, ite_false]

/-- A byte of a region apart from a frame is what it was once the frame's
bytes are lost. -/
theorem lost_byte {F R : Region} {m m' : Mem} (f : Frame [F] m m') (hd : R.Disjoint F) {i : Nat}
    (hi : i < R.len) : m' (R.base + BitVec.ofNat 64 i) = m (R.base + BitVec.ofNat 64 i) := by
  refine f _ fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  refine hd _ ?_ hc
  simp only [Region.Contains]
  rw [Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [hi, this]

end VG.AArch64
