module
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes

import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-! Vector register preservation, including through calls and stack frames. -/

@[expose] public section

namespace VG.AArch64

theorem VOp.eval_dst {op : VOp} {s : State} {d : VReg} {v : BitVec 128}
    (h : op.eval s = some (d, v)) : d = op.dst := by
  cases op
  case dup a _ _ =>
    cases a <;> simp only [reduceVOpEval] at h <;> exact (Prod.mk.inj (Option.some.inj h)).1.symm
  case ins a _ _ _ =>
    cases a <;> simp only [reduceVOpEval] at h <;>
    exact (Prod.mk.inj (Option.some.inj (Option.ite_none_right_eq_some.mp h).2)).1.symm
  case sqdmulh =>
    simp only [reduceVOpEval] at h
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    exact h.1.symm
  case moviB | dupS | dupE | insE | shift | ext | tblN | xar | xarS | mulH | mulHE | smullE | smlalE | addv | uaddlv | sm3tt =>
    exact (Prod.mk.inj (Option.some.inj (Option.ite_none_right_eq_some.mp h).2)).1.symm
  all_goals exact (Prod.mk.inj (Option.some.inj h)).1.symm

theorem vclobbers_of_vdstOf {i : Instr} {r : VReg} (h : vdstOf i = some r) : vclobbers i r = true := by
  unfold vclobbers
  split
  iterate 4
    · simp only [vdstOf, Option.some.injEq] at h
      simp [h]
  · simp [h]

theorem vclobbers_of_none {i : Instr} (h : vdstOf i = none) (r : VReg) : vclobbers i r = false := by
  unfold vclobbers
  split
  iterate 4
    · cases h
  · rw [h]; rfl

theorem vclobbers_of_isNone {i : Instr} (h : (vdstOf i).isNone = true) (r : VReg) : vclobbers i r = false :=
  vclobbers_of_none (Option.isNone_iff_eq_none.mp h) r

theorem vdstOf_ne_of_vclobbers {i : Instr} {r : VReg} (h : vclobbers i r = false) : vdstOf i ≠ some r :=
  fun e => by rw [vclobbers_of_vdstOf e] at h; cases h

theorem exec_vec {i : Instr} {r : VReg} {s s' : State}
    (hi : vclobbers i r = false) (h : exec i s = some s') : s'.v r = s.v r := by
  have hcl := hi
  replace hi := vdstOf_ne_of_vclobbers hi
  cases i with
  | str sz t n off | strb t n off | strh t n off | strq t n off | strz n off =>
    simp only [reduceExec, Option.bind_eq_some_iff, State.store] at h
    obtain ⟨a, -, h⟩ := h
    split at h <;> cases h; rfl
  | stur ms t n imm9 | strR ms t n m sc | sturq t n imm9 | strdR t n m sc | strdZr t n | st1 t n =>
    simp only [reduceExec, State.store] at h
    split at h <;> cases h; rfl
  | ldrPost ms t n off => obtain ⟨-, _, rfl⟩ := exec_ldrPost_eq h; rfl
  | strPost ms t n off => obtain ⟨_, rfl⟩ := exec_strPost_eq h; rfl
  | st1Post t n => obtain ⟨_, rfl⟩ := exec_st1Post_eq h; rfl
  | st1PostR t n m => obtain ⟨_, rfl⟩ := exec_st1PostR_eq h; rfl
  | st1x4 t n => obtain ⟨_, rfl⟩ := exec_st1x4_eq h; rfl
  | st1x4Post t n => obtain ⟨_, rfl⟩ := exec_st1x4Post_eq h; rfl
  | strSp t off | strbSp t off | strSp32 t off =>
    simp only [reduceExec] at h
    split at h <;> [skip; cases h]
    simp only [State.store] at h
    split at h <;> cases h; rfl
  | ldurh t n imm9 | ldur ms t n imm9 | ldrR ms t n m sc | ldrshR t n m => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | ldurq t n imm9 | ldrdR t n m sc | ld1 t n =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    have ht : r ≠ t := fun e => hi (by simp [vdstOf, e])
    simp only [State.setV, ht, ite_false]
  | ld1Post t n =>
    obtain ⟨_, rfl⟩ := exec_ld1Post_eq h
    have ht : r ≠ t := fun e => hi (by simp [vdstOf, e])
    simp only [State.write, State.setV, ht, ite_false]
  | ldrdPost t n off =>
    obtain ⟨_, rfl⟩ := exec_ldrdPost_eq h
    have ht : r ≠ t := fun e => hi (by simp [vdstOf, e])
    simp only [State.write, State.setV, ht, ite_false]
  | ld1PostR t n m =>
    obtain ⟨_, rfl⟩ := exec_ld1PostR_eq h
    have ht : r ≠ t := fun e => hi (by simp [vdstOf, e])
    simp only [State.write, State.setV, ht, ite_false]
  | ld1rPost t n =>
    obtain ⟨_, rfl⟩ := exec_ld1rPost_eq h
    have ht : r ≠ t := fun e => hi (by simp [vdstOf, e])
    simp only [State.write, State.setV, ht, ite_false]
  | ld1x4 t n =>
    obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4_eq h
    simp only [vclobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hcl
    simp only [State.setV, hcl.1.1.1, hcl.1.1.2, hcl.1.2, hcl.2, ite_false]
  | ld1x4Post t n =>
    obtain ⟨_, _, _, _, rfl⟩ := exec_ld1x4Post_eq h
    simp only [vclobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hcl
    simp only [State.write, State.setV, hcl.1.1.1, hcl.1.1.2, hcl.1.2, hcl.2, ite_false]
  | ldr sz t n off | ldrb t n off | ldrh t n off | ldrsh t n off =>
    simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h
    rfl
  | ldrq t n off | ldrd t n off =>
    simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h
    have ht : r ≠ t := fun e => hi (by simp [vdstOf, e])
    simp only [State.setV, ht, ite_false]
  | fmovDX d n | fmovSW d n =>
    obtain rfl := Option.some.inj h
    have hd : r ≠ d := fun e => hi (by simp [vdstOf, e])
    simp only [State.setV, hd, ite_false]
  | ldrqTbl t n off name ws =>
    simp only [reduceExec] at h
    split at h <;> [skip; cases h]
    cases h
    have ht : r ≠ t := fun e => hi (by simp [vdstOf, e])
    simp only [State.setV, ht, ite_false]
  | vop op =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨⟨d, v⟩, hd, rfl⟩ := h
    have ht : r ≠ d := fun e => hi (by simp [vdstOf, ← VOp.eval_dst hd, e])
    simp only [State.setV, ht, ite_false]
  | ldrSp t off | ldrbSp t off | ldrSp32 t off =>
    simp only [reduceExec] at h
    split at h <;> [skip; cases h]
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  | ccmp sz n imm nzcv cond | ccmpR sz n m nzcv cond =>
    simp only [reduceExec] at h
    split at h <;> [skip; cases h]
    simp only [Option.some.injEq] at h; subst h
    split <;> rfl
  | push _ | pop _ | pushPair _ _ _ | popPair _ _ _ | strLrPre _ | ldrLrPost _ | sturFp | ldurFp | alloc _ | free _ | blr _ => simp only [reduceExec, reduceCtorEq] at h
  | ldp t1 t2 n off => obtain ⟨_, _, rfl⟩ := exec_ldp_eq h; rfl
  | ldp32 t1 t2 n off => obtain ⟨_, _, rfl⟩ := exec_ldp32_eq h; rfl
  | ldpSp t1 t2 off => obtain ⟨_, _, rfl⟩ := exec_ldpSp_eq h; rfl
  | ldpPost t1 t2 n off => obtain ⟨_, _, rfl⟩ := exec_ldpPost_eq h; rfl
  | stp t1 t2 n off => obtain ⟨_, rfl⟩ := exec_stp_eq h; rfl
  | stp32 t1 t2 n off => obtain ⟨_, rfl⟩ := exec_stp32_eq h; rfl
  | stpz n off => obtain ⟨_, rfl⟩ := exec_stpz_eq h; rfl
  | ldpq t1 t2 n off =>
    obtain ⟨_, _, rfl⟩ := exec_ldpq_eq h
    simp only [vclobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hcl
    simp only [State.setV, hcl.1, hcl.2, ite_false]
  | stpq t1 t2 n off => obtain ⟨_, rfl⟩ := exec_stpq_eq h; rfl
  | ldpqPost t1 t2 n off =>
    obtain ⟨_, _, rfl⟩ := exec_ldpqPost_eq h
    simp only [vclobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hcl
    simp only [State.write, State.setV, hcl.1, hcl.2, ite_false]
  | stpqPost t1 t2 n off => obtain ⟨_, rfl⟩ := exec_stpqPost_eq h; rfl
  | logicRor _ _ _ _ _ _ | bicRor _ _ _ _ _ | extr _ _ _ _ _ | addSp _ _ | subSp _ _ | addImm _ _ _ _ | andImm _ _ _ _ _ | tstImm _ _ _ _ | cmpImm _ _ | cmnImm _ _ | subsImm _ _ _
  | movBitmask _ _ _ _
  | addImm12 _ _ _ _ | subImm12 _ _ _ _ | subsImm32 _ _ _ | subsImm12 _ _ _ _ | addShift _ _ _ _ _ _ | subShift _ _ _ _ _ _ | addsShift _ _ _ _ _ _
  | logicShift _ _ _ _ _ _ _ | andImm32 _ _ _ _ | orrImm32 _ _ _ _ | eorImm32 _ _ _ _ | andsImm _ _ _ _ _ | orrImm _ _ _ _ _ | eorImm _ _ _ _ _ | asr _ _ _ _ | ubfx _ _ _ _ | bfxil _ _ _ _
  | cmpImm32 _ _ | cmpImm12 _ _ _ | cmpShift _ _ _ _ _
  | subImm _ _ _ _ | ror _ _ _ _ | lsr _ _ _ _ | lsl _ _ _ _ | movz _ _ _ _ | movn _ _ _ _ | movk _ _ _ _
  | umov _ _ _ _ | umovH _ _ _ | umovB _ _ _ | subsShift _ _ _ _ _ _ | ldrTbl _ _ _ _ _ _ =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h; obtain rfl := Option.some.inj h; rfl
  | allocDyn _ _ _ | freeDyn _ => simp only [reduceExec, reduceCtorEq] at h
  | _ => obtain rfl := Option.some.inj h; rfl

theorem execBlock_vec {is : List Instr} {r : VReg} {s s' : State} {t : List Leak}
    (hc : ∀ i ∈ is, vclobbers i r = false) (h : execBlock isa is s = some (s', t)) :
    s'.v r = s.v r := by
  induction is generalizing s t with
  | nil => simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
  | cons i is ih =>
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ he
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨s₂, t₂, h2, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [ih (fun i hi => hc i (List.mem_cons_of_mem _ hi)) h2,
        exec_vec (hc i (List.mem_cons_self ..)) he]

theorem call_vec {s s' : State} (h : isa.call s = some s') : s'.v = s.v := by
  simp only [isa, call, Option.some.injEq] at h
  subst h; rfl

theorem push_vec {i : Instr} {s s' : State} (h : isa.push i s = some s') : s'.v = s.v := by
  cases isPush h <;> simp only [isa, push] at h
  all_goals split at h <;> cases h
  all_goals rfl

theorem pop_vec {i : Instr} {s₁ s₂ s' : State} (h : isa.pop i s₁ s₂ = some s') :
    s'.v = s₂.v := by
  cases isPop h <;> simp only [isa, pop] at h
  all_goals (repeat' split at h) <;> cases h
  all_goals rfl

/-- An unwritten vector register keeps its entire value through all control flow. -/
theorem Exec.vec {c : Prog isa} {r : VReg} (hc : ∀ i ∈ instrs c, vclobbers i r = false)
    {s s' : State} {t : List Leak} (h : Exec isa c s t s') : s'.v r = s.v r := by
  induction h with
  | icall _ hc₁ _ hr ih => rw [ret_eq hr, ih (fun i hi => hc i (List.mem_cons_of_mem _ (List.mem_append_left _ hi))), call_vec hc₁]
  | icallNext _ _ _ ih => exact ih (fun i hi => hc i (List.mem_cons_of_mem _ (List.mem_append_right _ hi)))
  | block h => exact execBlock_vec hc h
  | seq _ _ ih₁ ih₂ =>
    rw [ih₂ (fun i hi => hc i (List.mem_append_right _ hi)),
      ih₁ (fun i hi => hc i (List.mem_append_left _ hi))]
  | iteT _ _ ih => exact ih (fun i hi => hc i (List.mem_append_left _ hi))
  | iteF _ _ ih => exact ih (fun i hi => hc i (List.mem_append_right _ hi))
  | loopExit _ _ ih => exact ih hc
  | loopNext _ _ _ ih₁ ih₂ => rw [ih₂ hc, ih₁ hc]
  | call hc₁ _ hr ih => rw [ret_eq hr, ih hc, call_vec hc₁]
  | frame hp _ hq ih =>
    rw [pop_vec hq, ih (fun i hi => hc i (by simp [instrs, hi])), push_vec hp]

/-- Whether the calling convention preserves nothing of `v`. -/
def callerV : VReg → Bool
  | .v8 | .v9 | .v10 | .v11 | .v12 | .v13 | .v14 | .v15 => false
  | _ => true

theorem callerV_not_mem {v : VReg} (h : callerV v = true) : v ∉ preservedV := by
  revert h; cases v <;> decide

/-- Fast syntactic check: the instruction does not write a callee-saved vector. -/
def keepsV (i : Instr) : Bool :=
  match i with
  | .ldpq t1 t2 _ _ | .ldpqPost t1 t2 _ _ => callerV t1 && callerV t2
  | .ld1x4 t _ | .ld1x4Post t _ => callerV t && callerV t.succ && callerV t.succ.succ && callerV t.succ.succ.succ
  | _ =>
    match vdstOf i with
    | some .v8 | some .v9 | some .v10 | some .v11
    | some .v12 | some .v13 | some .v14 | some .v15 => false
    | _ => true

theorem keepsV_of_none {i : Instr} (h : vdstOf i = none) : keepsV i = true := by
  unfold keepsV
  split
  iterate 4
    · cases h
  · rw [h]

theorem keepsV_ne {i : Instr} (h : keepsV i = true) {r : VReg} (hr : r ∈ preservedV) :
    vclobbers i r = false := by
  unfold keepsV at h
  unfold vclobbers
  split at h
  case h_1 t1 t2 _ _ | h_2 t1 t2 _ _ =>
    simp only [Bool.and_eq_true] at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    constructor <;> rintro rfl <;> cases r <;> simp_all [preservedV, callerV]
  case h_3 t _ | h_4 t _ =>
    simp only [Bool.and_eq_true] at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨⟨⟨fun e => callerV_not_mem h.1.1.1 (e ▸ hr), fun e => callerV_not_mem h.1.1.2 (e ▸ hr)⟩,
      fun e => callerV_not_mem h.1.2 (e ▸ hr)⟩, fun e => callerV_not_mem h.2 (e ▸ hr)⟩
  · rename_i hp hp' hq hq'
    split
    · exact absurd rfl (hp _ _ _ _)
    · exact absurd rfl (hp' _ _ _ _)
    · exact absurd rfl (hq _ _)
    · exact absurd rfl (hq' _ _)
    rw [beq_eq_false_iff_ne]
    intro e
    rw [e] at h
    cases r <;> simp_all [preservedV]

/-- Existing code that never writes v8–v15 preserves their low 64 bits.
The certificate checks all instructions, including callees and frames. -/
theorem Exec.preservedV {c : Prog isa} {s s' : State} {t : List Leak}
    (h : Exec isa c s t s') (hc : c.allInstrs keepsV = true := by decide +kernel) :
    ∀ r ∈ preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64 := by
  intro r hr
  rw [Exec.vec (fun i hi => keepsV_ne (List.all_eq_true.mp
    ((Code.allInstrs_eq keepsV c) ▸ hc) i hi) hr) h]

/-- Carry a low-half vector preservation fact beside any postcondition. -/
theorem WP.preservedV {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s Q) (hc : c.allInstrs keepsV = true := by decide +kernel) :
    WP isa c s fun s' => Q s' ∧
      ∀ r ∈ preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64 := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, hq, Exec.preservedV he hc⟩

/-- The GPR and stack part of the ABI, useful for intermediate proof stages.
An exported Verified proof still requires the complete ABI, including vectors. -/
def GprAbi (s s' : State) : Prop :=
  (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.sp = s.sp

/-- Add the SIMD ABI obligation to an existing GPR/stack correctness proof. -/
theorem WP.withPreservedV {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s fun s' =>
      ((∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.sp = s.sp) ∧ Q s')
    (hc : c.allInstrs keepsV = true := by decide +kernel) :
    WP isa c s fun s' => abiPreserved s s' ∧ Q s' := by
  obtain ⟨t, s', he, ⟨hg, hsp⟩, hq⟩ := h
  exact ⟨t, s', he, ⟨hg, hsp, Exec.preservedV he hc⟩, hq⟩

end VG.AArch64
