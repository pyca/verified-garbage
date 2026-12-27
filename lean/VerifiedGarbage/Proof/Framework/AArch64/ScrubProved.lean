module

public import VerifiedGarbage.Proof.Framework.AArch64.ScrubAllW
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubSide
public import VerifiedGarbage.Proof.Framework.Lit

/-!
# The cleanup's theorems (AArch64)

The theorems a registration binds (`verified := …`), about a
function's code as emitted, its body and then its cleanup
(`Impl.Scrub.AArch64.scrubAll W rb cl`): `verifiedScrubbedAll`, with the
registers it clears stated, and `verifiedScrubbedOf`, with them read off the
code. What the cleanup needs of the code is one Boolean (`scrubSide`), which
the proof module gives by `lit_decide`, so the kernel checks it when that
module is built.
-/

@[expose] public section

namespace VG.AArch64.Scrub

open VG.Impl.Scrub.AArch64

theorem wf_of_wfB {cl : Clear} (h : wfB cl = true) : cl.WF := by
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- What `verifiedScrubbedAll` needs of code `c` run by `scrubAll W rb cl`,
with the tables `ts`: conditions on its stack, its instructions and its
calls, and that `cl` is a `Clear` that has
every register `c` (callees included) may write, the link registers among
them if `c` calls. One pass over the instructions, with the registers as bit
masks (`RegSet`); only the kernel evaluates it (`Code.allInstrs`). -/
noncomputable def scrubSide (c : Prog isa) (W rb : Nat) (cl : Clear) (ts : List (String × List FnTable)) : Bool :=
  (if W = 0 then c.aarch64Depth == 0
    else decide (W < 4096) && W % 16 == 0 && decide (16 * c.aarch64Depth ≤ W) && tablesCall c ts) &&
  (rb == 0 || rb == 32 || rb == 64) && wfB cl &&
  recAll (sideI (RegSet.ofList (keptG cl)) (RegSet.ofList (keptV cl))) c &&
  (c.noCalls || linkRegs.all fun q => !(keptG cl).contains q)

/- What the kernel evaluates of a function's code for its cleanup and its frame records. -/
kernel_fn @Code.aarch64Depth, @noIcall, @Impl.Frame.AArch64.plain
kernel_fn sideAll fun i => !i.writesDit, recAll fun i => !i.writesDit
kernel_fn scrubSide

theorem keeps_of_side {c : Prog isa} {W rb : Nat} {cl : Clear} {ts : List (String × List FnTable)}
    (h : scrubSide c W rb cl ts = true) : cl.WF ∧ cl.Keeps c ∧ recAll (fun i => !i.writesDit) c = true ∧
      (rb = 0 ∨ rb = 32 ∨ rb = 64) := by
  simp only [scrubSide, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨-, hrb⟩, hwf⟩, hi⟩, hl⟩ := h
  have hall : ∀ i ∈ instrs c, (∀ q ∈ keptG cl, clobbers i q = false) ∧ ∀ w ∈ keptV cl, vclobbers i w = false := by
    intro i hi'
    rcases (RecAll.of_recAll hi).instrs i hi' with h1 | h1
    · simp only [sideI_eq, Bool.and_eq_true] at h1
      refine ⟨fun q hq => ?_, fun w hw => ?_⟩
      · have h2 := (keeps_ofList (keptG cl) i).symm.trans h1.1.2
        simpa using List.all_eq_true.mp h2 q hq
      · have h3 := (vkeeps_ofList (keptV cl) i).symm.trans h1.2
        simpa using List.all_eq_true.mp h3 w hw
    · refine ⟨fun q hq => ?_, fun w _ => by rcases h1 with rfl | rfl | rfl <;> rfl⟩
      have hq : q ∈ allGprs := (List.mem_filter.mp hq).1
      have hr : ∀ q ∈ allGprs, clobbers i q = false := by rcases h1 with rfl | rfl | rfl <;> decide
      exact hr q hq
  have hG : ∀ q ∈ allGprs, q ∉ cl.gprs → q ∈ keptG cl := fun q hq hn =>
    List.mem_filter.mpr ⟨hq, by simpa using hn⟩
  refine ⟨wf_of_wfB hwf, ⟨fun q hq hn s t u e => ?_, fun w hw s t u e => ?_⟩, ?_, or_assoc.mp hrb⟩
  · refine Exec.gpr (fun i hi' => (hall i hi').1 q (hG q hq hn)) e ?_
    rcases hl with hc | hl
    · exact .inl hc
    · refine .inr fun hql => ?_
      have := List.all_eq_true.mp hl q hql
      rw [Bool.not_eq_true'] at this
      exact absurd (List.contains_iff_mem.mpr (hG q hq hn)) (by rw [this]; exact Bool.false_ne_true)
  · refine Exec.vec (fun i hi' => (hall i hi').2 w ?_) e
    rcases hw with ⟨ha, hn⟩ | ⟨ha, hn⟩
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨ha, by simpa using hn⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨ha, by simpa using hn⟩)
  · exact recAll_mono (fun i h => by rw [sideI_eq, Bool.and_eq_true, Bool.and_eq_true] at h; exact h.1.1) hi

theorem depth_of_side {c : Prog isa} {W rb : Nat} {cl : Clear} {ts : List (String × List FnTable)}
    (h : scrubSide c W rb cl ts = true) : 16 * c.aarch64Depth ≤ W := by
  simp only [scrubSide, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩ := h
  split at h
  · rw [beq_iff_eq.mp h]; exact Nat.zero_le _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

/-- What `verifiedScrubbedAll` proves of the code, for code verified against any
contract `k`: a caller that calls the scrubbed code by name (as
`vg_aes_gcm_seal_gather` calls `vg_aes_gcm_seal`) proves its call against
it. -/
theorem Verified.scrubAllOfV {c : Prog isa} {k : Contract isa} {cl : Clear} {W rb : Nat}
    {ts : List (String × List FnTable)} (hv : Verified target c k) (hok : ScrubAllOk k W rb)
    (h : scrubSide c W rb cl ts = true) : Verified target (VG.Impl.Scrub.AArch64.scrubAll W rb cl c) k := by
  obtain ⟨hwf, -, -, hrb⟩ := keeps_of_side h
  rcases Nat.eq_zero_or_pos W with h0 | hpos
  · subst h0; exact Verified.scrubAll0 hwf hv hrb hok
  · have hs := h
    simp only [scrubSide, Nat.pos_iff_ne_zero.mp hpos, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hs
    exact Verified.scrubAll hwf hv ⟨hpos, hs.1.1.1.1.1.1.1, hs.1.1.1.1.1.1.2⟩ hrb hok

/-- `Clear.union`: the registers of `a` and of `b`, in `Clear.all`'s order
(which is `Clear.of`'s). -/
abbrev clearUnion (a b : Clear) : Clear := a.union b

/-! ## The clears, in place or called -/

/-- Code that opens no frame has no frame record that `recAll` leaves out. -/
theorem all_of_recAll {p : Instr → Bool} {c : Prog isa} (h : recAll p c = true) (hd : c.aarch64Depth = 0) :
    c.all p = true := by
  fun_induction recAll p c with
  | case1 is => rw [Code.allInstrs_eq] at h; exact h
  | case2 a b iha ihb | case3 _ a b iha ihb =>
    rw [Bool.and_eq_true] at h
    simp only [Code.aarch64Depth, Nat.max_eq_zero_iff] at hd
    simp only [Code.all, iha h.1 hd.1, ihb h.2 hd.2, Bool.and_self]
  | case4 _ _ ih | case5 _ _ ih => exact ih h hd
  | case6 => cases hd
  | case7 _ _ _ _ ih =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    simp only [Code.aarch64Depth, Nat.add_eq_zero_iff] at hd
    simp only [Code.all, h.1.1, ih h.1.2 hd.1, h.2, Bool.and_self]
  | case8 _ _ _ _ iha ihb =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    simp only [Code.aarch64Depth, Nat.max_eq_zero_iff] at hd
    simp only [Code.all, h.1.1, iha h.1.2 hd.1, ihb h.2 hd.2, Bool.and_self]

theorem depth_clearCode (b : Bool) (cl : Clear) : (clearCode b cl).aarch64Depth = 0 := by
  unfold clearCode clearsCall
  split
  · split <;> simp [clearRegs, clearRegsHi, Code.aarch64Depth]
  · simp [Code.aarch64Depth]

theorem inames_clearCode (b : Bool) (cl : Clear) : inames (clearCode b cl) = [] := by
  unfold clearCode clearsCall
  split
  · split <;> simp [clearRegs, clearRegsHi, inames]
  · simp [inames]

private theorem isFp_of_all {q : Reg} (h : q ∈ allGprs) : q.isFp = false := by
  revert h; cases q <;> first | exact fun _ => rfl | (intro h; exact absurd h (by decide))

/-- A property of the clears' instructions is one of `clearCode`'s. A call
clears the registers it does whatever `cl` is. -/
theorem sideAll_clearCode {p : Instr → Bool} {b : Bool} {cl : Clear} (hwf : b = true ∨ cl.WF) (hsave : p (.addImm .x .x9 .x30 0) = true)
    (hback : p (.addImm .x .x30 .x9 0) = true) (hz : ∀ r, r.isFp = false → p (.movz .x r 0 0) = true)
    (hm : ∀ v, p (.vop (.movi0 v)) = true) (ht : p (.tst .x .x1 .x1) = true)
    (hi : ∀ v, p (.vop (.ins .d2 v 1 .x1)) = true) (he : ∀ v, p (.vop (.insE .d2 v 1 .v31 0)) = true) :
    sideAll p (clearCode b cl) = true := by
  have hcl : ∀ cl : Clear, (∀ q ∈ cl.gprs, q ∈ allGprs) → ∀ i ∈ clearsOf cl, p i = true := by
    intro cl hg i h
    simp only [clearsOf, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((⟨r, hr, rfl⟩ | ⟨v, -, rfl⟩) | rfl) | ⟨v, -, rfl⟩
    · exact hz r (isFp_of_all (hg r hr))
    · exact hm v
    · exact ht
    · exact hi v
  have hhi : ∀ l : List VReg, ∀ i ∈ clearHis l, p i = true := fun l i h => by
    simp only [clearHis, List.mem_map] at h
    obtain ⟨v, -, rfl⟩ := h
    exact he v
  have hcall : ∀ q ∈ callGprs, q ∈ allGprs := by decide
  unfold clearCode clearsCall
  split
  · split
    · simp only [clearRegsHi, sideAll, Code.allInstrs_eq, instrs, List.all_eq_true, Bool.and_eq_true]
      refine ⟨fun i h => ?_, fun i h => ?_, fun i h => ?_⟩
      · rcases List.mem_singleton.mp h with rfl; exact hsave
      · rcases List.mem_append.mp h with h | h
        · exact hcl _ hcall _ h
        · exact hhi _ _ h
      · rcases List.mem_singleton.mp h with rfl; exact hback
    · simp only [clearRegs, sideAll, Code.allInstrs_eq, instrs, List.all_eq_true, Bool.and_eq_true]
      refine ⟨fun i h => ?_, hcl _ hcall, fun i h => ?_⟩
      · rcases List.mem_singleton.mp h with rfl; exact hsave
      · rcases List.mem_cons.mp h with rfl | h
        · exact hback
        · exact hhi _ _ h
  · rename_i hb
    simp only [sideAll, Code.allInstrs_eq, instrs, List.all_eq_true]
    exact hcl cl (hwf.resolve_left hb).gprs

/-- A function's cleanup (`scrubAll`) writes no PSTATE.DIT and calls nothing:
`sideAll` of code with its cleanup, from the code's. For a function that
calls another as emitted, cleanup included. -/
theorem sideAll_scrubG {b : Bool} {W rb : Nat} {cl : Clear} {c : Prog isa} (hwf : b = true ∨ cl.WF)
    (hc : sideAll (fun i => !i.writesDit) c = true) :
    sideAll (fun i => !i.writesDit) (if W < 16 then withRet rb (.seq c (clearCode b cl))
      else .seq (withRet rb (.seq c (clearCode b cl))) (scrubTail W)) = true := by
  have hr : ∀ i ∈ retFix rb, (!i.writesDit) = true := by
    intro i hi
    unfold retFix at hi
    split at hi
    · rcases List.mem_singleton.mp hi with rfl; rfl
    · rcases List.mem_singleton.mp hi with rfl; rfl
    · exact absurd hi List.not_mem_nil
  have hcc : sideAll (fun i => !i.writesDit) (clearCode b cl) = true :=
    sideAll_clearCode hwf rfl rfl (fun r hr => by cases r <;> first | rfl | cases hr) (fun _ => rfl) rfl (fun _ => rfl) fun _ => rfl
  have hbody : sideAll (fun i => !i.writesDit) (withRet rb (.seq c (clearCode b cl))) = true := by
    simp only [withRet, sideAll, Bool.and_eq_true]
    refine ⟨⟨hc, hcc⟩, ?_⟩
    simp only [Code.allInstrs_eq, instrs, List.all_eq_true]; exact hr
  have hst : ∀ ks, ∀ i ∈ scrubStoresL ks, (!i.writesDit) = true := by
    intro ks i hi
    simp only [scrubStoresL, List.mem_map] at hi
    obtain ⟨k, -, rfl⟩ := hi
    rfl
  split
  · exact hbody
  · simp only [sideAll, Bool.and_eq_true]
    refine ⟨hbody, ?_⟩
    unfold scrubTail
    split
    · simp only [scrubTailLoop, scrubLoopBody, sideAll, Code.allInstrs_eq, instrs, List.all_eq_true,
        Bool.and_eq_true]
      refine ⟨⟨rfl, ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => hst _ i hi⟩⟩, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl
      · simp only [scrubPass, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp only [sideAll, scrubTailG, Code.allInstrs_eq, instrs, List.all_eq_true, Bool.and_eq_true]
      refine ⟨⟨rfl, fun i hi => ?_⟩, rfl⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · rfl
      rcases List.mem_cons.mp hi with rfl | hi
      · rfl
      exact scrubFillL_all (p := fun i => (!i.writesDit) = true) (fun _ => rfl) (fun _ => rfl) _ _ i hi

theorem sideAll_scrubAll {W rb : Nat} {cl : Clear} {c : Prog isa} (hwf : cl.WF)
    (hc : sideAll (fun i => !i.writesDit) c = true) :
    sideAll (fun i => !i.writesDit) (scrubAll W rb cl c) = true := sideAll_scrubG (b := false) (.inr hwf) hc

theorem sideAll_scrubAllC {W rb : Nat} {cl : Clear} {c : Prog isa}
    (hc : sideAll (fun i => !i.writesDit) c = true) :
    sideAll (fun i => !i.writesDit) (scrubAllC W rb cl c) = true := sideAll_scrubG (b := true) (.inl rfl) hc

private theorem scrubStores_noDit (ks : List Nat) : ∀ i ∈ scrubStoresL ks, (!i.writesDit) = true := by
  intro i hi
  simp only [scrubStoresL, List.mem_map] at hi
  obtain ⟨k, -, rfl⟩ := hi
  rfl

private theorem all_scrubTail (W : Nat) : Code.all (fun i => !i.writesDit) (scrubTail W) = true := by
  unfold scrubTail
  split
  · simp only [scrubTailLoop, scrubLoopBody, Code.all, List.all_eq_true, Bool.and_eq_true]
    refine ⟨⟨rfl, ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => scrubStores_noDit _ i hi⟩⟩, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
    · simp only [scrubPass, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [scrubTailG, Code.all, List.all_eq_true, Bool.and_eq_true]
    refine ⟨⟨rfl, fun i hi => ?_⟩, rfl⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · rfl
    rcases List.mem_cons.mp hi with rfl | hi
    · rfl
    exact scrubFillL_all (p := fun i => (!i.writesDit) = true) (fun _ => rfl) (fun _ => rfl) _ _ i hi

private theorem all_scrubTailL (W : Nat) (hW : 4080 < W) : Code.all (fun i => !i.writesDit) (scrubTailL W) = true := by
  have h := all_scrubTail W
  rw [scrubTail, ite_eq_left (by omega), scrubTailLoop] at h
  simp only [Code.all, Bool.and_eq_true] at h
  simp only [scrubTailL, Code.all, Bool.and_eq_true]
  exact ⟨⟨rfl, ⟨rfl, h.1.2⟩, rfl⟩, rfl⟩

private theorem all_retFix (rb : Nat) : (retFix rb).all (fun i => !i.writesDit) = true := by
  unfold retFix
  split <;> rfl

private theorem all_clearCode {b : Bool} {cl : Clear} (hwf : b = true ∨ cl.WF) :
    Code.all (fun i => !i.writesDit) (clearCode b cl) = true := by
  have h : sideAll (fun i => !i.writesDit) (clearCode b cl) = true :=
    sideAll_clearCode hwf rfl rfl (fun r hr => by cases r <;> first | rfl | cases hr) (fun _ => rfl) rfl (fun _ => rfl) fun _ => rfl
  revert h
  unfold clearCode clearsCall
  split
  · split <;> simp only [clearRegsHi, clearRegs, sideAll, Code.all, Code.allInstrs_eq, instrs] <;> exact id
  · simp only [sideAll, Code.all, Code.allInstrs_eq, instrs]; exact id

section
variable {W rb : Nat} {cl : Clear} {c : Prog isa} {k : Contract isa}

private theorem all_cleared {b : Bool} (hwf : b = true ∨ cl.WF) (hc : c.all (fun i => !i.writesDit) = true) :
    Code.all (fun i => !i.writesDit) (withRet rb (.seq c (clearCode b cl))) = true := by
  simp only [withRet, Code.all, hc, all_clearCode hwf, all_retFix, Bool.and_self]

private theorem recAll_seq {p : Instr → Bool} {a b : Prog isa} (ha : recAll p a = true) (hb : recAll p b = true) :
    recAll p (.seq a b) = true := by rw [recAll, ha, hb]; rfl

private theorem recAll_cleared {b : Bool} (hwf : b = true ∨ cl.WF) (hc : recAll (fun i => !i.writesDit) c = true) :
    recAll (fun i => !i.writesDit) (withRet rb (.seq c (clearCode b cl))) = true :=
  recAll_seq (recAll_seq hc (recAll_of_all (all_clearCode hwf))) (recAll_of_all (c := .block (retFix rb)) (all_retFix rb))

/-- What `fpSafe_of_recAll` needs of code with its cleanup, from the code's. -/
theorem recAll_scrubAll (hwf : cl.WF) (hc : recAll (fun i => !i.writesDit) c = true) :
    recAll (fun i => !i.writesDit) (scrubAll W rb cl c) = true := by
  have h := recAll_cleared (b := false) (rb := rb) (.inr hwf) hc
  unfold scrubAll
  split
  · exact h
  · exact recAll_seq h (recAll_of_all (all_scrubTail W))

theorem recAll_scrubAllC (hc : recAll (fun i => !i.writesDit) c = true) :
    recAll (fun i => !i.writesDit) (scrubAllC W rb cl c) = true := by
  have h := recAll_cleared (b := true) (rb := rb) (cl := cl) (.inl rfl) hc
  unfold scrubAllC
  split
  · exact h
  · exact recAll_seq h (recAll_of_all (all_scrubTail W))

theorem recAll_scrubAllL (hwf : cl.WF) (hW : 4080 < W) (hc : recAll (fun i => !i.writesDit) c = true) :
    recAll (fun i => !i.writesDit) (scrubAllL W rb cl c) = true :=
  recAll_seq (recAll_cleared (b := false) (rb := rb) (.inr hwf) hc) (recAll_of_all (all_scrubTailL W hW))

theorem recAll_scrubAllLC (hW : 4080 < W) (hc : recAll (fun i => !i.writesDit) c = true) :
    recAll (fun i => !i.writesDit) (scrubAllLC W rb cl c) = true :=
  recAll_seq (recAll_cleared (b := true) (rb := rb) (cl := cl) (.inl rfl) hc) (recAll_of_all (all_scrubTailL W hW))

theorem depth_scrubTail (W : Nat) : 16 * (scrubTail W).aarch64Depth ≤ W := by
  unfold scrubTail
  split <;> simp only [scrubTailLoop, scrubTailG, scrubLoopBody, Code.aarch64Depth, Instr.frameUnits, Nat.max_self, Nat.zero_add] <;>
    exact Nat.mul_div_le _ _

theorem depth_scrubAll (h : 16 * c.aarch64Depth ≤ W) : 16 * (scrubAll W rb cl c).aarch64Depth ≤ W := by
  have := depth_scrubTail W
  unfold scrubAll
  split <;> simp only [withRet, Code.aarch64Depth] <;> omega_using [h, this]

theorem depth_scrubAllC (h : 16 * c.aarch64Depth ≤ W) : 16 * (scrubAllC W rb cl c).aarch64Depth ≤ W := by
  have := depth_scrubTail W
  unfold scrubAllC
  split <;> simp only [withRet, Code.aarch64Depth, depth_clearCode] <;> omega_using [h, this]

theorem depth_scrubAllL (hW : 4080 < W ∧ W < 8176 ∧ W % 16 = 0) (h : 16 * c.aarch64Depth ≤ W) :
    16 * (scrubAllL W rb cl c).aarch64Depth ≤ W := by
  simp only [scrubAllL, scrubTailL, scrubLoopBody, withRet, Code.aarch64Depth, Instr.frameUnits, Nat.max_self,
    Nat.max_zero, Nat.zero_add]
  omega_using [hW, h]

theorem depth_scrubAllLC (hW : 4080 < W ∧ W < 8176 ∧ W % 16 = 0) (h : 16 * c.aarch64Depth ≤ W) :
    16 * (scrubAllLC W rb cl c).aarch64Depth ≤ W := by
  simp only [scrubAllLC, scrubTailL, scrubLoopBody, withRet, Code.aarch64Depth, Instr.frameUnits, depth_clearCode,
    Nat.max_self, Nat.max_zero, Nat.zero_add]
  omega_using [hW, h]

/-- Code that uses the frame pointer only in the frame records of the functions
it calls meets `VerifiedScrubbed.fpSafe` with its cleanup (`scrubAll`, …),
which does not use it. -/
theorem fpSafe_scrubAll (hwf : cl.WF) (hc : recAll (fun i => !i.writesDit) c = true)
    (hr : ∀ s, k.pre s → Room W s) (hd : 16 * c.aarch64Depth ≤ W) : FpSafe isa (scrubAll W rb cl c) k :=
  fpSafe_of_recAll (recAll_scrubAll hwf hc) fun s hs => (hr s hs).mono (depth_scrubAll hd)

theorem fpSafe_scrubAllC (hc : recAll (fun i => !i.writesDit) c = true)
    (hr : ∀ s, k.pre s → Room W s) (hd : 16 * c.aarch64Depth ≤ W) : FpSafe isa (scrubAllC W rb cl c) k :=
  fpSafe_of_recAll (recAll_scrubAllC hc) fun s hs => (hr s hs).mono (depth_scrubAllC hd)

theorem fpSafe_scrubAllL (hwf : cl.WF) (hW : 4080 < W ∧ W < 8176 ∧ W % 16 = 0)
    (hc : recAll (fun i => !i.writesDit) c = true) (hr : ∀ s, k.pre s → Room W s) (hd : 16 * c.aarch64Depth ≤ W) :
    FpSafe isa (scrubAllL W rb cl c) k :=
  fpSafe_of_recAll (recAll_scrubAllL hwf hW.1 hc) fun s hs => (hr s hs).mono (depth_scrubAllL hW hd)

theorem fpSafe_scrubAllLC (hW : 4080 < W ∧ W < 8176 ∧ W % 16 = 0)
    (hc : recAll (fun i => !i.writesDit) c = true) (hr : ∀ s, k.pre s → Room W s) (hd : 16 * c.aarch64Depth ≤ W) :
    FpSafe isa (scrubAllLC W rb cl c) k :=
  fpSafe_of_recAll (recAll_scrubAllLC hW.1 hc) fun s hs => (hr s hs).mono (depth_scrubAllLC hW hd)

end

/-! ## The cleanup as part of the code

`verifiedScrubbedAll` is the theorem about the code with its cleanup (`scrubAll W rb cl c`, which `Impl/` defines as the
function): the proof a registration binds (`verified := …`).
`scrubSide_union` gives its side condition for a function that calls an
implementation chosen among several, from what the function proves of its
own instructions and the implementation of its own (`calleeSide`). -/

theorem wfB_union (a b : Clear) : wfB (a.union b) = true := by
  simp only [wfB, Clear.union, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨⟨fun q hq => (List.mem_filter.mp hq).1, fun w hw => (List.mem_filter.mp hw).1⟩,
    fun w hw => (List.mem_filter.mp hw).1⟩

theorem noIcall_of_sideAll {p : Instr → Bool} {c : Prog isa} (hc : sideAll p c = true) :
    noIcall c = true := by
  fun_induction sideAll p c with
  | case1 is => rfl
  | case2 a b iha ihb | case3 _ a b iha ihb =>
    rw [Bool.and_eq_true] at hc; simp only [noIcall, iha hc.1, ihb hc.2, Bool.and_self]
  | case4 _ _ ih | case5 _ _ ih | case6 _ ih => simp only [noIcall, ih hc, Bool.and_self]
  | case7 _ _ _ _ ih => rw [Bool.and_eq_true, Bool.and_eq_true] at hc; exact ih hc.1.2
  | case8 => cases hc

/-- What `l` has of neither `a'` nor `b`, it has of neither `a` nor `b`, for
`a` within `a'`. -/
private theorem kept_mono {α : Type} [BEq α] [LawfulBEq α] {l a a' b : List α} {q : α}
    (ha : ∀ q, q ∈ a → q ∈ a')
    (h : q ∈ l.filter fun q => !(l.filter fun q => a'.contains q || b.contains q).contains q) :
    q ∈ l.filter fun q => !(l.filter fun q => a.contains q || b.contains q).contains q := by
  obtain ⟨hq, hn⟩ := List.mem_filter.mp h
  refine List.mem_filter.mpr ⟨hq, ?_⟩
  rw [Bool.not_eq_true'] at hn ⊢
  cases hm : (l.filter fun q => a.contains q || b.contains q).contains q with
  | false => rfl
  | true =>
    obtain ⟨_, hab⟩ := List.mem_filter.mp (List.contains_iff_mem.mp hm)
    have hab' : (a'.contains q || b.contains q) = true := by
      rw [Bool.or_eq_true] at hab ⊢
      exact hab.imp (fun h => List.contains_iff_mem.mpr (ha q (List.contains_iff_mem.mp h))) id
    rw [List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hq, hab'⟩)] at hn
    exact absurd hn (by decide)

/-- `calleeSide` of code a function calls, which holds with the registers `a`
of another function that calls it, holds with the function's own `a'`, which
has them all. -/
theorem calleeSide_union_mono {a a' b : Clear} {c : Prog isa}
    (hs : (a.gprs.all a'.gprs.contains && a.vecs.all a'.vecs.contains &&
      a.his.all a'.his.contains) = true)
    (h : calleeSide c (a.union b) = true) : calleeSide c (a'.union b) = true := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hs
  refine sideAll_mono (fun _ => sideI_mono (fun q hq => kept_mono hs.1.1 hq) fun w hw => ?_) h
  rcases List.mem_append.mp hw with h | h
  · exact List.mem_append_left _ (kept_mono hs.1.2 h)
  · exact List.mem_append_right _ (kept_mono hs.2 h)

/-- `scrubSide` of code with frames that takes no table, for the registers
`own` and `cl` together: from `calleeSide` of all of it with them (which
`sideAll_union_left` and `sideAll_union_right` give of its parts), and `own`
having the link registers. -/
theorem scrubSide_union {c : Prog isa} {W rb : Nat} {own cl : Clear}
    (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (hd : 16 * c.aarch64Depth ≤ W)
    (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) (hc : calleeSide c (own.union cl) = true)
    (hl : (linkRegs.all fun q => !(keptG own).contains q) = true) :
    scrubSide c W rb (own.union cl) [] = true := by
  have hi := inames_of_noIcall (noIcall_of_sideAll hc)
  simp only [scrubSide, Nat.pos_iff_ne_zero.mp hW.1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hW.2.1, hW.2.2⟩, hd⟩, ?_⟩, or_assoc.mpr hrb⟩, wfB_union _ _⟩, recAll_of_sideAll hc⟩,
    .inr ?_⟩
  · rw [tablesCall, hi]; rfl
  · rw [List.all_eq_true] at hl ⊢
    intro q hq
    have h1 := hl q hq
    rw [Bool.not_eq_true'] at h1 ⊢
    cases hm : (keptG (own.union cl)).contains q with
    | false => rfl
    | true =>
      rw [List.contains_iff_mem.mpr (keptG_union_left (List.contains_iff_mem.mp hm))] at h1
      exact absurd h1 (by decide)

/-- `scrubSide_union` for code that uses no stack (so calls nothing through
a table): from `calleeSide` of all of it with `own` and `cl` together, and
`own` having the link registers. -/
theorem scrubSide_union0 {c : Prog isa} {rb : Nat} {own cl : Clear}
    (hd : c.aarch64Depth = 0) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64)
    (hc : calleeSide c (own.union cl) = true)
    (hl : (linkRegs.all fun q => !(keptG own).contains q) = true) :
    scrubSide c 0 rb (own.union cl) [] = true := by
  simp only [scrubSide, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true]
  refine ⟨⟨⟨⟨hd, or_assoc.mpr hrb⟩, wfB_union _ _⟩, recAll_of_sideAll hc⟩, .inr ?_⟩
  rw [List.all_eq_true] at hl ⊢
  intro q hq
  have h1 := hl q hq
  rw [Bool.not_eq_true'] at h1 ⊢
  cases hm : (keptG (own.union cl)).contains q with
  | false => rfl
  | true =>
    rw [List.contains_iff_mem.mpr (keptG_union_left (List.contains_iff_mem.mp hm))] at h1
    exact absurd h1 (by decide)

/-- The link registers that `a` has, `a` with more has: the last premise of
`scrubSide_union` and `scrubSide_union0` for a function whose own registers
are themselves a union (it calls two implementations). -/
theorem linkRegs_union {a b : Clear} (h : (linkRegs.all fun q => !(keptG a).contains q) = true) :
    (linkRegs.all fun q => !(keptG (a.union b)).contains q) = true := by
  rw [List.all_eq_true] at h ⊢
  intro q hq
  have h1 := h q hq
  rw [Bool.not_eq_true'] at h1 ⊢
  cases hm : (keptG (a.union b)).contains q with
  | false => rfl
  | true =>
    rw [List.contains_iff_mem.mpr (keptG_union_left (List.contains_iff_mem.mp hm))] at h1
    exact absurd h1 (by decide)

/-- `r`'s code with its cleanup (`scrubAll`, over its whole stack, the
registers `cl` cleared) meets `r`'s contract in constant time and returns
without secret residue: the theorem about the code that a registration binds
(`verified := …`). -/
theorem verifiedScrubbedAll {api : Api} (r : Unscrubbed api target) (cl : Clear) {W rb : Nat}
    (hok : ScrubAllOk r.contract W rb) (hs : scrubSide r.code W rb cl r.tables = true)
    (hW : r.stack = W := by rfl) (hb : retBitsOf r = rb := by rfl) :
    VerifiedScrubbed target (scrubAll W rb cl r.code) r.contract rb := by
  subst hW hb
  have hv := Verified.scrubAllOfV (ts := r.tables) r.verified hok hs
  refine ⟨hv, ?_, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_scrubAll (keeps_of_side hs).1 (keeps_of_side hs).2.2.1 hok.room (depth_of_side hs)⟩
  obtain ⟨hwf, hkp, hdit, hrb⟩ := keeps_of_side hs
  rcases Nat.eq_zero_or_pos r.stack with h0 | hpos
  · have hs' := hs
    simp only [scrubSide, h0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hs'
    rw [h0]; exact noResidue_scrubAll0 hwf hkp r.verified hs'.1.1.1.1 hdit hrb
  · have hs' := hs
    simp only [scrubSide, Nat.pos_iff_ne_zero.mp hpos, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hs'
    exact noResidue_scrubAll hwf hkp r.verified ⟨hpos, hs'.1.1.1.1.1.1.1, hs'.1.1.1.1.1.1.2⟩ hok.room
      hs'.1.1.1.1.1.2 hdit (tablesCall_syms hs'.1.1.1.1.2) hrb

/-- `c` with its cleanup over `W` bytes of stack, the registers it may write
cleared (`Clear.of`, read off the code), meets `c`'s contract in constant
time and returns without secret residue, if no instruction of it, or of what
it calls, writes PSTATE.DIT and it calls nothing indirectly (`sideAll`): of a
function generic over the implementations of the functions it calls, which
states no registers. -/
theorem verifiedScrubbedOf {c : Prog isa} {k : Contract isa} {W rb : Nat} (hv : Verified target c k)
    (hok : ScrubAllOk k W rb) (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (hd : 16 * c.aarch64Depth ≤ W)
    (hs : sideAll (fun i => !i.writesDit) c = true) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) :
    VerifiedScrubbed target (scrubAll W rb (Clear.of c) c) k rb :=
  ⟨Verified.scrubAll (Clear.of_wf _) hv hW hrb hok,
    noResidue_scrubAll (Clear.of_wf _) (Clear.of_keeps _) hv hW hok.room hd
      (recAll_of_sideAll hs)
      (fun _ _ _ n hn => by rw [inames_of_noIcall (noIcall_of_sideAll hs)] at hn; cases hn) hrb, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_scrubAll (Clear.of_wf _) (recAll_of_sideAll hs) hok.room hd⟩

/-- `sideAll` of code in a frame of its own (`withStackScratch`). -/
theorem sideAll_withStackScratch {p : Instr → Bool} {bytes : Nat} {r : Reg} {c : Prog isa}
    (ha : p (.alloc bytes) = true) (hr : p (.addSp r 0) = true) (hf : p (.free bytes) = true)
    (hc : sideAll p c = true) : sideAll p (Impl.StackScratch.AArch64.withStackScratch bytes r c) = true := by
  simp only [Impl.StackScratch.AArch64.withStackScratch, sideAll, Code.allInstrs_eq, instrs, List.all_cons,
    List.all_nil, ha, hr, hf, hc, Bool.and_self]

/-- How deeply the frames of code in a frame of its own nest. -/
theorem depth_withStackScratch (bytes : Nat) (r : Reg) (c : Prog isa) :
    (Impl.StackScratch.AArch64.withStackScratch bytes r c).aarch64Depth = c.aarch64Depth + bytes / 16 := by
  simp only [Impl.StackScratch.AArch64.withStackScratch, Code.aarch64Depth, Instr.frameUnits, Nat.zero_max]

/-! ## With the clears called

`verifiedScrubbedAllC` and `verifiedScrubbedOfC`: as `verifiedScrubbedAll` and
`verifiedScrubbedOf`, for a function whose cleanup is `scrubAllC`'s. -/

theorem Verified.scrubAllCOfV {c : Prog isa} {k : Contract isa} {cl : Clear} {W rb : Nat}
    {ts : List (String × List FnTable)} (hv : Verified target c k) (hok : ScrubAllOk k W rb)
    (h : scrubSide c W rb cl ts = true) : Verified target (VG.Impl.Scrub.AArch64.scrubAllC W rb cl c) k := by
  obtain ⟨hwf, -, -, hrb⟩ := keeps_of_side h
  rcases Nat.eq_zero_or_pos W with h0 | hpos
  · subst h0; exact Verified.scrubAllC0 hwf hv hrb hok
  · have hs := h
    simp only [scrubSide, Nat.pos_iff_ne_zero.mp hpos, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hs
    exact Verified.scrubAllC hwf hv ⟨hpos, hs.1.1.1.1.1.1.1, hs.1.1.1.1.1.1.2⟩ hrb hok

theorem verifiedScrubbedAllC {api : Api} (r : Unscrubbed api target) (cl : Clear) {W rb : Nat}
    (hok : ScrubAllOk r.contract W rb) (hs : scrubSide r.code W rb cl r.tables = true)
    (hW : r.stack = W := by rfl) (hb : retBitsOf r = rb := by rfl) :
    VerifiedScrubbed target (scrubAllC W rb cl r.code) r.contract rb := by
  subst hW hb
  have hv := Verified.scrubAllCOfV (ts := r.tables) r.verified hok hs
  refine ⟨hv, ?_, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_scrubAllC (keeps_of_side hs).2.2.1 hok.room (depth_of_side hs)⟩
  obtain ⟨hwf, hkp, hdit, hrb⟩ := keeps_of_side hs
  rcases Nat.eq_zero_or_pos r.stack with h0 | hpos
  · have hs' := hs
    simp only [scrubSide, h0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hs'
    rw [h0]; exact noResidue_scrubAllC0 hwf hkp r.verified hs'.1.1.1.1 hdit hrb
  · have hs' := hs
    simp only [scrubSide, Nat.pos_iff_ne_zero.mp hpos, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hs'
    exact noResidue_scrubAllC hwf hkp r.verified ⟨hpos, hs'.1.1.1.1.1.1.1, hs'.1.1.1.1.1.1.2⟩ hok.room
      hs'.1.1.1.1.1.2 hdit (tablesCall_syms hs'.1.1.1.1.2) hrb

theorem verifiedScrubbedOfC {c : Prog isa} {k : Contract isa} {W rb : Nat} (hv : Verified target c k)
    (hok : ScrubAllOk k W rb) (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (hd : 16 * c.aarch64Depth ≤ W)
    (hs : sideAll (fun i => !i.writesDit) c = true) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) :
    VerifiedScrubbed target (scrubAllC W rb (Clear.of c) c) k rb :=
  ⟨Verified.scrubAllC (Clear.of_wf _) hv hW hrb hok,
    noResidue_scrubAllC (Clear.of_wf _) (Clear.of_keeps _) hv hW hok.room hd
      (recAll_of_sideAll hs)
      (fun _ _ _ n hn => by rw [inames_of_noIcall (noIcall_of_sideAll hs)] at hn; cases hn) hrb, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_scrubAllC (recAll_of_sideAll hs) hok.room hd⟩

end VG.AArch64.Scrub
