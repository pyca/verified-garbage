module

public import VerifiedGarbage.Impl.Scrub.AArch64.Union
public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Proof.Framework.AArch64.Inline
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
public import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint

/-!
# What a function's cleanup needs of its code, as Booleans (AArch64)

The cleanup of a function (`Impl.Scrub.AArch64.scrubAll`) clears the
registers a `Clear` lists, and the function returns without secret residue if
its code writes no other register the calling convention does not preserve
(`Scrub.scrubSide`, `Proof/Framework/AArch64/ScrubProved.lean`). That is a
test of every instruction (`sideI`), which holds of code and of the code it
calls separately: an implementation that several functions call proves it
once, of its own code and the registers it states it writes (`calleeSide`),
and a function that calls it proves it of its own instructions; the two give
it of the function with the union of the registers (`sideAll_union_left`,
`sideAll_union_right`), whatever the implementation.

These are definitions on code only, for the modules that state an
implementation's facts without the proofs about the cleanup.
-/

@[expose] public section

namespace VG.AArch64.Scrub

open VG.Impl.Scrub.AArch64

/-- `Clear.WF`, as a Boolean. -/
def wfB (cl : Clear) : Bool :=
  cl.gprs.all allGprs.contains && cl.vecs.all allVecs.contains && cl.his.all hiVecs.contains

/-- The general-purpose registers the tail leaves as the code left them:
those the calling convention does not preserve that `cl` does not clear. -/
def keptG (cl : Clear) : List Reg := allGprs.filter fun q => !cl.gprs.contains q

/-- The vector registers the tail leaves, wholly or in their high halves, as
the code left them. -/
def keptV (cl : Clear) : List VReg :=
  (allVecs.filter fun w => !cl.vecs.contains w) ++ hiVecs.filter fun w => !cl.his.contains w

/-- Instruction `i` writes none of the vector registers `vs`. -/
def vkeeps (vs : RegSet VReg) (i : Instr) : Bool :=
  match i with
  | .ldpq t1 t2 _ _ | .ldpqPost t1 t2 _ _ => !vs.mem t1 && !vs.mem t2
  | .ld1x4 t _ | .ld1x4Post t _ => !vs.mem t && !vs.mem t.succ && !vs.mem t.succ.succ && !vs.mem t.succ.succ.succ
  | _ =>
    match vdstOf i with
    | none => true
    | some w => !vs.mem w

theorem vkeeps_ofList (vs : List VReg) (i : Instr) :
    vkeeps (RegSet.ofList vs) i = vs.all fun w => !vclobbers i w := by
  have m : ∀ t, (RegSet.ofList vs).mem t = false ↔ t ∉ vs := fun t => by
    rw [← RegSet.mem_ofList]
    show _ ↔ ¬((RegSet.ofList vs).mem t = true)
    simp
  unfold vkeeps vclobbers
  split
  case h_1 | h_2 =>
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', List.all_eq_true, m, m]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨fun h w hw => ⟨fun e => h.1 (e ▸ hw), fun e => h.2 (e ▸ hw)⟩,
      fun h => ⟨fun hd => (h _ hd).1 rfl, fun hd => (h _ hd).2 rfl⟩⟩
  case h_3 | h_4 =>
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
      Bool.not_eq_true', Bool.not_eq_true', List.all_eq_true, m, m, m, m]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨fun h w hw => ⟨⟨⟨fun e => h.1.1.1 (e ▸ hw), fun e => h.1.1.2 (e ▸ hw)⟩, fun e => h.1.2 (e ▸ hw)⟩, fun e => h.2 (e ▸ hw)⟩,
      fun h => ⟨⟨⟨fun hd => (h _ hd).1.1.1 rfl, fun hd => (h _ hd).1.1.2 rfl⟩, fun hd => (h _ hd).1.2 rfl⟩, fun hd => (h _ hd).2 rfl⟩⟩
  cases vdstOf i with
  | none => simp
  | some d =>
    rw [Bool.eq_iff_iff, Bool.not_eq_true', m, List.all_eq_true]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact ⟨fun h w hw e => h (e ▸ hw), fun h hd => h d hd rfl⟩

/-- Code that writes none of the registers `vs`, v8–v15 among them, keeps v8–v15. -/
theorem keepsV_of_vkeeps {vs : List VReg} {i : Instr} (h : vkeeps (RegSet.ofList vs) i = true)
    (hv : ∀ v ∈ [VReg.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15], v ∈ vs) : keepsV i = true := by
  rw [vkeeps_ofList, List.all_eq_true] at h
  have hc (v : VReg) (hm : v ∈ [VReg.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15]) : vclobbers i v = false := by
    simpa using h v (hv v hm)
  unfold keepsV
  split
  case h_3 t _ | h_4 t _ =>
    have ht (t : VReg) (hn : ∀ v ∈ [VReg.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15], v ≠ t) : callerV t = true := by
      revert hn; cases t <;> decide
    simp only [vclobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hc
    rw [ht t fun v hm => (hc v hm).1.1.1, ht t.succ fun v hm => (hc v hm).1.1.2, ht t.succ.succ fun v hm => (hc v hm).1.2,
      ht t.succ.succ.succ fun v hm => (hc v hm).2]; rfl
  case h_1 t1 t2 _ _ | h_2 t1 t2 _ _ =>
    have ht (t : VReg) (hn : ∀ v ∈ [VReg.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15], v ≠ t) : callerV t = true := by
      revert hn; cases t <;> decide
    simp only [vclobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hc
    rw [ht t1 fun v hm => (hc v hm).1, ht t2 fun v hm => (hc v hm).2]; rfl
  · have hn (v : VReg) (hm : v ∈ [VReg.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15]) : vdstOf i ≠ some v :=
      vdstOf_ne_of_vclobbers (hc v hm)
    split <;> first | rfl | (rename_i e; exact absurd e (hn _ (by decide)))

/-- `VOp.dst`, with its cases closed (`inline_match%`). -/
def vopDstK : VOp → VReg := inline_match% VG.AArch64.VOp.dst

theorem vopDstK_eq (op : VOp) : vopDstK op = op.dst := by cases op <;> rfl

/-- `sideI`, the instruction first: one match. -/
def sideFn : Instr → RegSet Reg → RegSet VReg → Bool
  | .msrDitImm _ => fun _ _ => false
  | .ldp t1 t2 _ _ | .ldp32 t1 t2 _ _ | .ldpSp t1 t2 _ => fun g _ => !(t1.isFp || t2.isFp) && (!g.mem t1 && !g.mem t2)
  | .ldpPost t1 t2 n _ => fun g _ => !(t1.isFp || t2.isFp || n.isFp) && (!g.mem t1 && !g.mem t2 && !g.mem n)
  | .sturFp | .ldurFp | .strLrPre _ => fun _ _ => false
  | .popPair t1 t2 _ | .ldrPost _ t1 t2 _ => fun g _ => !(t1.isFp || t2.isFp) && (!g.mem t1 && !g.mem t2)
  | .pushPair t1 t2 _ => fun _ _ => !(t1.isFp || t2.isFp)
  | .vop op => fun _ v => !v.mem (vopDstK op)
  | .ldrq d .. | .ldurq d .. | .ldrd d .. | .fmovDX d _ | .ldrqTbl d ..
  | .ldrdR d .. | .ld1 d _ | .fmovSW d _ => fun _ v => !v.mem d
  | .ldpq t1 t2 _ _ => fun _ v => !v.mem t1 && !v.mem t2
  | .ldpqPost t1 t2 n _ => fun g v => (!n.isFp && !g.mem n) && (!v.mem t1 && !v.mem t2)
  | .ld1Post t n | .ldrdPost t n _ | .ld1PostR t n _ | .ld1rPost t n => fun g v => (!n.isFp && !g.mem n) && !v.mem t
  | .ld1x4 t _ => fun _ v => !v.mem t && !v.mem t.succ && !v.mem t.succ.succ && !v.mem t.succ.succ.succ
  | .ld1x4Post t n => fun g v => (!n.isFp && !g.mem n) &&
    (!v.mem t && !v.mem t.succ && !v.mem t.succ.succ && !v.mem t.succ.succ.succ)
  | i => match dstOf i with
    | some d => fun g _ => !d.isFp && !g.mem d
    | none => fun _ _ => true

/-- `sideFn`, with its cases closed (`inline_match%`). -/
def sideFnK : Instr → RegSet Reg → RegSet VReg → Bool := inline_match% VG.AArch64.Scrub.sideFn VG.AArch64.dstOf

/-- What a function's cleanup needs of an instruction (`sideI_eq`): it writes
neither PSTATE.DIT nor the frame pointer, and none of the registers `g` and
`v`. The kernel evaluates it at every instruction of the code: it is one match, with its cases closed. -/
def sideI (g : RegSet Reg) (v : RegSet VReg) (i : Instr) : Bool := sideFnK i g v

theorem sideI_eq (g : RegSet Reg) (v : RegSet VReg) (i : Instr) :
    sideI g v i = (!i.writesDit && keeps g i && vkeeps v i) := by
  cases i <;> first
    | rfl
    | exact (Bool.and_true _).symm
    | exact ((Bool.and_true _).trans (Bool.and_true _)).symm
    | (rename_i op; show (!v.mem (vopDstK op)) = !v.mem op.dst; rw [vopDstK_eq])

/-- Code that never writes PSTATE.DIT, nor uses the frame pointer, meets
`FpSafe`. -/
theorem _root_.VG.AArch64.fpSafe_of_noDit {c : Prog isa} {k : Contract isa}
    (h : c.all (fun i => !i.writesDit) = true) : FpSafe isa c k := fpSafe_of_instrs (usesFp_of_noDit h)

/-- `recAll p c` (`c.allInstrs p`, the instructions of frame records apart), of
code that calls nothing indirectly. Only the kernel evaluates it
(`Code.allInstrs`). -/
noncomputable def sideAll (p : Instr → Bool) : Prog isa → Bool
  | .block is => Code.allInstrs p (.block is : Prog isa)
  | .seq a b => sideAll p a && sideAll p b
  | .ite _ t e => sideAll p t && sideAll p e
  | .loop b _ => sideAll p b
  | .call _ b => sideAll p b
  | .frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) c) (.popPair .x29 .x30 16) => sideAll p c
  | .frame i b j => p i && sideAll p b && p j
  | .icall .. => false

kernel_fn sideAll fun i => !i.writesDit

theorem sideAll_framed {p : Instr → Bool} (c : Prog isa) : sideAll p (Impl.Frame.AArch64.framed c) = sideAll p c := by
  rw [Impl.Frame.AArch64.framed, sideAll]

theorem recAll_framed {p : Instr → Bool} (c : Prog isa) : recAll p (Impl.Frame.AArch64.framed c) = recAll p c := by
  rw [Impl.Frame.AArch64.framed, recAll]

theorem recAll_of_sideAll {p : Instr → Bool} {c : Prog isa} (hc : sideAll p c = true) :
    recAll p c = true := by
  fun_induction sideAll p c with
  | case1 is => exact hc
  | case2 a b iha ihb | case3 _ a b iha ihb =>
    rw [Bool.and_eq_true] at hc; rw [recAll, Bool.and_eq_true]; exact ⟨iha hc.1, ihb hc.2⟩
  | case4 _ _ ih | case5 _ _ ih | case6 _ ih => rw [recAll]; exact ih hc
  | case7 _ _ _ hn ih =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    rw [recAll, Bool.and_eq_true, Bool.and_eq_true]
    · exact ⟨⟨hc.1.1, ih hc.1.2⟩, hc.2⟩
    · exact hn
  | case8 => cases hc

theorem sideAll_frame {p : Instr → Bool} {i j : Instr} {b : Prog isa} (hi : p i = true) (hb : sideAll p b = true)
    (hj : p j = true) : sideAll p (.frame i b j) = true := by
  unfold sideAll
  split <;> rename_i e <;> cases e
  · exact (Bool.and_eq_true_iff.mp hb).2
  · rw [hi, hb, hj]; rfl

theorem sideAll_mono {p q : Instr → Bool} (h : ∀ i, p i = true → q i = true) {c : Prog isa}
    (hc : sideAll p c = true) : sideAll q c = true := by
  fun_induction sideAll p c with
  | case1 is =>
    rw [Code.allInstrs_eq, List.all_eq_true] at hc
    rw [sideAll, Code.allInstrs_eq, List.all_eq_true]
    exact fun i hi => h i (hc i hi)
  | case2 a b iha ihb | case3 _ a b iha ihb =>
    rw [Bool.and_eq_true] at hc; rw [sideAll, Bool.and_eq_true]; exact ⟨iha hc.1, ihb hc.2⟩
  | case4 _ _ ih | case5 _ _ ih | case6 _ ih => rw [sideAll]; exact ih hc
  | case7 _ _ _ hn ih =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    rw [sideAll, Bool.and_eq_true, Bool.and_eq_true]
    · exact ⟨⟨h _ hc.1.1, ih hc.1.2⟩, h _ hc.2⟩
    · exact hn
  | case8 => cases hc

/-- `sideI` of fewer registers. -/
theorem sideI_mono {g g' : List Reg} {v v' : List VReg} (hg : ∀ q, q ∈ g' → q ∈ g)
    (hv : ∀ w, w ∈ v' → w ∈ v) {i : Instr}
    (h : sideI (RegSet.ofList g) (RegSet.ofList v) i = true) :
    sideI (RegSet.ofList g') (RegSet.ofList v') i = true := by
  simp only [sideI_eq, Bool.and_eq_true] at h ⊢
  refine ⟨⟨h.1.1, ?_⟩, ?_⟩
  · have h2 := h.1.2
    rw [keeps_ofList, List.all_eq_true] at h2 ⊢
    exact fun q hq => h2 q (hg q hq)
  · have h3 := h.2
    rw [vkeeps_ofList, List.all_eq_true] at h3 ⊢
    exact fun w hw => h3 w (hv w hw)

/-- What neither of two lists has, of a list: it is not in the part of the
list that either has. -/
private theorem kept_union {α : Type} [BEq α] [LawfulBEq α] {l a b : List α} {q : α}
    (h : q ∈ l.filter fun q => !(l.filter fun q => a.contains q || b.contains q).contains q) :
    (q ∈ l.filter fun q => !a.contains q) ∧ (q ∈ l.filter fun q => !b.contains q) := by
  obtain ⟨hq, hn⟩ := List.mem_filter.mp h
  have hab : (a.contains q || b.contains q) = false := by
    cases hab : (a.contains q || b.contains q) with
    | false => rfl
    | true =>
      rw [List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hq, hab⟩)] at hn
      exact absurd hn (by decide)
  rw [Bool.or_eq_false_iff] at hab
  exact ⟨List.mem_filter.mpr ⟨hq, by rw [hab.1]; rfl⟩, List.mem_filter.mpr ⟨hq, by rw [hab.2]; rfl⟩⟩

theorem keptG_union_left {a b : Clear} {q : Reg} (h : q ∈ keptG (a.union b)) : q ∈ keptG a :=
  (kept_union h).1

theorem keptG_union_right {a b : Clear} {q : Reg} (h : q ∈ keptG (a.union b)) : q ∈ keptG b :=
  (kept_union h).2

theorem keptV_union_left {a b : Clear} {w : VReg} (h : w ∈ keptV (a.union b)) : w ∈ keptV a := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (kept_union h).1
  · exact List.mem_append_right _ (kept_union h).1

theorem keptV_union_right {a b : Clear} {w : VReg} (h : w ∈ keptV (a.union b)) : w ∈ keptV b := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (kept_union h).2
  · exact List.mem_append_right _ (kept_union h).2

/-- What the cleanup of a function that calls `c` needs of `c`, for the
registers `cl` it states it writes: every instruction of `c` writes, of the
registers the calling convention does not preserve, only those of `cl`, and
no PSTATE.DIT, and `c` calls nothing indirectly. An implementation proves it
once, where it is defined; the kernel evaluates it there. -/
noncomputable def calleeSide (c : Prog isa) (cl : Clear) : Bool :=
  sideAll (sideI (RegSet.ofList (keptG cl)) (RegSet.ofList (keptV cl))) c

/-- A function's own instructions, with the union of its registers and
those of what it calls. -/
theorem sideAll_union_left {a b : Clear} {c : Prog isa} (h : calleeSide c a = true) :
    calleeSide c (a.union b) = true :=
  sideAll_mono (fun _ => sideI_mono (fun _ => keptG_union_left) (fun _ => keptV_union_left)) h

/-- The instructions of what a function calls, with the union. -/
theorem sideAll_union_right {a b : Clear} {c : Prog isa} (h : calleeSide c b = true) :
    calleeSide c (a.union b) = true :=
  sideAll_mono (fun _ => sideI_mono (fun _ => keptG_union_right) (fun _ => keptV_union_right)) h

end VG.AArch64.Scrub
