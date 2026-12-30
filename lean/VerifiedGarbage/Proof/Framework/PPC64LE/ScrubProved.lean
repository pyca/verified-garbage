module

public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubWiped
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Framework.CodeWalk
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd

/-!
# The cleanup's theorems (PPC64LE)

The theorems a registration binds (`verified := …`), about a function's code
as emitted, where its cleanup clears registers alone
(`Impl.Scrub.PPC64LE.scrubAll rb cl`):

* `verifiedScrubbedAll` covers code that uses no stack;
* `verifiedScrubbedWiped` covers code that wipes its own frame.

`sharedScrubbedAll` (`ScrubShared.lean`) covers code that uses the stack.

The registers the cleanup clears are literals in `Impl/`. What it needs of
the code is one Boolean (`scrubSide`, `wipedSide`), which the proof module
gives by `lit_decide`, so the kernel checks it when that module is built.
-/

@[expose] public section

open VG.Impl.Scrub.PPC64LE VG.Impl.StackScratch.PPC64LE

namespace VG.PPC64LE.Scrub

instance : RegIdx VReg := ⟨VReg.ctorIdx, fun {a b} h => by
  rw [← VReg.ofNat_ctorIdx a, h, VReg.ofNat_ctorIdx]⟩

instance : RegIdx FReg := ⟨FReg.ctorIdx, fun {a b} h => by
  rw [← FReg.ofNat_ctorIdx a, h, FReg.ofNat_ctorIdx]⟩

/-- `Clear.WF`, as a Boolean. -/
def wfB (cl : Clear) : Bool := (!cl.ca || cl.r0) && cl.gs.all scratchRegs.contains

theorem wf_of_wfB {cl : Clear} (h : wfB cl = true) : cl.WF := by
  simp only [wfB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem] at h
  exact ⟨fun hc => h.1.resolve_left (by rw [hc]; decide), h.2⟩

/-- The general-purpose registers the tail leaves as the code left them: the
volatile ones `cl` does not zero, and `r3` unless `cl.r3`. -/
def keptG (cl : Clear) : List Reg :=
  ((Reg.r0 :: scratchRegs).filter fun r => !((r == .r0 && cl.r0) || cl.gs.contains r)) ++
    (if cl.r3 then [] else [.r3])

/-- The vector registers the tail leaves as the code left them. -/
def keptV (cl : Clear) : List VReg := vregs.filter fun v => !cl.vs.contains v

/-- The vector-scalar registers the tail leaves as the code left them. -/
def keptF (cl : Clear) : List FReg := fregs.filter fun f => !cl.fs.contains f

/-- `VOp.dst`, with its cases closed (`inline_match%`). -/
def vopDstK : VOp → VReg := inline_match% VG.PPC64LE.VOp.dst

theorem vopDstK_eq (op : VOp) : vopDstK op = op.dst := by cases op <;> rfl

/-- `sideI`, the instruction first: one match. -/
def sideFn : Instr → RegSet Reg → RegSet VReg → RegSet FReg → Bool → Bool
  | .addc d .. | .adde d .. | .addze d _ | .subc d .. | .sube d .. => fun g _ _ ca => !g.mem d && ca
  | .vop op => fun _ v _ _ => !v.mem (vopDstK op)
  | .lxvd2x d .. | .lxvd2xTbl d .. | .mtvsrd d _ => fun _ v _ _ => !v.mem d
  | .xxlogic _ (.v d) .. => fun _ v _ _ => !v.mem d
  | .xxlogic _ (.f d) .. => fun _ _ f _ => !f.mem d
  | i => match dstOf i with
    | some d => fun g _ _ _ => !g.mem d
    | none => fun _ _ _ _ => true

/-- `sideFn`, with its cases closed (`inline_match%`). -/
def sideFnK : Instr → RegSet Reg → RegSet VReg → RegSet FReg → Bool → Bool :=
  inline_match% VG.PPC64LE.Scrub.sideFn VG.PPC64LE.dstOf

/-- Instruction `i` writes none of the registers `g`, `v` and `f`, nor CA
unless `ca` (`sideI_eq`). The kernel evaluates it at every instruction of the
code: it is one match, with its cases closed. -/
def sideI (g : RegSet Reg) (v : RegSet VReg) (f : RegSet FReg) (ca : Bool) (i : Instr) : Bool :=
  sideFnK i g v f ca

theorem sideI_eq (g : RegSet Reg) (v : RegSet VReg) (f : RegSet FReg) (ca : Bool) (i : Instr) :
    sideI g v f ca i =
    ((match dstOf i with
      | none => true
      | some r => !g.mem r) &&
    (match vdstOf i with
      | none => true
      | some w => !v.mem w) &&
    (match fdstOf i with
      | none => true
      | some w => !f.mem w) &&
    (ca || !writesCa i)) := by
  cases i
  case xxlogic op d n m => cases d <;> cases ca <;> simp [sideI, sideFnK, dstOf, vdstOf, fdstOf, writesCa]
  all_goals first
    | (rename_i op; show (!v.mem (vopDstK op)) = _; rw [vopDstK_eq]
       cases ca <;> simp [dstOf, vdstOf, fdstOf, writesCa])
    | (cases ca <;> simp [sideI, sideFnK, dstOf, vdstOf, fdstOf, writesCa])

/-- `writesCa`, with its cases closed (`inline_match%`). -/
def writesCaK : Instr → Bool := inline_match% VG.PPC64LE.writesCa

theorem writesCaK_eq (i : Instr) : writesCaK i = writesCa i := by cases i <;> rfl

/-! ## The checks the kernel evaluates (`CodeWalk`) -/

theorem inames_walk (c : Prog isa) : CodeWalk.inames c = inames c := by
  induction c with
  | block => rfl
  | seq a b iha ihb | ite _ a b iha ihb => rw [CodeWalk.inames, inames, iha, ihb]
  | loop b _ ih | call _ b ih | frame _ b _ ih => exact ih
  | icall _ _ a b iha ihb => rw [CodeWalk.inames, inames, iha, ihb]

theorem icallFree_of_namesIn {c : Prog isa} (h : CodeWalk.namesIn [] c = true) : icallFree c = true := by
  have hn : inames c = [] := by
    rw [← inames_walk]
    exact List.eq_nil_iff_forall_not_mem.mpr fun f hf => nomatch CodeWalk.namesIn_iff.mp h f hf
  clear h
  induction c with
  | block => rfl
  | seq a b iha ihb | ite _ a b iha ihb =>
    rw [inames, List.append_eq_nil_iff] at hn
    rw [icallFree, iha hn.1, ihb hn.2, Bool.and_self]
  | loop b _ ih | call _ b ih | frame _ b _ ih => exact ih hn
  | icall i n b nx => cases hn

/-- `c.ppc64leDepth`. Only the kernel evaluates it. -/
noncomputable def depthK (c : Prog isa) : Nat := CodeWalk.depth frameBytes 0 c

theorem depthK_eq (c : Prog isa) : depthK c = c.ppc64leDepth := by
  unfold depthK
  induction c with
  | block => rfl
  | seq a b iha ihb => rw [CodeWalk.depth_seq, Code.ppc64leDepth, iha, ihb]
  | ite _ a b iha ihb => rw [CodeWalk.depth_ite, Code.ppc64leDepth, iha, ihb]
  | icall _ _ a b iha ihb => rw [CodeWalk.depth_icall, Code.ppc64leDepth, iha, ihb, Nat.add_zero]
  | loop b _ ih => exact ih
  | call _ b ih => exact ih
  | frame i b _ ih => rw [CodeWalk.depth_frame, Code.ppc64leDepth, ih]

/-- Code `c` (callees included) writes no register the tail with `cl` leaves
as it is, the link registers among them if `c` calls: `Clear.Keeps`, as one
pass over the instructions with the registers as bit masks (`RegSet`); and it
calls indirectly only functions of `N`. Only the kernel evaluates it
(`Code.allInstrs`). When the tail clears every register, only writes to CA can
matter. -/
noncomputable def keepsB (c : Prog isa) (cl : Clear) (N : List String) : Bool :=
  if keptG cl = [] ∧ keptV cl = [] ∧ keptF cl = [] then
    Bool.rec (CodeWalk.sideAll (fun i => !writesCaK i) N c) (CodeWalk.namesIn N c) cl.ca
  else
    CodeWalk.sideAll (sideI (RegSet.ofList (keptG cl)) (RegSet.ofList (keptV cl)) (RegSet.ofList (keptF cl))
      cl.ca) N c &&
      (callFree c || linkRegs.all fun r => !(keptG cl).contains r)

private theorem keepsB_eq (c : Prog isa) (cl : Clear) (N : List String) : keepsB c cl N =
    ((c.allInstrs (sideI (RegSet.ofList (keptG cl)) (RegSet.ofList (keptV cl)) (RegSet.ofList (keptF cl))
      cl.ca) &&
      (inames c).all fun f => decide (f ∈ N)) &&
      (callFree c || linkRegs.all fun r => !(keptG cl).contains r)) := by
  unfold keepsB
  split
  · rename_i h
    obtain ⟨hg, hv, hf⟩ := h
    rw [hg, hv, hf]
    have empty : sideI (RegSet.ofList ([] : List Reg)) (RegSet.ofList ([] : List VReg))
        (RegSet.ofList ([] : List FReg)) cl.ca = fun i => cl.ca || !writesCa i := by
      funext i
      cases hd : dstOf i <;> cases hvec : vdstOf i <;> cases hfd : fdstOf i <;>
        simp [sideI_eq, hd, hvec, hfd, RegSet.ofList, RegSet.mem, RegSet.empty]
    rw [empty]
    cases cl.ca
    · rw [show (Bool.rec (CodeWalk.sideAll (fun i => !writesCaK i) N c) (CodeWalk.namesIn N c) false : Bool) =
        CodeWalk.sideAll (fun i => !writesCaK i) N c from rfl, CodeWalk.sideAll_eq, inames_walk]
      simp [Code.allInstrs_eq, linkRegs, writesCaK_eq]
    · rw [show (Bool.rec (CodeWalk.sideAll (fun i => !writesCaK i) N c) (CodeWalk.namesIn N c) true : Bool) =
        CodeWalk.namesIn N c from rfl, CodeWalk.namesIn_eq, inames_walk]
      simp [Code.allInstrs_eq, linkRegs]
  · rw [CodeWalk.sideAll_eq, inames_walk]

theorem keeps_of_keepsB {c : Prog isa} {cl : Clear} {N : List String} (h : keepsB c cl N = true) : cl.Keeps c := by
  simp only [keepsB_eq, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hi, -⟩, hl⟩ := h
  have hall : ∀ i ∈ instrs c, (∀ r ∈ keptG cl, dstOf i ≠ some r) ∧ (∀ w ∈ keptV cl, vdstOf i ≠ some w) ∧
      (cl.ca = false → writesCa i = false) ∧ (∀ w ∈ keptF cl, fdstOf i ≠ some w) := by
    intro i hi'
    have h1 := List.all_eq_true.mp ((Code.allInstrs_eq _ c).symm.trans hi) i hi'
    simp only [sideI_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1
    obtain ⟨⟨⟨hg, hv⟩, hf⟩, hca⟩ := h1
    refine ⟨fun r hr he => ?_, fun w hw he => ?_, fun hc => ?_, fun w hw he => ?_⟩
    · rw [he] at hg
      have hm : (RegSet.ofList (keptG cl)).mem r = true := RegSet.mem_ofList.mpr hr
      dsimp only at hg
      rw [hm] at hg; cases hg
    · rw [he] at hv
      have hm : (RegSet.ofList (keptV cl)).mem w = true := RegSet.mem_ofList.mpr hw
      dsimp only at hv
      rw [hm] at hv; cases hv
    · rcases hca with hca | hca
      · rw [hc] at hca; cases hca
      · exact hca
    · rw [he] at hf
      have hm : (RegSet.ofList (keptF cl)).mem w = true := RegSet.mem_ofList.mpr hw
      dsimp only at hf
      rw [hm] at hf; cases hf
  have hlink : ∀ r ∈ keptG cl, callFree c = true ∨ r ∉ linkRegs := by
    intro r hr
    rcases hl with hl | hl
    · exact .inl hl
    · refine .inr fun hrl => ?_
      have := List.all_eq_true.mp hl r hrl
      rw [Bool.not_eq_true'] at this
      exact absurd (List.contains_iff_mem.mpr hr) (by rw [this]; exact Bool.false_ne_true)
  have hgk : ∀ r ∈ keptG cl, ∀ s t u, Exec isa c s t u → u.gpr r = s.gpr r := fun r hr s t u e =>
    Exec.gpr_of (fun i hi' => (hall i hi').1 r hr) e (hlink r hr)
  intro s t u he
  refine ⟨fun r h3 hv hz => hgk r (List.mem_append_left _ (List.mem_filter.mpr ⟨?_, ?_⟩)) s t u he,
    fun h3 => hgk .r3 (List.mem_append_right _ (by rw [h3]; exact List.mem_singleton.mpr rfl)) s t u he,
    fun v hv => (Exec.vpr_ca he).1 v fun i hi' => (hall i hi').2.1 v (List.mem_filter.mpr ⟨?_, ?_⟩),
    fun hc => (Exec.vpr_ca he).2 fun i hi' => (hall i hi').2.2.1 hc,
    fun f hf => Exec.fsr (fun i hi' => (hall i hi').2.2.2 f (List.mem_filter.mpr ⟨?_, ?_⟩)) he⟩
  · rcases hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hv
  · rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hc
    rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    exact hz hc
  · cases v <;> simp [vregs]
  · simpa using hv
  · cases f <;> simp [fregs]
  · simpa using hf

theorem inames_of_keepsB {c : Prog isa} {cl : Clear} {N : List String} (h : keepsB c cl N = true) :
    ∀ n ∈ inames c, n ∈ N := by
  simp only [keepsB_eq, Bool.and_eq_true] at h
  exact fun n hn => of_decide_eq_true (List.all_eq_true.mp h.1.2 n hn)

/-- What `verifiedScrubbedAll` needs of code `c` run by `scrubAll rb cl`,
with the tables `ts` (none by default): that it has no frames and calls
indirectly only functions of `ts` (`tableFns`, which with no table is that it
makes no indirect call), that the result has at most 64 bits, and that `cl`
is a `Clear` the tail can run that has every volatile register `c` may
write. -/
noncomputable def scrubSide (c : Prog isa) (rb : Nat) (cl : Clear)
    (ts : List (String × List FnTable) := []) : Bool :=
  Nat.beq (depthK c) 0 && decide (rb ≤ 64) && wfB cl && keepsB c cl (tableFns ts) && (cl.r3 || rb != 32)

/-- `r`'s code, scrubbed of the registers stated, is verified against `r`'s
contract and returns without secret residue. The functions it calls
indirectly have the same addresses in two runs that agree on what is
public. -/
private theorem scrubAll_ok {api : Api} (r : Unscrubbed api target) {cl : Clear}
    (hs : scrubSide r.code (retBitsOf r) cl r.tables = true) (hpost : PostOut r.contract (retBitsOf r)) :
    Verified target (scrubAll (retBitsOf r) cl r.code) r.contract ∧
      NoResidue (scrubAll (retBitsOf r) cl r.code) r.contract (retBitsOf r) := by
  simp only [scrubSide, Bool.and_eq_true, decide_eq_true_eq, depthK_eq, Nat.beq_eq] at hs
  obtain ⟨⟨⟨⟨hd, hrb⟩, hwf⟩, hk⟩, -⟩ := hs
  obtain ⟨pre, post, leak, e⟩ := r.ofSig
  have hv := r.verified
  have hp := hpost
  unfold retBitsOf at hrb hp ⊢
  rw [e] at hv hp ⊢
  have hrb' := hrb
  exact Verified.scrubOf (ScrubAbi.of r.consts api.sig r.tables) hv (wf_of_wfB hwf) (keeps_of_keepsB hk) hrb' hp
    (Verified.agreeFrameless hv hd fun s₁ s₂ hp n hn => tables_pub_syms (contract_pub hp) n (inames_of_keepsB hk n hn))

/-- What `verifiedScrubbedWiped` needs of code `c` that is
`withStackScratchWiped bytes reg words body`: that the frame is one
`withStackScratchWiped` can push, that its wipe covers the frame's region
and the body has no frames and makes no indirect call, that the result has at most 64 bits,
and that `cl` is a `Clear` the tail can run that has
every volatile register `c` may write. -/
noncomputable def wipedSide (c body : Prog isa) (bytes words rb : Nat) (cl : Clear) : Bool :=
  decide (32 < bytes) && decide (bytes < 4096) && bytes % 16 == 0 && 8 * words == bytes - 32 &&
    CodeWalk.namesIn [] body && Nat.beq (depthK body) 0 && decide (rb ≤ 64) && wfB cl && keepsB c cl [] &&
    (cl.r3 || rb != 32)

/-- `r`'s code, followed by the clearing of the registers stated alone, is
verified against `r`'s contract and returns without secret residue. -/
private theorem scrubWiped_ok {api : Api} (r : Unscrubbed api target) {bytes : Nat} {reg : Reg} {words : Nat}
    {body : Prog isa} {cl : Clear} (hc : r.code = withStackScratchWiped bytes reg words body)
    (hs : wipedSide r.code body bytes words (retBitsOf r) cl = true) (hst : bytes ≤ r.stack)
    (hpost : PostOut r.contract (retBitsOf r)) :
    Verified target (.seq r.code (scrubTail (retBitsOf r) cl)) r.contract ∧
      NoResidue (.seq r.code (scrubTail (retBitsOf r) cl)) r.contract (retBitsOf r) := by
  simp only [wipedSide, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, depthK_eq, Nat.beq_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hw⟩, hic⟩, hd⟩, hrb⟩, hwf⟩, hk⟩, -⟩ := hs
  have hic := icallFree_of_namesIn hic
  have sh : WipedShape r.code r.stack := ⟨bytes, reg, words, body, hc, ⟨hB1, hB2, hB3⟩, hw, hic, hd, hst⟩
  obtain ⟨pre, post, leak, e⟩ := r.ofSig
  have hv := r.verified
  have hp := hpost
  unfold retBitsOf at hrb hp ⊢
  rw [e] at hv hp ⊢
  have hrb' := hrb
  have hA := ScrubAbi.of r.consts api.sig r.tables
  exact Verified.scrubOf hA hv (wf_of_wfB hwf) (keeps_of_keepsB hk) hrb' hp (WipedShape.agree hA hv sh)

/-- `r`'s code, then the clearing of the registers `cl`, which fixes `r3`
wherever the result has 32 bits, returns its result as ELFv2 requires. -/
private theorem retAbi_scrub {api : Api} (r : Unscrubbed api target) {cl : Clear}
    (hcl : (cl.r3 || retBitsOf r != 32) = true) (hgs : ∀ g ∈ cl.gs, g ∈ scratchRegs) :
    RetAbi target (.seq r.code (scrubTail (retBitsOf r) cl)) r.contract := by
  refine retAbi_of_fixA (rb := retBitsOf r) (fun f hf => ?_) (fun h32 s t s' _ he => ?_)
  · obtain ⟨pre, post, leak, e⟩ := r.ofSig
    rw [e] at hf
    exact retBits_of_retExt (ScrubAbi.of r.consts api.sig r.tables) hf
  · have hc : cl.r3 = true := by simpa [h32] using hcl
    cases he with | seq _ ht =>
    exact scrubTail_r3 hc (fun h => absurd (hgs _ h) (by decide)) ht

/-! ## The theorems a registration binds

`rb` is an argument, so that the hypotheses are stated with it and not with
a projection of `r`; `hb` ties it to `r`'s result. -/

/-- `r`'s code, which has no frames, with its cleanup (`scrubAll rb cl`)
meets `r`'s contract in constant time and returns without secret residue. -/
theorem verifiedScrubbedAll {api : Api} (r : Unscrubbed api target) (cl : Clear) {rb : Nat}
    (hpost : PostOut r.contract rb) (hs : scrubSide r.code rb cl r.tables = true)
    (hb : retBitsOf r = rb := by rfl) :
    VerifiedScrubbed target (scrubAll rb cl r.code) r.contract rb := by
  subst hb
  have h := scrubAll_ok r hs hpost
  simp only [scrubSide, Bool.and_eq_true] at hs
  exact ⟨h.1, h.2, retAbi_scrub r hs.2 (wf_of_wfB hs.1.1.2).gs,
    Code.fpSafe_of_forall (fun _ => rfl) _⟩

/-- `verifiedScrubbedAll`, of code that wipes its own frame
(`withStackScratchWiped bytes reg words body`, with no frame inside it). -/
theorem verifiedScrubbedWiped {api : Api} (r : Unscrubbed api target) (bytes : Nat) (reg : Reg)
    (words : Nat) (body : Prog isa) (cl : Clear) {rb : Nat}
    (hc : r.code = withStackScratchWiped bytes reg words body) (hpost : PostOut r.contract rb)
    (hs : wipedSide r.code body bytes words rb cl = true)
    (hst : bytes ≤ r.stack := by first | decide | (dsimp only; decide)) (hb : retBitsOf r = rb := by rfl) :
    VerifiedScrubbed target (scrubAll rb cl r.code) r.contract rb := by
  subst hb
  have h := scrubWiped_ok r hc hs hst hpost
  simp only [wipedSide, Bool.and_eq_true] at hs
  exact ⟨h.1, h.2, retAbi_scrub r hs.2 (wf_of_wfB hs.1.1.2).gs,
    Code.fpSafe_of_forall (fun _ => rfl) _⟩

end VG.PPC64LE.Scrub
