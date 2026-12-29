module

public import VerifiedGarbage.TCB.X86.Isa
public import VerifiedGarbage.Proof.Framework.FpWalk
public import VerifiedGarbage.Proof.Framework.InlineMatch

/-!
# What a function's cleanup needs of the code it calls, as Booleans (x86, 32-bit)

The cleanup of a function on x86 (`Impl.Scrub.X86.scrubAll`, whose theorem
is `X86.Scrub.verifiedScrubbedAll`, `Proof/Framework/X86/ScrubProved.lean`) needs of its code, callees included,
that it has no MMX instruction (`Instr.isMmx`), makes no indirect call
(`noIcall`), and uses at most the stack it zeroes (`stackUse`). Its tail
clears every register a callee may change whatever the code, so nothing is
needed of the registers the code writes.

These hold of a function and of the code it calls separately: an
implementation that several functions call, a variant
(`Proof/Variants/<Iface>/X86.lean`), proves its part once, where it is
defined (`calleeOk`, by `lit_decide`, with the stack it states), and a
function that calls it proves the rest of its own code, whatever the
implementation (`X86.Scrub.scrubFSide_of_fill`,
`Proof/Framework/X86/ScrubCall.lean`).

These are definitions on code only, for the modules that state an
implementation's facts without the proofs about the cleanup.
-/

@[expose] public section

namespace VG.X86

/-- An MMX instruction, or the push or pop of an MMX frame. -/
def Instr.isMmx : Instr → Bool
  | .mop _ | .mmxStore .. | .mmxEnter | .emms => true
  | _ => false

/-- `Instr.isMmx`, with its cases closed (`inline_match%`). -/
def Instr.isMmxK : Instr → Bool := inline_match% VG.X86.Instr.isMmx

theorem Instr.isMmxK_eq (i : Instr) : i.isMmxK = i.isMmx := by cases i <;> rfl

theorem Instr.isMmxK_fn : (fun i : Instr => !i.isMmxK) = fun i => !i.isMmx :=
  funext fun i => by rw [Instr.isMmxK_eq]

/-- An instruction that does not write `ebp`. -/
def Instr.leavesFp : Instr → Bool
  | .symPush d _ | .mcdtEnter d | .allocDyn _ d _ | .mov d _ | .alu _ d _ | .shift _ d _ | .bswap d | .movzx8 d _
  | .pop d _ | .imul3 d .. | .movdX d _ => match d with
    | .ebp => false
    | _ => true
  | _ => true

/-- `Instr.leavesFp`, with its cases closed (`inline_match%`). -/
def Instr.leavesFpK : Instr → Bool := inline_match% VG.X86.Instr.leavesFp

theorem Instr.leavesFpK_dst {i : Instr} (h : i.leavesFpK = true) : i.dst ≠ some .ebp := by
  cases i <;> simp only [Instr.dst, ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq] <;>
    rintro rfl <;> cases h

/-- `c`, and the functions it calls, change `ebp` only to save and set it in a frame record: the test of
`Code.fpSafe` (`fpSafe_of_fpOk`). Only the kernel evaluates it. -/
noncomputable def fpOk (c : Prog isa) (first : Bool := false) : Bool :=
  CodeWalk.fpWalk Instr.leavesFpK isa.setsFp isa.savesFp c first

/-- A block that never writes `ebp`. -/
theorem fpOk_block {is : List Instr} (h : ∀ i ∈ is, i.leavesFpK = true ∧ isa.savesFp i = false) :
    fpOk (.block is) = true := CodeWalk.fpWalk_of_instrs h

/-- Code in a frame that saves no frame record. -/
theorem fpOk_frame {i j : Instr} {b : Prog isa} (h : fpOk b = true)
    (hi : (i.leavesFpK && !isa.savesFp i && (j.leavesFpK && !isa.savesFp j)) = true := by rfl) :
    fpOk (.frame i b j) = true := CodeWalk.fpWalk_frame_of h hi

theorem fpOk_ite {c : Cond} {a b : Prog isa} : fpOk (.ite c a b) = (fpOk a && fpOk b) :=
  CodeWalk.fpWalk_ite.trans (Bool.true_and _)

theorem fpOk_loop {c : Cond} {b : Prog isa} : fpOk (.loop b c) = fpOk b := CodeWalk.fpWalk_loop.trans (Bool.true_and _)

theorem fpOk_call {n : String} {b : Prog isa} : fpOk (.call n b) = fpOk b := CodeWalk.fpWalk_call.trans (Bool.true_and _)

theorem fpOk_seq {a b : Prog isa} {f : Bool} : fpOk (.seq a b) f = (fpOk a f && fpOk b) := CodeWalk.fpWalk_seq

/-- `Instr.leavesFp` and no MMX instruction, in one `match`. -/
def Instr.leavesFpMmx : Instr → Bool
  | .symPush d _ | .mcdtEnter d | .allocDyn _ d _ | .mov d _ | .alu _ d _ | .shift _ d _ | .bswap d | .movzx8 d _
  | .pop d _ | .imul3 d .. | .movdX d _ => match d with
    | .ebp => false
    | _ => true
  | .mop _ | .mmxStore .. | .mmxEnter | .emms => false
  | _ => true

/-- `Instr.leavesFpMmx`, with its cases closed (`inline_match%`). -/
def Instr.leavesFpMmxK : Instr → Bool := inline_match% VG.X86.Instr.leavesFpMmx

theorem Instr.leavesFpMmxK_eq (i : Instr) : i.leavesFpMmxK = (i.leavesFpK && !i.isMmxK) := by
  cases i <;> first | rfl | (rename Reg => d; cases d <;> rfl) | (rename_i d _ _; cases d <;> rfl)

/-- `c` leaves the frame pointer to frame records (`fpOk`), has no MMX instruction and calls indirectly only
functions of `N`, in one walk (`sideOk_eq`). Only the kernel evaluates it. -/
noncomputable def sideOk (N : List String) (c : Prog isa) : Bool :=
  CodeWalk.fpSide Instr.leavesFpMmxK (fun i => !i.isMmxK) isa.setsFp isa.savesFp N c false

theorem sideOk_eq (N : List String) (c : Prog isa) :
    sideOk N c = (fpOk c && CodeWalk.sideAll (fun i => !i.isMmxK) N c) := CodeWalk.fpSide_eq Instr.leavesFpMmxK_eq c

/-- `c`, and the functions it calls, make no indirect call. -/
def noIcall : Prog isa → Bool
  | .block _ => true
  | .seq a b => noIcall a && noIcall b
  | .ite _ t e => noIcall t && noIcall e
  | .loop b _ => noIcall b
  | .call _ b => noIcall b
  | .frame _ b _ => noIcall b
  | .icall .. => false

/-- What the cleanup of a function that calls `c` needs of `c`, but its
stack: `c`, and the functions it calls, make no indirect call, have no
MMX instruction (`noIcall c` and `c.allInstrs (!·.isMmx)`, in one pass,
`calleeOk_iff`) and leave the frame pointer to frame records (`fpOk`). Only
the kernel evaluates it. -/
noncomputable def calleeOk (c : Prog isa) : Bool := sideOk [] c

theorem inames_nil_iff (c : Prog isa) : CodeWalk.inames c = [] ↔ noIcall c = true := by
  induction c with
  | block => simp only [CodeWalk.inames, noIcall]
  | seq a b iha ihb | ite _ a b iha ihb =>
    simp only [CodeWalk.inames, noIcall, List.append_eq_nil_iff, Bool.and_eq_true, iha, ihb]
  | loop b _ ih | call _ b ih | frame _ b _ ih => exact ih
  | icall => simp only [CodeWalk.inames, noIcall, List.cons_append, reduceCtorEq]

theorem calleeOk_iff (c : Prog isa) :
    calleeOk c = true ↔ noIcall c = true ∧ c.allInstrs (fun i => !i.isMmx) = true ∧ fpOk c = true := by
  rw [calleeOk, sideOk_eq, Bool.and_comm, Bool.and_eq_true, CodeWalk.sideAll_iff, Instr.isMmxK_fn, ← inames_nil_iff, ← and_assoc,
    and_comm (a := CodeWalk.inames c = []), List.eq_nil_iff_forall_not_mem]
  simp only [List.not_mem_nil]

end VG.X86
