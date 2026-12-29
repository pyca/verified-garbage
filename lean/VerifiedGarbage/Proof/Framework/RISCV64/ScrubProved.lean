module

public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.RISCV64.KeepFp
public import VerifiedGarbage.Proof.Framework.CodeWalk
public import VerifiedGarbage.Proof.Framework.InlineMatch
public import VerifiedGarbage.TCB.Registration

/-!
# Scrubbed code, verified (64-bit RISC-V)

The theorem a registration binds (`verified := …`) for the
cleanup of the whole frame: `verifiedScrubbedAll` states, of the code with
its cleanup, `scrubAll rb W c`, which `Impl/` defines as the function, that
it meets its contract in constant time and returns without secret residue.
The registration binds that definition and that theorem, and nothing else:
no builder, no wrapper and no side condition of its own. The selective
cleanup's, `verifiedScrubbedSel`, is in `ScrubSel.lean`.

What the cleanup needs of the code and of its stack is one Boolean
(`scrubSide`), a hypothesis the proof module gives: by the kernel's
evaluation of it (`lit_decide`) when that module is built. A fact that does
not hold is an error at the theorem.

The clearing itself needs nothing of the code on RISC-V: it wipes the
function's `W` bytes of stack (or the runs the call site states) and every
caller-saved register. `scrubSide` also asks that no instruction of the
code writes `s0`, the frame pointer (`noFp`), which the cleanup leaves
alone too (`scrubAll_noFp`).
-/

@[expose] public section

namespace VG.RISCV64.Scrub

open VG.Impl.Scrub.RISCV64

/-! ## The cleanup leaves `s0` alone

It writes only `t0`–`t2`, `a0` and the scratch registers. -/

theorem stores_noFp : ∀ k n, (stores k n).all fpFree = true
  | _, 0 => rfl
  | k, n + 1 => by simp only [stores, List.all_cons, stores_noFp (k + 1) n, Bool.and_true]; rfl

theorem storesRuns_noFp : ∀ rs, (storesRuns rs).all fpFree = true
  | [] => rfl
  | (k, n) :: rs => by simp only [storesRuns, List.all_append, stores_noFp, storesRuns_noFp rs, Bool.and_true]

theorem retFix_noFp (rb : Nat) : (retFix rb).all fpFree = true := by
  unfold retFix; split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem frameBody_noFp (b : Nat) : noFp (frameBody b) = true := by
  unfold frameBody noFp; split
  · simp only [Code.all, wipePass, List.all_append, stores_noFp, Bool.and_true, Bool.true_and]; rfl
  · simp only [Code.all, List.all_cons, stores_noFp, Bool.and_true]; rfl

theorem wipe_noFp : ∀ cs, noFp (wipe cs) = true
  | [] => rfl
  | b :: bs => by
    have h1 := frameBody_noFp b
    have h2 := wipe_noFp bs
    simp only [noFp] at h1 h2 ⊢
    simp only [wipe, Code.all, h1, h2, Bool.and_true]; rfl

theorem scrubAll_noFp {rb W : Nat} {c : Prog isa} (h : noFp c = true) : noFp (scrubAll rb W c) = true := by
  have h2 := wipe_noFp (chunks W)
  simp only [noFp] at h h2 ⊢
  simp only [scrubAll, scrubTail, Code.all, List.all_append, h, h2, retFix_noFp, Bool.true_and]
  rfl

theorem runL_noFp (k n : Nat) : noFp (runL k n) = true := by
  unfold runL noFp; split
  · simp only [Code.all, wipePass, List.all_append, stores_noFp, Bool.true_and]; rfl
  · simp only [Code.all, stores_noFp]

theorem runsL_noFp : ∀ rs, noFp (runsL rs) = true
  | [] => rfl
  | (k, n) :: rs => by
    have h1 := runL_noFp k n
    have h2 := runsL_noFp rs
    simp only [noFp] at h1 h2 ⊢
    simp only [runsL, Code.all, h1, h2, Bool.and_self]

theorem wipeSelL_noFp : ∀ fs, noFp (wipeSelL fs) = true
  | [] => rfl
  | (b, rs) :: bs => by
    have h1 := runsL_noFp rs
    have h2 := wipeSelL_noFp bs
    simp only [noFp] at h1 h2 ⊢
    simp only [wipeSelL, Code.all, h1, h2, Bool.and_true]; rfl

theorem scrubSel_noFp {rb : Nat} {fs : List (Nat × List (Nat × Nat))} {c : Prog isa} (h : noFp c = true) :
    noFp (scrubSel rb fs c) = true := by
  have h2 := wipeSelL_noFp fs
  simp only [noFp] at h h2 ⊢
  simp only [scrubSel, scrubSelBodyL, scrubTailSelL, Code.all, h, h2, retFix_noFp, Bool.and_true, Bool.true_and]
  rfl

/-! ## What the kernel evaluates of the code -/

/-- `r` is not `s0`. -/
def notS0 : Reg → Bool
  | .s0 => false
  | _ => true

/-- `fpFree`, with one match. -/
def fpFreeFn : Instr → Bool
  | .add d .. | .sub d .. | .addw d .. | .subw d .. | .sltu d .. | .mul d .. | .mulhu d ..
  | .logic _ d .. | .addi d ..
  | .addiw d .. | .logicImm _ d .. | .li d _ | .lui d _ | .shift _ _ d .. | .shiftReg _ _ d ..
  | .load _ d ..
  | .pop d | .addSp d _ | .lla d _ | .allocDyn _ d _ | .popRa d | .pushRa d => notS0 d
  | .store .. | .push _ | .alloc _ | .free _ | .freeDyn | .jalr _ | .align _ => true

/-- `fpFreeFn`, with its cases closed (`inline_match%`). -/
def fpFreeK : Instr → Bool := inline_match% VG.RISCV64.Scrub.fpFreeFn

theorem notS0_eq (r : Reg) : notS0 r = (some r != some Reg.s0) := by cases r <;> rfl

theorem fpFreeK_eq (i : Instr) : fpFreeK i = fpFree i := by
  cases i
  case pushRa r => cases r <;> rfl
  all_goals first | rfl | exact (notS0_eq _).trans (Bool.and_true _).symm

theorem all_eq (c : Prog isa) : c.allInstrs fpFreeK = noFp c := by
  rw [show fpFreeK = fpFree from funext fpFreeK_eq, noFp]
  induction c with
  | block is =>
    induction is with
    | nil => rfl
    | cons i is ih => exact congrArg (fpFree i && ·) ih
  | seq a b iha ihb | ite _ a b iha ihb => rw [Code.allInstrs, Code.all, iha, ihb]
  | loop b _ ih | call _ b ih => exact ih
  | frame i b j ih => rw [Code.allInstrs, Code.all, ih]
  | icall i _ a b iha ihb => rw [Code.allInstrs, Code.all, iha, ihb]

theorem inames_walk (c : Prog isa) : CodeWalk.inames c = inames c := by
  induction c with
  | block => rfl
  | seq a b iha ihb | ite _ a b iha ihb => rw [CodeWalk.inames, inames, iha, ihb]
  | loop b _ ih | call _ b ih | frame _ b _ ih => exact ih
  | icall _ _ a b iha ihb => rw [CodeWalk.inames, inames, iha, ihb]

/-- `Code.riscv64Depth`. Only the kernel evaluates it. -/
noncomputable def depthK (c : Prog isa) : Nat := CodeWalk.depth Instr.frameBytes 0 c

theorem depthK_eq (c : Prog isa) : depthK c = c.riscv64Depth := by
  unfold depthK
  induction c with
  | block => rfl
  | seq a b iha ihb => rw [CodeWalk.depth_seq, Code.riscv64Depth, iha, ihb]
  | ite _ a b iha ihb => rw [CodeWalk.depth_ite, Code.riscv64Depth, iha, ihb]
  | icall _ _ a b iha ihb => rw [CodeWalk.depth_icall, Code.riscv64Depth, iha, ihb, Nat.add_zero]
  | loop b _ ih => exact ih
  | call _ b ih => rw [CodeWalk.depth_call, Code.riscv64Depth, ih, Nat.add_zero]
  | frame i b _ ih => rw [CodeWalk.depth_frame, Code.riscv64Depth, ih]

/-- What `verifiedScrubbedAll` needs of code `c` scrubbed over `stack` bytes,
with the tables `ts` and a result of `rb` bits: its frames use at most
`stack` bytes, a multiple of 16 below `2 ^ 64`; it calls indirectly only
the functions of its tables; the result has at most 64 bits
(`scrubSide_eq`). The kernel walks the code once for its instructions and
its indirect calls. -/
noncomputable def scrubSide (c : Prog isa) (stack rb : Nat) (ts : List (String × List FnTable)) : Bool :=
  Nat.ble (depthK c) stack && decide (stack < 2 ^ 64) && stack % 16 == 0 &&
    CodeWalk.sideAll fpFreeK (tableFns ts) c && decide (rb ≤ 64)

theorem scrubSide_eq (c : Prog isa) (stack rb : Nat) (ts : List (String × List FnTable)) :
    scrubSide c stack rb ts =
      (decide (c.riscv64Depth ≤ stack) && decide (stack < 2 ^ 64) && stack % 16 == 0 && tablesCall c ts &&
        decide (rb ≤ 64) && noFp c) := by
  rw [scrubSide, depthK_eq, CodeWalk.sideAll_eq, all_eq, inames_walk, tablesCall,
    show Nat.ble c.riscv64Depth stack = decide (c.riscv64Depth ≤ stack) from by
      rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]]
  ac_rfl

theorem of_scrubSide {c : Prog isa} {stack rb : Nat} {ts : List (String × List FnTable)}
    (h : scrubSide c stack rb ts = true) :
    c.riscv64Depth ≤ stack ∧ stack < 2 ^ 64 ∧ stack % 16 = 0 ∧ tablesCall c ts = true ∧ rb ≤ 64 ∧
      noFp c = true := by
  simp only [scrubSide_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## The cleanup as part of the code

The theorems a registration binds (`verified := …`): of the code
as emitted, its body and then its cleanup (`scrubAll rb W c`; `scrubSel rb fs c`,
`ScrubSel.lean`), which `Impl/` defines as the function with the stack
`W` and the result's bits `rb` as literals. Each takes
what the cleanup needs of the code as a hypothesis, which the proof module
gives: by `lit_decide` of `scrubSide`, or, for code generic
over the implementations of a function it calls, from what the function
proves of its own instructions and each implementation of its own
(`scrubSide_of_fill`). `W` and `rb` are
arguments, so that the hypotheses are stated with them and not with
projections of `r`; `hW` and `hb` tie them to `r`'s stack and result. -/

/-- `r`'s contract requires a rule of its result only for a 32-bit one. -/
theorem retBits32 {api : Api} (r : Unscrubbed api target) :
    ∀ f, r.contract.retExt = some f → retBitsOf r = 32 := by
  intro f hf
  obtain ⟨pre, post, leak, e⟩ := r.ofSig
  rw [e] at hf
  exact retBits_of_retExt (ScrubAbi.of r.consts api.sig r.tables) hf

/-- `r`'s code with its cleanup (`scrubAll`, over `W` bytes of stack, the
stack its frames use, with a result of `rb` bits) meets `r`'s contract in
constant time and returns without secret residue, given `scrubSide`: the
theorem about the code that a registration binds. -/
theorem verifiedScrubbedAll {api : Api} (r : Unscrubbed api target) {W rb : Nat}
    (hpost : PostOut r.contract rb) (hs : scrubSide r.code W rb r.tables = true)
    (hW : r.stack = W := by rfl) (hb : retBitsOf r = rb := by rfl) :
    VerifiedScrubbed target (scrubAll rb W r.code) r.contract rb := by
  subst hW hb
  obtain ⟨hd, hst, h16, htc, hrb, hfp⟩ := of_scrubSide hs
  have h := scrubCode_ok r hd hst h16 htc hrb hpost
  exact ⟨h.1, h.2, retAbi_of_fixA (retBits32 r) (fun _ _ _ _ he => scrubAll_a0 hrb he),
    fpSafe_of_noFp (scrubAll_noFp hfp)⟩

/-- `verifiedScrubbedAll` for code that saves a frame record, which `scrubSide`'s `noFp` rules out: the
rest of `scrubSide`, and that the code with its cleanup keeps the frame pointer (`FpSafe`), proven apart. -/
theorem verifiedScrubbedAllFp {api : Api} (r : Unscrubbed api target) {W rb : Nat}
    (hpost : PostOut r.contract rb)
    (hs : (decide (r.code.riscv64Depth ≤ W) && decide (W < 2 ^ 64) && W % 16 == 0 && tablesCall r.code r.tables &&
      decide (rb ≤ 64)) = true)
    (hfp : FpSafe isa (scrubAll rb W r.code) r.contract)
    (hW : r.stack = W := by rfl) (hb : retBitsOf r = rb := by rfl) :
    VerifiedScrubbed target (scrubAll rb W r.code) r.contract rb := by
  subst hW hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨hd, hst⟩, h16⟩, htc⟩, hrb⟩ := hs
  have h := scrubCode_ok r hd hst h16 htc hrb hpost
  exact ⟨h.1, h.2, retAbi_of_fixA (retBits32 r) (fun _ _ _ _ he => scrubAll_a0 hrb he), hfp⟩

end VG.RISCV64.Scrub
