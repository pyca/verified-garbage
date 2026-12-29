module

public import VerifiedGarbage.Proof.Framework.Arm.KeepFp
public import VerifiedGarbage.Impl.Bignum.Arm.MontCallFios2
import VerifiedGarbage.Proof.Bignum.Arm.MontPipelineFnBody
import VerifiedGarbage.Proof.Bignum.Arm.MontPipelineCTFnBody
public import VerifiedGarbage.Proof.Bignum.Arm.Fios2.CT
public import VerifiedGarbage.Proof.Bignum.Arm.MontBackend
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Impl.Bignum.Arm.MontCallWith
public import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Bignum.Arm.MontCallContract
import VerifiedGarbage.Proof.Framework.Sig
public import VerifiedGarbage.Proof.Framework.Arm.Contract
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Proof.Rsa.MontContract
public import VerifiedGarbage.Proof.Bignum.Arm.DownRowUmaal
public import VerifiedGarbage.Proof.Framework.Arm.CallerTransform
public import VerifiedGarbage.Proof.Framework.SubstLocal
public import VerifiedGarbage.Impl.Bignum.Arm.Row
import VerifiedGarbage.Proof.Bignum.Arm.UmaalArithmetic
import VerifiedGarbage.Impl.Bignum.Arm.DownRow
public import VerifiedGarbage.Proof.Bignum.Arm.MontPipelineLoop
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Impl.Bignum.Arm.Fios2
public import VerifiedGarbage.Proof.Bignum.Arm.FiosState
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.PlainSimp
import Init.Data.BitVec.Lemmas
import VerifiedGarbage.Proof.Bignum.Arm.MontMath
meta import VerifiedGarbage.Impl.Bignum.Arm.Fios2
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Bignum.Arm.Fios2.CT
public import VerifiedGarbage.Proof.Bignum.Arm.Workspace
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Bignum.Arm.Mac
import VerifiedGarbage.Proof.Bignum.Arm.FiosArithmetic
public import VerifiedGarbage.Proof.Bignum.Arm.RoundMeta
import VerifiedGarbage.Proof.Bignum.Arm.RoundFinishMemory
public import VerifiedGarbage.Proof.Bignum.Arm.RoundCT
public import VerifiedGarbage.Impl.Bignum.Arm.MontPipeline

/-! ### `Bignum.Arm.MontCallFios2`, which only this module used -/

section

/-! ### `Bignum.Arm.MontCallWithContract`, which only this module used -/

section

/-! The shared reviewed Montgomery contract for a supplied dispatcher. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm
open VG.Proof.Rsa.Mont (wOf Operand)

theorem montCallWith_contract_correct (arithmetic : Prog isa) (law : CallArithmeticLaw arithmetic) (s : State) (h : (Proof.Rsa.Mont.mulContract abi 40).pre s) :
    ∃ tr t, Exec isa (MontCallWith.code arithmetic) s tr t ∧ abiPreserved s t ∧
      (Proof.Rsa.Mont.mulContract abi 40).post s t := by
  obtain ⟨input, ho, ha, hb⟩ := montCall_contract_pre s h
  obtain ⟨tr, t, run, preserved, post⟩ := montCallWithFn_ok arithmetic law s input ho ha hb
  refine ⟨tr, t, run, preserved, ?_⟩
  sig_post [Proof.Rsa.Mont.mulContract, Proof.Rsa.Mont.sig, abi, argRegs, reduceClassify, Loc.val, State.addr]
  obtain argValue : stackArg s 0 = callStackB s := by simp [stackArg, stackArgAddr, callStackB]
  rw [argValue]
  exact post

theorem montCallWith_contract_ct (arithmetic : Prog isa) (law : CallArithmeticLaw arithmetic) : ConstantTime isa (Proof.Rsa.Mont.mulContract abi 40).pre
    (Proof.Rsa.Mont.mulContract abi 40).pub (MontCallWith.code arithmetic) := by
  intro s t tr1 tr2 u v hs ht hp e1 e2
  obtain ⟨is, ho, ha, hb⟩ := montCall_contract_pre s hs
  obtain ⟨it, _, _, _⟩ := montCall_contract_pre t ht
  sig_pub [Proof.Rsa.Mont.mulContract, Proof.Rsa.Mont.sig, abi, argRegs, reduceClassify, Loc.val, State.addr] at hp
  obtain ⟨sp, width, p0, p1, p2, p3, pb⟩ := hp
  change [wOf s.mem (State.addr (s.gpr .r0))] = [wOf t.mem (State.addr (t.gpr .r0))] at width
  obtain wb := List.singleton_inj.mp width
  obtain bb : callStackB s = callStackB t := by simpa only [stackArg, stackArgAddr, Nat.mul_zero, BitVec.add_zero, callStackB] using pb
  rw [← wb, ← p0, ← p1, ← p2, ← p3, ← bb] at it
  exact (montCallWithFn_ct arithmetic law ho ha hb s t tr1 tr2 u v ⟨is, it, sp⟩ e1 e2).1

theorem montCallWith_verified (arithmetic : Prog isa) (law : CallArithmeticLaw arithmetic) :
    Verified target (MontCallWith.code arithmetic) (Proof.Rsa.Mont.mulContract abi 40) :=
  ⟨montCallWith_contract_correct arithmetic law, montCallWith_contract_ct arithmetic law,
    montCall_contract_sat⟩

theorem montCallWith_stack (arithmetic : Prog isa) (law : CallArithmeticLaw arithmetic) :
    FrameStack.armStack (MontCallWith.code arithmetic) ≤ 40 := by
  simp only [MontCallWith.code, FrameStack.armStack, law.stack]
  decide

end VG.Proof.Bignum.Arm

end

end

/-! ### `Bignum.Arm.UmaalArithmeticCaller`, which only this module used -/

section

/-! Generic callers inherit both row choices without changing named calls. -/

-- Formerly `VerifiedGarbage/Proof/Bignum/Arm/RowCaller.lean`, which only this module imported.
section

/-! A row implementation can optimize inline caller arithmetic without touching calls. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm

theorem armStack_rowLocal (replacement : Prog isa)
    (stack : FrameStack.armStack replacement = 0) (c : Prog isa) :
    FrameStack.armStack (Code.substLocal row replacement c) ≤ FrameStack.armStack c := by
  induction c with
  | block _ => simp only [Code.substLocal]; split <;> simp [FrameStack.armStack, stack]
  | seq a b iha ihb =>
    simp only [Code.substLocal]; split
    · simp [stack]
    · simp only [FrameStack.armStack]; omega_using [iha, ihb]
  | ite _ t e iht ihe =>
    simp only [Code.substLocal]; split
    · simp [stack]
    · simp only [FrameStack.armStack]; omega_using [iht, ihe]
  | loop b _ ih =>
    simp only [Code.substLocal]; split
    · simp [stack]
    · simpa only [FrameStack.armStack] using ih
  | call _ _ _ => exact Nat.le_refl _
  | icall => exact Nat.le_refl _
  | frame i _ _ ih =>
    simp only [Code.substLocal]; split
    · simp [stack]
    · cases i <;> simp only [FrameStack.armStack] <;> omega_using [ih]

/-- Substituting code that calls nothing indirectly keeps code that calls
nothing indirectly so. -/
theorem calleeOk_substLocal {a b : Prog isa} (hb : VG.Arm.calleeOk b = true) (c : Prog isa)
    (hc : VG.Arm.calleeOk c = true) : VG.Arm.calleeOk (Code.substLocal a b c) = true := by
  induction c with
  | block _ => simp only [Code.substLocal]; split <;> with_reducible assumption
  | seq x y ihx ihy =>
    simp only [VG.Arm.calleeOk, Bool.and_eq_true] at hc
    simp only [Code.substLocal]; split
    · exact hb
    · simp only [VG.Arm.calleeOk, ihx hc.1, ihy hc.2, Bool.and_self]
  | ite _ t e iht ihe =>
    simp only [VG.Arm.calleeOk, Bool.and_eq_true] at hc
    simp only [Code.substLocal]; split
    · exact hb
    · simp only [VG.Arm.calleeOk, iht hc.1, ihe hc.2, Bool.and_self]
  | loop x _ ih =>
    simp only [VG.Arm.calleeOk] at hc
    simp only [Code.substLocal]; split
    · exact hb
    · simp only [VG.Arm.calleeOk, ih hc]
  | call _ _ _ => exact hc
  | icall => exact hc
  | frame _ x _ ih =>
    simp only [VG.Arm.calleeOk, Bool.and_eq_true] at hc
    simp only [Code.substLocal]; split
    · exact hb
    · simp only [VG.Arm.calleeOk, hc.1.1, ih hc.1.2, hc.2, Bool.and_self]

/-- Substituting code that does not write `r11` keeps code that does not
write it so. -/
theorem noFp_substLocal {a b : Prog isa} (hb : noFp b = true) (c : Prog isa) (hc : noFp c = true) :
    noFp (Code.substLocal a b c) = true := by
  induction c with
  | block _ => simp only [Code.substLocal]; split <;> with_reducible assumption
  | seq x y ihx ihy | ite _ x y ihx ihy =>
    simp only [noFp, Code.all, Bool.and_eq_true] at hc
    simp only [Code.substLocal]; split
    · exact hb
    · first | exact noFp_seq (ihx hc.1) (ihy hc.2) | exact noFp_ite (ihx hc.1) (ihy hc.2)
  | loop x _ ih =>
    simp only [Code.substLocal]; split
    · exact hb
    · exact noFp_loop (ih hc)
  | call _ _ _ => exact hc
  | icall => exact hc
  | frame _ x _ ih =>
    simp only [noFp, Code.all, Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [Code.substLocal]; split
    · exact hb
    · exact noFp_frame hc.1.1 (ih hc.1.2) hc.2

/-- Any verified call-free, frame-free row replacement supplies a caller decorator. -/
def rowCaller (replacement : Prog isa) (sim : Sim row replacement)
    (stack : FrameStack.armStack replacement = 0) (calls : replacement.calls = []) : CallerTransform where
  code := Code.substLocal row replacement
  sim := by intro c s tr s' h; exact Exec.substLocal sim h
  stack_le := armStack_rowLocal replacement stack
  calls_eq := fun _ => Code.calls_substLocal (by rfl) calls

end VG.Proof.Bignum.Arm
end

end

-- Formerly `VerifiedGarbage/Proof/Bignum/Arm/RowUmaalCaller.lean`, which only this module imported.
section

/-! UMAAL arithmetic inherited by callers of the shared Montgomery backend. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm
open VG.Impl.Bignum.Arm

def umaalCaller : VG.Arm.CallerTransform := rowCaller rowU row_sim rfl rfl

end VG.Proof.Bignum.Arm
end

end

@[expose] public section
namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm

theorem armStack_downLocal (c : Prog isa) :
    FrameStack.armStack (Code.substLocal DownRow.code DownRow.codeU c) ≤ FrameStack.armStack c := by
  induction c with
  | block _ => simp only [Code.substLocal]; split <;> simp [DownRowUmaal.codeU_stack, FrameStack.armStack]
  | seq a b iha ihb =>
    simp only [Code.substLocal]; split
    · simp [DownRowUmaal.codeU_stack]
    · simp only [FrameStack.armStack]; omega_using [iha, ihb]
  | ite _ t e iht ihe =>
    simp only [Code.substLocal]; split
    · simp [DownRowUmaal.codeU_stack]
    · simp only [FrameStack.armStack]; omega_using [iht, ihe]
  | loop b _ ih =>
    simp only [Code.substLocal]; split
    · simp [DownRowUmaal.codeU_stack]
    · simpa only [FrameStack.armStack] using ih
  | call _ _ _ => exact Nat.le_refl _
  | icall => exact Nat.le_refl _
  | frame i _ _ ih =>
    simp only [Code.substLocal]; split
    · simp [DownRowUmaal.codeU_stack]
    · cases i <;> simp only [FrameStack.armStack] <;> omega_using [ih]

def downCaller : CallerTransform where
  code := Code.substLocal DownRow.code DownRow.codeU
  sim := by intro c s tr t h;exact Exec.substLocal DownRowUmaal.code_sim h
  stack_le := armStack_downLocal
  calls_eq := fun c => Code.calls_substLocal (M := isa)
    (a := DownRow.code) (b := DownRow.codeU) (c := c) (by rfl) (by rfl)

def umaalArithmeticCaller : CallerTransform where
  code := fun c => downCaller.code (umaalCaller.code c)
  sim := by intro c s tr t h;exact downCaller.sim _ (umaalCaller.sim c h)
  stack_le := fun c => Nat.le_trans (downCaller.stack_le _) (umaalCaller.stack_le c)
  calls_eq := fun c => (downCaller.calls_eq _).trans (umaalCaller.calls_eq c)

theorem rowU_calleeOk : VG.Arm.calleeOk rowU = true := by lit_decide

theorem downRowU_calleeOk : VG.Arm.calleeOk DownRow.codeU = true := by lit_decide

/-- The UMAAL rows keep what the cleanup needs of a caller's code. -/
theorem umaalArithmeticCaller_ok (c : Prog isa) (n : Nat) (h : VG.Arm.Scrub.CodeOk c n) :
    VG.Arm.Scrub.CodeOk (umaalArithmeticCaller.code c) n :=
  ⟨Nat.le_trans (umaalArithmeticCaller.stack_le c) h.1,
    calleeOk_substLocal downRowU_calleeOk _ (calleeOk_substLocal rowU_calleeOk c h.2)⟩

/-- The UMAAL rows do not write `r11` either. -/
theorem umaalArithmeticCaller_fp (c : Prog isa) (h : noFp c = true) : noFp (umaalArithmeticCaller.code c) = true :=
  noFp_substLocal (by lit_decide) _ (noFp_substLocal (by lit_decide) c h)

end VG.Proof.Bignum.Arm

end

end


/-! The two-row round supplies the shared callable Montgomery backend. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm

theorem montCallFios2_law
    (law : MontPipeline.LoopLaw Fios2.round)
    (ctLaw : MontPipeline.LoopCTLaw Fios2.round) :
    CallArithmeticLaw MontCallFios2.arithmetic where
  correct := by
    intro s base len w o a b h ho ha hb
    obtain body := MontPipeline.fnBody_ok Fios2.round law s h.input.workspace h.input.layout
      ho ha hb h.input.ptr h.input.outIndex h.input.aIndex h.input.bIndex
      (by rw [h.input.width]; exact h.input.inverse)
      (by rw [h.input.width]; exact h.input.operand)
    simpa only [MontCallFios2.arithmetic, h.input.width] using body
  ct := by
    intro base len w o a b ho ha hb fit s t tr1 tr2 u v h e1 e2
    exact MontPipeline.fnBody_ct Fios2.round law ctLaw ho ha hb fit
      s t tr1 tr2 u v ⟨h.1.input, h.2.1.input⟩ e1 e2
  stack := rfl
  fp := by lit_decide

def montCallFios2_backend
    (law : MontPipeline.LoopLaw Fios2.round)
    (ctLaw : MontPipeline.LoopCTLaw Fios2.round) : MontBackend where
  mul := MontCallFios2.code
  verified := montCallWith_verified _ (montCallFios2_law law ctLaw)
  correct := montCallWithFn_ok _ (montCallFios2_law law ctLaw)
  rawCT := montCallWithFn_ct _ (montCallFios2_law law ctLaw)
  stackOk := montCallWith_stack _ (montCallFios2_law law ctLaw)
  caller := umaalArithmeticCaller
  mulOk := by lit_decide
  callerOk := umaalArithmeticCaller_ok
  mulFp := by lit_decide
  callerFp := umaalArithmeticCaller_fp
  suffix := "_umaal"
  features := ["umaal"]

end VG.Proof.Bignum.Arm

end

end

/-! ### `Bignum.Arm.Fios2.Round`, which only this module used -/

section

/-! ### `Bignum.Arm.Fios2.Code`, which only this module used -/

section

/-! ### `Bignum.Arm.Fios2.First`, which only this module used -/

section

/-! The first words of both rows: each quotient cancels the low word it is
computed from, and the scan starts with nothing stored. -/

-- Formerly `VerifiedGarbage/Proof/Bignum/Arm/Fios2/Cancel.lean`, which only this module imported.
section

/-! A quotient `q = m' u` cancels the low word of `u + q m`. -/

section
namespace VG.Proof.Bignum.Arm.Fios2

theorem cancel_low {u q inv lo hi : BitVec 32} {m c : Nat} (hq : q = inv * u)
    (h : lo.toNat + 2 ^ 32 * hi.toNat = m * q.toNat + u.toNat + c) (hc : c = 0)
    (hinv : (m * inv.toNat + 1) % 2 ^ 32 = 0) : lo = 0 := by
  apply BitVec.eq_of_toNat_eq
  obtain cancel := VG.Proof.Bignum.Arm.mont_low u.toNat inv.toNat m hinv
  obtain qN : q.toNat = u.toNat * inv.toNat % 2 ^ 32 := by
    rw [hq, BitVec.toNat_mul, Nat.mul_comm]
  rw [qN, hc, Nat.add_zero] at h
  have lr := lo.isLt
  change lo.toNat = 0
  rw [Nat.mul_comm m] at h
  omega

end VG.Proof.Bignum.Arm.Fios2
end

end

@[expose] public section
namespace VG.Proof.Bignum.Arm.Fios2
open VG VG.Arm VG.Proof.Mont VG.Proof.Bignum.Arm
open VG.Proof.X25519.Arm (Rest wp_ldr wp_str wp_mul wp_dp wp_mov op2_imm dpVal)

/-- The registers `first` writes. -/
abbrev firstClobbers : List Reg := [.r2, .r3, .r5, .r6, .r7, .r8, .r10, .lr]

theorem first_ok (s : State) {base : BitVec 32} {size acc b mod n : Nat}
    (ctx : Fios.Ctx s base size acc b mod n) (positive : 4 ≤ n)
    (ptr : s.gpr .r0 = base + BitVec.ofNat 32 acc)
    (source : s.gpr .r12 = base + BitVec.ofNat 32 b)
    (modulus : s.gpr .r4 = base + BitVec.ofNat 32 mod)
    (count : s.gpr .lr = BitVec.ofNat 32 n)
    (inv2 : s.gpr .r10 = s.gpr .r2)
    (c7 : s.gpr .r7 = 0) (c8 : s.gpr .r8 = 0) (c5 : s.gpr .r5 = 0)
    (inverse : (w32 s.mem (State.addr base) mod * (s.gpr .r2).toNat + 1) % 2 ^ 32 = 0) :
    WP isa VG.Impl.Bignum.Arm.Fios2.first s fun t =>
      Inv s (s.gpr .r1) (t.gpr .r2) (s.gpr .r9) (t.gpr .r10) base acc b mod n 0 0 t ∧
        Left base acc n 0 t := by
  have nowrap := ctx.workspace.nowrap
  have outf := ctx.accFits
  have inf := ctx.bFits
  have modf := ctx.mFits
  have ws := ctx.workspace
  let K : List Reg := firstClobbers
  -- r6 := T₀
  rw [VG.Impl.Bignum.Arm.Fios2.first, WP.seq_iff]
  refine wp_ldr (a := off (State.addr base) (acc + 0)) (by decide) (ws.ea ptr (by omega_arith)) (ws.read (by omega_arith))
    fun s1 h1 => WP.block_nil ?_
  obtain k1 : Rest K s s1 := h1.rest (by decide)
  -- r6 + 2³² r7 := T₀ + B₀ a₀
  rw [WP.seq_iff]
  refine WP.mono (macAt_ok s1 (ws.congr k1.wr) ((k1.gpr .r12 (by decide)).trans source) (k := 0)
    (by omega_arith) (by decide) (c := .r7) (x := .r1) (by decide) (by decide) (by decide)) ?_
  rintro s2 ⟨x1, m2, r2⟩
  obtain k2 : Rest K s s2 := k1.trans (r2.mono (by decide))
  -- q₀ := m' (r6)
  rw [WP.seq_iff]
  refine wp_mul fun s3 h3 => WP.block_nil ?_
  obtain k3 : Rest K s s3 := k2.trans (h3.rest (by decide))
  -- r6 + 2³² r8 := q₀ M₀ + r6, low word 0
  rw [WP.seq_iff]
  refine WP.mono (macAt_ok s3 (ws.congr k3.wr) ((k3.gpr .r4 (by decide)).trans modulus) (k := 0)
    (by omega_arith) (by decide) (c := .r8) (x := .r2) (by decide) (by decide) (by decide)) ?_
  rintro s4 ⟨x2, m4, r4⟩
  obtain k4 : Rest K s s4 := k3.trans (r4.mono (by decide))
  -- r6 := T₁
  rw [WP.seq_iff]
  refine wp_ldr (a := off (State.addr base) (acc + 4)) (by decide)
    ((ws.congr k4.wr).ea ((k4.gpr .r0 (by decide)).trans ptr) (by omega_arith))
    ((ws.congr k4.wr).read (by omega_arith))
    fun s5 h5 => WP.block_nil ?_
  obtain k5 : Rest K s s5 := k4.trans (h5.rest (by decide))
  -- r6 + 2³² r7 := T₁ + B₁ a₀ + r7
  rw [WP.seq_iff]
  refine WP.mono (macAt_ok s5 (ws.congr k5.wr) ((k5.gpr .r12 (by decide)).trans source) (k := 4)
    (by omega_arith) (by decide) (c := .r7) (x := .r1) (by decide) (by decide) (by decide)) ?_
  rintro s6 ⟨x3, m6, r6⟩
  obtain k6 : Rest K s s6 := k5.trans (r6.mono (by decide))
  -- r6 + 2³² r8 := M₁ q₀ + r6 + r8: row i's output word 0
  rw [WP.seq_iff]
  refine WP.mono (macAt_ok s6 (ws.congr k6.wr) ((k6.gpr .r4 (by decide)).trans modulus) (k := 4)
    (by omega_arith) (by decide) (c := .r8) (x := .r2) (by decide) (by decide) (by decide)) ?_
  rintro s7 ⟨x4, m7, r7⟩
  obtain k7 : Rest K s s7 := k6.trans (r7.mono (by decide))
  -- r6 + 2³² r5 := B₀ a₁ + r6
  rw [WP.seq_iff]
  refine WP.mono (macAt_ok s7 (ws.congr k7.wr) ((k7.gpr .r12 (by decide)).trans source) (k := 0)
    (by omega_arith) (by decide) (c := .r5) (x := .r9) (by decide) (by decide) (by decide)) ?_
  rintro s8 ⟨x5, m8, r8⟩
  obtain k8 : Rest K s s8 := k7.trans (r8.mono (by decide))
  -- q₁ := m' (r6)
  rw [WP.seq_iff]
  refine wp_mul fun s9 h9 => WP.block_nil ?_
  obtain k9 : Rest K s s9 := k8.trans (h9.rest (by decide))
  -- the count goes to the accumulator's word 1, and lr is the fourth carry
  rw [WP.seq_iff]
  refine wp_dp (op2_imm (by decide)) fun sa ha => ?_
  obtain ka : Rest K s sa := k9.trans (ha.rest (by decide))
  refine wp_str (a := off (State.addr base) (acc + 4)) (by decide)
    ((ws.congr ka.wr).ea ((ka.gpr .r0 (by decide)).trans ptr) (by omega_arith))
    ((ws.congr ka.wr).write (by omega_arith)) fun sb hb => ?_
  refine wp_mov (op2_imm (by decide)) fun sc hc => WP.block_nil ?_
  obtain kc : Rest K s sc := ka.trans ((hb.rest _).trans (hc.rest (by decide)))
  have other (r : Reg) (h : r ≠ .lr) : sc.gpr r = s9.gpr r := by
    rw [hc.other r h, hb.gpr, ha.other r h]
  obtain lra : sa.gpr .lr = BitVec.ofNat 32 (n - 2) := by
    rw [ha.gpr, dpVal, h9.other .lr (by decide), r8.gpr .lr (by decide),
      r7.gpr .lr (by decide), r6.gpr .lr (by decide), h5.other .lr (by decide), r4.gpr .lr (by decide),
      h3.other .lr (by decide), r2.gpr .lr (by decide), h1.other .lr (by decide), count]
    exact BitVec.ofNat_sub_ofNat_of_le n 2 (by decide) (by omega_arith)
  -- r6 + 2³² lr := M₀ q₁ + r6, low word 0
  refine WP.mono (macAt_ok sc (ws.congr kc.wr) ((kc.gpr .r4 (by decide)).trans modulus) (k := 0)
    (by omega_arith) (by decide) (c := .lr) (x := .r10) (by decide) (by decide) (by decide)) ?_
  rintro t ⟨x6, mt, rt⟩
  obtain kt : Rest K s t := kc.trans (rt.mono (by decide))
  have keep (r : Reg) (h : r ∉ K) : t.gpr r = s.gpr r := kt.gpr r h
  -- registers through the steps
  obtain q0t : t.gpr .r2 = s3.gpr .r2 := by
    rw [rt.gpr .r2 (by decide), other .r2 (by decide), h9.other .r2 (by decide), r8.gpr .r2 (by decide),
      r7.gpr .r2 (by decide), r6.gpr .r2 (by decide), h5.other .r2 (by decide), r4.gpr .r2 (by decide)]
  obtain q1t : t.gpr .r10 = s9.gpr .r10 := by
    rw [rt.gpr .r10 (by decide), other .r10 (by decide)]
  obtain q0 : s3.gpr .r2 = s.gpr .r2 * s2.gpr .r6 := by
    rw [h3.gpr, r2.gpr .r2 (by decide), h1.other .r2 (by decide)]
  obtain q1 : s9.gpr .r10 = s.gpr .r2 * s8.gpr .r6 := by
    rw [h9.gpr, r8.gpr .r10 (by decide), r7.gpr .r10 (by decide), r6.gpr .r10 (by decide),
      h5.other .r10 (by decide), r4.gpr .r10 (by decide), h3.other .r10 (by decide),
      r2.gpr .r10 (by decide), h1.other .r10 (by decide), inv2]
  -- memory: unchanged throughout
  obtain mem2 : s2.mem = s.mem := m2.trans h1.mem
  obtain mem4 : s4.mem = s.mem := m4.trans (h3.mem.trans mem2)
  obtain mem6 : s6.mem = s.mem := m6.trans (h5.mem.trans mem4)
  obtain mem7 : s7.mem = s.mem := m7.trans mem6
  obtain mem8 : s8.mem = s.mem := m8.trans mem7
  obtain memc : sc.mem = s.mem.writeW (off (State.addr base) (acc + 4)) (sa.gpr .lr) := by
    rw [hc.mem, hb.mem, ha.mem, h9.mem, mem8]
  obtain memt : t.mem = s.mem.writeW (off (State.addr base) (acc + 4)) (sa.gpr .lr) := mt.trans memc
  obtain writes := writeW32_outside s.mem (State.addr base) (d := acc + 4) (sa.gpr .lr) (by omega_arith)
  rw [← memt] at writes
  obtain modulus0 : w32 sc.mem (State.addr base) (mod + 0) = w32 s.mem (State.addr base) mod := by
    rw [← mt]
    exact writes.w32 (d := mod) (by rcases ctx.accM with h | h <;> omega_arith) (by omega_arith)
  -- each product in terms of `s`, the quotients and the words in flight
  obtain s1r1 : s1.gpr .r1 = s.gpr .r1 := h1.other .r1 (by decide)
  obtain s5r1 : s5.gpr .r1 = s.gpr .r1 := by
    rw [h5.other .r1 (by decide), r4.gpr .r1 (by decide), h3.other .r1 (by decide), r2.gpr .r1 (by decide), s1r1]
  obtain s7r9 : s7.gpr .r9 = s.gpr .r9 := by
    rw [r7.gpr .r9 (by decide), r6.gpr .r9 (by decide), h5.other .r9 (by decide), r4.gpr .r9 (by decide),
      h3.other .r9 (by decide), r2.gpr .r9 (by decide), h1.other .r9 (by decide)]
  obtain s6r2 : s6.gpr .r2 = s3.gpr .r2 := by
    rw [r6.gpr .r2 (by decide), h5.other .r2 (by decide), r4.gpr .r2 (by decide)]
  obtain e1 : (s2.gpr .r6).toNat + 2 ^ 32 * (s2.gpr .r7).toNat =
      w32 s.mem (State.addr base) b * (s.gpr .r1).toNat + w32 s.mem (State.addr base) acc := by
    rw [h1.mem, s1r1, h1.gpr, h1.other .r7 (by decide), c7] at x1
    simpa only [Nat.add_zero, w32, show (0 : BitVec 32).toNat = 0 from rfl] using x1
  obtain x2' : (s4.gpr .r6).toNat + 2 ^ 32 * (s4.gpr .r8).toNat =
      w32 s.mem (State.addr base) mod * (s3.gpr .r2).toNat + (s2.gpr .r6).toNat + 0 := by
    rw [h3.mem, mem2, h3.other .r6 (by decide), h3.other .r8 (by decide), r2.gpr .r8 (by decide),
      h1.other .r8 (by decide), c8] at x2
    simpa only [Nat.add_zero, show (0 : BitVec 32).toNat = 0 from rfl] using x2
  obtain z1 : s4.gpr .r6 = 0 := cancel_low q0 x2' rfl inverse
  obtain e2 : 0 + 2 ^ 32 * (s4.gpr .r8).toNat =
      w32 s.mem (State.addr base) mod * (s3.gpr .r2).toNat + (s2.gpr .r6).toNat := by
    rw [z1, Nat.add_zero] at x2'
    exact x2'
  obtain e3 : (s6.gpr .r6).toNat + 2 ^ 32 * (s6.gpr .r7).toNat =
      w32 s.mem (State.addr base) (b + 4) * (s.gpr .r1).toNat + w32 s.mem (State.addr base) (acc + 4) +
        (s2.gpr .r7).toNat := by
    rw [h5.mem, s5r1, h5.gpr, mem4, h5.other .r7 (by decide), r4.gpr .r7 (by decide),
      h3.other .r7 (by decide)] at x3
    simpa only [w32] using x3
  obtain e4 : (s7.gpr .r6).toNat + 2 ^ 32 * (s7.gpr .r8).toNat =
      w32 s.mem (State.addr base) (mod + 4) * (s3.gpr .r2).toNat + (s6.gpr .r6).toNat +
        (s4.gpr .r8).toNat := by
    rw [mem6, s6r2, r6.gpr .r8 (by decide), h5.other .r8 (by decide)] at x4
    exact x4
  obtain e5 : (s8.gpr .r6).toNat + 2 ^ 32 * (s8.gpr .r5).toNat =
      w32 s.mem (State.addr base) b * (s.gpr .r9).toNat + (s7.gpr .r6).toNat := by
    rw [mem7, s7r9, r7.gpr .r5 (by decide), r6.gpr .r5 (by decide), h5.other .r5 (by decide),
      r4.gpr .r5 (by decide), h3.other .r5 (by decide), r2.gpr .r5 (by decide), h1.other .r5 (by decide),
      c5] at x5
    simpa only [Nat.add_zero, show (0 : BitVec 32).toNat = 0 from rfl] using x5
  obtain x6' : (t.gpr .r6).toNat + 2 ^ 32 * (t.gpr .lr).toNat =
      w32 s.mem (State.addr base) mod * (s9.gpr .r10).toNat + (s8.gpr .r6).toNat + 0 := by
    rw [modulus0, other .r10 (by decide), other .r6 (by decide), h9.other .r6 (by decide), hc.gpr] at x6
    simpa only [Nat.add_zero, show (0 : BitVec 32).toNat = 0 from rfl] using x6
  obtain z2 : t.gpr .r6 = 0 := cancel_low q1 x6' rfl inverse
  obtain e6 : 0 + 2 ^ 32 * (t.gpr .lr).toNat =
      w32 s.mem (State.addr base) mod * (s9.gpr .r10).toNat + (s8.gpr .r6).toNat := by
    rw [z2, Nat.add_zero] at x6'
    exact x6'
  obtain total := first_value e1 e2 e3 e4 e5 e6
  -- the carries at the end
  obtain t7 : t.gpr .r7 = s6.gpr .r7 := by
    rw [rt.gpr .r7 (by decide), other .r7 (by decide), h9.other .r7 (by decide), r8.gpr .r7 (by decide),
      r7.gpr .r7 (by decide)]
  obtain t8 : t.gpr .r8 = s7.gpr .r8 := by
    rw [rt.gpr .r8 (by decide), other .r8 (by decide), h9.other .r8 (by decide), r8.gpr .r8 (by decide)]
  obtain t5 : t.gpr .r5 = s8.gpr .r5 := by
    rw [rt.gpr .r5 (by decide), other .r5 (by decide), h9.other .r5 (by decide)]
  refine ⟨⟨by omega_arith, by omega_arith, ?_, ?_, ?_, keep .r1 (by decide), rfl, keep .r9 (by decide), rfl,
    writes.mono (by omega_arith) (by omega_arith), ?_, kt.mono (by decide)⟩, ?_⟩
  · rw [keep .r0 (by decide), ptr, Nat.mul_zero, Nat.add_zero]
  · rw [keep .r12 (by decide), source, Nat.mul_zero, Nat.add_zero]
  · rw [keep .r4 (by decide), modulus, Nat.mul_zero, Nat.add_zero]
  · rw [carries, t7, t8, t5, q0t, q1t]
    simp only [val32, Nat.zero_add, Nat.mul_zero, Nat.add_zero, show 32 * 2 = 64 from rfl]
    rw [show b + 4 = b + 4 from rfl] -- keep the offsets as `total` states them
    simpa only [Nat.mul_comm (w32 s.mem (State.addr base) b) (s.gpr .r9).toNat,
      Nat.mul_comm (w32 s.mem (State.addr base) mod) (s9.gpr .r10).toNat] using total
  · rw [Left, memt, Mem.readW_writeW_self32, lra, Nat.sub_zero]

end VG.Proof.Bignum.Arm.Fios2

end

end

/-! ### `Bignum.Arm.Fios2.Loop`, which only this module used -/

section

/-! ### `Bignum.Arm.Fios2.StepInv`, which only this module used -/

section

/-! ### `Bignum.Arm.Fios2.Step`, which only this module used -/

section

/-! One step of the two-row scan: a word of row `i` and one of row `i + 1`. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm.Fios2
open VG VG.Arm VG.Proof.Mont VG.Proof.Bignum.Arm
open VG.Proof.X25519.Arm (Rest wp_ldr wp_str)

/-- With `r0`, `r12` and `r4` at offsets `d`, `bb` and `mm`: the word at
`d + k + 8` plus row `i`'s products with the words at `bb + k + 8` and
`mm + k + 8` and row `i + 1`'s with those at `bb + k + 4` and `mm + k + 4`,
plus the carries, is the word left in `r6` and the new carries. -/
theorem macs_ok (s : State) {base : BitVec 32} {size d bb mm k : Nat}
    (ws : Workspace s base size) (hk : k + 8 < 4096)
    (fd : d + k + 12 ≤ size) (fb : bb + k + 12 ≤ size) (fm : mm + k + 12 ≤ size)
    (pd : s.gpr .r0 = base + BitVec.ofNat 32 d)
    (pb : s.gpr .r12 = base + BitVec.ofNat 32 bb)
    (pm : s.gpr .r4 = base + BitVec.ofNat 32 mm) :
    WP isa (VG.Impl.Bignum.Arm.Fios2.macs k) s fun t =>
      (t.gpr .r6).toNat + 2 ^ 32 * carries t =
        w32 s.mem (State.addr base) (d + k + 8) +
        (s.gpr .r1).toNat * w32 s.mem (State.addr base) (bb + k + 8) +
        (s.gpr .r2).toNat * w32 s.mem (State.addr base) (mm + k + 8) +
        (s.gpr .r9).toNat * w32 s.mem (State.addr base) (bb + k + 4) +
        (s.gpr .r10).toNat * w32 s.mem (State.addr base) (mm + k + 4) + carries s ∧
      t.mem = s.mem ∧
      Rest [.r3, .r5, .r6, .r7, .r8, .lr] s t := by
  rw [VG.Impl.Bignum.Arm.Fios2.macs, WP.seq_iff]
  refine wp_ldr (a := off (State.addr base) (d + (k + 8))) (by omega_using [hk]) (ws.ea pd (by omega_using [fd]))
    (ws.read (by omega_using [fd])) fun u hu => WP.block_nil ?_
  obtain ru : Rest [.r3, .r5, .r6, .r7, .r8, .lr] s u := hu.rest (by decide)
  obtain wu := ws.congr ru.wr
  rw [WP.seq_iff]
  refine WP.mono (macAt_ok u wu ((ru.gpr .r12 (by decide)).trans pb) (by omega_using [fb]) (by omega_using [hk])
    (c := .r7) (x := .r1) (by decide) (by decide) (by decide)) ?_
  rintro v ⟨vv, vm, rv⟩
  obtain r1 := rv.trans (Rest.refl _ _) |>.mono (ws' := [.r3, .r5, .r6, .r7, .r8, .lr]) (by decide)
  obtain kv : Rest [.r3, .r5, .r6, .r7, .r8, .lr] s v := ru.trans r1
  rw [WP.seq_iff]
  refine WP.mono (macAt_ok v (ws.congr kv.wr) ((kv.gpr .r4 (by decide)).trans pm) (by omega_using [fm]) (by omega_using [hk])
    (c := .r8) (x := .r2) (by decide) (by decide) (by decide)) ?_
  rintro w ⟨ww, wm, rw'⟩
  obtain kw : Rest [.r3, .r5, .r6, .r7, .r8, .lr] s w := kv.trans (rw'.mono (by decide))
  rw [WP.seq_iff]
  refine WP.mono (macAt_ok w (ws.congr kw.wr) ((kw.gpr .r12 (by decide)).trans pb) (by omega_using [fb]) (by omega_using [hk])
    (c := .r5) (x := .r9) (by decide) (by decide) (by decide)) ?_
  rintro x ⟨xv, xm, rx⟩
  obtain kx : Rest [.r3, .r5, .r6, .r7, .r8, .lr] s x := kw.trans (rx.mono (by decide))
  refine WP.mono (macAt_ok x (ws.congr kx.wr) ((kx.gpr .r4 (by decide)).trans pm) (by omega_using [fm]) (by omega_using [hk])
    (c := .lr) (x := .r10) (by decide) (by decide) (by decide)) ?_
  rintro y ⟨yv, ym, ry⟩
  obtain ky : Rest [.r3, .r5, .r6, .r7, .r8, .lr] s y := kx.trans (ry.mono (by decide))
  obtain my : y.mem = s.mem := ym.trans (xm.trans (wm.trans (vm.trans hu.mem)))
  refine ⟨?_, my, ky⟩
  -- the carries and scalars through the four products
  obtain c8v : v.gpr .r8 = u.gpr .r8 := rv.gpr .r8 (by decide)
  obtain c5v : v.gpr .r5 = u.gpr .r5 := rv.gpr .r5 (by decide)
  obtain c14v : v.gpr .lr = u.gpr .lr := rv.gpr .lr (by decide)
  obtain c7w : w.gpr .r7 = v.gpr .r7 := rw'.gpr .r7 (by decide)
  obtain c5w : w.gpr .r5 = v.gpr .r5 := rw'.gpr .r5 (by decide)
  obtain c14w : w.gpr .lr = v.gpr .lr := rw'.gpr .lr (by decide)
  obtain c7x : x.gpr .r7 = w.gpr .r7 := rx.gpr .r7 (by decide)
  obtain c8x : x.gpr .r8 = w.gpr .r8 := rx.gpr .r8 (by decide)
  obtain c14x : x.gpr .lr = w.gpr .lr := rx.gpr .lr (by decide)
  obtain c7y : y.gpr .r7 = x.gpr .r7 := ry.gpr .r7 (by decide)
  obtain c8y : y.gpr .r8 = x.gpr .r8 := ry.gpr .r8 (by decide)
  obtain c5y : y.gpr .r5 = x.gpr .r5 := ry.gpr .r5 (by decide)
  obtain s1 : u.gpr .r1 = s.gpr .r1 := ru.gpr .r1 (by decide)
  obtain s2 : v.gpr .r2 = s.gpr .r2 := (rv.gpr .r2 (by decide)).trans (ru.gpr .r2 (by decide))
  obtain s9 : w.gpr .r9 = s.gpr .r9 :=
    (rw'.gpr .r9 (by decide)).trans ((rv.gpr .r9 (by decide)).trans (ru.gpr .r9 (by decide)))
  obtain s10 : x.gpr .r10 = s.gpr .r10 :=
    (rx.gpr .r10 (by decide)).trans ((rw'.gpr .r10 (by decide)).trans
      ((rv.gpr .r10 (by decide)).trans (ru.gpr .r10 (by decide))))
  obtain u6 : (u.gpr .r6).toNat = w32 s.mem (State.addr base) (d + (k + 8)) := by
    rw [hu.gpr]
  obtain u7 : u.gpr .r7 = s.gpr .r7 := hu.other .r7 (by decide)
  obtain u8 : u.gpr .r8 = s.gpr .r8 := hu.other .r8 (by decide)
  obtain u5 : u.gpr .r5 = s.gpr .r5 := hu.other .r5 (by decide)
  obtain u14 : u.gpr .lr = s.gpr .lr := hu.other .lr (by decide)
  rw [hu.mem, s1, u6, u7] at vv
  rw [vm, hu.mem, s2, c8v, u8] at ww
  rw [wm, vm, hu.mem, s9, c5w, c5v, u5] at xv
  rw [xm, wm, vm, hu.mem, s10, c14x, c14w, c14v, u14] at yv
  simp only [carries, c7y, c7x, c7w, c8y, c8x, c5y]
  rw [Nat.mul_comm (s.gpr .r1).toNat, Nat.mul_comm (s.gpr .r2).toNat, Nat.mul_comm (s.gpr .r9).toNat,
    Nat.mul_comm (s.gpr .r10).toNat]
  simp only [Nat.add_assoc] at vv ww xv yv ⊢
  omega_using [vv, ww, xv, yv]

/-- `macs_ok`, with the word stored at `d + k`. -/
theorem step_ok (s : State) {base : BitVec 32} {size d bb mm k : Nat}
    (ws : Workspace s base size) (hk : k + 8 < 4096)
    (fd : d + k + 12 ≤ size) (fb : bb + k + 12 ≤ size) (fm : mm + k + 12 ≤ size)
    (pd : s.gpr .r0 = base + BitVec.ofNat 32 d)
    (pb : s.gpr .r12 = base + BitVec.ofNat 32 bb)
    (pm : s.gpr .r4 = base + BitVec.ofNat 32 mm) :
    WP isa (VG.Impl.Bignum.Arm.Fios2.step k) s fun t =>
      (t.gpr .r6).toNat + 2 ^ 32 * carries t =
        w32 s.mem (State.addr base) (d + k + 8) +
        (s.gpr .r1).toNat * w32 s.mem (State.addr base) (bb + k + 8) +
        (s.gpr .r2).toNat * w32 s.mem (State.addr base) (mm + k + 8) +
        (s.gpr .r9).toNat * w32 s.mem (State.addr base) (bb + k + 4) +
        (s.gpr .r10).toNat * w32 s.mem (State.addr base) (mm + k + 4) + carries s ∧
      t.mem = s.mem.writeW (off (State.addr base) (d + k)) (t.gpr .r6) ∧
      Rest [.r3, .r5, .r6, .r7, .r8, .lr] s t := by
  rw [VG.Impl.Bignum.Arm.Fios2.step, WP.seq_iff]
  refine WP.mono (macs_ok s ws hk fd fb fm pd pb pm) ?_
  rintro y ⟨value, my, ky⟩
  obtain py : y.gpr .r0 = base + BitVec.ofNat 32 d := (ky.gpr .r0 (by decide)).trans pd
  refine wp_str (a := off (State.addr base) (d + k)) (by omega_using [hk])
    (by simpa only [Nat.add_assoc] using (ws.congr ky.wr).ea py (imm := k) (by omega_using [fd]))
    (by rw [ky.wr]; exact ws.write (by omega_using [fd])) fun t ht => WP.block_nil ?_
  exact ⟨by simpa only [carries, ht.gpr] using value, by rw [ht.mem, my, ht.gpr], ky.trans (ht.rest _)⟩

end VG.Proof.Bignum.Arm.Fios2

end

end


/-! A word of the two-row scan extends the invariant. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm.Fios2
open VG VG.Arm VG.Proof.Mont VG.Proof.Bignum.Arm
open VG.Proof.X25519.Arm (Rest)

/-- A state after a word of both rows, whose output word is stored and whose
other writes are to the two spent words after it, extends the invariant. -/
theorem extend_inv {s0 s t : State} {a0 q0 a1 q1 base : BitVec 32} {size acc b mod n j p : Nat}
    (ctx : Fios.Ctx s0 base size acc b mod n) (inv : Inv s0 a0 q0 a1 q1 base acc b mod n j p s)
    (hj : j + 3 ≤ n) (hp : j ≤ p + 1)
    (value : (t.gpr .r6).toNat + 2 ^ 32 * carries t =
      w32 s.mem (State.addr base) (acc + 4 * j + 8) +
      (s.gpr .r1).toNat * w32 s.mem (State.addr base) (b + 4 * j + 8) +
      (s.gpr .r2).toNat * w32 s.mem (State.addr base) (mod + 4 * j + 8) +
      (s.gpr .r9).toNat * w32 s.mem (State.addr base) (b + 4 * j + 4) +
      (s.gpr .r10).toNat * w32 s.mem (State.addr base) (mod + 4 * j + 4) + carries s)
    (writes : Outside (State.addr base) (acc + 4 * j) 12 s.mem t.mem)
    (top : w32 t.mem (State.addr base) (acc + 4 * j) = (t.gpr .r6).toNat)
    (rest : Rest [.r3, .r5, .r6, .r7, .r8, .lr] s t) :
    Inv s0 a0 q0 a1 q1 base acc b mod n (j + 1) p t := by
  have nowrap := ctx.workspace.nowrap
  have outf := ctx.accFits
  have inf := ctx.bFits
  have modf := ctx.mFits
  have lag := inv.lag
  rw [inv.scalar0, inv.quotient0, inv.scalar1, inv.quotient1] at value
  obtain oldT := inv.outside.w32 (d := acc + 4 * j + 8) (by omega_using []) (by omega_using [hj, nowrap, outf])
  obtain oldB2 := inv.outside.w32 (d := b + 4 * j + 8) (by rcases ctx.accB with h | h <;> omega_arith) (by omega_using [hj, nowrap, inf])
  obtain oldM2 := inv.outside.w32 (d := mod + 4 * j + 8) (by rcases ctx.accM with h | h <;> omega_arith) (by omega_using [hj, nowrap, modf])
  obtain oldB1 := inv.outside.w32 (d := b + 4 * j + 4) (by rcases ctx.accB with h | h <;> omega_arith) (by omega_using [hj, nowrap, inf])
  obtain oldM1 := inv.outside.w32 (d := mod + 4 * j + 4) (by rcases ctx.accM with h | h <;> omega_arith) (by omega_using [hj, nowrap, modf])
  rw [oldT, oldB2, oldM2, oldB1, oldM1] at value
  obtain low := writes.val32 (d := acc) (k := j) (by omega_using []) (by omega_using [hj, nowrap, outf])
  obtain stored : val32 t.mem (State.addr base) acc (j + 1) =
      val32 s.mem (State.addr base) acc j + 2 ^ (32 * j) * (t.gpr .r6).toNat := by
    rw [val32_succ, low, top]
  have keep (r : Reg) (h : r ∉ [.r3, .r5, .r6, .r7, .r8, .lr]) : t.gpr r = s.gpr r := rest.gpr r h
  refine ⟨by omega_using [hj], by omega_using [hp, lag], (keep .r0 (by decide)).trans inv.outPtr,
    (keep .r12 (by decide)).trans inv.bPtr, (keep .r4 (by decide)).trans inv.mPtr,
    (keep .r1 (by decide)).trans inv.scalar0,
    (keep .r2 (by decide)).trans inv.quotient0, (keep .r9 (by decide)).trans inv.scalar1,
    (keep .r10 (by decide)).trans inv.quotient1,
    (inv.outside.mono (Nat.le_refl _) (by omega_using [])).trans (writes.mono (by omega_using []) (by omega_using [])), ?_,
    inv.rest.trans (rest.mono (by decide))⟩
  refine value_extend inv.value ?_ stored
  rw [show acc + 4 * (j + 2) = acc + 4 * j + 8 by omega_using [], show b + 4 * (j + 2) = b + 4 * j + 8 by omega_using [],
    show mod + 4 * (j + 2) = mod + 4 * j + 8 by omega_using [], show b + 4 * (j + 1) = b + 4 * j + 4 by omega_using [],
    show mod + 4 * (j + 1) = mod + 4 * j + 4 by omega_using []]
  exact value

end VG.Proof.Bignum.Arm.Fios2

end

end


/-! The two-row scan's loop: two words an iteration over the middle `n - 2`. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm.Fios2
open VG VG.Arm VG.Proof.Mont VG.Proof.Bignum.Arm
open VG.Proof.X25519.Arm (Rest wp_ldr wp_str wp_dp wp_subs op2_imm dpVal ofNat_beq_zero)

/-- The iteration's second word goes where the count was, the pointers move
two words and the count, less two, goes to the next spent word. -/
theorem advance_ok (s : State) {base : BitVec 32} {size d bb mm : Nat} (ws : Workspace s base size)
    (fit : d + 16 ≤ size)
    (pd : s.gpr .r0 = base + BitVec.ofNat 32 d)
    (pb : s.gpr .r12 = base + BitVec.ofNat 32 bb)
    (pm : s.gpr .r4 = base + BitVec.ofNat 32 mm) :
    WP isa (.block VG.Impl.Bignum.Arm.Fios2.advance) s fun t =>
      t.gpr .r0 = base + BitVec.ofNat 32 (d + 8) ∧
      t.gpr .r12 = base + BitVec.ofNat 32 (bb + 8) ∧
      t.gpr .r4 = base + BitVec.ofNat 32 (mm + 8) ∧
      t.mem = (s.mem.writeW (off (State.addr base) (d + 4)) (s.gpr .r6)).writeW
        (off (State.addr base) (d + 12)) (s.mem.readW (off (State.addr base) (d + 4)) 32 - 2) ∧
      t.z = (s.mem.readW (off (State.addr base) (d + 4)) 32 - 2 == 0) ∧
      Rest [.r0, .r12, .r4, .r3] s t := by
  unfold VG.Impl.Bignum.Arm.Fios2.advance
  refine wp_ldr (a := off (State.addr base) (d + 4)) (by decide) (ws.ea pd (by omega_using [fit]))
    (ws.read (by omega_using [fit])) fun a ha => ?_
  obtain wa := ws.congr ha.wr
  refine wp_str (a := off (State.addr base) (d + 4)) (by decide)
    (wa.ea ((ha.other .r0 (by decide)).trans pd) (by omega_using [fit])) (wa.write (by omega_using [fit])) fun e he => ?_
  refine wp_dp (op2_imm (by decide)) fun f hf => ?_
  refine wp_dp (op2_imm (by decide)) fun g hg => ?_
  refine wp_dp (op2_imm (by decide)) fun h hh => ?_
  refine wp_subs (op2_imm (by decide)) fun v hv hz => ?_
  obtain kv : Rest [.r0, .r12, .r4, .r3] s v :=
    (ha.rest (by decide)).trans ((he.rest _).trans ((hf.rest (by decide)).trans ((hg.rest (by decide)).trans
      ((hh.rest (by decide)).trans (hv.rest (by decide))))))
  obtain r0 : v.gpr .r0 = base + BitVec.ofNat 32 (d + 8) := by
    rw [hv.other .r0 (by decide), hh.other .r0 (by decide), hg.other .r0 (by decide), hf.gpr, dpVal, he.gpr,
      ha.other .r0 (by decide), pd]
    exact Offset.add_add _ _ _
  obtain r3 : h.gpr .r3 = s.mem.readW (off (State.addr base) (d + 4)) 32 := by
    rw [hh.other .r3 (by decide), hg.other .r3 (by decide), hf.other .r3 (by decide), he.gpr, ha.gpr]
  refine wp_str_z (a := off (State.addr base) (d + 12)) (by decide)
    ((ws.congr kv.wr).ea r0 (by omega_using [fit])) ((ws.congr kv.wr).write (by omega_using [fit]))
    fun t ht htz => WP.block_nil ?_
  refine ⟨by rw [ht.gpr, r0], ?_, ?_, ?_, ?_, kv.trans (ht.rest _)⟩
  · rw [ht.gpr, hv.other .r12 (by decide), hh.other .r12 (by decide), hg.gpr, dpVal, hf.other .r12 (by decide),
      he.gpr, ha.other .r12 (by decide), pb]
    exact Offset.add_add _ _ _
  · rw [ht.gpr, hv.other .r4 (by decide), hh.gpr, dpVal, hg.other .r4 (by decide), hf.other .r4 (by decide),
      he.gpr, ha.other .r4 (by decide), pm]
    exact Offset.add_add _ _ _
  · rw [ht.mem, hv.mem, hh.mem, hg.mem, hf.mem, he.mem, ha.mem, ha.other .r6 (by decide), hv.gpr, r3]
  · rw [htz, hz, r3]

theorem body_ok {s0 s : State} {a0 q0 a1 q1 base : BitVec 32} {size acc b mod n j : Nat}
    (ctx : Fios.Ctx s0 base size acc b mod n) (inv : Inv s0 a0 q0 a1 q1 base acc b mod n j j s)
    (left : Left base acc n j s) (hj : j + 4 ≤ n) :
    WP isa VG.Impl.Bignum.Arm.Fios2.body s fun t =>
      Inv s0 a0 q0 a1 q1 base acc b mod n (j + 2) (j + 2) t ∧ Left base acc n (j + 2) t ∧
        t.z = decide (j + 2 + 2 = n) := by
  have nowrap := ctx.workspace.nowrap
  have outf := ctx.accFits
  have inf := ctx.bFits
  have modf := ctx.mFits
  obtain small : n < 2 ^ 32 := by omega_arith
  obtain nowrap' : (State.addr base).toNat + size ≤ 2 ^ 32 := by
    simpa only [VG.Proof.X25519.Arm.addr_toNat] using nowrap
  rw [VG.Impl.Bignum.Arm.Fios2.body, WP.seq_iff]
  refine WP.mono (step_ok s (ctx.workspace.congr inv.rest.wr) (k := 0) (by decide) (by omega_using [hj, outf])
    (by omega_using [hj, inf]) (by omega_using [hj, modf]) inv.outPtr inv.bPtr inv.mPtr) ?_
  rintro u ⟨valueU, memU, restU⟩
  obtain writesU := writeW32_outside s.mem (State.addr base) (d := acc + 4 * j) (u.gpr .r6)
    (by omega_using [hj, nowrap, outf])
  rw [Nat.add_zero] at memU
  rw [← memU] at writesU
  obtain iu : Inv s0 a0 q0 a1 q1 base acc b mod n (j + 1) j u :=
    extend_inv ctx inv (by omega_using [hj]) (by omega_using []) valueU
      (writesU.mono (Nat.le_refl _) (by omega_using [])) (by rw [memU, w32_write_self]) restU
  obtain leftU : u.mem.readW (off (State.addr base) (acc + 4 * j + 4)) 32 = BitVec.ofNat 32 (n - 2 - j) :=
    (outside_read32 writesU (by omega_using []) (by omega_using [hj, nowrap, outf])).trans left
  rw [WP.seq_iff]
  refine WP.mono (macs_ok u (ctx.workspace.congr iu.rest.wr) (k := 4) (by decide) (by omega_using [hj, outf])
    (by omega_using [hj, inf]) (by omega_using [hj, modf]) iu.outPtr iu.bPtr iu.mPtr) ?_
  rintro v ⟨valueV, memV, restV⟩
  obtain kv := iu.rest.trans (restV.mono (ws' := roundClobbers) (by decide))
  refine WP.mono (advance_ok v (ctx.workspace.congr kv.wr) (d := acc + 4 * j) (by omega_using [hj, outf])
    ((restV.gpr .r0 (by decide)).trans iu.outPtr) ((restV.gpr .r12 (by decide)).trans iu.bPtr)
    ((restV.gpr .r4 (by decide)).trans iu.mPtr)) ?_
  rintro t ⟨p0, p12, p4, memT, zero, restT⟩
  rw [memV, leftU, show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega_using []) (by omega_using [hj])] at memT zero
  -- the state with the pointers still at word `j`
  let w : State := { v with mem := t.mem }
  obtain w1 := writeW32_outside u.mem (State.addr base) (d := acc + 4 * j + 4) (v.gpr .r6)
    (by omega_using [hj, nowrap, outf])
  obtain w2 := writeW32_outside (u.mem.writeW (off (State.addr base) (acc + 4 * j + 4)) (v.gpr .r6))
    (State.addr base) (d := acc + 4 * j + 12) (BitVec.ofNat 32 (n - 2 - j - 2)) (by omega_using [hj, nowrap, outf])
  obtain writesW : Outside (State.addr base) (acc + 4 * (j + 1)) 12 u.mem t.mem := by
    rw [memT]
    exact (w1.mono (by omega_using []) (by omega_using [])).trans (w2.mono (by omega_using []) (by omega_using []))
  obtain topW : w32 t.mem (State.addr base) (acc + 4 * (j + 1)) = (v.gpr .r6).toNat := by
    rw [memT, show acc + 4 * (j + 1) = acc + 4 * j + 4 by omega_using [],
      w2.w32 (d := acc + 4 * j + 4) (by omega_using []) (by omega_using [hj, nowrap, outf]), w32_write_self]
  obtain iw : Inv s0 a0 q0 a1 q1 base acc b mod n (j + 1 + 1) j w := by
    refine extend_inv (t := w) ctx iu (by omega_using [hj]) (by omega_using []) ?_ writesW topW
      ⟨restV.gpr, restV.rd, restV.wr, restV.sp⟩
    rw [show acc + 4 * (j + 1) + 8 = acc + 4 * j + 4 + 8 by omega_using [],
      show b + 4 * (j + 1) + 8 = b + 4 * j + 4 + 8 by omega_using [],
      show mod + 4 * (j + 1) + 8 = mod + 4 * j + 4 + 8 by omega_using [],
      show b + 4 * (j + 1) + 4 = b + 4 * j + 4 + 4 by omega_using [],
      show mod + 4 * (j + 1) + 4 = mod + 4 * j + 4 + 4 by omega_using []]
    exact valueV
  have keep (r : Reg) (h : r ∉ [.r0, .r12, .r4, .r3]) : t.gpr r = v.gpr r := restT.gpr r h
  refine ⟨⟨by omega_using [hj], by omega_using [], ?_, ?_, ?_, (keep .r1 (by decide)).trans iw.scalar0,
    (keep .r2 (by decide)).trans iw.quotient0, (keep .r9 (by decide)).trans iw.scalar1,
    (keep .r10 (by decide)).trans iw.quotient1, iw.outside, ?_,
    kv.trans (restT.mono (by decide))⟩, ?_, ?_⟩
  · rw [p0]; congr 2
  · rw [p12]; congr 2
  · rw [p4]; congr 2
  · simp only [carries, keep .r7 (by decide), keep .r8 (by decide), keep .r5 (by decide),
      keep .lr (by decide)]
    exact iw.value
  · rw [Left, memT, show acc + 4 * (j + 2) + 4 = acc + 4 * j + 12 by omega_using [], Mem.readW_writeW_self32]
    congr 1
  · rw [zero, ofNat_beq_zero (by omega_using [small])]
    simp only [show n - 2 - j - 2 = 0 ↔ j + 2 + 2 = n by omega_using [hj]]

theorem loop_ok {s0 s : State} {a0 q0 a1 q1 base : BitVec 32} {size acc b mod n : Nat}
    (ctx : Fios.Ctx s0 base size acc b mod n) (inv : Inv s0 a0 q0 a1 q1 base acc b mod n 0 0 s)
    (left : Left base acc n 0 s) (positive : 4 ≤ n) (even : n % 2 = 0) :
    WP isa VG.Impl.Bignum.Arm.Fios2.loop s (Inv s0 a0 q0 a1 q1 base acc b mod n (n - 2) (n - 2)) := by
  let I := fun k t => ∃ j, j + 2 + 2 * k = n ∧ 0 < k ∧ Inv s0 a0 q0 a1 q1 base acc b mod n j j t ∧
    Left base acc n j t
  unfold VG.Impl.Bignum.Arm.Fios2.loop
  refine WP.loop (M := isa) I ?_ ((n - 2) / 2) s ?_
  · intro k t h
    obtain ⟨j, hjk, hk, hj, hl⟩ := h
    refine WP.mono (body_ok ctx hj hl (by omega_using [hjk, hk])) ?_
    rintro u ⟨hu, hv, hz⟩
    by_cases last : j + 2 + 2 = n
    · left
      refine ⟨?_, ?_⟩
      · change some (!u.z) = some false
        simp only [hz, last, decide_true, Bool.not_true]
      · have index : j + 2 = n - 2 := by omega_using [last]
        simpa only [index] using hu
    · right
      refine ⟨?_, k - 1, by omega_using [hk], j + 2, by omega_using [hjk, hk], by omega_using [hjk, hk, last], hu, hv⟩
      change some (!u.z) = some true
      simp only [hz, last, decide_false, Bool.not_false]
  · exact ⟨0, by omega_using [positive, even], by omega_using [positive], inv, left⟩

end VG.Proof.Bignum.Arm.Fios2

end

end

/-! ### `Bignum.Arm.Fios2.Top`, which only this module used -/

section

/-! The tops of both rows: row `i`'s top words plus its carries, row `i + 1`'s
last word, and its top plus its carries, stored as three words. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm.Fios2
open VG VG.Arm VG.Proof.Mont VG.Proof.Bignum.Arm
open VG.Proof.X25519.Arm (Rest wp_ldr wp_str wp_mov wp_dp op2_imm op2_reg dpVal)

theorem macFrame_rest {rs : List Reg} {s t : State} (h : MacFrame rs s t) : Rest rs s t :=
  ⟨h.regs, h.rd, h.wr, h.sp⟩

/-- With `r0`, `r12` and `r4` at offsets `d`, `bb` and `mm`, the three words
stored at `d`, `d + 4` and `d + 8` are row `i + 1`'s products with the words
at `bb + 4` and `mm + 4`, plus the words at `d + 8` and `d + 12` and the four
carries. -/
theorem top_ok (s : State) {base : BitVec 32} {size d bb mm : Nat}
    (ws : Workspace s base size) (fd : d + 16 ≤ size) (fb : bb + 8 ≤ size) (fm : mm + 8 ≤ size)
    (pd : s.gpr .r0 = base + BitVec.ofNat 32 d)
    (pb : s.gpr .r12 = base + BitVec.ofNat 32 bb)
    (pm : s.gpr .r4 = base + BitVec.ofNat 32 mm)
    (bound : w32 s.mem (State.addr base) (d + 8) + 2 ^ 32 * w32 s.mem (State.addr base) (d + 12) +
      (s.gpr .r7).toNat + (s.gpr .r8).toNat < 2 ^ 64) :
    WP isa VG.Impl.Bignum.Arm.Fios2.top s fun t =>
      ∃ v0 v1 v2 : BitVec 32,
        t.mem = ((s.mem.writeW (off (State.addr base) d) v0).writeW (off (State.addr base) (d + 4)) v1).writeW
          (off (State.addr base) (d + 8)) v2 ∧
        v0.toNat + 2 ^ 32 * (v1.toNat + 2 ^ 32 * v2.toNat) =
          w32 s.mem (State.addr base) (bb + 4) * (s.gpr .r9).toNat +
          w32 s.mem (State.addr base) (mm + 4) * (s.gpr .r10).toNat +
          (w32 s.mem (State.addr base) (d + 8) + 2 ^ 32 * w32 s.mem (State.addr base) (d + 12)) + carries s ∧
        t.gpr .r0 = base + BitVec.ofNat 32 (d + 12) ∧
        Rest [.r0, .r1, .r2, .r3, .r4, .r5, .r6, .lr] s t := by
  have nowrap := ws.nowrap
  rw [VG.Impl.Bignum.Arm.Fios2.top, WP.seq_iff]
  -- the last words of b and m, and the top words of the accumulator
  refine wp_ldr (a := off (State.addr base) (bb + 4)) (by decide) (ws.ea pb (by omega_arith)) (ws.read (by omega_arith))
    fun s1 h1 => ?_
  refine wp_ldr (a := off (State.addr base) (mm + 4)) (by decide)
    (by rw [h1.other .r4 (by decide)]; exact ws.ea pm (by omega_arith))
    (by rw [h1.rd, h1.wr]; exact ws.read (by omega_arith)) fun s2 h2 => ?_
  refine wp_ldr (a := off (State.addr base) (d + 8)) (by decide)
    (by rw [h2.other .r0 (by decide), h1.other .r0 (by decide)]; exact ws.ea pd (by omega_arith))
    (by rw [h2.rd, h2.wr, h1.rd, h1.wr]; exact ws.read (by omega_arith)) fun s3 h3 => ?_
  refine wp_ldr (a := off (State.addr base) (d + 12)) (by decide)
    (by rw [h3.other .r0 (by decide), h2.other .r0 (by decide), h1.other .r0 (by decide)]
        exact ws.ea pd (by omega_arith))
    (by rw [h3.rd, h3.wr, h2.rd, h2.wr, h1.rd, h1.wr]; exact ws.read (by omega_arith))
    fun s4 h4 => WP.block_nil ?_
  obtain K4 : Rest [.r1, .r2, .r3, .r4] s s4 :=
    (h1.rest (by decide)).trans ((h2.rest (by decide)).trans ((h3.rest (by decide)).trans (h4.rest (by decide))))
  obtain m4 : s4.mem = s.mem := h4.mem.trans (h3.mem.trans (h2.mem.trans h1.mem))
  obtain b4 : s4.gpr .r1 = s.mem.readW (off (State.addr base) (bb + 4)) 32 := by
    rw [h4.other .r1 (by decide), h3.other .r1 (by decide), h2.other .r1 (by decide), h1.gpr]
  obtain mm4 : s4.gpr .r2 = s.mem.readW (off (State.addr base) (mm + 4)) 32 := by
    rw [h4.other .r2 (by decide), h3.other .r2 (by decide), h2.gpr, h1.mem]
  obtain t3 : s4.gpr .r3 = s.mem.readW (off (State.addr base) (d + 8)) 32 := by
    rw [h4.other .r3 (by decide), h3.gpr, h2.mem, h1.mem]
  obtain t4 : s4.gpr .r4 = s.mem.readW (off (State.addr base) (d + 12)) 32 := by
    rw [h4.gpr, h3.mem, h2.mem, h1.mem]
  obtain t3n : (s4.gpr .r3).toNat = w32 s.mem (State.addr base) (d + 8) := by rw [t3]
  obtain t4n : (s4.gpr .r4).toNat = w32 s.mem (State.addr base) (d + 12) := by rw [t4]
  obtain b4n : (s4.gpr .r1).toNat = w32 s.mem (State.addr base) (bb + 4) := by rw [b4]
  obtain mm4n : (s4.gpr .r2).toNat = w32 s.mem (State.addr base) (mm + 4) := by rw [mm4]
  -- row i's top: r4:r3 += r7, r8
  rw [WP.seq_iff]
  refine WP.mono (addWord_ok s4 .r7 (by
    rw [t3, t4, K4.gpr .r7 (by decide)]; simp only [w32] at bound; omega_arith)) ?_
  rintro s5 ⟨v5, f5⟩
  rw [WP.seq_iff]
  refine WP.mono (addWord_ok s5 .r8 (by
    rw [v5, t3, t4, K4.gpr .r7 (by decide), f5.regs .r8 (by decide), K4.gpr .r8 (by decide)]
    simp only [w32] at bound; omega_arith)) ?_
  rintro s6 ⟨v6, f6⟩
  -- row i + 1's last word
  rw [WP.seq_iff]
  refine WP.mono (Fios.umaal_ok s6 .r3 .r5 .r1 .r9 (by decide)) ?_
  rintro s7 ⟨v7, f7⟩
  rw [WP.seq_iff]
  refine WP.mono (Fios.umaal_ok s7 .r3 .lr .r2 .r10 (by decide)) ?_
  rintro s8 ⟨v8, f8⟩
  obtain K8 : Rest [.r1, .r2, .r3, .r4, .r5, .lr] s s8 :=
    (K4.mono (by decide)).trans ((macFrame_rest f5).mono (by decide) |>.trans
      ((macFrame_rest f6).mono (by decide) |>.trans ((macFrame_rest f7).mono (by decide) |>.trans
        ((macFrame_rest f8).mono (by decide)))))
  obtain m8 : s8.mem = s.mem := f8.mem.trans (f7.mem.trans (f6.mem.trans (f5.mem.trans m4)))
  obtain p8 : s8.gpr .r0 = base + BitVec.ofNat 32 d := (K8.gpr .r0 (by decide)).trans pd
  obtain ws8 := ws.congr K8.wr
  -- store it, then row i + 1's top: r4:r3 := the high word, += r5, r11
  rw [WP.seq_iff]
  refine wp_str (a := off (State.addr base) d) (by decide)
    (by simpa only [Nat.add_zero] using ws8.ea p8 (imm := 0) (by omega_arith)) (ws8.write (by omega_arith)) fun s9 h9 => ?_
  refine wp_mov (op2_reg _ .r4) fun s10 h10 => ?_
  refine wp_mov (op2_imm (by decide)) fun s11 h11 => WP.block_nil ?_
  obtain hi11 : s11.gpr .r3 = s8.gpr .r4 := by rw [h11.other .r3 (by decide), h10.gpr, h9.gpr]
  have z11 : s11.gpr .r4 = 0 := h11.gpr
  obtain c5 : s11.gpr .r5 = s8.gpr .r5 := by rw [h11.other .r5 (by decide), h10.other .r5 (by decide), h9.gpr]
  obtain c11 : s11.gpr .lr = s8.gpr .lr := by
    rw [h11.other .lr (by decide), h10.other .lr (by decide), h9.gpr]
  rw [WP.seq_iff]
  refine WP.mono (addWord_ok s11 .r5 (by
    rw [hi11, z11, c5]; have := (s8.gpr .r5).isLt; change _ + 0 * _ + _ < _; omega_arith)) ?_
  rintro s12 ⟨v12, f12⟩
  rw [WP.seq_iff]
  refine WP.mono (addWord_ok s12 .lr (by
    rw [v12, hi11, z11, c5, f12.regs .lr (by decide), c11]
    have := (s8.gpr .r5).isLt; have := (s8.gpr .lr).isLt; change _ + 0 * _ + _ + _ < _; omega_arith)) ?_
  rintro s13 ⟨v13, f13⟩
  obtain f1213 := f12.trans f13
  obtain m13 : s13.mem = s9.mem := f1213.mem.trans (h11.mem.trans h10.mem)
  obtain p13 : s13.gpr .r0 = base + BitVec.ofNat 32 d := by
    rw [f1213.regs .r0 (by decide), h11.other .r0 (by decide), h10.other .r0 (by decide), h9.gpr, p8]
  obtain w13 : s13.wr = s.wr := by rw [f1213.wr, h11.wr, h10.wr, h9.wr, K8.wr]
  refine wp_str (a := off (State.addr base) (d + 4)) (by decide) ((ws.congr w13).ea p13 (by omega_arith))
    (by rw [w13]; exact ws.write (by omega_arith)) fun s14 h14 => ?_
  refine wp_str (a := off (State.addr base) (d + 8)) (by decide)
    (by rw [h14.gpr]; exact (ws.congr w13).ea p13 (by omega_arith))
    (by rw [h14.wr, w13]; exact ws.write (by omega_arith)) fun s15 h15 => ?_
  refine wp_dp (op2_imm (by decide)) fun t ht => WP.block_nil ?_
  refine ⟨s8.gpr .r3, s13.gpr .r3, s13.gpr .r4, ?_, ?_, ?_, ?_⟩
  · rw [ht.mem, h15.mem, h14.gpr, h14.mem, m13, h9.mem, m8]
  · -- the arithmetic
    obtain e7 : s6.gpr .r9 = s.gpr .r9 := by
      rw [f6.regs .r9 (by decide), f5.regs .r9 (by decide), K4.gpr .r9 (by decide)]
    obtain e10 : s7.gpr .r10 = s.gpr .r10 := by
      rw [f7.regs .r10 (by decide), f6.regs .r10 (by decide), f5.regs .r10 (by decide), K4.gpr .r10 (by decide)]
    obtain e1 : s6.gpr .r1 = s4.gpr .r1 := by rw [f6.regs .r1 (by decide), f5.regs .r1 (by decide)]
    obtain e2 : s7.gpr .r2 = s4.gpr .r2 := by
      rw [f7.regs .r2 (by decide), f6.regs .r2 (by decide), f5.regs .r2 (by decide)]
    obtain e5 : s6.gpr .r5 = s.gpr .r5 := by
      rw [f6.regs .r5 (by decide), f5.regs .r5 (by decide), K4.gpr .r5 (by decide)]
    obtain e11 : s7.gpr .lr = s.gpr .lr := by
      rw [f7.regs .lr (by decide), f6.regs .lr (by decide), f5.regs .lr (by decide), K4.gpr .lr (by decide)]
    obtain e8 : s5.gpr .r8 = s.gpr .r8 := (f5.regs .r8 (by decide)).trans (K4.gpr .r8 (by decide))
    obtain r4 : s8.gpr .r4 = s6.gpr .r4 := (f8.regs .r4 (by decide)).trans (f7.regs .r4 (by decide))
    rw [t3n, t4n, K4.gpr .r7 (by decide)] at v5
    rw [v5, e8] at v6
    rw [e1, b4n, e7, e5] at v7
    rw [e2, mm4n, e10, e11] at v8
    obtain r5' : s8.gpr .r5 = s7.gpr .r5 := f8.regs .r5 (by decide)
    rw [v12, hi11, z11, c5, f12.regs .lr (by decide), c11] at v13
    unfold carries
    rw [r4] at v13
    rw [show (0 : BitVec 32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at v13
    rw [r5'] at v13
    omega_arith
  · rw [ht.gpr, dpVal, h15.gpr, h14.gpr, p13]
    exact Offset.add_add _ _ _
  · have k11 : Rest [.r0, .r1, .r2, .r3, .r4, .r5, .r6, .lr] s s11 :=
      (K8.mono (by decide)).trans ((h9.rest _).trans ((h10.rest (by decide)).trans (h11.rest (by decide))))
    obtain k13 : Rest [.r0, .r1, .r2, .r3, .r4, .r5, .r6, .lr] s s13 :=
      k11.trans ((macFrame_rest f1213).mono (by decide))
    exact k13.trans ((h14.rest _).trans ((h15.rest _).trans (ht.rest (by decide))))

end VG.Proof.Bignum.Arm.Fios2

end

end


/-! The two-row scan: both rows' products and quotients, divided by `2⁶⁴`. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm.Fios2
open VG VG.Arm VG.Proof.Mont VG.Proof.Bignum.Arm
open VG.Proof.X25519.Arm (Rest)

/-- Three words stored at `d`, read back as a number below the words at `o`. -/
theorem three_words {m : Mem} {base : BitVec 32} {size o d k : Nat} (v0 v1 v2 : BitVec 32)
    (nowrap : base.toNat + size ≤ 2 ^ 32) (fit : d + 12 ≤ size) (hd : d = o + 4 * k) :
    val32 (((m.writeW (off (State.addr base) d) v0).writeW (off (State.addr base) (d + 4)) v1).writeW
        (off (State.addr base) (d + 8)) v2) (State.addr base) o (k + 3) =
      val32 m (State.addr base) o k + 2 ^ (32 * k) * (v0.toNat + 2 ^ 32 * (v1.toNat + 2 ^ 32 * v2.toNat)) := by
  obtain nb : (State.addr base).toNat + size ≤ 2 ^ 32 := by
    simpa only [VG.Proof.X25519.Arm.addr_toNat] using nowrap
  obtain w0 := writeW32_outside m (State.addr base) (d := d) v0 (by omega_arith)
  obtain w1 := writeW32_outside (m.writeW (off (State.addr base) d) v0) (State.addr base) (d := d + 4) v1 (by omega_arith)
  obtain w2 := writeW32_outside ((m.writeW (off (State.addr base) d) v0).writeW (off (State.addr base) (d + 4)) v1)
    (State.addr base) (d := d + 8) v2 (by omega_arith)
  obtain all : Outside (State.addr base) d 12 m _ :=
    (w0.mono (by omega_arith) (by omega_arith)).trans ((w1.mono (by omega_arith) (by omega_arith)).trans (w2.mono (by omega_arith) (by omega_arith)))
  rw [val32_append, all.val32 (by omega_arith) (by omega_arith), ← hd]
  congr 2
  simp only [val32, Nat.mul_zero, Nat.add_zero]
  rw [w32_write_ne nb (by omega_arith) (by omega_arith) (by omega_arith), w32_write_ne nb (by omega_arith) (by omega_arith) (by omega_arith),
    w32_write_self, w32_write_ne nb (by omega_arith) (by omega_arith) (by omega_arith), w32_write_self, w32_write_self]

theorem code_ok (s : State) {base : BitVec 32} {size acc b mod n : Nat}
    (ctx : Fios.Ctx s base size acc b mod n) (positive : 4 ≤ n) (even : n % 2 = 0)
    (ptr : s.gpr .r0 = base + BitVec.ofNat 32 acc)
    (source : s.gpr .r12 = base + BitVec.ofNat 32 b)
    (modulus : s.gpr .r4 = base + BitVec.ofNat 32 mod)
    (count : s.gpr .lr = BitVec.ofNat 32 n)
    (inv2 : s.gpr .r10 = s.gpr .r2)
    (c7 : s.gpr .r7 = 0) (c8 : s.gpr .r8 = 0) (c5 : s.gpr .r5 = 0)
    (inverse : (w32 s.mem (State.addr base) mod * (s.gpr .r2).toNat + 1) % 2 ^ 32 = 0)
    (high : w32 s.mem (State.addr base) (acc + 4 * (n + 1)) = 0) :
    WP isa VG.Impl.Bignum.Arm.Fios2.code s fun t =>
      (∃ q0 q1 : BitVec 32, 2 ^ 64 * val32 t.mem (State.addr base) acc (n + 1) =
        val32 s.mem (State.addr base) acc (n + 2) +
        ((s.gpr .r1).toNat + 2 ^ 32 * (s.gpr .r9).toNat) * val32 s.mem (State.addr base) b n +
        (q0.toNat + 2 ^ 32 * q1.toNat) * val32 s.mem (State.addr base) mod n) ∧
      t.gpr .r0 = base + BitVec.ofNat 32 (acc + 4 * (n + 1)) ∧
      Outside (State.addr base) acc (4 * (n + 1)) s.mem t.mem ∧
      Rest roundClobbers s t := by
  have nowrap := ctx.workspace.nowrap
  have outf := ctx.accFits
  have inf := ctx.bFits
  have modf := ctx.mFits
  rw [VG.Impl.Bignum.Arm.Fios2.code, WP.seq_iff]
  refine WP.mono (first_ok s ctx positive ptr source modulus count inv2 c7 c8 c5 inverse) fun u ⟨iu, left⟩ => ?_
  rw [WP.seq_iff]
  refine WP.mono (loop_ok ctx iu left positive even) fun v iv => ?_
  let d := acc + 4 * (n - 2)
  obtain ws := ctx.workspace.congr iv.rest.wr
  obtain oldT0 := iv.outside.w32 (d := acc + 4 * n) (by omega_arith) (by omega_arith)
  obtain oldT1 := iv.outside.w32 (d := acc + 4 * (n + 1)) (by omega_arith) (by omega_arith)
  obtain oldB := iv.outside.w32 (d := b + 4 * (n - 1)) (by rcases ctx.accB with h | h <;> omega_arith) (by omega_arith)
  obtain oldM := iv.outside.w32 (d := mod + 4 * (n - 1)) (by rcases ctx.accM with h | h <;> omega_arith) (by omega_arith)
  obtain e8 : d + 8 = acc + 4 * n := by omega_arith
  obtain e12 : d + 12 = acc + 4 * (n + 1) := by omega_arith
  obtain eb : b + 4 * (n - 2) + 4 = b + 4 * (n - 1) := by omega_arith
  obtain em : mod + 4 * (n - 2) + 4 = mod + 4 * (n - 1) := by omega_arith
  obtain bound : w32 v.mem (State.addr base) (d + 8) + 2 ^ 32 * w32 v.mem (State.addr base) (d + 12) +
      (v.gpr .r7).toNat + (v.gpr .r8).toNat < 2 ^ 64 := by
    rw [e8, e12, oldT0, oldT1]
    have := (v.gpr .r7).isLt; have := (v.gpr .r8).isLt
    have := (s.mem.readW (off (State.addr base) (acc + 4 * n)) 32).isLt
    rw [high]
    simp only [w32] at *
    omega_arith
  refine WP.mono (top_ok v ws (d := d) (by omega_arith) (by omega_arith) (by omega_arith) iv.outPtr iv.bPtr iv.mPtr bound) ?_
  rintro t ⟨v0, v1, v2, mem, value, pt, rest⟩
  refine ⟨⟨u.gpr .r2, u.gpr .r10, ?_⟩, ?_, ?_, iv.rest.trans (rest.mono (by decide))⟩
  · rw [e8, e12, oldT0, oldT1, eb, em, oldB, oldM, iv.scalar1, iv.quotient1] at value
    obtain stored := three_words (m := v.mem) (o := acc) (k := n - 2) v0 v1 v2 nowrap (by omega_arith) rfl
    rw [← mem, show n - 2 + 3 = n + 1 by omega_arith] at stored
    have prior := iv.value
    -- the old numbers, split at their last words
    obtain eT : val32 s.mem (State.addr base) acc (n + 2) = val32 s.mem (State.addr base) acc n +
        2 ^ 64 * 2 ^ (32 * (n - 2)) * (w32 s.mem (State.addr base) (acc + 4 * n) +
          2 ^ 32 * w32 s.mem (State.addr base) (acc + 4 * (n + 1))) := by
      rw [val32_append s.mem _ acc n 2]
      congr 1
      rw [show 2 ^ 64 * 2 ^ (32 * (n - 2)) = 2 ^ (32 * n) by
        rw [← Nat.pow_add]; congr 1; omega_arith]
      simp only [val32, Nat.mul_zero, Nat.add_zero, show acc + 4 * n + 4 = acc + 4 * (n + 1) by omega_arith]
    obtain eB : val32 s.mem (State.addr base) b n = val32 s.mem (State.addr base) b (n - 2 + 1) +
        2 ^ 32 * 2 ^ (32 * (n - 2)) * w32 s.mem (State.addr base) (b + 4 * (n - 1)) := by
      rw [show n = (n - 2 + 1) + 1 by omega_arith, val32_succ, ← pow32_succ]
      congr 3 <;> omega_arith
    obtain eM : val32 s.mem (State.addr base) mod n = val32 s.mem (State.addr base) mod (n - 2 + 1) +
        2 ^ 32 * 2 ^ (32 * (n - 2)) * w32 s.mem (State.addr base) (mod + 4 * (n - 1)) := by
      rw [show n = (n - 2 + 1) + 1 by omega_arith, val32_succ, ← pow32_succ]
      congr 3 <;> omega_arith
    rw [show n - 2 + 2 = n by omega_arith, show n - 2 + 1 = n - 1 by omega_arith] at prior
    rw [show n - 2 + 1 = n - 1 by omega_arith] at eB eM
    rw [show 2 ^ (32 * n) = 2 ^ 64 * 2 ^ (32 * (n - 2)) by rw [← Nat.pow_add]; congr 1; omega_arith, eB, eM] at prior
    rw [stored, eT, eB, eM]
    unfold carries at prior value
    exact top_value prior value rfl
  · rw [pt, show d + 12 = acc + 4 * (n + 1) by omega_arith]
  · have nb : (State.addr base).toNat + size ≤ 2 ^ 32 := by
      simpa only [VG.Proof.X25519.Arm.addr_toNat] using nowrap
    rw [mem]
    obtain w0 := writeW32_outside v.mem (State.addr base) (d := d) v0 (by omega_arith)
    obtain w1 := writeW32_outside (v.mem.writeW (off (State.addr base) d) v0) (State.addr base) (d := d + 4) v1
      (by omega_arith)
    obtain w2 := writeW32_outside ((v.mem.writeW (off (State.addr base) d) v0).writeW
      (off (State.addr base) (d + 4)) v1) (State.addr base) (d := d + 8) v2 (by omega_arith)
    exact (iv.outside.mono (Nat.le_refl _) (by omega_arith)).trans ((w0.mono (by omega_arith) (by omega_arith)).trans
      ((w1.mono (by omega_arith) (by omega_arith)).trans (w2.mono (by omega_arith) (by omega_arith))))

end VG.Proof.Bignum.Arm.Fios2

end

end

/-! ### `Bignum.Arm.Fios2.Finish`, which only this module used -/

section

/-! The end of a two-row round: clear the top word, move the first operand's
pointer by two words and the remaining rounds down by two. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm.Fios2
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont VG.Proof.Bignum.Arm
open VG.Proof.X25519.Arm (Rest wp_ldr wp_str wp_dp wp_subs op2_imm dpVal)

theorem advanceOperand2_ok (s : State) {base : BitVec 32} {size tmp : Nat}
    (ws : Workspace s base size) (fit : tmp + 20 ≤ size)
    (ptr : s.gpr .r0 = base + BitVec.ofNat 32 tmp) :
    WP isa (.block VG.Impl.Bignum.Arm.Fios2.advanceOperand2) s fun t =>
      t.mem = s.mem.writeW (off (State.addr base) (tmp + 16))
        (s.mem.readW (off (State.addr base) (tmp + 16)) 32 + 8) ∧ Rest [.r4] s t := by
  unfold VG.Impl.Bignum.Arm.Fios2.advanceOperand2
  refine wp_ldr (by decide) (ws.ea ptr (by omega_using [fit])) (ws.read fit) fun u hu => ?_
  refine wp_dp (op2_imm (by decide)) fun v hv => ?_
  obtain wv := (ws.congr hu.wr).congr hv.wr
  obtain pv := (hv.other .r0 (by decide)).trans ((hu.other .r0 (by decide)).trans ptr)
  refine wp_str (by decide) (wv.ea pv (by omega_using [fit])) (wv.write fit) fun t ht => WP.block_nil ?_
  refine ⟨?_, ?_⟩
  · rw [ht.mem, hv.mem, hu.mem, hv.gpr, dpVal, hu.gpr]
  · exact (hu.rest (by simp)).trans ((hv.rest (by simp)).trans (ht.rest _))

theorem decrementRounds2_ok (s : State) {base : BitVec 32} {size tmp : Nat}
    (ws : Workspace s base size) (fit : tmp + 24 ≤ size)
    (ptr : s.gpr .r0 = base + BitVec.ofNat 32 tmp) :
    WP isa (.block VG.Impl.Bignum.Arm.Fios2.decrementRounds2) s fun t =>
      t.mem = s.mem.writeW (off (State.addr base) (tmp + 20))
        (s.mem.readW (off (State.addr base) (tmp + 20)) 32 - 2) ∧
      t.z = (s.mem.readW (off (State.addr base) (tmp + 20)) 32 - 2 == 0) ∧ Rest [.lr] s t := by
  unfold VG.Impl.Bignum.Arm.Fios2.decrementRounds2
  refine wp_ldr (by decide) (ws.ea ptr (by omega_using [fit])) (ws.read fit) fun u hu => ?_
  refine wp_subs (op2_imm (by decide)) fun v hv hz => ?_
  obtain wv := (ws.congr hu.wr).congr hv.wr
  obtain pv := (hv.other .r0 (by decide)).trans ((hu.other .r0 (by decide)).trans ptr)
  refine wp_str_z (by decide) (wv.ea pv (by omega_using [fit])) (wv.write fit) fun t ht htz => WP.block_nil ?_
  refine ⟨?_, ?_, ?_⟩
  · rw [ht.mem, hv.mem, hu.mem, hv.gpr, hu.gpr]
  · rw [htz, hz, hu.gpr]
  · exact (hu.rest (by simp)).trans ((hv.rest (by simp)).trans (ht.rest _))

def finishMem2 (mem : Mem) (base : Addr) (top tmp : Nat) : Mem :=
  ((mem.writeW (off base top) (0 : BitVec 32)).writeW (off base (tmp + 16))
    (mem.readW (off base (tmp + 16)) 32 + 8)).writeW (off base (tmp + 20))
    (mem.readW (off base (tmp + 20)) 32 - 2)

theorem finish_ok (s : State) {base : BitVec 32} {size top tmp : Nat}
    (ws : Workspace s base size) (fit : tmp + 24 ≤ size) (htmp : tmp = top + 12)
    (ptr : s.gpr .r0 = base + BitVec.ofNat 32 top) :
    WP isa (.block VG.Impl.Bignum.Arm.Fios2.finish) s fun t =>
      t.mem = finishMem2 s.mem (State.addr base) top tmp ∧
      t.gpr .r0 = base + BitVec.ofNat 32 tmp ∧
      t.z = (s.mem.readW (off (State.addr base) (tmp + 20)) 32 - 2 == 0) ∧
      Rest [.r0, .r3, .r4, .lr] s t := by
  have hn := ws.nowrap
  rw [VG.Impl.Bignum.Arm.Fios2.finish, List.append_assoc]
  apply WP.block_append_iff.mpr
  refine WP.mono (clearTop_ok s ws (by omega_using [fit, htmp]) ptr) ?_
  rintro u ⟨mem1, ptr1, keep1⟩
  rw [← htmp] at ptr1
  obtain wr1 := writeW32_outside s.mem (State.addr base) (d := top) (0 : BitVec 32) (by omega)
  rw [← mem1] at wr1
  obtain oldPtr := outside_read32 wr1 (d := tmp + 16) (by omega_using [htmp]) (by omega_using [fit, hn])
  obtain oldCount := outside_read32 wr1 (d := tmp + 20) (by omega_using [htmp]) (by omega_using [fit, hn])
  apply WP.block_append_iff.mpr
  refine WP.mono (advanceOperand2_ok u (ws.congr keep1.wr) (by omega_using [fit]) ptr1) ?_
  rintro v ⟨mem2, keep2⟩
  obtain wr2 := writeW32_outside u.mem (State.addr base) (d := tmp + 16)
    (u.mem.readW (off (State.addr base) (tmp + 16)) 32 + 8) (by omega_using [fit, hn])
  rw [← mem2] at wr2
  obtain oldCount2 := (outside_read32 wr2 (d := tmp + 20) (by omega_using []) (by omega_using [fit, hn])).trans oldCount
  refine WP.mono (decrementRounds2_ok v ((ws.congr keep1.wr).congr keep2.wr) fit
    ((keep2.gpr .r0 (by simp)).trans ptr1)) ?_
  rintro t ⟨mem3, zero, keep3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem3, oldCount2, mem2, oldPtr, mem1, finishMem2]
  · rw [keep3.gpr .r0 (by simp), keep2.gpr .r0 (by simp), ptr1]
  · rw [zero, oldCount2]
  · exact (keep1.mono (by simp_all)).trans
      ((keep2.mono (by simp_all)).trans (keep3.mono (by simp_all)))

theorem finish_meta {mem : Mem} {base : BitVec 32} {size top tmp a b mod acc n i : Nat} {inv : BitVec 32}
    (nowrap : base.toNat + size ≤ 2 ^ 32) (fit : tmp + 32 ≤ size) (htmp : tmp = top + 12)
    (hdr : RoundMeta mem base tmp a b mod acc n i inv) (hi : i + 2 ≤ n) :
    RoundMeta (finishMem2 mem (State.addr base) top tmp) base tmp a b mod acc n (i + 2) inv := by
  obtain hb : (State.addr base).toNat + size ≤ 2 ^ 32 := by
    rw [VG.Proof.X25519.Arm.addr_toNat]
    exact nowrap
  have stable (d : Nat) (hd : d + 4 ≤ 32) (sep : d + 4 ≤ 16 ∨ 24 ≤ d) :
      (finishMem2 mem (State.addr base) top tmp).readW (off (State.addr base) (tmp + d)) 32 =
        mem.readW (off (State.addr base) (tmp + d)) 32 := by
    apply BitVec.eq_of_toNat_eq
    change w32 (finishMem2 mem (State.addr base) top tmp) (State.addr base) (tmp + d) =
      w32 mem (State.addr base) (tmp + d)
    rw [finishMem2, w32_write_ne hb (by omega_using [fit]) (by omega_using [fit, hd]) (by omega_using [sep]),
      w32_write_ne hb (by omega_using [fit]) (by omega_using [fit, hd]) (by omega_using [sep]),
      w32_write_ne hb (by omega_using [fit, htmp]) (by omega_using [fit, hd]) (by omega_using [htmp])]
  obtain ap : (finishMem2 mem (State.addr base) top tmp).readW (off (State.addr base) (tmp + 16)) 32 =
      mem.readW (off (State.addr base) (tmp + 16)) 32 + 8 := by
    apply BitVec.eq_of_toNat_eq
    change w32 (finishMem2 mem (State.addr base) top tmp) (State.addr base) (tmp + 16) = _
    rw [finishMem2, w32_write_ne hb (by omega_using [fit]) (by omega_using [fit]) (by omega_using []), w32_write_self]
  obtain count : (finishMem2 mem (State.addr base) top tmp).readW (off (State.addr base) (tmp + 20)) 32 =
      mem.readW (off (State.addr base) (tmp + 20)) 32 - 2 := by
    rw [finishMem2, Mem.readW_writeW_self32]
  refine ⟨(stable 0 (by decide) (by decide)).trans hdr.count,
    (stable 4 (by decide) (by decide)).trans hdr.bPtr,
    (stable 8 (by decide) (by decide)).trans hdr.mPtr,
    (stable 12 (by decide) (by decide)).trans hdr.inverse, ?_, ?_,
    (stable 28 (by decide) (by decide)).trans hdr.accPtr⟩
  · rw [ap, hdr.aPtr]
    change base + BitVec.ofNat 32 (a + 4 * i) + BitVec.ofNat 32 8 = _
    rw [Offset.add_add]
    congr 1
  · rw [count, hdr.remaining]
    change BitVec.ofNat 32 (n - i) - BitVec.ofNat 32 2 = _
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega_using [hi])]
    congr 1

theorem finish_value {mem : Mem} {base : Addr} {size acc top tmp n : Nat}
    (nowrap : base.toNat + size ≤ 2 ^ 32) (fit : tmp + 24 ≤ size)
    (htop : top = acc + 4 * (n + 1)) (htmp : tmp = top + 12) :
    val32 (finishMem2 mem base top tmp) base acc (n + 2) = val32 mem base acc (n + 1) ∧
      Outs base [(acc, 4 * (n + 2)), (tmp + 16, 8)] mem (finishMem2 mem base top tmp) := by
  obtain k1 := writeW32_outside mem base (d := top) (0 : BitVec 32) (by omega)
  obtain k2 := writeW32_outside (mem.writeW (off base top) (0 : BitVec 32)) base (d := tmp + 16)
    (mem.readW (off base (tmp + 16)) 32 + 8) (by omega_using [nowrap, fit])
  obtain k3 := writeW32_outside ((mem.writeW (off base top) (0 : BitVec 32)).writeW
    (off base (tmp + 16)) (mem.readW (off base (tmp + 16)) 32 + 8)) base (d := tmp + 20)
    (mem.readW (off base (tmp + 20)) 32 - 2) (by omega_using [nowrap, fit])
  obtain low1 := k1.val32 (d := acc) (k := n + 1) (by omega_using [htop]) (by omega)
  obtain low2 := k2.val32 (d := acc) (k := n + 1) (by omega_using [htop, htmp]) (by omega)
  obtain low3 := k3.val32 (d := acc) (k := n + 1) (by omega_using [htop, htmp]) (by omega)
  obtain hi2 := k2.w32 (d := top) (by omega_using [htmp]) (by omega)
  obtain hi3 := k3.w32 (d := top) (by omega_using [htmp]) (by omega)
  refine ⟨?_, ?_⟩
  · rw [show n + 2 = (n + 1) + 1 by omega_using [], val32_succ, finishMem2, low3, low2, low1,
      ← htop, hi3, hi2, w32_write_self]
    simp only [show (0 : BitVec 32).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
  · exact (Outs.of_outside (k1.mono (o' := acc) (n' := 4 * (n + 2)) (by omega_using [htop]) (by omega_using [htop])) (by simp)).trans
      ((Outs.of_outside (k2.mono (o' := tmp + 16) (n' := 8) (by omega_using []) (by omega_using [])) (by simp)).trans
        (Outs.of_outside (k3.mono (o' := tmp + 16) (n' := 8) (by omega_using []) (by omega_using [])) (by simp)))

end VG.Proof.Bignum.Arm.Fios2

end

end


/-! The two-row round meets the two-row round contract. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm.Fios2
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont VG.Proof.Bignum.Arm
open VG.Proof.X25519.Arm (Rest ofNat_beq_zero)

/-- An accumulator below `2m`, for `m` of `n` words, has a zero top word. -/
theorem top_zero {mem : Mem} {base : Addr} {acc m n : Nat}
    (hT : val32 mem base acc (n + 2) < 2 * m) (hm : m < 2 ^ (32 * n)) :
    w32 mem base (acc + 4 * (n + 1)) = 0 := by
  rw [show n + 2 = (n + 1) + 1 by omega_using [], val32_succ] at hT
  obtain p : 2 ^ (32 * (n + 1)) = 2 ^ 32 * 2 ^ (32 * n) := pow32_succ n
  rw [p] at hT
  by_contra hne
  have : 2 ^ 32 * 2 ^ (32 * n) ≤ 2 ^ 32 * 2 ^ (32 * n) * w32 mem base (acc + 4 * (n + 1)) :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
  have : 2 * 2 ^ (32 * n) ≤ 2 ^ 32 * 2 ^ (32 * n) := Nat.mul_le_mul_right _ (by decide)
  omega_arith

/-- A check of `c` from the public registers `rs`, by the analysis for `pub`. -/
private theorem keeping (pub rs : List Reg) {P : State → State → Prop} {c : Prog isa}
    (hp : ∀ s t, P s t → ∀ r ∈ rs, s.gpr r = t.gpr r)
    {hint : VG.Taint.Hint VG.Arm.Taint.T}
    (hc : ((Taint.analysis pub).check (VG.Arm.Taint.ofRegs rs) c hint).isSome = true) :
    RelCT isa P c (fun _ _ => True) := by
  intro s t tr₁ tr₂ u v h ex ey
  obtain ⟨τ, ht⟩ := Option.isSome_iff_exists.mp hc
  exact ⟨(VG.Taint.check_sound ht (VG.Arm.Taint.agree_ofRegs (hp s t h)) ex ey).1, trivial⟩

/-- What `first` starts from. -/
structure ScanReady (base : BitVec 32) (size acc b mod n : Nat) (s : State) : Prop where
  ctx : Fios.Ctx s base size acc b mod n
  ptr : s.gpr .r0 = base + BitVec.ofNat 32 acc
  source : s.gpr .r12 = base + BitVec.ofNat 32 b
  modulus : s.gpr .r4 = base + BitVec.ofNat 32 mod
  count : s.gpr .lr = BitVec.ofNat 32 n
  inv2 : s.gpr .r10 = s.gpr .r2
  c7 : s.gpr .r7 = 0
  c8 : s.gpr .r8 = 0
  c5 : s.gpr .r5 = 0
  inverse : (w32 s.mem (State.addr base) mod * (s.gpr .r2).toNat + 1) % 2 ^ 32 = 0

/-- Between iterations: the loop's invariant for some operands. -/
def Scanning (base : BitVec 32) (size acc b mod n j : Nat) (s : State) : Prop :=
  ∃ s0 a0 q0 a1 q1, Fios.Ctx s0 base size acc b mod n ∧
    Inv s0 a0 q0 a1 q1 base acc b mod n j j s ∧ Left base acc n j s

/-- Two scans at the same word have the same pointers. -/
theorem Scanning.pointers {base : BitVec 32} {size acc b mod n j : Nat} {s t : State}
    (hs : Scanning base size acc b mod n j s) (ht : Scanning base size acc b mod n j t) :
    ∀ r ∈ [Reg.r0, .r12, .r4], s.gpr r = t.gpr r := by
  obtain ⟨_, _, _, _, _, _, is, _⟩ := hs
  obtain ⟨_, _, _, _, _, _, it, _⟩ := ht
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact is.outPtr.trans it.outPtr.symm
  · exact is.bPtr.trans it.bPtr.symm
  · exact is.mPtr.trans it.mPtr.symm

theorem first_ct {base : BitVec 32} {size acc b mod n : Nat} (positive : 4 ≤ n) :
    RelCT isa (fun s t => ScanReady base size acc b mod n s ∧ ScanReady base size acc b mod n t)
      VG.Impl.Bignum.Arm.Fios2.first
      (fun s t => Scanning base size acc b mod n 0 s ∧ Scanning base size acc b mod n 0 t) := by
  refine pair_posts (keeping [.r0, .r12, .r4] [.r0, .r12, .r4] ?_ (by taint_decide)) fun s h =>
    WP.mono (first_ok s h.ctx positive h.ptr h.source h.modulus h.count h.inv2 h.c7 h.c8 h.c5 h.inverse)
      fun t ht => ⟨s, _, _, _, _, h.ctx, ht.1, ht.2⟩
  intro s t h r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact h.1.ptr.trans h.2.ptr.symm
  · exact h.1.source.trans h.2.source.symm
  · exact h.1.modulus.trans h.2.modulus.symm

/-- The count is in memory, so the branch is public because the invariant
says what the count is, not by the taint analysis. -/
theorem loop_ct {base : BitVec 32} {size acc b mod n : Nat} (positive : 4 ≤ n) (even : n % 2 = 0) :
    RelCT isa (fun s t => Scanning base size acc b mod n 0 s ∧ Scanning base size acc b mod n 0 t)
      VG.Impl.Bignum.Arm.Fios2.loop
      (fun s t => Scanning base size acc b mod n (n - 2) s ∧ Scanning base size acc b mod n (n - 2) t) := by
  let I := fun k s t => ∃ j, j + 2 + 2 * k = n ∧ 0 < k ∧
    Scanning base size acc b mod n j s ∧ Scanning base size acc b mod n j t
  have step (k : Nat) : RelCT isa (I k) VG.Impl.Bignum.Arm.Fios2.body fun s t =>
      isa.eval .ne s = isa.eval .ne t ∧
      (isa.eval .ne s = some false →
        Scanning base size acc b mod n (n - 2) s ∧ Scanning base size acc b mod n (n - 2) t) ∧
      (isa.eval .ne s = some true → ∃ i < k, I i s t) := by
    apply RelCT.exists_
    intro j s t tr1 tr2 u v h e1 e2
    obtain ⟨hjk, hk, hs, ht⟩ := h
    have wp (s : State) (h : Scanning base size acc b mod n j s) :
        WP isa VG.Impl.Bignum.Arm.Fios2.body s fun t =>
          Scanning base size acc b mod n (j + 2) t ∧ t.z = decide (j + 2 + 2 = n) := by
      obtain ⟨s0, a0, q0, a1, q1, ctx, inv, left⟩ := h
      exact WP.mono (body_ok ctx inv left (by omega_using [hjk, hk])) fun t h =>
        ⟨⟨s0, a0, q0, a1, q1, ctx, h.1, h.2.1⟩, h.2.2⟩
    obtain ⟨trace, ⟨hu, zu⟩, ⟨hv, zv⟩⟩ := pair_posts (keeping [.r0, .r12, .r4] [.r0, .r12, .r4]
      (fun s t h => Scanning.pointers h.1 h.2) (by taint_decide)) wp s t tr1 tr2 u v ⟨hs, ht⟩ e1 e2
    refine ⟨trace, ?_, fun stop => ?_, fun go => ?_⟩
    · change some (!u.z) = some (!v.z)
      rw [zu, zv]
    · change some (!u.z) = some false at stop
      have last : j + 2 = n - 2 := by
        by_contra hne
        rw [zu, decide_eq_false (by omega_using [hne])] at stop
        cases stop
      rw [last] at hu hv
      exact ⟨hu, hv⟩
    · change some (!u.z) = some true at go
      have more : j + 2 + 2 ≠ n := by
        intro eq
        rw [zu, decide_eq_true eq] at go
        cases go
      exact ⟨k - 1, by omega_using [hk], j + 2, by omega_using [hjk, hk], by omega_using [hjk, hk, more], hu, hv⟩
  exact (RelCT.loop I step ((n - 2) / 2)).mono
    (fun _ _ h => ⟨0, by omega_using [positive, even], by omega_using [positive], h⟩) (fun _ _ h => h)

/-- The scan's schedule is public, and it ends with the pointer `code_ok` gives. -/
theorem code_ct {base : BitVec 32} {size acc b mod n : Nat} (positive : 4 ≤ n) (even : n % 2 = 0) :
    RelCT isa (fun s t => ScanReady base size acc b mod n s ∧ ScanReady base size acc b mod n t)
      VG.Impl.Bignum.Arm.Fios2.code (fun _ _ => True) := by
  unfold VG.Impl.Bignum.Arm.Fios2.code
  exact (first_ct positive).seq ((loop_ct positive even).seq
    (keeping [.r0] [.r0, .r12, .r4] (fun s t h => Scanning.pointers h.1 h.2) (by taint_decide)))

/-- `args` establishes what the scan starts from: the two words of the first
operand, a zero top word and unchanged memory. -/
theorem args_ready (s : State) {base : BitVec 32} {size tmp a b mod acc n i : Nat} {inv : BitVec 32}
    (ctx : RoundCtx s base size tmp a b mod acc n)
    (hdr : RoundMeta s.mem base tmp a b mod acc n i inv) (hi : i + 2 ≤ n)
    (ptr : s.gpr .r0 = base + BitVec.ofNat 32 tmp)
    (hInv : (val32 s.mem (State.addr base) mod n * inv.toNat + 1) % 2 ^ 32 = 0) :
    WP isa (.block VG.Impl.Bignum.Arm.Fios2.args) s fun u =>
      ScanReady base size acc b mod n u ∧
      (u.gpr .r1).toNat = w32 s.mem (State.addr base) (a + 4 * i) ∧
      (u.gpr .r9).toNat = w32 s.mem (State.addr base) (a + 4 * i + 4) ∧
      u.mem = s.mem ∧ Rest roundClobbers s u := by
  refine WP.mono (args_ok s ctx hdr hi ptr) ?_
  rintro u ⟨a0, a1, p0, p12, p4, p2, p10, cnt, c7, c8, c5, memU, restU⟩
  obtain split : val32 s.mem (State.addr base) mod n =
      w32 s.mem (State.addr base) mod + 2 ^ 32 * val32 s.mem (State.addr base) (mod + 4) (n - 1) := by
    calc
      _ = val32 s.mem (State.addr base) mod ((n - 1) + 1) := by congr 1; omega_using [hi]
      _ = _ := rfl
  refine ⟨⟨⟨ctx.workspace.congr restU.wr, ctx.accFits, ctx.bFits, ctx.mFits, ctx.accB, ctx.accM⟩,
    p0, p12, p4, cnt, p10.trans p2.symm, c7, c8, c5, ?_⟩, by rw [a0], by rw [a1], memU, restU⟩
  rw [memU, p2]
  rw [split, Nat.add_mul, Nat.add_right_comm, Nat.mul_assoc, Nat.add_mul_mod_self_left] at hInv
  exact hInv

theorem round_law : MontPipeline.PairLaw VG.Impl.Bignum.Arm.Fios2.round := by
  intro s base size tmp a b mod acc n i inv ctx even hdr hi ptr hT hB hInv
  have count := ctx.count
  have nowrap := ctx.workspace.nowrap
  have fits := ctx.tmpFits
  have layout := ctx.layout
  rw [VG.Impl.Bignum.Arm.Fios2.round, WP.seq_iff]
  refine WP.mono (args_ready s ctx hdr hi ptr hInv) ?_
  rintro u ⟨r, a0n, a1n, memU, restU⟩
  obtain high : w32 u.mem (State.addr base) (acc + 4 * (n + 1)) = 0 := by
    rw [memU]
    exact top_zero hT (val32_lt s.mem (State.addr base) mod n)
  rw [WP.seq_iff]
  refine WP.mono (code_ok u r.ctx (by omega_using [count]) even r.ptr r.source r.modulus r.count r.inv2
    r.c7 r.c8 r.c5 r.inverse high) ?_
  rintro v ⟨⟨q0, q1, value⟩, ptrV, outsideV, keepV⟩
  rw [memU, a0n, a1n] at value
  rw [memU] at outsideV
  obtain hdrV := hdr.of_outside outsideV (by omega_using [layout]) (by omega_using [nowrap, fits])
  refine WP.mono (finish_ok (top := acc + 4 * (n + 1)) (tmp := tmp) v (ctx.workspace.congr (restU.trans keepV).wr)
    (by omega_using [fits]) (by omega_using [layout]) ptrV) ?_
  rintro t ⟨memT, ptrT, zero, keepT⟩
  obtain nowrap' : (State.addr base).toNat + size ≤ 2 ^ 32 := by
    simpa only [VG.Proof.X25519.Arm.addr_toNat] using nowrap
  obtain ⟨result, frame⟩ := finish_value (mem := v.mem) (acc := acc) (n := n) (tmp := tmp)
    nowrap' (by omega_using [fits]) rfl (by omega_using [layout])
  rw [← memT] at result frame
  obtain hq : q0.toNat + 2 ^ 32 * q1.toNat < 2 ^ 64 := by
    have := q0.isLt; have := q1.isLt; omega_using []
  obtain hA : w32 s.mem (State.addr base) (a + 4 * i) + 2 ^ 32 * w32 s.mem (State.addr base) (a + 4 * i + 4) <
      2 ^ 64 := by
    have := (s.mem.readW (off (State.addr base) (a + 4 * i)) 32).isLt
    have := (s.mem.readW (off (State.addr base) (a + 4 * i + 4)) 32).isLt
    simp only [w32]; omega_using []
  obtain value' : 2 ^ 64 * val32 t.mem (State.addr base) acc (n + 2) =
      val32 s.mem (State.addr base) acc (n + 2) +
        (w32 s.mem (State.addr base) (a + 4 * i) + 2 ^ 32 * w32 s.mem (State.addr base) (a + 4 * i + 4)) *
          val32 s.mem (State.addr base) b n +
        (q0.toNat + 2 ^ 32 * q1.toNat) * val32 s.mem (State.addr base) mod n := by
    rw [result, value]
  refine ⟨?_, ptrT, ⟨_, hq, value'⟩, MontPipeline.pair_lt value' hT hA hB hq, ?_, ?_, ?_⟩
  · rw [memT]
    exact finish_meta nowrap fits (by omega_using [layout]) hdrV hi
  · have enlarged : Outside (State.addr base) acc (4 * (n + 2)) s.mem v.mem :=
      outsideV.mono (Nat.le_refl _) (by omega_using [])
    exact (Outs.of_outside enlarged (by simp)).trans frame
  · rw [zero, hdrV.remaining]
    change (BitVec.ofNat 32 (n - i) - BitVec.ofNat 32 2 == 0) = _
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega_using [hi]), ofNat_beq_zero (by omega)]
    simp only [show n - i - 2 = 0 ↔ i + 2 = n by omega_using [hi]]
  · exact restU.trans (keepV.trans (keepT.mono (by decide)))

/-- The scan ends with the pointer at the accumulator's top word. -/
theorem code_ptr {base : BitVec 32} {size acc b mod n : Nat} (positive : 4 ≤ n) (even : n % 2 = 0)
    (s : State) (h : ScanReady base size acc b mod n s ∧
      w32 s.mem (State.addr base) (acc + 4 * (n + 1)) = 0) :
    WP isa VG.Impl.Bignum.Arm.Fios2.code s fun t =>
      t.gpr .r0 = base + BitVec.ofNat 32 (acc + 4 * (n + 1)) :=
  WP.mono (code_ok s h.1.ctx positive even h.1.ptr h.1.source h.1.modulus h.1.count h.1.inv2
    h.1.c7 h.1.c8 h.1.c5 h.1.inverse h.2) fun _ h => h.2.1

theorem round_ct {base : BitVec 32} {size tmp a b mod acc n i : Nat} (even : n % 2 = 0) (hi : i + 2 ≤ n) :
    RelCT isa (fun s t => RoundReady base size tmp a b mod acc n i s ∧
      RoundReady base size tmp a b mod acc n i t)
      VG.Impl.Bignum.Arm.Fios2.round (fun _ _ => True) := by
  intro s t tr1 tr2 u v h e1 e2
  have positive : 4 ≤ n := h.1.ctx.count
  let R := fun s : State => ScanReady base size acc b mod n s ∧
    w32 s.mem (State.addr base) (acc + 4 * (n + 1)) = 0
  have args := pair_posts (P := RoundReady base size tmp a b mod acc n i) (Q := R)
    (args_ct.mono (fun _ _ h => ⟨h.1.stage, h.2.stage⟩) (fun _ _ h => h)) fun s h => by
      obtain ⟨inv, hdr, inverse⟩ := h.secret
      refine WP.mono (args_ready s h.ctx hdr hi h.ptr inverse) ?_
      rintro t ⟨r, _, _, mem, _⟩
      refine ⟨r, ?_⟩
      rw [mem]
      exact top_zero h.bound (val32_lt s.mem (State.addr base) mod n)
  have scan := pair_posts (P := R)
    ((code_ct positive even).mono (fun _ _ h => ⟨h.1.1, h.2.1⟩) (fun _ _ h => h))
    (code_ptr positive even)
  have finish : RelCT isa (fun s t => s.gpr .r0 = base + BitVec.ofNat 32 (acc + 4 * (n + 1)) ∧
      t.gpr .r0 = base + BitVec.ofNat 32 (acc + 4 * (n + 1)))
      (.block VG.Impl.Bignum.Arm.Fios2.finish) (fun _ _ => True) := by
    apply RelCT.taint (A := taint) (Taint.ofRegs [.r0]) _ (by taint_decide)
    intro s t h
    exact Taint.agree_ofRegs (by simpa using h.1.trans h.2.symm)
  exact (args.seq (scan.seq finish)) s t tr1 tr2 u v h e1 e2

end VG.Proof.Bignum.Arm.Fios2

end

end

/-! ### `Bignum.Arm.MontPipelinePairCT`, which only this module used -/

section

/-! The public schedule of a loop of two-row rounds. -/

@[expose] public section
namespace VG.Proof.Bignum.Arm.MontPipeline
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont VG.Proof.Bignum.Arm

/-- A two-row round has a public schedule for its public index and count. -/
def PairCTLaw (round : Prog isa) : Prop :=
  ∀ {base : BitVec 32} {size tmp a b mod acc n i : Nat}, n % 2 = 0 → i + 2 ≤ n →
    RelCT isa (fun s t => RoundReady base size tmp a b mod acc n i s ∧
      RoundReady base size tmp a b mod acc n i t) round (fun _ _ => True)

theorem pair_round_ready (round : Prog isa) (law : PairLaw round) {base : BitVec 32}
    {size tmp a b mod acc n i : Nat} (even : n % 2 = 0) (hi : i + 2 ≤ n)
    (s : State) (h : RoundReady base size tmp a b mod acc n i s) :
    WP isa round s fun t => RoundReady base size tmp a b mod acc n (i + 2) t ∧
      t.z = decide (i + 2 = n) := by
  obtain ⟨inv, hdr, inverse⟩ := h.secret
  refine WP.mono (law s h.ctx even hdr hi h.ptr h.bound h.operand inverse) ?_
  intro t post
  have nowrap := h.ctx.workspace.nowrap
  have fitsB := h.ctx.bFits
  have fitsM := h.ctx.mFits
  have accB := h.ctx.accB
  have accM := h.ctx.accM
  have tmpB := h.ctx.tmpB
  have tmpM := h.ctx.tmpM
  obtain oldB := post.outside.val32 (d := b) (k := n) (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only <;> omega_arith) (by omega_using [nowrap, fitsB])
  obtain oldM := post.outside.val32 (d := mod) (k := n) (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only <;> omega_arith) (by omega_using [nowrap, fitsM])
  refine ⟨⟨h.ctx.congr post.rest.wr, ⟨inv, post.hdr, ?_⟩, post.ptr, ?_, ?_⟩, post.zero⟩
  · rw [oldM]; exact inverse
  · rw [oldM]; exact post.bound
  · rw [oldB, oldM]; exact h.operand

theorem pair_rounds_ct (round : Prog isa) (law : PairLaw round) (ctLaw : PairCTLaw round)
    {base : BitVec 32} {size tmp a b mod acc n : Nat} (even : n % 2 = 0) :
    RelCT isa (fun s t => RoundReady base size tmp a b mod acc n 0 s ∧
      RoundReady base size tmp a b mod acc n 0 t) (VG.Impl.Bignum.Arm.MontPipeline.rounds round)
      (fun _ _ => True) := by
  let I := fun k s t => ∃ i, i + 2 * k = n ∧ 0 < k ∧
    RoundReady base size tmp a b mod acc n i s ∧ RoundReady base size tmp a b mod acc n i t
  obtain step : ∀ k, RelCT isa (I k) round fun s t => isa.eval .ne s = isa.eval .ne t ∧
      (isa.eval .ne s = some false → True) ∧
      (isa.eval .ne s = some true → ∃ j < k, I j s t) := by
    intro k
    apply RelCT.exists_
    intro i s t tr1 tr2 u v h e1 e2
    obtain ⟨hik, hk, hs, ht⟩ := h
    obtain hi : i + 2 ≤ n := by omega_using [hik, hk]
    obtain ⟨trace, posts⟩ := pair_posts (ctLaw even hi) (pair_round_ready round law even hi)
      s t tr1 tr2 u v ⟨hs, ht⟩ e1 e2
    obtain ⟨⟨hu, zu⟩, ⟨hv, zv⟩⟩ := posts
    refine ⟨trace, ?_, fun _ => trivial, ?_⟩
    · change some (!u.z) = some (!v.z)
      rw [zu, zv]
    · intro branch
      obtain ne : i + 2 ≠ n := by
        intro eq
        change some (!u.z) = some true at branch
        simp only [zu, eq, decide_true, Bool.not_true] at branch
        cases branch
      exact ⟨k - 1, by omega_using [hk], i + 2, by omega_using [hik, hk], by omega_using [hik, hk, ne], hu, hv⟩
  apply (RelCT.loop I step (n / 2)).mono _ (fun _ _ h => h)
  intro s t h
  have count := h.1.ctx.count
  exact ⟨0, by omega_using [even], by omega_using [count], h⟩

theorem PairCTLaw.loop {round : Prog isa} (law : PairLaw round) (ctLaw : PairCTLaw round) :
    LoopCTLaw round :=
  fun even => pair_rounds_ct round law ctLaw even

end VG.Proof.Bignum.Arm.MontPipeline

end

end


/-! One two-row UMAAL kernel supplies every caller of the shared Montgomery backend. -/

@[expose] public section
namespace VG.Proof.Variants.RsaMont.Arm.Umaal
open VG VG.Impl.Bignum.Arm VG.Proof.Bignum.Arm

def variant : MontBackend := montCallFios2_backend
  (MontPipeline.PairLaw.loop Fios2.round_law)
  (MontPipeline.PairCTLaw.loop Fios2.round_law fun even hi => Fios2.round_ct even hi)

end VG.Proof.Variants.RsaMont.Arm.Umaal
