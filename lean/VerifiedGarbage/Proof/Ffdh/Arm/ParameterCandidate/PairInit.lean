module

public import VerifiedGarbage.Impl.Ffdh.Arm.ParameterCandidate
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.PairState
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.Table
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.SieveControl
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.SieveContext

/-! Initialize the paired sieve with the existing table cursor and rejection flag. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG.Impl.Ffdh.Arm.ParameterCandidate (trialCount trialSym sieveLocation)
open VG VG.Arm VG.Proof.Mont VG.Proof.X25519.Arm

private theorem setReg_self (s : State) (r : Reg) : s.setReg r (s.gpr r) = s := by
  have eq : (fun q => if q = r then s.gpr r else s.gpr q) = s.gpr := by
    funext q
    by_cases same : q = r <;> simp [same]
  cases s
  simpa only [State.setReg, State.mk.injEq, and_true] using eq

private theorem repeat_no_effect {s : State} {i : Instr} (h : exec i s = some s) (n : Nat)
    {P : State → Prop} (hs : P s) : WP isa (.block (List.replicate n i)) s P := by
  induction n with
  | zero => exact WP.block_nil hs
  | succ n ih => exact WP.cons h ih

private theorem sieveLocation_ok (s : State) :
    WP isa (.block sieveLocation) s fun t => t = s.setReg .r11 (s.syms trialSym) := by
  let u := s.setReg .r11 (s.syms trialSym)
  have mv : exec (.mov .r11 (.reg .r11)) u = some u :=
    congrArg some (setReg_self u _)
  have add : exec (.dp .add .r11 .r11 (.imm 0)) u = some u := by
    change some (u.setReg .r11 (u.gpr .r11 + 0#32)) = some u
    rw [BitVec.add_zero, setReg_self]
  refine WP.cons exec_adrSym (WP.block_append_iff.mpr ?_)
  exact repeat_no_effect mv 5 (repeat_no_effect add 12 rfl)

theorem pairInit_ok {s : State} {dst base : BitVec 32} {n : Nat} (h : SieveContext dst base n s)
    (sym : s.syms trialSym = base) :
    WP isa VG.Impl.Ffdh.Arm.ParameterCandidate.sieveInit s
      (PairInv s dst base n (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (State.addr dst) n)) 0) := by
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.sieveInit
  have ptr_ok : WP isa (.block sieveLocation) s fun u =>
      (u.gpr .r11 = base ∧ u.mem = s.mem) ∧ Rest [.r11] s u :=
    WP.mono (sieveLocation_ok s) fun _ eq => by
      subst eq
      exact ⟨⟨(RegUpd.gpr_setReg_self _ _ _).trans sym, rfl⟩, (Upd.setReg _ _ _).rest (by simp)⟩
  refine WP.seq (WP.mono ptr_ok ?_)
  rintro u ⟨⟨ptr, memory⟩, rest⟩
  have ctx := h.after_memory memory rest
  refine WP.mono (sieveInitTail_ok u ctx.read.frame.space ctx.widthBound ctx.read.width) ?_
  rintro t ⟨⟨cursor, count, memT⟩, restT⟩
  have changed : Frame [sieveLocal u.sp] u.mem t.mem := by
    rw [memT]
    exact sieveLocal_frame u 0#32
  have finalCtx := ctx.after_frame changed restT
  have bytes := ctx.bytes_after changed
  rw [memory] at bytes
  have total : Rest sieveRegs s t := (rest.mono (by simp [sieveRegs])).trans (restT.mono (by simp [sieveRegs]))
  have positive := trialCount_positive n
  refine ⟨finalCtx, by omega_using [], ?_, count, ?_, ?_, ?_, total⟩
  · simpa only [Nat.mul_zero, BitVec.add_zero] using cursor.trans ptr
  · rw [restT.sp, memT, Mem.readW_writeW_self32]
    rfl
  · rw [bytes]
  · rwa [memory, rest.sp] at changed

end VG.Proof.Ffdh.Arm.ParameterCandidate
