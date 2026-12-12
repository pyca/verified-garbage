module

public import VerifiedGarbage.Impl.Ffdh.Arm.ParameterCandidate
public import VerifiedGarbage.Proof.Bignum.Arm.Workspace
import VerifiedGarbage.Proof.Ffdh.Arm.Block
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Omega

/-! Fixed native local stores used by parameter generation. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Bignum.Arm VG.Proof.Ffdh.Arm
open VG.Proof.X25519.Arm (Rest)

theorem saveR1_ok {s : State} {d : Nat} (stack : Workspace s s.sp 72) (fit : d + 4 ≤ 72) :
    WP isa (.block (VG.Impl.Ffdh.Arm.ParameterCandidate.save .r1 d)) s fun t =>
      t.mem = s.mem.writeW (State.addr (s.sp + BitVec.ofNat 32 d)) (s.gpr .r1) ∧ Rest [.r12] s t := by
  have write : InRegions s.wr (State.addr (s.sp + BitVec.ofNat 32 d)) 4 := by
    rw [VG.Arm.addr_add (by have := stack.nowrap; omega_using [fit, this])]
    exact stack.write fit
  have offset : d < 4096 := by omega_using [fit]
  refine withRest_all [.r12] ?_ (by rfl) (by rfl)
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.save
  ffrun [BitVec.add_zero, write, offset]

theorem saveWord_ok {s : State} {d : Nat} (stack : Workspace s s.sp 72) (fit : d + 4 ≤ 72)
    (value : BitVec 32) (enc : encodable value = true) :
    WP isa (.block (([.mov .r1 (.imm value)] : List Instr) ++ VG.Impl.Ffdh.Arm.ParameterCandidate.save .r1 d)) s fun t =>
      t.mem = s.mem.writeW (State.addr (s.sp + BitVec.ofNat 32 d)) value ∧ Rest [.r1, .r12] s t := by
  have write : InRegions s.wr (State.addr (s.sp + BitVec.ofNat 32 d)) 4 := by
    rw [VG.Arm.addr_add (by have := stack.nowrap; omega_using [fit, this])]
    exact stack.write fit
  have offset : d < 4096 := by omega_using [fit]
  refine withRest_all [.r1, .r12] ?_ (by rfl) (by rfl)
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.save
  ffrun [List.cons_append, List.nil_append, BitVec.add_zero, write, enc, offset]

/-- `lr` saved in the frame's word `d`. -/
theorem saveLr_ok {s : State} {d : Nat} (stack : Workspace s s.sp 72) (fit : d + 4 ≤ 72) :
    WP isa (.block (VG.Impl.Ffdh.Arm.ParameterCandidate.save .lr d)) s fun t =>
      t.mem = s.mem.writeW (State.addr (s.sp + BitVec.ofNat 32 d)) (s.gpr .lr) ∧ Rest [.r12] s t := by
  have write : InRegions s.wr (State.addr (s.sp + BitVec.ofNat 32 d)) 4 := by
    rw [VG.Arm.addr_add (by have := stack.nowrap; omega_using [fit, this])]
    exact stack.write fit
  have offset : d < 4096 := by omega_using [fit]
  refine withRest_all [.r12] ?_ (by rfl) (by rfl)
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.save
  ffrun [List.cons_append, List.nil_append, BitVec.add_zero, write, offset]

/-- `lr` loaded from the frame's word `d`. -/
theorem loadLr_ok {s : State} {d : Nat} (stack : Workspace s s.sp 72) (fit : d + 4 ≤ 72) :
    WP isa (.block [.ldrSp .lr d]) s fun t =>
      (t.gpr .lr = s.mem.readW (State.addr (s.sp + BitVec.ofNat 32 d)) 32 ∧ t.mem = s.mem) ∧ Rest [.lr] s t := by
  have read : InRegions (s.rd ++ s.wr) (State.addr (s.sp + BitVec.ofNat 32 d)) 4 := by
    rw [VG.Arm.addr_add (by have := stack.nowrap; omega_using [fit, this])]
    exact stack.read fit
  have offset : d < 4096 := by omega_using [fit]
  refine withRest_all [.lr] ?_ (by rfl) (by rfl)
  ffrun [read, offset]

end VG.Proof.Ffdh.Arm.ParameterCandidate
