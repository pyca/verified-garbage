module

public import VerifiedGarbage.Proof.Ed25519.Arm.ScalarABI
public import VerifiedGarbage.Spec.Ed25519.Contract
import VerifiedGarbage.Proof.Ed25519.Arm.ScalarCodec
import VerifiedGarbage.Proof.Ed25519.Arm.PackField
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub

/-! Restoration of `lr` and the saved registers after the scalar tail. -/

@[expose] public section

namespace VG.Proof.Ed25519.Arm
open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm

abbrev scalarFinishClob : List Reg := [.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12]

/-- `lr` back from `r11`, and the callee-saved registers restored. -/
theorem scalarFinish_ok {b : BitVec 32} {s : State} (hc : Ctx b s)
    {g : Reg → BitVec 32} (hs : ScalarSaved (State.addr b) g s.mem) :
    WP isa (.block scalarFinish) s fun t =>
      (∀ i < 8, t.gpr (scalarSavedReg i) = g (scalarSavedReg i)) ∧ t.gpr .lr = s.gpr .r11 ∧
      Rest (.lr :: scalarFinishClob) s t ∧ t.mem = s.mem := by
  rw [scalarFinish]
  refine wp_mov (op2_reg _ _) fun u hu => ?_
  refine WP.mono (scalarRestore_ok (hc.of_rest (hu.rest (ws := [.lr]) (by decide)) (by decide))
    (hu.mem ▸ hs)) fun t ⟨saved, kt, mt⟩ =>
    ⟨saved, by rw [kt.gpr _ (by decide), hu.gpr], (hu.rest (by decide)).trans (kt.mono (by decide)),
      by rw [mt, hu.mem]⟩

end VG.Proof.Ed25519.Arm
