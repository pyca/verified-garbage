module

public import VerifiedGarbage.Proof.Bignum.Arm.PcPush
public import VerifiedGarbage.Proof.Bignum.Arm.PdChecked
public import VerifiedGarbage.Proof.Bignum.Words
public import VerifiedGarbage.Proof.Framework.Arm.CallF
import VerifiedGarbage.Proof.Bignum.Arm.ExponentCheck
import VerifiedGarbage.Proof.Bignum.Arm.ExponentFlag
import VerifiedGarbage.Proof.Bignum.Arm.PcStack
import VerifiedGarbage.Proof.Bignum.Arm.PdFail
import VerifiedGarbage.Proof.Bignum.Arm.PdImported
import VerifiedGarbage.Proof.Bignum.Arm.PublicArgs
import VerifiedGarbage.Proof.Framework.Arm.Spill
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Mont.Words
import VerifiedGarbage.TCB.Arm.Isa


/-! # The secret acceptance slot does not overlap saved AAPCS registers -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Proof.Mont

theorem public_callee_saved {s t : State} {base dst : BitVec 32} {len k : Nat} {g : Reg → BitVec 32}
    (saved : Spill.Saved s.mem (State.addr s.sp) g pcCalleeSaved)
    (frame : Frame [⟨State.addr base, 8 * len⟩, ⟨off (State.addr s.sp) 48, 4⟩, ⟨State.addr dst, k⟩,
      FrameStack.belowA s.sp 48] s.mem t.mem)
    (call : 48 ≤ s.sp.toNat)
    (workspace : (⟨State.addr s.sp, 56⟩ : Region).Disjoint ⟨State.addr base, 8 * len⟩)
    (output : (⟨State.addr s.sp, 56⟩ : Region).Disjoint ⟨State.addr dst, k⟩) :
    Spill.Saved t.mem (State.addr s.sp) g pcCalleeSaved := by
  intro p hp
  have fit : p.2 + 4 ≤ 56 := by
    simp only [pcCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have gap : p.2 + 4 ≤ 48 ∨ 52 ≤ p.2 := by
    simp only [pcCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have sub : (⟨off (State.addr s.sp) p.2, 4⟩ : Region).Sub ⟨State.addr s.sp, 56⟩ :=
    Offset.sub_base _ fit
  have keep := frame.readW (a := off (State.addr s.sp) p.2) (w := 32) (r := ⟨off (State.addr s.sp) p.2, 4⟩) (by simp [Region.Contains])
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact workspace.sub_left sub
      · exact Offset.disjoint _ gap (by omega_using [fit]) (by decide)
      · exact output.sub_left sub
      · exact (below48_apart (n := 56) call (by decide)).sub_left sub) (by decide : 32 / 8 < 2 ^ 64)
  exact keep.trans (saved p hp)

end VG.Proof.Bignum.Arm

end

/-! # Complete ARMv7 checked public RSA body, including invalid-key failures -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.X25519.Arm (Rest)

theorem pdBody_ok (A : CallOp) (s : State) {base dst np ep xp : BitVec 32} {len k eLen N R : Nat} {eb xb : List Byte}
    (h : PdBodyInput base dst np ep xp len k eLen N R eb xb s) :
    WP isa (PdFn.body A.op) s fun t =>
      (if Spec.Rsa.exponentValid (Spec.Rsa.os2ip eb) then PdOutput dst k N R eb xb t
       else t.gpr .r0 = 0 ∧ Spec.Rsa.bytesAt t.mem (State.addr dst) k = List.replicate k 0) ∧
      Frame [⟨State.addr base, 8 * len⟩, ⟨off (State.addr s.sp) 48, 4⟩, ⟨State.addr dst, k⟩,
        FrameStack.belowA s.sp 48] s.mem t.mem ∧
      Rest roundClobbers s t := by
  rw [PdFn.body, WP.seq_iff]
  refine WP.mono (publicExponentArgs_ok s h.stack) ?_
  rintro u ⟨pointer, count, memU, restU⟩
  have hu := h.of_mem memU restU ((restU.gpr .r0 (by decide)).trans h.ptr)
  have length := hu.buffers.exponent.length
  rw [WP.seq_iff]
  refine WP.mono (exponentCheck_ok u
    (by rw [length]; exact hu.buffers.exponentPositive)
    (by rw [length]; have := hu.buffers.exponentFits; have := hu.buffers.maxLength; omega_arith)
    (by rw [length]; exact hu.buffers.exponent.fits)
    (by rw [length]; exact hu.buffers.exponent.read) hu.buffers.exponent.byte pointer
    (by rw [length]; exact count)) ?_
  rintro v ⟨status, memV, restV⟩
  have hv := hu.of_mem memV restV ((restV.gpr .r0 (by decide)).trans hu.ptr)
  rw [WP.seq_iff]
  refine WP.mono (exponentFlag_ok v status) ?_
  rintro z ⟨zero, memZ, restZ⟩
  have hz := hv.of_mem memZ restZ ((restZ.gpr .r0 (by decide)).trans hv.ptr)
  have rest : Rest roundClobbers s z := (restU.mono (by decide)).trans
    ((restV.mono (by decide)).trans (restZ.mono (by decide)))
  have mem : z.mem = s.mem := memZ.trans (memV.trans memU)
  refine WP.ite (!Spec.Rsa.exponentValid (Spec.Rsa.os2ip eb)) (by change some z.z = _; rw [zero]) ?_ ?_
  · intro invalid
    have invalidE : Spec.Rsa.exponentValid (Spec.Rsa.os2ip eb) = false := by simpa using invalid
    refine WP.mono (pdFail_ok z hz) ?_
    rintro t ⟨status, bytes, frame, restT⟩
    simp only [invalidE, Bool.false_eq_true, ite_false]
    rw [mem] at frame
    exact ⟨⟨status, bytes⟩, frame.mono (by simp), rest.trans restT⟩
  · intro valid
    have validE : Spec.Rsa.exponentValid (Spec.Rsa.os2ip eb) = true := by simpa using valid
    refine WP.mono (pdImported_ok A z hz) ?_
    rintro t ⟨result, frame, restT⟩
    rw [mem, rest.sp] at frame
    simp only [validE, ite_true]
    exact ⟨result, frame, rest.trans restT⟩

end VG.Proof.Bignum.Arm
