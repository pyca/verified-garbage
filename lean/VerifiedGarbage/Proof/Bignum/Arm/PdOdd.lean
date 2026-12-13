module

public import VerifiedGarbage.Impl.Bignum.Arm.ArrayCompare
public import VerifiedGarbage.Impl.Bignum.Arm.PdChecks
public import VerifiedGarbage.Proof.Bignum.Arm.PdCheckState
public import VerifiedGarbage.Proof.Bignum.Arm.RoundState
public import VerifiedGarbage.Proof.Bignum.Arm.SanitizeModulusCT
public import VerifiedGarbage.Proof.Bignum.Words
import VerifiedGarbage.Proof.Bignum.Arm.ArrayCompare
import VerifiedGarbage.Proof.Bignum.Arm.LayoutFrameReady
import VerifiedGarbage.Proof.Bignum.Arm.PdOddFinish
import VerifiedGarbage.Proof.Bignum.Arm.PdParity
import VerifiedGarbage.Proof.Bignum.Arm.SetSmallFn
import VerifiedGarbage.Proof.Bignum.Arm.SmallConstLayout
import VerifiedGarbage.Proof.Framework.Block


/-! # Check that the public packed modulus exceeds one -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (arrAt numAt Operand)
open VG.Proof.X25519.Arm (Rest)

theorem pdCheckFirst_ok (s : State) {base : BitVec 32} {len w N R : Nat}
    (h : PdCheckState base len w N R s) :
    WP isa (.seq (smallConst 7 1) (arrayCompare 7 0)) s fun t =>
      PdCheckState base len w N R t ∧ t.gpr .r11 = BitVec.ofNat 32 (decide (1 < N)).toNat ∧
      Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest roundClobbers s t := by
  rw [WP.seq_iff]
  refine WP.mono (smallConstLayout_ok s 1 h.ready.workspace h.ready.layout h.ready.width h.ready.ptr
    (by decide : 7 < 8) (by decide) (by decide) h.ready.stackRead h.ready.stackSep h.ready.saved) ?_
  rintro u ⟨_, _, one, outside, frameU, restU, ptr⟩
  have keeps := outside_array_keeps outside (len := len) (by have := h.ready.workspace.nowrap; omega_using [this])
  have readyU := h.ready.after_array keeps frameU restU ptr
  have hu := h.after_array readyU restU keeps (by decide) (by decide)
  refine WP.mono (arrayCompare_ok u hu.ready (by decide : 7 < 8) (by decide : 0 < 8)
    (by decide) (by decide)) ?_
  rintro t ⟨readyT, flag, keepsT, frameT, restT⟩
  rw [one, hu.modulus] at flag
  refine ⟨hu.after_array readyT restT keepsT (by decide) (by decide), ?_, frameU.trans frameT, restU.trans restT⟩
  by_cases valid : 1 < N <;> simpa [valid] using flag

end VG.Proof.Bignum.Arm

end

/-! # The public precomputation checks include exact odd-modulus validation -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (numAt)
open VG.Proof.X25519.Arm (Rest)

theorem pdOdd_ok (s : State) {base : BitVec 32} {len w : Nat} {accepted : Bool}
    (h : LayoutFrameReady base len w s) (fit : s.sp.toNat + 52 ≤ 2 ^ 32)
    (read : InRegions (s.rd ++ s.wr) (off (State.addr s.sp) 48) 4)
    (flag : s.mem.readW (off (State.addr s.sp) 48) 32 = BitVec.ofNat 32 accepted.toNat) :
    WP isa pdOdd s fun t =>
      t.gpr .r11 = BitVec.ofNat 32 (accepted && decide (numAt s.mem (State.addr base) w 0 % 2 = 1)).toNat ∧
      t.z = !(accepted && decide (numAt s.mem (State.addr base) w 0 % 2 = 1)) ∧
      t.mem = s.mem ∧ Rest [.r1, .r11] s t := by
  have positive : 0 < w := by have := h.width ▸ h.layout.1; omega_using [this]
  rw [pdOdd, WP.seq_iff]
  refine WP.mono (pdOddRead_ok s h fit read) ?_
  rintro u ⟨byte, saved, memU, restU⟩
  refine WP.mono (pdOddFinish_ok u) ?_
  rintro t ⟨value, zero, memT, restT⟩
  have parity : (s.mem (off (State.addr base) (Proof.Rsa.Mont.arrAt w 0))).setWidth 32 &&& 1 =
      BitVec.ofNat 32 (numAt s.mem (State.addr base) w 0 % 2) := numAt_parity_word s.mem _ positive
  rw [byte, saved, flag, parity] at value zero
  have bit : BitVec.ofNat 32 accepted.toNat &&& BitVec.ofNat 32 (numAt s.mem (State.addr base) w 0 % 2) =
      BitVec.ofNat 32 (accepted && decide (numAt s.mem (State.addr base) w 0 % 2 = 1)).toNat := by
    have cases : numAt s.mem (State.addr base) w 0 % 2 = 0 ∨ numAt s.mem (State.addr base) w 0 % 2 = 1 := by omega_using []
    rcases cases with hh | hh <;> cases accepted <;> simp [hh]
  rw [bit] at value zero
  refine ⟨value, ?_, memT.trans memU, restU.trans restT⟩
  rw [zero]
  cases accepted && decide (numAt s.mem (State.addr base) w 0 % 2 = 1) <;> rfl

end VG.Proof.Bignum.Arm
