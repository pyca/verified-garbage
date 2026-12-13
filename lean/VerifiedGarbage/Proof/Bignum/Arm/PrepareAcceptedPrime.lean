module

public import VerifiedGarbage.Impl.Bignum.Arm.CrtAcceptance
public import VerifiedGarbage.Impl.Bignum.Arm.PrepareAcceptedPrime
public import VerifiedGarbage.Proof.Bignum.Arm.PreparePrime
public import VerifiedGarbage.Proof.Bignum.Arm.Workspace
import VerifiedGarbage.Proof.Bignum.Arm.HeaderBridge
import VerifiedGarbage.Proof.Bignum.Arm.HeaderStore
import VerifiedGarbage.Proof.Bignum.Arm.PcEntry
import VerifiedGarbage.Proof.Bignum.Arm.RestoreBase
import VerifiedGarbage.Proof.Bignum.Arm.SetSmallFn
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PlainSimp


/-! # Copy the validity bit without exposing it in control flow -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Impl.Bignum.Arm.Crt VG.Proof.Mont
open VG.Proof.X25519.Arm (Rest wp_ldr wp_str)

theorem crt_installAcceptance_ok (s : State) {base : BitVec 32} {size : Nat}
    (ws : Workspace s base size) (fit : 216 ≤ size) (ptr : s.gpr .r0 = base)
    (stackFit : s.sp.toNat + 52 ≤ 2 ^ 32)
    (read : InRegions (s.rd ++ s.wr) (off (State.addr s.sp) 48) 4) :
    WP isa (.block installAcceptance) s fun t =>
      t.mem = s.mem.writeW (off (State.addr base) 212) (s.mem.readW (off (State.addr s.sp) 48) 32) ∧
      Outside (State.addr base) 212 4 s.mem t.mem ∧ Rest [.r11, .r12] s t := by
  unfold installAcceptance
  refine wp_stackAddr (by decide) fun u h => ?_
  refine wp_ldr (a := off (State.addr s.sp) 48) (by decide)
    (by rw [h.gpr, BitVec.add_zero]; exact addr_add (by omega_using [stackFit]))
    (by rw [h.rd, h.wr]; exact read) fun v j => ?_
  refine wp_str (a := off (State.addr base) 212) (by decide)
    (by rw [j.other .r0 (by decide), h.other .r0 (by decide), ptr]
        exact addr_add (by have := ws.nowrap; omega_using [fit, this]))
    (by rw [j.wr, h.wr]; exact ws.write fit) fun t k => WP.block_nil ?_
  have mem : t.mem = s.mem.writeW (off (State.addr base) 212) (s.mem.readW (off (State.addr s.sp) 48) 32) := by
    rw [k.mem, j.gpr, j.mem, h.mem]
  refine ⟨mem, ?_, (h.rest (by simp)).trans ((j.rest (by simp)).trans ((k.rest []).mono (by simp)))⟩
  rw [mem]
  exact writeW32_outside _ _ _ (by decide)

end VG.Proof.Bignum.Arm

end

/-! # The saved validation bit establishes the sanitized-factor precondition -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Impl.Bignum.Arm.Crt VG.Proof.Mont
open VG.Proof.Rsa.Mont (numAt arrAt)
open VG.Proof.X25519.Arm (Rest)

theorem crt_primeAcceptance_ready (s : State) {base : BitVec 32} {len w : Nat}
    (h : LayoutFrameReady base len w s) (stackFit : s.sp.toNat + 52 ≤ 2 ^ 32)
    (read : InRegions (s.rd ++ s.wr) (off (State.addr s.sp) 48) 4)
    (bit : (s.mem.readW (off (State.addr s.sp) 48) 32).toNat ≤ 1)
    (valid : (s.mem.readW (off (State.addr s.sp) 48) 32).toNat ≠ 0 →
      1 < numAt s.mem (State.addr base) w 0 ∧ numAt s.mem (State.addr base) w 0 % 2 = 1) :
    WP isa (.block installAcceptance) s fun t => PrimeInput base len w t ∧
      numAt t.mem (State.addr base) w 0 = numAt s.mem (State.addr base) w 0 ∧
      (t.mem.readW (off (State.addr base) 212) 32) = s.mem.readW (off (State.addr s.sp) 48) 32 ∧
      Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest [.r11, .r12] s t := by
  have fit : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have small : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fit; omega_using [fit]
  have nowrap := h.workspace.nowrap
  refine WP.mono (crt_installAcceptance_ok s h.workspace (by omega_using [small]) h.ptr stackFit read) ?_
  rintro t ⟨mem, outside, rest⟩
  have kl := control_outside_layout (by decide : 128 ≤ 212) outside h.layout
  have frame := outside_workspace outside (by omega_using [small] : 212 + 4 ≤ 8 * len)
  have number : numAt t.mem (State.addr base) w 0 = numAt s.mem (State.addr base) w 0 := by
    have bound := Nat.le_trans (array_end_le (w := w) (j := 0) (by decide : 0 < 8)) fit
    rw [numAt_native, numAt_native]
    apply VG.Proof.Mont.Outside.val32 outside
    · right; simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_using []
    · omega_using [nowrap, bound]
  have value : t.mem.readW (off (State.addr base) 212) 32 = s.mem.readW (off (State.addr s.sp) 48) 32 := by
    rw [mem, Mem.readW_writeW_self32]
  refine ⟨⟨⟨⟨h.workspace.congr rest.wr, kl.2, kl.1.trans h.width,
    (rest.gpr .r0 (by simp)).trans h.ptr⟩, ?_, ?_, ?_⟩, ?_, ?_⟩, number, value, frame, rest⟩
  · rw [rest.rd, rest.wr, rest.sp]; exact h.stackRead
  · rw [rest.sp]; exact h.stackSep
  · exact saved_base_kept frame h.stackSep h.saved rest.sp
  · rw [value]; exact bit
  · rw [value, number]; exact valid

end VG.Proof.Bignum.Arm

end

/-! # Exact Montgomery preparation for accepted and rejected CRT factors -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Impl.Bignum.Arm.Crt VG.Proof.Mont
open VG.Proof.Rsa.Mont (numAt)
open VG.Proof.X25519.Arm (Rest)

structure AcceptedPrimeInput (base : BitVec 32) (len w : Nat) (s : State) : Prop
    extends LayoutFrameReady base len w s where
  stackFit : s.sp.toNat + 52 ≤ 2 ^ 32
  flagRead : InRegions (s.rd ++ s.wr) (off (State.addr s.sp) 48) 4
  bit : (s.mem.readW (off (State.addr s.sp) 48) 32).toNat ≤ 1
  valid : (s.mem.readW (off (State.addr s.sp) 48) 32).toNat ≠ 0 →
    1 < numAt s.mem (State.addr base) w 0 ∧ numAt s.mem (State.addr base) w 0 % 2 = 1

theorem prepareAcceptedPrime_ok (s : State) {base : BitVec 32} {len w : Nat}
    (h : AcceptedPrimeInput base len w s) (countFits : 128 * w < 2 ^ 32) :
    WP isa prepareAcceptedPrime s fun t =>
      let M := safePrime (s.mem.readW (off (State.addr s.sp) 48) 32).toNat (numAt s.mem (State.addr base) w 0)
      DoubleLoopReady base len w 0 t ∧ numAt t.mem (State.addr base) w 0 = M ∧
      numAt t.mem (State.addr base) w 4 = 2 ^ (128 * w) % M ∧
      Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest roundClobbers s t := by
  rw [prepareAcceptedPrime, WP.seq_iff]
  refine WP.mono (crt_primeAcceptance_ready s h.toLayoutFrameReady h.stackFit h.flagRead h.bit h.valid) ?_
  rintro u ⟨ready, number, value, frameU, restU⟩
  refine WP.mono (preparePrime_ok u ready countFits) ?_
  rintro t ⟨done, modulus, r2, frameT, restT⟩
  rw [number, value] at modulus r2
  exact ⟨done, modulus, r2, frameU.trans frameT, (restU.mono (by decide)).trans restT⟩

end VG.Proof.Bignum.Arm
