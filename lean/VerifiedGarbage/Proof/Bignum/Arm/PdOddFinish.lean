module

public import VerifiedGarbage.Impl.Bignum.Arm.PdChecks
public import VerifiedGarbage.Proof.Bignum.Arm.SanitizeModulusCT
public import VerifiedGarbage.Proof.X25519.Arm.Instr
import VerifiedGarbage.Proof.Bignum.Arm.HeaderBridge
import VerifiedGarbage.Proof.Bignum.Arm.Stack
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp


/-! # Load the modulus's low byte and the public sanity-check bit -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (arrAt)
open VG.Proof.X25519.Arm (Rest wp_ldr wp_ldrb)

theorem pdOddRead_ok (s : State) {base : BitVec 32} {len w : Nat}
    (h : LayoutFrameReady base len w s) (fit : s.sp.toNat + 52 ≤ 2 ^ 32)
    (read : InRegions (s.rd ++ s.wr) (off (State.addr s.sp) 48) 4) :
    WP isa pdOddRead s fun t =>
      t.gpr .r1 = (s.mem (off (State.addr base) (arrAt w 0))).setWidth 32 ∧
      t.gpr .r11 = s.mem.readW (off (State.addr s.sp) 48) 32 ∧
      t.mem = s.mem ∧ Rest [.r1, .r11] s t := by
  have nowrap := h.workspace.nowrap
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have end0 := array_end_le (w := w) (by decide : 0 < 8)
  have small : 128 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_using [fits]
  have header := nativeHeader_of_layout s.mem base nowrap (Nat.le_refl _) h.layout
  rw [h.width] at header
  rw [pdOddRead, WP.seq_iff]
  refine wp_ldr (a := off (State.addr base) 64) (by decide)
    (by rw [h.ptr]; exact addr_add (by omega_using [nowrap, small])) (h.workspace.read (by omega_using [small])) fun u a => WP.block_nil ?_
  have ptrU : u.gpr .r1 = base + BitVec.ofNat 32 (arrAt w 0) := a.gpr.trans (header.array 0 (by decide))
  rw [WP.seq_iff]
  refine wp_ldrb (a := off (State.addr base) (arrAt w 0)) (by decide)
    (by rw [ptrU, BitVec.add_zero]; exact addr_add (by omega_using [nowrap, fits, end0]))
    (by rw [a.rd, a.wr]; exact ⟨_, List.mem_append_right _ h.workspace.writable,
      Offset.contains_base _ (by omega_using [fits, end0]) (by omega_using [nowrap, fits, end0])⟩) fun v b => WP.block_nil ?_
  refine wp_loadStack (a := off (State.addr s.sp) 48) (by decide)
    (by rw [b.sp, a.sp]; exact addr_add (by omega_using [fit]))
    (by rw [b.rd, b.wr, a.rd, a.wr]; exact read) fun t c => WP.block_nil ?_
  exact ⟨by rw [c.other .r1 (by decide), b.gpr, a.mem],
    by rw [c.gpr, b.mem, a.mem], c.mem.trans (b.mem.trans a.mem),
    (a.rest (by simp)).trans ((b.rest (by simp)).trans (c.rest (by simp)))⟩

end VG.Proof.Bignum.Arm

end

/-! # Combine the public comparison and parity bits into one branch condition -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm
open VG.Proof.X25519.Arm (Rest wp_dp wp_subs op2_imm op2_reg dpVal)

theorem pdOddFinish_ok (s : State) :
    WP isa (.block pdOddFinish) s fun t =>
      t.gpr .r11 = s.gpr .r11 &&& (s.gpr .r1 &&& 1) ∧
      t.z = ((s.gpr .r11 &&& (s.gpr .r1 &&& 1)) == 0) ∧
      t.mem = s.mem ∧ Rest [.r1, .r11] s t := by
  unfold pdOddFinish
  refine wp_dp (op2_imm (by decide)) fun u a => ?_
  refine wp_dp (op2_reg _ _) fun v b => ?_
  refine wp_subs (op2_imm (by decide)) fun t c zero => WP.block_nil ?_
  have value : v.gpr .r11 = s.gpr .r11 &&& (s.gpr .r1 &&& 1) := by
    rw [b.gpr, dpVal, a.other .r11 (by decide), a.gpr, dpVal]
  have subzero : v.gpr .r11 - (0 : BitVec 32) = v.gpr .r11 := BitVec.sub_zero _
  exact ⟨by rw [c.gpr, subzero, value], by rw [zero, subzero, value],
    c.mem.trans (b.mem.trans a.mem),
    (a.rest (by simp)).trans ((b.rest (by simp)).trans (c.rest (by simp)))⟩

end VG.Proof.Bignum.Arm
