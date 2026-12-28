module
public import VerifiedGarbage.Proof.Framework.X86.RelCT
public import VerifiedGarbage.Impl.Rsa.X86.PrivChecked
public import VerifiedGarbage.Proof.Mont.X86.Words

import VerifiedGarbage.Proof.Rsa.X86.PrivStatusMask
import VerifiedGarbage.Proof.Dsa.X86.TimingBlocks
import VerifiedGarbage.Proof.Rsa.X86.PrivZeroTest
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Framework.X86.Wp

/-! # Complete branchless private-result release decision -/

@[expose] public section
namespace VG.Proof.Rsa.X86.PrivChecked
open VG VG.X86 VG.X86.Wp VG.Proof.Mont.X86 VG.Impl.Rsa.X86.PrivChecked VG.Proof.Dsa.X86

/-- The comparison's result: the acceptance bit at the top, ORed with a byte
that is zero exactly when the results are equal. -/
def Packed (v : BitVec 32) (accepted equal : Bool) : Prop :=
  ∃ d : BitVec 32, d.toNat < 256 ∧ v = (BitVec.ofNat 32 accepted.toNat).rotateRight 1 ||| d ∧
    (d = 0 ↔ equal = true)

theorem unpack_vals (accepted : Bool) (d : BitVec 32) (hd : d.toNat < 256) :
    ((BitVec.ofNat 32 accepted.toNat).rotateRight 1 ||| d) &&& 255 = d ∧
    ((BitVec.ofNat 32 accepted.toNat).rotateRight 1 ||| d) >>> 31 = BitVec.ofNat 32 accepted.toNat := by
  have top : ∀ a : Nat, a ≤ 1 → ((BitVec.ofNat 32 a).rotateRight 1 ||| d).toNat = 2 ^ 31 * a + d.toNat := by
    intro a ha
    have rot : ((BitVec.ofNat 32 a).rotateRight 1).toNat = 2 ^ 31 * a := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;> decide
    rw [BitVec.toNat_or, rot, Nat.two_pow_add_eq_or_of_lt (by omega_using [hd])]
  have e := top accepted.toNat (by cases accepted <;> decide)
  have hb : accepted.toNat ≤ 1 := by cases accepted <;> decide
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, e, show (255 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega_using [hd, hb]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_using [hb])]
    omega_using [hd, hb]

theorem masks_ok (s : State) (accepted equal : Bool) (pack : Packed (s.gpr .ebx) accepted equal) :
    WP isa (.block masks) s fun t =>
      t.gpr .edx = -BitVec.ofNat 32 (accepted && equal).toNat ∧
      t.gpr .ebx = (if accepted then if equal then 1 else 2 else 0) ∧
      t.mem = s.mem ∧ Keeps [.eax, .edx, .ecx, .ebx] s t := by
  obtain ⟨d, dlt, dv, dz⟩ := pack
  obtain ⟨low, high⟩ := unpack_vals accepted d dlt
  unfold masks
  rw [List.append_assoc, List.append_assoc]
  unfold unpack
  refine wp_movS rfl fun a A _ => ?_
  refine wp_logicS (.inl rfl) rfl fun b B => ?_
  have db : b.gpr .edx = d := by rw [B.gpr, A.gpr, dv]; exact low
  show WP isa (.block (zeroTest .edx ++ ([.shift .shr .ebx 31] ++ statusMask))) b _
  refine WP.block_append (WP.mono (zeroTest_ok b (acc := .edx)) fun u ⟨E, M, K⟩ => ?_)
  have Eu : u.gpr .eax = BitVec.ofNat 32 equal.toNat := by
    rw [E, db]
    simp only [dz, Bool.decide_eq_true]
  refine wp_shr (by decide) fun v V _ => ?_
  have good : v.gpr .ebx = BitVec.ofNat 32 accepted.toNat := by
    rw [V.gpr, K.1 .ebx (by decide), B.other .ebx (by decide), A.other .ebx (by decide), dv]; exact high
  refine WP.mono (statusMask_ok v accepted equal good (by rw [V.other .eax (by decide)]; exact Eu))
    fun t ⟨D, Bt, Mt, Kt⟩ => ?_
  refine ⟨D, Bt, Mt.trans (V.mem.trans (M.trans (B.mem.trans A.mem))), ?_⟩
  exact (A.keeps.mono (by decide)).trans ((B.keeps.mono (by decide)).trans ((K.mono (by decide)).trans
    ((V.keeps.mono (by decide)).trans (Kt.mono (by decide)))))

theorem masks_relCT : RelCT isa (VG.X86.Taint.Agree (τr [.esp])) (.block masks)
    (VG.X86.Taint.Agree (τr [.esp])) := checkedBlockInvariant rfl rfl

end VG.Proof.Rsa.X86.PrivChecked
