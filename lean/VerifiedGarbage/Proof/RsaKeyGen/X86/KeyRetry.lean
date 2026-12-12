module

public import VerifiedGarbage.Impl.RsaKeyGen.X86.KeyExponent
public import VerifiedGarbage.Impl.RsaKeyGen.X86.KeyIO
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Rsa.X86.KeyWs
import Aesop.BuiltinRules
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Mont.X86.ExponentShift
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Rsa.KeyBits32
import VerifiedGarbage.Proof.Rsa.X86.KeyScalar


/-! # Branch only on the public exponent, at its full 64-bit width -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.Key
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Rsa.X86.Keys
open VG.Impl.Rsa.X86.Keys hiding slot
open VG.Impl.RsaKeyGen.X86.Key

theorem exponent_pair_equal (lo hi value : BitVec 32) :
    (((lo ^^^ value) ||| hi) == 0) = decide (lo.toNat + 2 ^ 32 * hi.toNat = value.toNat) := by
  have Z : ((lo ^^^ value) ||| hi) = 0 ↔ lo = value ∧ hi = 0 := by
    change ((lo ^^^ value) ||| hi) = 0#32 ↔ lo = value ∧ hi = 0#32
    rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
  have V : lo.toNat + 2 ^ 32 * hi.toNat = value.toNat ↔ lo = value ∧ hi = 0 := by
    have lb := lo.isLt
    have vb := value.isLt
    constructor
    · intro E
      have H : hi.toNat = 0 := by omega_using [E]
      exact ⟨BitVec.eq_of_toNat_eq (by omega_using [E]), BitVec.eq_of_toNat_eq H⟩
    · rintro ⟨rfl, rfl⟩
      simp
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq, decide_eq_true_eq] using Z.trans V.symm

theorem equalExponent_ok {s : State} {B : Addr} {Z n N : Nat} (h : Ws s B Z n N) (value : BitVec 32) :
    WP isa (.block (equalExponent value)) s fun t =>
      Ws t B Z n N ∧ t.mem = s.mem ∧
      isa.eval .e t = some (decide (val32 s.mem B kEv 2 = value.toNat)) ∧ Keeps [.eax] s t := by
  have head := h.hdr_le
  unfold equalExponent
  refine wp_movS (readSrc_sc h.workspace (by unfold kEv hdr at *; omega_using [head])) fun u U _ => ?_
  refine wp_logicS (.inr rfl) rfl fun v V => ?_
  have hv := (h.rest U.keeps).rest V.keeps
  refine wp_orS (readSrc_sc hv.workspace (by unfold kEvHi hdr at *; omega_using [head])) fun w W => ?_
  refine wp_cmpS rfl fun t T flag => WP.block_nil ?_
  have K : Keeps [.eax] s t := ((U.keeps.trans V.keeps).trans W.keeps).trans (T.keeps _)
  refine ⟨h.rest K, T.mem.trans (W.mem.trans (V.mem.trans U.mem)), ?_, K⟩
  change t.zf = _
  rw [flag]
  change some (w.gpr .eax - 0#32 == 0#32) = _
  rw [BitVec.sub_zero, W.gpr, V.gpr, U.gpr, V.mem, U.mem]
  change some (((s.mem.readW (off B kEv) 32 ^^^ value) ||| s.mem.readW (off B kEvHi) 32) == 0) = _
  rw [exponent_pair_equal]
  rfl

theorem parityExponent_ok {s : State} {B : Addr} {Z n N : Nat} (h : Ws s B Z n N) :
    WP isa (.block parityExponent) s fun t =>
      Ws t B Z n N ∧ t.mem = s.mem ∧
      isa.eval .e t = some (decide (val32 s.mem B kEv 2 % 2 = 0)) ∧ Keeps [.eax] s t := by
  have head := h.hdr_le
  unfold parityExponent
  refine wp_movS (readSrc_sc h.workspace (by unfold kEv hdr at *; omega_using [head])) fun u U _ => ?_
  refine wp_logicS (.inl rfl) rfl fun v V => ?_
  refine wp_cmpS rfl fun t T flag => WP.block_nil ?_
  have K : Keeps [.eax] s t := (U.keeps.trans V.keeps).trans (T.keeps _)
  refine ⟨h.rest K, T.mem.trans (V.mem.trans U.mem), ?_, K⟩
  change t.zf = _
  rw [flag]
  change some (v.gpr .eax - 0#32 == 0#32) = _
  rw [BitVec.sub_zero, V.gpr, U.gpr]
  change some (s.mem.readW (off B kEv) 32 &&& (1 : BitVec 32) == 0#32) = _
  apply congrArg some
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_zero]
  rw [VG.Proof.Rsa.KeyBits32.bv_and_one, VG.Proof.Mont.X86.Dynamic.val32_parity]

end VG.Proof.RsaKeyGen.X86.Key

end

/-! ### `RsaKeyGen.X86.KeyDTrivial`, which this module and modules that import it used -/

section

/-! ### `RsaKeyGen.X86.KeyNotSlot`, which this module and modules that import it used -/

section

/-! # Complement a native header bit -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.Key
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Rsa.X86.Keys
open VG.Impl.RsaKeyGen.X86.Key

theorem not_bit (x : BitVec 32) (bit : x.toNat ≤ 1) :
    ((1 : BitVec 32) - x).toNat = 1 - x.toNat := by
  rcases VG.Proof.Rsa.KeyBits32.bit_cases bit with rfl | rfl <;> decide

theorem notSlot_ok {s : State} {B : Addr} {Z n N out input : Nat} (h : Ws s B Z n N)
    (ho : out + 4 ≤ VG.Impl.Rsa.X86.Keys.hdr) (hi : input + 4 ≤ VG.Impl.Rsa.X86.Keys.hdr)
    (bit : slot s.mem B input ≤ 1) :
    WP isa (.block (notSlot out input)) s fun t =>
      Ws t B Z n N ∧ Keep B n [] [out] s.mem t.mem ∧
      slot t.mem B out = 1 - slot s.mem B input ∧ Keeps [.eax] s t := by
  have head := h.hdr_le
  unfold notSlot
  refine wp_movS rfl fun u U _ => ?_
  have hu := h.rest U.keeps
  refine wp_subS (readSrc_sc hu.workspace (by omega_using [hi, head])) fun v V _ => ?_
  have hv := hu.rest V.keeps
  refine wp_storeS (hv.workspace.ea (by omega_using [ho, head])) (hv.workspace.write (by omega_using [ho, head])) fun t T => WP.block_nil ?_
  have K : Keeps [.eax] s t := (U.keeps.trans V.keeps).trans (T.keeps _)
  refine ⟨h.rest K, ?_, ?_, K⟩
  · rw [T.mem, V.mem, U.mem]
    exact Keep.of_slot (writeW32_outside _ _ _ (by unfold VG.Impl.Rsa.X86.Keys.hdr at ho; omega_using [ho])) (by simp)
  · unfold slot
    rw [T.mem, V.mem, U.mem, w32_write_self, V.gpr, U.gpr, U.mem, not_bit _ bit]

end VG.Proof.RsaKeyGen.X86.Key

end

end

/-! # Handle public exponents zero and one, including degenerate LCMs -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.Key
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Rsa.X86.Keys
open VG.Impl.Rsa.X86.Keys hiding slot
open VG.Impl.RsaKeyGen.X86.Key

theorem dZero_ok {s : State} {B : Addr} {Z n : Nat} (h : Ws s B Z n 32) :
    WP isa dZero s fun t => Ws t B Z n 32 ∧ Keep B n [] [kOk] s.mem t.mem ∧
      slot t.mem B kOk = 0 ∧ Keeps [.eax] s t := by
  have head := h.hdr_le
  unfold dZero
  refine wp_movS rfl fun u U _ => ?_
  have hu := h.rest U.keeps
  refine wp_storeS (hu.workspace.ea (by unfold kOk hdr at *; omega_using [head]))
    (hu.workspace.write (by unfold kOk hdr at *; omega_using [head])) fun t T => WP.block_nil ?_
  refine ⟨hu.rest (T.keeps []), ?_, ?_, U.keeps.trans (T.keeps _)⟩
  · rw [T.mem, U.mem]
    exact Keep.of_slot (writeW32_outside _ _ _ (by decide)) (by simp)
  · unfold slot
    rw [T.mem, U.mem, w32_write_self, U.gpr]
    rfl

end VG.Proof.RsaKeyGen.X86.Key

end

end

/-! # Retry clears the export mask and returns the specified status two -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.Key
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Rsa.X86.Keys
open VG.Impl.Rsa.X86.Keys hiding slot
open VG.Impl.RsaKeyGen.X86.Key

theorem retry_ok {s : State} {B : Addr} {Z n : Nat} (h : Ws s B Z n 32) :
    WP isa retry s fun t =>
      Ws t B Z n 32 ∧ Keep B n [] [kOk, kStatus] s.mem t.mem ∧
      slot t.mem B kOk = 0 ∧ slot t.mem B kStatus = 2 ∧ Keeps [.eax] s t := by
  change WP isa (.block ([.mov .eax (.imm 0), .store (VG.Impl.Mont.X86.sc kOk) .eax] ++
    [.mov .eax (.imm 2), .store (VG.Impl.Mont.X86.sc kStatus) .eax])) s _
  refine WP.block_append (WP.mono (dZero_ok h) fun u ⟨hu, Ou, mask, Ku⟩ => ?_)
  refine wp_movS rfl fun v V _ => ?_
  refine WP.mono (store_slot (hu.rest V.keeps) (by decide) .eax)
    fun t ⟨ht, Ot, status, Kt⟩ => ?_
  rw [V.mem] at Ot
  rw [V.gpr] at status
  refine ⟨ht, Ou.join Ot (js := []) (ds := [kOk, kStatus]), ?_, status,
    Ku.trans (V.keeps.trans (Kt.mono (by decide)))⟩
  exact (Ot.slot (by decide) (by decide)).trans mask

end VG.Proof.RsaKeyGen.X86.Key
