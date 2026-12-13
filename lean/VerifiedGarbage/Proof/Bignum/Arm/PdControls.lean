module

public import VerifiedGarbage.Impl.Bignum.Arm.PublicFn
public import VerifiedGarbage.Proof.Bignum.Arm.ConditionalExp.ExpPhaseInput
public import VerifiedGarbage.Proof.Bignum.Arm.PdArithmetic
import VerifiedGarbage.Proof.Bignum.Arm.ExpControls
import VerifiedGarbage.Proof.Bignum.Arm.ImportOperand
import VerifiedGarbage.Proof.Bignum.Arm.InputCompare
import VerifiedGarbage.Proof.Bignum.Arm.KeepsLayout
import VerifiedGarbage.Proof.Bignum.Arm.PcDimensions
import VerifiedGarbage.Proof.Bignum.Arm.PdAccepted
import VerifiedGarbage.Proof.Bignum.Arm.PublicAccepted
import VerifiedGarbage.Proof.Bignum.Arm.PublicArgs
import VerifiedGarbage.Proof.Bignum.Arm.SaveAcceptance
import VerifiedGarbage.Proof.Bignum.Arm.SquareOpCT
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset


/-! # Save the exact secret range-check result while preserving every public argument -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (arrAt numAt Operand)
open VG.Proof.X25519.Arm (Rest)

theorem pdCompare_ok (s : State) {base dst np ep xp : BitVec 32} {len k eLen N R : Nat} {eb xb : List Byte}
    (h : PdOperand base dst np ep xp len k eLen N R eb xb s) :
    WP isa inputCompare s fun t => PdOperand base dst np ep xp len k eLen N R eb xb t ∧
      t.gpr .r11 = BitVec.ofNat 32 (decide (Spec.Rsa.os2ip xb < N)).toNat ∧
      Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest roundClobbers s t := by
  refine WP.mono (inputCompare_ok s h.ready) ?_
  rintro t ⟨ready, flag, keeps, frame, rest⟩
  have arithmetic := h.toPdArithmetic.after_array ready keeps frame rest (by decide) (by decide)
  have fits : arrAt (Spec.Rsa.modulusWords k) 8 ≤ 8 * len := h.ready.width ▸ h.ready.layout.2.2.1
  have op1 : Operand 1 := by simp [Operand, Proof.Rsa.Mont.aAcc, Proof.Rsa.Mont.aTmp]
  have input := (keeps_array_num keeps fits op1 (by decide : 1 ≠ 3)).trans h.input
  rw [h.input, h.modulus] at flag
  refine ⟨⟨arithmetic, input⟩, ?_, frame, rest⟩
  by_cases valid : Spec.Rsa.os2ip xb < N
  · simpa [valid] using flag
  · simpa [valid] using flag

theorem pdSaveAcceptance_ok (s : State) {base dst np ep xp : BitVec 32} {len k eLen N R : Nat} {eb xb : List Byte}
    (h : PdOperand base dst np ep xp len k eLen N R eb xb s)
    (flag : s.gpr .r11 = BitVec.ofNat 32 (decide (Spec.Rsa.os2ip xb < N)).toNat) :
    WP isa (.block saveAcceptance) s fun t => PdAccepted base dst np ep xp len k eLen N R eb xb t ∧
      Frame [⟨off (State.addr s.sp) 48, 4⟩] s.mem t.mem ∧ Rest [.r12] s t := by
  have write : InRegions s.wr (off (State.addr s.sp) 48) 4 :=
    ⟨_, h.stack.frameWritable, Offset.contains_base _ (by decide) (by decide)⟩
  have sep : Region.Disjoint ⟨State.addr base, 8 * len⟩ ⟨off (State.addr s.sp) 48, 4⟩ :=
    h.stack.separate.symm.sub_right (Offset.sub_base _ (by decide))
  refine WP.mono (saveAcceptance_ready s h.ready (by have := h.stack.nowrap; omega_using [this]) write sep) ?_
  rintro t ⟨ready, saved, eq, frame, rest, mem⟩
  have fits : arrAt (Spec.Rsa.modulusWords k) 8 ≤ 8 * len := h.ready.width ▸ h.ready.layout.2.2.1
  have arithmetic : PdArithmetic base dst np ep xp len k eLen N R eb xb t :=
    ⟨h.buffers.after_acceptance frame rest, h.stack.after_acceptance mem rest, ready,
      (eq.number fits (by decide : 0 < 8)).trans h.modulus, h.odd,
      (eq.number fits (by decide : 4 < 8)).trans h.r2, h.r2bound⟩
  exact ⟨⟨⟨arithmetic, (eq.number fits (by decide : 1 < 8)).trans h.input⟩, saved.trans flag⟩, frame, rest⟩

theorem pdAccept_ok (s : State) {base dst np ep xp : BitVec 32} {len k eLen N R : Nat} {eb xb : List Byte}
    (h : PdOperand base dst np ep xp len k eLen N R eb xb s) :
    WP isa PublicFn.acceptInput s fun t => PdAccepted base dst np ep xp len k eLen N R eb xb t ∧
      Frame [⟨State.addr base, 8 * len⟩, ⟨off (State.addr s.sp) 48, 4⟩] s.mem t.mem ∧
      Rest roundClobbers s t := by
  rw [PublicFn.acceptInput, WP.seq_iff]
  refine WP.mono (pdCompare_ok s h) ?_
  rintro u ⟨operand, flag, frameU, restU⟩
  refine WP.mono (pdSaveAcceptance_ok u operand flag) ?_
  rintro t ⟨accepted, frameT, restT⟩
  rw [restU.sp] at frameT
  exact ⟨accepted, (frameU.mono (by simp)).trans (frameT.mono (by simp)),
    restU.trans (restT.mono (by decide))⟩

end VG.Proof.Bignum.Arm

end

/-! # Import the secret RSA input while retaining precomputed public-key arithmetic -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm
open VG.Proof.X25519.Arm (Rest)

theorem pdInputImport_ok (s : State) {base dst np ep xp : BitVec 32} {len k eLen N R : Nat} {eb xb : List Byte}
    (h : PdArithmetic base dst np ep xp len k eLen N R eb xb s) :
    WP isa PublicFn.importInput s fun t => PdOperand base dst np ep xp len k eLen N R eb xb t ∧
      Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest roundClobbers s t := by
  rw [PublicFn.importInput, WP.seq_iff]
  refine WP.mono (publicInputArgs_ok s h.stack) ?_
  rintro u ⟨source, count, memU, restU⟩
  have hu := h.of_mem memU restU ((restU.gpr .r0 (by decide)).trans h.ready.ptr)
  have dims := pc_dimensions hu.buffers.minLength hu.buffers.maxLength hu.buffers.space
  refine WP.mono (importOperand_ok u hu.ready (by decide : 1 < 8) (by decide)
    (by have := hu.buffers.minLength; omega_using [this]) dims.2.2.2.1 hu.buffers.input.fits
    hu.buffers.input.read hu.buffers.inputSeparate source count) ?_
  rintro t ⟨ready, value, keeps, frameT, restT⟩
  rw [hu.buffers.input.bytes] at value
  have ht := hu.after_array ready keeps frameT restT (by decide) (by decide)
  rw [memU] at frameT
  exact ⟨⟨ht, value⟩, frameT, (restU.mono (by decide)).trans restT⟩

end VG.Proof.Bignum.Arm

end

/-! # Establish the complete exponentiation precondition from public RSA arguments -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (numAt)
open VG.Proof.X25519.Arm (Rest)

theorem pdPhaseInput (s : State) {base dst np ep xp : BitVec 32} {len k eLen N R : Nat} {eb xb : List Byte}
    (h : PdAccepted base dst np ep xp len k eLen N R eb xb s)
    (ptr : s.mem.readW (off (State.addr base) 128) 32 = ep)
    (count : s.mem.readW (off (State.addr base) 132) 32 = BitVec.ofNat 32 eLen) :
    ConditionalExp.ExpPhaseInput (pdGood k N R) base ep len (Spec.Rsa.modulusWords k) (N) (Spec.Rsa.os2ip xb) eb s := by
  have length := h.buffers.exponent.length
  refine ⟨h.ready, h.modulus, h.odd, h.input, ?_, ?_, ptr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.r2]; exact h.r2bound
  · intro good
    rw [h.r2, good, Nat.mod_mod, ← Nat.pow_add, show 64 * Spec.Rsa.modulusWords k + 64 * Spec.Rsa.modulusWords k =
        128 * Spec.Rsa.modulusWords k by omega_using []]
  · rw [length]; exact count
  · rw [length]; exact h.buffers.exponentPositive
  · rw [length]; have := h.buffers.exponentFits; have := h.buffers.maxLength; omega_arith
  · rw [length]; exact h.buffers.exponent.fits
  · rw [length]; exact h.buffers.exponent.read
  · rw [length]; exact h.buffers.exponentSeparate
  · exact h.buffers.exponent.byte

theorem pdControls_ok (s : State) {base dst np ep xp : BitVec 32} {len k eLen N R : Nat} {eb xb : List Byte}
    (h : PdAccepted base dst np ep xp len k eLen N R eb xb s) :
    WP isa PublicFn.controls s fun t => PdAccepted base dst np ep xp len k eLen N R eb xb t ∧
      ConditionalExp.ExpPhaseInput (pdGood k N R) base ep len (Spec.Rsa.modulusWords k) (N) (Spec.Rsa.os2ip xb) eb t ∧
      Frame [⟨State.addr base, 8 * len⟩] s.mem t.mem ∧ Rest roundClobbers s t := by
  rw [PublicFn.controls, WP.seq_iff]
  refine WP.mono (publicControlArgs_ok s h.stack) ?_
  rintro u ⟨ptr, count, memU, restU⟩
  have hu := h.of_mem memU restU ((restU.gpr .r0 (by decide)).trans h.ready.ptr)
  refine WP.mono (expControls_ok u hu.ready) ?_
  rintro t ⟨ready, pointer, counter, arrays, frame, restT⟩
  have ht := hu.after_arrays ready arrays frame restT
  rw [ptr] at pointer
  rw [count] at counter
  have phase := pdPhaseInput t ht pointer counter
  rw [memU] at frame
  exact ⟨ht, phase, frame, (restU.mono (by decide)).trans (restT.mono (by decide))⟩

end VG.Proof.Bignum.Arm
