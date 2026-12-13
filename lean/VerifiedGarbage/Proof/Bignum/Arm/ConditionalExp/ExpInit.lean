module

public import VerifiedGarbage.Impl.Bignum.Arm.Exp
public import VerifiedGarbage.Proof.Bignum.Arm.ConditionalExp.ExpByte
public import VerifiedGarbage.Proof.Bignum.Arm.ConditionalExp.ExpState
public import VerifiedGarbage.Proof.Bignum.Arm.ConditionalExp.ExpStep
public import VerifiedGarbage.Spec.Rsa
import VerifiedGarbage.Proof.Bignum.Arm.KeepsLayout
import VerifiedGarbage.Proof.Bignum.Arm.SmallConst
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.CallLay


/-! # The complete exponent-buffer loop computes its big-endian integer power -/

@[expose] public section

namespace VG.Proof.Bignum.Arm.ConditionalExp

open VG VG.Arm VG.Impl.Bignum.Arm
open VG.Proof.X25519.Arm (Rest)
variable {ok : Prop} {Q : State → Prop} {regions : List Region}

theorem expBytes_ok (s : State) {base ep : BitVec 32} {len w M x : Nat} {eb : List Byte}
    (K : TwoExp.Montgomery base len w Q regions) (h : ExpState ok base len w M x 0 s) (q : Q s) (positive : 0 < eb.length) (countFit : eb.length < 2 ^ 32)
    (sourceFit : ep.toNat + eb.length ≤ 2 ^ 32)
    (read : InRegions (s.rd ++ s.wr) (State.addr ep) eb.length)
    (separate : ∀ r ∈ regions, Region.Disjoint ⟨State.addr ep, eb.length⟩ r)
    (bytes : ∀ i (hi : i < eb.length), s.mem (State.addr ep + BitVec.ofNat 64 i) = eb[i])
    (pointer : s.mem.readW (VG.Proof.Mont.off (State.addr base) 128) 32 = ep)
    (count : s.mem.readW (VG.Proof.Mont.off (State.addr base) 132) 32 = BitVec.ofNat 32 eb.length) :
    WP isa (expBytesWith K.op) s fun t => ExpState ok base len w M x (Spec.Rsa.os2ip eb) t ∧ Q t ∧
      Frame regions s.mem t.mem ∧ Rest roundClobbers s t := by
  let I := fun k t => ∃ j, j + k = eb.length ∧ 0 < k ∧ ExpState ok base len w M x (pre eb j) t ∧ Q t ∧
    t.mem.readW (VG.Proof.Mont.off (State.addr base) 128) 32 = ep + BitVec.ofNat 32 j ∧
    t.mem.readW (VG.Proof.Mont.off (State.addr base) 132) 32 = BitVec.ofNat 32 k ∧
    Frame regions s.mem t.mem ∧ Rest roundClobbers s t
  unfold expBytesWith
  refine WP.loop (M := isa) I ?_ eb.length s ?_
  · intro k t inv
    obtain ⟨j, jk, hk, state, qt, ptr, counter, frame, rest⟩ := inv
    have hj : j < eb.length := by omega_using [jk, hk]
    have address : State.addr (ep + BitVec.ofNat 32 j) = State.addr ep + BitVec.ofNat 64 j :=
      addr_add (by omega_using [sourceFit, hj])
    have currentRead : InRegions (t.rd ++ t.wr) (State.addr (ep + BitVec.ofNat 32 j)) 1 := by
      rw [rest.rd, rest.wr, address]
      exact CallLay.inRegions_sub read (by omega_using [hj]) (by omega_using [countFit])
    have currentByte : t.mem (State.addr (ep + BitVec.ofNat 32 j)) = eb[j] := by
      rw [address, frame.bytes (R := ⟨State.addr ep, eb.length⟩)
        (fun r hr => separate r hr) (by change eb.length ≤ 2 ^ 64; omega_using [countFit]) hj]
      exact bytes j hj
    refine WP.mono (expByte_ok t K state qt hk (by omega_using [countFit, jk]) ptr counter currentRead) ?_
    rintro u ⟨next, qu, ptrU, counterU, zero, frameU, restU⟩
    rw [currentByte] at next
    have prefixEq : 256 * pre eb j + (eb[j]).toNat = pre eb (j + 1) := by
      rw [pre_succ eb hj, Nat.mul_comm]
    rw [prefixEq] at next
    have ptrNext : u.mem.readW (VG.Proof.Mont.off (State.addr base) 128) 32 = ep + BitVec.ofNat 32 (j + 1) := by
      rw [ptrU]
      change ep + BitVec.ofNat 32 j + BitVec.ofNat 32 1 = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    by_cases last : k = 1
    · left
      refine ⟨?_, ?_, qu, frame.trans frameU, rest.trans restU⟩
      · change some (!u.z) = some false
        simp only [zero, last, decide_true, Bool.not_true]
      · simpa only [show j + 1 = eb.length by omega_using [jk, last], pre_len] using next
    · right
      refine ⟨?_, k - 1, by omega_using [hk], j + 1, by omega_using [jk, hk], by omega_using [hk, last], next, qu, ptrNext, counterU,
        frame.trans frameU, rest.trans restU⟩
      change some (!u.z) = some true
      simp only [zero, last, decide_false, Bool.not_false]
  · refine ⟨0, by omega_using [], positive, h, q, ?_, count, Frame.refl _ _, Rest.refl _ _⟩
    simpa only [BitVec.add_zero] using pointer

end VG.Proof.Bignum.Arm.ConditionalExp

end

/-! # Initialize both Montgomery values used by binary RSA exponentiation -/

@[expose] public section

namespace VG.Proof.Bignum.Arm.ConditionalExp

open VG VG.Arm VG.Impl.Bignum.Arm
variable {ok : Prop} {Q : State → Prop} {regions : List Region}
open VG.Proof.Rsa.Mont (numAt arrAt Operand)
open VG.Proof.X25519.Arm (Rest)

theorem expInit_ok (s : State) {base : BitVec 32} {len w M x : Nat}
    (K : TwoExp.Montgomery base len w Q regions)
    (h : ArithmeticReady base len w s) (q : Q s) (modulus : numAt s.mem (State.addr base) w 0 = M)
    (odd : M % 2 = 1) (input : numAt s.mem (State.addr base) w 1 = x)
    (r2bound : numAt s.mem (State.addr base) w 4 < M)
    (r2value : ok → numAt s.mem (State.addr base) w 4 % M = 2 ^ (64 * w) * 2 ^ (64 * w) % M) :
    WP isa (expInitWith K.op) s fun t => ExpState ok base len w M x 0 t ∧ Q t ∧
      (∀ d, d + 4 ≤ 256 → t.mem.readW (VG.Proof.Mont.off (State.addr base) d) 32 =
        s.mem.readW (VG.Proof.Mont.off (State.addr base) d) 32) ∧
      Frame regions s.mem t.mem ∧ Rest roundClobbers s t := by
  have op (q : Nat) (hq : q = 1 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) : Operand q := by
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [Operand, Proof.Rsa.Mont.aAcc, Proof.Rsa.Mont.aTmp]
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_using [fits]
  have coprime := coprime_pow2 odd (64 * w)
  rw [expInitWith, WP.seq_iff]
  refine WP.mono (smallConst_ok s (1 : BitVec 32) h (o := 7) (by decide) (by decide) (by decide) (by decide)) ?_
  rintro u ⟨readyU, oneU, _, keepsU, frameU, restU⟩
  have qU := K.stable frameU restU q
  change numAt u.mem (State.addr base) w 7 = 1 at oneU
  have modU := (h.after_array (by decide) keepsU frameU restU readyU.ptr).2.trans modulus
  have inputU := (keeps_array_num keepsU fits (op 1 (by decide)) (by decide)).trans input
  have r2U := keeps_array_num keepsU fits (op 4 (by decide)) (by decide)
  rw [WP.seq_iff]
  refine WP.mono (K.op_ok u 6 4 7 readyU qU (op 6 (by decide)) (op 4 (by decide)) (op 7 (by decide)) (by decide)
    (by rw [oneU]; exact readyU.modulus)) ?_
  rintro v ⟨readyV, modV, boundV, valueV, keepsV, qV, frameV, restV⟩
  rw [modU] at modV boundV valueV
  rw [oneU, Nat.mul_one, r2U] at valueV
  have powerV (ho : ok) := mont_cancel coprime (valueV.trans (r2value ho))
  have oneV := (keeps_array_num keepsV fits (op 7 (by decide)) (by decide)).trans oneU
  have inputV := (keeps_array_num keepsV fits (op 1 (by decide)) (by decide)).trans inputU
  have r2V := (keeps_array_num keepsV fits (op 4 (by decide)) (by decide)).trans r2U
  refine WP.mono (K.op_ok v 5 1 4 readyV qV (op 5 (by decide)) (op 1 (by decide)) (op 4 (by decide)) (by decide)
    (by rw [modV, r2V]; exact r2bound)) ?_
  rintro t ⟨readyT, modT, boundT, valueT, keepsT, qT, frameT, restT⟩
  rw [modV] at modT boundT valueT
  rw [inputV, r2V] at valueT
  have encoded : ok → numAt t.mem (State.addr base) w 5 % M = x * 2 ^ (64 * w) % M := by
    intro ho
    apply mont_cancel coprime
    rw [valueT, Nat.mul_mod, r2value ho, ← Nat.mul_mod, Nat.mul_assoc]
  have powerT := keeps_array_num keepsT fits (op 6 (by decide)) (by decide)
  have oneT := (keeps_array_num keepsT fits (op 7 (by decide)) (by decide)).trans oneV
  have r2T := (keeps_array_num keepsT fits (op 4 (by decide)) (by decide)).trans r2V
  have r2Exact : ok → numAt s.mem (State.addr base) w 4 = 2 ^ (128 * w) % M := by
    intro ho
    have rv := r2value ho
    rw [Nat.mod_eq_of_lt r2bound, ← Nat.pow_add,
      show 64 * w + 64 * w = 128 * w by omega_using []] at rv
    exact rv
  refine ⟨⟨readyT, modT, coprime, boundT, encoded, ?_, ?_, oneT, fun ho => r2T.trans (r2Exact ho)⟩, qT, ?_,
    (liftFrame K frameU).trans (frameV.trans frameT), restU.trans (restV.trans restT)⟩
  · rw [powerT]; exact boundV
  · intro ho
    rw [powerT, Nat.pow_zero, Nat.one_mul]; exact powerV ho
  · intro d hd
    rw [keeps_header_readW keepsT size (d := d) (bits := 32) hd,
      keeps_header_readW keepsV size (d := d) (bits := 32) hd,
      keeps_header_readW keepsU size (d := d) (bits := 32) hd]

end VG.Proof.Bignum.Arm.ConditionalExp
