module

public import VerifiedGarbage.Proof.Dsa.X86.SignLayout
public import VerifiedGarbage.Proof.Dsa.X86.ShapeCall
public import VerifiedGarbage.Proof.Dsa.X86.DeepCall
public import VerifiedGarbage.Proof.Mont.X86.DynamicTiming
import VerifiedGarbage.Proof.Dsa.X86.VerifySizedTiming
import VerifiedGarbage.Proof.Dsa.X86.KeyTiming
import VerifiedGarbage.Proof.Dsa.X86.InstalledInputs
import VerifiedGarbage.Proof.Dsa.OutputBytes
import VerifiedGarbage.Proof.Dsa.X86.CheckingDispatchCT
import VerifiedGarbage.Proof.Dsa.X86.EntryTiming
import VerifiedGarbage.Proof.Dsa.X86.LayoutAgreement
import VerifiedGarbage.Proof.Dsa.X86.WriteSignature
import VerifiedGarbage.Proof.Dsa.X86.TimingBlocks
import VerifiedGarbage.Proof.Dsa.X86.VerifyingOperation
import VerifiedGarbage.Proof.Framework.RelCTAssoc
public import VerifiedGarbage.Impl.Dsa.X86.PrevalidatedSign
public import VerifiedGarbage.Spec.Dsa.PrevalidatedSign
public import VerifiedGarbage.Proof.Dsa.Accepted
public import VerifiedGarbage.Proof.Dsa.X86.Checks
public import VerifiedGarbage.Proof.Dsa.X86.Execution
public import VerifiedGarbage.Proof.Dsa.X86.Moduli
public import VerifiedGarbage.Proof.Dsa.X86.ABIResources
public import VerifiedGarbage.Proof.Dsa.X86.Installed
public import VerifiedGarbage.Proof.Dsa.X86.OutputFrame
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.X86.Spill
public import VerifiedGarbage.Proof.Framework.X86.KeepFp
import VerifiedGarbage.Proof.Dsa.X86.StageMinus
import VerifiedGarbage.Proof.Dsa.X86.StagePower
import VerifiedGarbage.Proof.Dsa.X86.StageArithmetic
import VerifiedGarbage.Proof.Dsa.X86.StageChecks
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.X86.RelCT
import VerifiedGarbage.Proof.Dsa.X86.Persistent
import VerifiedGarbage.Proof.Dsa.X86.Result
import VerifiedGarbage.Proof.Dsa.X86.EntrySave
import VerifiedGarbage.Proof.Dsa.X86.CallerBuffer
import VerifiedGarbage.Proof.Dsa.X86.ShapeModuli
import VerifiedGarbage.Proof.Dsa.X86.ShapeSavedFrame
import VerifiedGarbage.Proof.Dsa.X86.SavedFrame
import VerifiedGarbage.Proof.Dsa.X86.PackedKeyBuffers
import VerifiedGarbage.Proof.Dsa.X86.ValidatePrivate
import VerifiedGarbage.Proof.Dsa.PrivateKeyWitness
import VerifiedGarbage.Proof.Dsa.X86.Layout
import VerifiedGarbage.Proof.Framework.Offset

/-! ### `Dsa.X86.PrevalidatedSign`, which this module and modules that import it used -/

section

/-! # Functional correctness of i686 DSA signing for a validated private key

The signer's body with its checks of the domain and key replaced by
rebuilding q−2 and the nonce's range check. Validation of the exact key
bytes, the precondition, makes the replaced checks hold, so the result is
still `signBytes`. -/

@[expose] public section
namespace VG.Proof.Dsa.X86
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Impl.Dsa.Layout VG.Impl.Dsa.X86 VG.Proof.Ecdsa.X86

/-- The body of `PrevalidatedSign.start`: q−2, then the nonce's range check. -/
theorem startBody_ok {base : Addr} {size pLen qLen p q k : Nat} {s0 : State}
    (M : Moduli base size pLen qLen p q s0)
    (K : CallerBuffer s0 base size (.input .nonce) qLen)
    (hk : operandValue s0 base (.input .nonce) qLen = k) :
    WP isa (Core.sequence [Validate.minus qLen .q 2 qMinusTwo, Validate.range qLen .q (.input .nonce)]) s0
      fun sf =>
      Moduli base size pLen qLen p q sf ∧
      operandValue sf base (.local qMinusTwo) qLen = q - 2 ∧
      flagW base (Layout.field .mask) sf = flagW base (Layout.field .mask) s0 &&& mask32 (0 < k ∧ k < q) ∧
      Execution base s0 sf := by
  have L := M.lengths
  have A := M.aligned
  have nq : (qLen + 7) / 8 ≤ 48 := by omega_using [L]
  unfold Core.sequence
  dsimp only [List.foldr]
  refine WP.seq (WP.mono (stageMinusQ_ok M (by have := M.qLarge; omega_using [this])
    (by decide) (M.scalarFit (by decide))) fun s1 ⟨M1, R1⟩ => ?_)
  have E1 := R1.toStageFrame.execution (.inl ⟨by decide, M.scalarFit (by decide)⟩)
  have Q1 : operandValue s1 base (.local qMinusTwo) qLen = q - 2 :=
    R1.scalar_value M (by decide) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) M.valueBounds.2)
  have F1 := R1.toStageFrame.mask_keep (by decide)
  have K1 := E1.buffer K (by decide)
  refine WP.seq (WP.mono (stageRange_ok M1 (by omega_using [L]) (by omega_using [L]) (by omega_using [A])
    M1.qReady (K1.ready (M1.context nq)) false) fun s2 ⟨M2, F2, A2⟩ => ?_)
  refine WP.block_nil ⟨M2, by rw [A2.scalar_keep_mask M1 (by decide), Q1], ?_,
    E1.trans (A2.execution (.inr ⟨rfl, rfl⟩))⟩
  rw [F2, F1, E1.value K (by decide) M.extent, hk, M1.qValue]
  simp only [Bool.false_eq_true, ite_false]

theorem mask32_accept (c P Q : Prop) [Decidable c] [Decidable P] [Decidable Q] :
    mask32 c &&& mask32 P &&& mask32 Q = mask32 (c ∧ P ∧ Q) := by
  rw [BitVec.and_assoc, mask32_and, mask32_and]

/-- The body of `PrevalidatedSign.finish`: k⁻¹, s, the checks that r and s
are nonzero, and the signature's masked stores. -/
theorem finishBody_ok {base : Addr} {size pLen qLen p q x k digestLen digest rv e : Nat} {s0 : State}
    {out : BitVec 32}
    (M : Moduli base size pLen qLen p q s0)
    (X : CallerBuffer s0 base size (.input .x) qLen)
    (K : CallerBuffer s0 base size (.input .nonce) qLen)
    (D : CallerBuffer s0 base size (.input .digest) digestLen)
    (hd : digestLen ≤ 32)
    (hP : pointerValue base s0 (.input .digestPrefixLen) = BitVec.ofNat 32 digestLen)
    (hx : operandValue s0 base (.input .x) qLen = x)
    (hk : operandValue s0 base (.input .nonce) qLen = k)
    (hD : operandValue s0 base (.input .digest) digestLen = digest)
    (hr : operandValue s0 base (.local r) qLen = rv)
    (hq2 : operandValue s0 base (.local qMinusTwo) qLen = e)
    (c : Prop) [Decidable c] (hm : flagW base (Layout.field .mask) s0 = mask32 c)
    (hp : pointerValue base s0 (.input .out) = out)
    (hf : out.toNat + 2 * qLen ≤ 2 ^ 32)
    (hw : ∀ e k, e + k ≤ 2 * qLen → InRegions s0.wr (out.setWidth 64 + BitVec.ofNat 64 e) k)
    (ha : Region.Disjoint ⟨base, size⟩ ⟨out.setWidth 64, 2 * qLen⟩) :
    let sv := k ^ e % q * ((digest % q + x * rv % q) % q) % q
    let accepted := c ∧ rv ≠ 0 ∧ sv ≠ 0
    WP isa (Core.sequence [Core.power qLen qLen .q (.input .nonce) (.local qMinusTwo) inverse,
      Core.signFinish qLen,
      .seq (Validate.zero qLen (.local r) true) (Validate.zero qLen (.local VG.Impl.Dsa.Layout.s) true),
      SignVerify.writeScalar qLen r false, SignVerify.writeScalar qLen VG.Impl.Dsa.Layout.s true]) s0 fun sf =>
      Spec.Rsa.bytesAt sf.mem (out.setWidth 64) qLen =
        (if accepted then Spec.Dsa.encodeBE qLen rv else List.replicate qLen 0) ∧
      Spec.Rsa.bytesAt sf.mem (out.setWidth 64 + BitVec.ofNat 64 qLen) qLen =
        (if accepted then Spec.Dsa.encodeBE qLen sv else List.replicate qLen 0) ∧
      flagW base (Layout.field .mask) sf = mask32 accepted ∧
      Keeps powerClob s0 sf ∧
      StackOutputFrame (s0.gpr .esp) base (out.setWidth 64) usedBytes (2 * qLen) s0.mem sf.mem ∧
      ∀ regs, VG.X86.Spill.Saved s0.mem (off base) regs Entry.savedRegisters →
        VG.X86.Spill.Saved sf.mem (off base) regs Entry.savedRegisters := by
  dsimp only
  have L := M.lengths
  have A := M.aligned
  obtain nq : (qLen + 7) / 8 ≤ 48 := by omega_using [L]
  obtain qp : 0 < q := by have := M.qLarge; omega_using [this]
  unfold Core.sequence
  dsimp only [List.foldr]
  refine WP.seq (WP.mono (stagePowerQ_ok M (K.ready (M.context nq)) (M.scalarReady (by decide) nq)
    (by decide) (M.scalarFit (by decide))) fun s1 ⟨M1, R1⟩ => ?_)
  obtain E1 := R1.toStageFrame.execution (.inl ⟨by decide, M.scalarFit (by decide)⟩)
  obtain I1 : operandValue s1 base (.local VG.Impl.Dsa.Layout.inverse) qLen = k ^ e % q := by
    have V := R1.scalar_value M (by decide) (Nat.lt_trans (Nat.mod_lt _ qp) M.valueBounds.2)
    rw [hk, hq2] at V
    exact V
  obtain Rr1 : operandValue s1 base (.local r) qLen = rv := by
    rw [R1.toStageFrame.scalar_keep M (by decide) (by decide) (by decide), hr]
  refine WP.seq (WP.mono (signFinish_ok M1 (E1.buffer X (by decide)) (E1.buffer D (by decide)) hd
    (E1.prefixLen.trans hP) ((E1.value X (by decide) M.extent).trans hx)
    ((E1.value D (by decide) M.extent).trans hD) Rr1 I1) fun s2 ⟨M2, R2, S2, E2, F2⟩ => ?_)
  refine WP.seq (WP.seq (WP.mono (stageZero_ok M2 (by omega_using [L]) (by omega_using [L]) (by omega_using [A])
    (M2.scalarReady (by decide) nq) true) fun s3 ⟨M3, F3, A3⟩ => ?_))
  obtain E3 := A3.execution (.inr ⟨rfl, rfl⟩)
  refine WP.mono (stageZero_ok M3 (by omega_using [L]) (by omega_using [L]) (by omega_using [A])
    (M3.scalarReady (by decide) nq) true) fun s4 ⟨M4, F4, A4⟩ => ?_
  obtain E14 := ((E1.trans E2).trans E3).trans (A4.execution (.inr ⟨rfl, rfl⟩))
  obtain R4 : operandValue s4 base (.local r) qLen = rv := by
    rw [A4.scalar_keep_mask M3 (by decide), A3.scalar_keep_mask M2 (by decide), R2]
  obtain S4 : operandValue s4 base (.local VG.Impl.Dsa.Layout.s) qLen =
      k ^ e % q * ((digest % q + x * rv % q) % q) % q := by
    rw [A4.scalar_keep_mask M3 (by decide), A3.scalar_keep_mask M2 (by decide), S2]
  obtain mask4 : flagW base (Layout.field .mask) s4 =
      mask32 (c ∧ rv ≠ 0 ∧ k ^ e % q * ((digest % q + x * rv % q) % q) % q ≠ 0) := by
    rw [F4, F3, F2, R1.toStageFrame.mask_keep (by decide), hm,
      A3.scalar_keep_mask M2 (d := VG.Impl.Dsa.Layout.s) (by decide), R2, S2]
    simp only [ite_true]
    exact mask32_accept _ _ _
  obtain ptr4 : pointerValue base s4 (.input .out) = out := by
    rw [runFrame_pointer E14.mem E14.keeps (by decide) (by decide), hp]
  refine wp_seq_assoc (WP.seq (WP.mono (writeSignature_ok M4
    (decide (c ∧ rv ≠ 0 ∧ k ^ e % q * ((digest % q + x * rv % q) % q) % q ≠ 0))
    (by simpa only [mask32, decide_eq_true_eq] using mask4) R4 S4 ptr4 hf
    (by intro e k h; rw [E14.keeps.2.2]; exact hw e k h) ha)
    fun s5 ⟨B1, B2, F5, K5, O5⟩ => WP.block_nil ?_))
  have C := VG.Proof.Dsa.X86.Layout.context_bound nq
  refine ⟨by simpa only [decide_eq_true_eq] using B1, by simpa only [decide_eq_true_eq] using B2,
    F5.trans mask4, E14.keeps.trans K5, ?_, ?_⟩
  · intro a ha hb hstack
    rw [O5 a (by change 15712 ≤ ofs base a at ha; omega_using [C, ha]) hb]
    exact execution_outside E14 a ha hstack
  · intro regs saved
    exact O5.saved ha (by omega_using [C]) (by have H : 15712 ≤ size := M.extent; omega_using [H])
      (by have := M.scr.nowrap; omega_using [this]) (E14.saved saved)

/-- `PrevalidatedSign.body`: `PrevalidatedSign.start`, r, then `PrevalidatedSign.finish`;
the calls' bodies use the 112 bytes below `esp`. -/
theorem prevalidatedSignBody_ok {base : Addr} {size pLen qLen p q g x k digestLen digest : Nat} {s0 : State}
    {out : BitVec 32}
    (M : Moduli base size pLen qLen p q s0)
    (G : CallerBuffer s0 base size (.input .g) pLen)
    (X : CallerBuffer s0 base size (.input .x) qLen)
    (K : CallerBuffer s0 base size (.input .nonce) qLen)
    (D : CallerBuffer s0 base size (.input .digest) digestLen)
    (room : Room4 (s0.gpr .esp) base size)
    (Dp : DeepBuffer s0 base (.input .p) pLen) (Dq : DeepBuffer s0 base (.input .q) qLen)
    (Dg : DeepBuffer s0 base (.input .g) pLen) (Dx : DeepBuffer s0 base (.input .x) qLen)
    (Dk : DeepBuffer s0 base (.input .nonce) qLen) (Dd : DeepBuffer s0 base (.input .digest) digestLen)
    (outDeep : Region.Disjoint ⟨out.setWidth 64, 2 * qLen⟩ (deepStack (s0.gpr .esp)))
    (hd : digestLen ≤ 32)
    (hP : pointerValue base s0 (.input .digestPrefixLen) = BitVec.ofNat 32 digestLen)
    (hg : operandValue s0 base (.input .g) pLen = g)
    (hx : operandValue s0 base (.input .x) qLen = x)
    (hk : operandValue s0 base (.input .nonce) qLen = k)
    (hD : operandValue s0 base (.input .digest) digestLen = digest)
    (hm : flagW base (Layout.field .mask) s0 = BitVec.allOnes 32)
    (hp : pointerValue base s0 (.input .out) = out)
    (hf : out.toNat + 2 * qLen ≤ 2 ^ 32)
    (hw : ∀ e k, e + k ≤ 2 * qLen → InRegions s0.wr (out.setWidth 64 + BitVec.ofNat 64 e) k)
    (ha : Region.Disjoint ⟨base, size⟩ ⟨out.setWidth 64, 2 * qLen⟩) :
    let rv := g ^ k % p % q
    let sv := k ^ (q - 2) % q * ((digest % q + x * rv % q) % q) % q
    let accepted := (0 < k ∧ k < q) ∧ rv ≠ 0 ∧ sv ≠ 0
    WP isa (PrevalidatedSign.body pLen qLen) s0 fun sf =>
      sf.gpr .eax = (if accepted then 1 else 0) ∧
      Spec.Rsa.bytesAt sf.mem (out.setWidth 64) qLen =
        (if accepted then Spec.Dsa.encodeBE qLen rv else List.replicate qLen 0) ∧
      Spec.Rsa.bytesAt sf.mem (out.setWidth 64 + BitVec.ofNat 64 qLen) qLen =
        (if accepted then Spec.Dsa.encodeBE qLen sv else List.replicate qLen 0) ∧
      Keeps powerClob s0 sf ∧
      StackOutputFrame4 (s0.gpr .esp) base (out.setWidth 64) usedBytes (2 * qLen) s0.mem sf.mem ∧
      ∀ regs, VG.X86.Spill.Saved s0.mem (off base) regs Entry.savedRegisters →
        VG.X86.Spill.Saved sf.mem (off base) regs Entry.savedRegisters := by
  dsimp only
  have L := M.lengths
  have A := M.aligned
  obtain np : (pLen + 7) / 8 ≤ 48 := by omega_using [L]
  obtain nq : (qLen + 7) / 8 ≤ 48 := by omega_using [L]
  obtain qp : 0 < q := by have := M.qLarge; omega_using [this]
  obtain pp : 0 < p := by have := M.pLarge; omega_using [this]
  have nw := M.scr.nowrap
  have hz : 8256 ≤ size := M.saved
  have r4 := room.1
  unfold PrevalidatedSign.body Core.sequence
  dsimp only [List.foldr]
  -- `start`
  refine WP.seq (wp_callDeep room nw M.extent (WP.mono (startBody_ok (M.callEntry room Dp Dq)
    (K.callEntry room Dk nw hz) ((K.callEntry_value nw hz).trans hk)) fun w ⟨_, Qw, Fw, Ew⟩ =>
    ⟨Ew, fun E4 => ?_⟩))
  have M1 := M.keep4 Dp Dq E4
  have Q1 : operandValue (w.setReg .esp (s0.gpr .esp)) base (.local qMinusTwo) qLen = q - 2 := by
    rw [operandValue_setEsp]; exact Qw
  have F1 : flagW base (Layout.field .mask) (w.setReg .esp (s0.gpr .esp)) = mask32 (0 < k ∧ k < q) := by
    change flagW base (Layout.field .mask) w = _
    rw [Fw, callEntry_flag M.scr room.room (by change 8248 ≤ size; omega_using [hz]), hm, BitVec.allOnes_and]
  -- r
  refine WP.seq (WP.mono (stagePowerP_ok M1 ((G.keep4 E4 (by decide)).ready (M1.context np))
    ((K.keep4 E4 (by decide)).ready (M1.context np)) (by decide) (M1.wideFit (by decide))) fun s2 ⟨M2, R2⟩ => ?_)
  obtain E2 := R2.toStageFrame.execution (.inl ⟨by decide, M1.wideFit (by decide)⟩)
  obtain V2 : operandValue s2 base (.local VG.Impl.Dsa.Layout.t) pLen = g ^ k % p := by
    obtain V := R2.wide_value M1 (by decide) (Nat.lt_trans (Nat.mod_lt _ pp) M.valueBounds.1)
    rw [E4.value G Dg (by decide) M.extent, hg, E4.value K Dk (by decide) M.extent, hk] at V
    exact V
  refine WP.seq (WP.mono (stageReduce_ok (LenOperand.imm _ _ _ _ _) M2 (M2.wideStream (by decide) nq)
    (M2.wideStack (by decide)) (by omega_using [L]) (by decide) (M2.scalarFit (by decide))) fun s3 ⟨M3, R3⟩ => ?_)
  obtain E3 := R3.toStageFrame.execution (.inl ⟨by decide, M2.scalarFit (by decide)⟩)
  obtain E23 := E2.trans E3
  obtain E13 := (E4.then E2 r4).then E3 r4
  obtain V3 : operandValue s3 base (.local r) qLen = g ^ k % p % q := by
    obtain V := R3.scalar_value M2 (by decide) (Nat.lt_trans (Nat.mod_lt _ qp) M.valueBounds.2)
    rw [V2] at V
    exact V
  obtain Q3 : operandValue s3 base (.local qMinusTwo) qLen = q - 2 := by
    rw [R3.toStageFrame.scalar_keep M2 (by decide) (by decide) (by decide),
      R2.toStageFrame.scalar_keep_wide M1 (by decide) (by decide), Q1]
  obtain F3 : flagW base (Layout.field .mask) s3 = mask32 (0 < k ∧ k < q) := by
    rw [R3.toStageFrame.mask_keep (by decide), R2.toStageFrame.mask_keep (by decide), F1]
  obtain esp3 : s3.gpr .esp = s0.gpr .esp := E13.keeps.1 .esp (by decide)
  obtain room3 : Room4 (s3.gpr .esp) base size := by rw [esp3]; exact room
  obtain X3 := X.keep4 E13 (by decide)
  obtain K3 := K.keep4 E13 (by decide)
  obtain D3 := D.keep4 E13 (by decide)
  obtain sfit : r + qLen ≤ size := Nat.le_trans (M3.scalarFit (by decide)) M3.extent
  obtain qfit : qMinusTwo + qLen ≤ size := Nat.le_trans (M3.scalarFit (by decide)) M3.extent
  -- `finish`
  refine WP.seq (wp_callOut room3 nw M.extent (by rw [esp3]; exact outDeep)
    (WP.mono (finishBody_ok (M3.callEntry room3 (Dp.keep4 E13 (by decide)) (Dq.keep4 E13 (by decide)))
      (X3.callEntry room3 (Dx.keep4 E13 (by decide)) nw hz) (K3.callEntry room3 (Dk.keep4 E13 (by decide)) nw hz)
      (D3.callEntry room3 (Dd.keep4 E13 (by decide)) nw hz) hd
      ((shapeEntry_pointer room3.room nw hz _).trans (E13.prefixLen.trans hP))
      ((X3.callEntry_value nw hz).trans ((E13.value X Dx (by decide) M.extent).trans hx))
      ((K3.callEntry_value nw hz).trans ((E13.value K Dk (by decide) M.extent).trans hk))
      ((D3.callEntry_value nw hz).trans ((E13.value D Dd (by decide) M.extent).trans hD))
      ((callEntry_local M3.scr room3.room (by omega_using [L]) sfit).trans V3)
      ((callEntry_local M3.scr room3.room (by omega_using [L]) qfit).trans Q3)
      (0 < k ∧ k < q) ((callEntry_flag M3.scr room3.room (by change 8248 ≤ size; omega_using [hz])).trans F3)
      ((shapeEntry_pointer room3.room nw hz _).trans ((E13.pointer (by decide)).trans hp)) hf
      (by intro e k' h; rw [State.callEntry_wr, E13.keeps.2.2]; exact hw e k' h) ha)
    fun w ⟨B1, B2, Fw, Kw, Ow, Sw⟩ => ⟨Kw, Ow, fun K' O' => ?_⟩))
  refine WP.seq (WP.mono (result_ok (M3.scr.of_keeps K' (by decide)) M.saved _ Fw)
    fun sf ⟨Vf, Kf, Of⟩ => WP.block_nil ?_)
  refine ⟨Vf, by rw [Of, VG.X86.RegUpd.mem_setReg]; exact B1, by rw [Of, VG.X86.RegUpd.mem_setReg]; exact B2,
    E13.keeps.trans (K'.trans (Kf.mono (by decide))), ?_, ?_⟩
  · intro a ha hb hs
    rw [Of]
    exact (O' a ha hb (by rw [esp3]; exact hs)).trans (execution4_outside E13 a ha hs)
  · intro regs saved
    rw [Of, VG.X86.RegUpd.mem_setReg]
    exact Sw regs (callEntry_saved room3.room nw (by have H : 15712 ≤ size := M.extent; omega_using [H])
      (E13.saved saved))
theorem prevalidatedSignBody_spec {base : Addr} {size pLen qLen p q g y x k digestLen n : Nat} {s0 : State}
    {out : BitVec 32} {key nonce digest : List Byte}
    (M : Moduli base size pLen qLen p q s0)
    (G : CallerBuffer s0 base size (.input .g) pLen)
    (X : CallerBuffer s0 base size (.input .x) qLen)
    (K : CallerBuffer s0 base size (.input .nonce) qLen)
    (D : CallerBuffer s0 base size (.input .digest) digestLen)
    (room : Room4 (s0.gpr .esp) base size)
    (Dp : DeepBuffer s0 base (.input .p) pLen) (Dq : DeepBuffer s0 base (.input .q) qLen)
    (Dg : DeepBuffer s0 base (.input .g) pLen) (Dx : DeepBuffer s0 base (.input .x) qLen)
    (Dk : DeepBuffer s0 base (.input .nonce) qLen) (Dd : DeepBuffer s0 base (.input .digest) digestLen)
    (outDeep : Region.Disjoint ⟨out.setWidth 64, 2 * qLen⟩ (deepStack (s0.gpr .esp)))
    (hd : digestLen ≤ 32)
    (hP : pointerValue base s0 (.input .digestPrefixLen) = BitVec.ofNat 32 digestLen)
    (hg : operandValue s0 base (.input .g) pLen = g)
    (hx : operandValue s0 base (.input .x) qLen = x)
    (hk : operandValue s0 base (.input .nonce) qLen = k)
    (hD : operandValue s0 base (.input .digest) digestLen = Spec.Dsa.decodeBE (digest.take n))
    (hm : flagW base (Layout.field .mask) s0 = BitVec.allOnes 32)
    (hp : pointerValue base s0 (.input .out) = out)
    (hf : out.toNat + 2 * qLen ≤ 2 ^ 32)
    (hw : ∀ e k, e + k ≤ 2 * qLen → InRegions s0.wr (out.setWidth 64 + BitVec.ofNat 64 e) k)
    (ha : Region.Disjoint ⟨base, size⟩ ⟨out.setWidth 64, 2 * qLen⟩)
    (shape : shapeValid p q)
    (keyLen : key.length = 3 * pLen + 2 * qLen) (nonceLen : nonce.length = qLen)
    (keyValue : Spec.Dsa.privateKeyBytes pLen qLen key = ⟨⟨p, q, g⟩, y, some x⟩)
    (nonceValue : Spec.Dsa.decodeBE nonce = k) (qBits : Spec.Dsa.bitLength q = 8 * n)
    (valid : Spec.Dsa.validatePrivateKeyBytes pLen qLen key = true) :
    WP isa (PrevalidatedSign.body pLen qLen) s0 fun sf =>
      (sf.gpr .eax).toNat = Spec.Dsa.signStatus (Spec.Dsa.signBytes pLen qLen key nonce digest) ∧
      Spec.Rsa.bytesAt sf.mem (out.setWidth 64) (2 * qLen) =
        (Spec.Dsa.signBytes pLen qLen key nonce digest).getD (List.replicate (2 * qLen) 0) ∧
      Keeps powerClob s0 sf ∧
      StackOutputFrame4 (s0.gpr .esp) base (out.setWidth 64) usedBytes (2 * qLen) s0.mem sf.mem ∧
      ∀ regs, VG.X86.Spill.Saved s0.mem (off base) regs Entry.savedRegisters →
        VG.X86.Spill.Saved sf.mem (off base) regs Entry.savedRegisters := by
  have spec := signBytes_compute M.widths shape keyLen nonceLen keyValue nonceValue qBits (digest := digest)
  have checks : publicChecks p q g y ∧ (0 < x ∧ x < q) ∧ g ^ x % p = y := by
    rw [validatePrivateKeyBytes_eq M.widths keyLen keyValue] at valid
    have V := of_decide_eq_true valid
    exact ⟨V.2.1, V.2.2.1, V.2.2.2⟩
  refine WP.mono (prevalidatedSignBody_ok M G X K D room Dp Dq Dg Dx Dk Dd outDeep hd hP hg hx hk hD hm hp hf hw ha)
    fun sf ⟨V, R, S, Keep, Frame, Saved⟩ => ?_
  have B := signatureBytes _ R S
  have iff : (publicChecks p q g y ∧ (0 < x ∧ x < q) ∧ (0 < k ∧ k < q) ∧ g ^ x % p = y ∧
      g ^ k % p % q ≠ 0 ∧ k ^ (q - 2) % q *
        ((Spec.Dsa.decodeBE (digest.take n) % q + x * (g ^ k % p % q) % q) % q) % q ≠ 0) ↔
      ((0 < k ∧ k < q) ∧ g ^ k % p % q ≠ 0 ∧ k ^ (q - 2) % q *
        ((Spec.Dsa.decodeBE (digest.take n) % q + x * (g ^ k % p % q) % q) % q) % q ≠ 0) :=
    ⟨fun H => ⟨H.2.2.1, H.2.2.2.2⟩, fun H => ⟨checks.1, checks.2.1, H.1, checks.2.2, H.2⟩⟩
  simp only [iff] at spec
  refine ⟨?_, ?_, Keep, Frame, Saved⟩
  · rw [spec]
    split
    · rename_i H
      rw [ite_eq_left H] at V
      rw [V]
      rfl
    · rename_i H
      rw [ite_eq_right H] at V
      rw [V]
      rfl
  · rw [spec]
    split
    · rename_i H
      rw [ite_eq_left H] at B
      exact B
    · rename_i H
      rw [ite_eq_right H] at B
      exact B

theorem prevalidatedSignSized_spec {base : Addr} {size pLen qLen p q g y x k total : Nat}
    {s : State} {out : BitVec 32} {key nonce digest : List Byte}
    (scr : Scr s base size) (extent : usedBytes ≤ size) (widths : Spec.Dsa.lengthsValid pLen qLen)
    (P : CallerBuffer s base size (.input .p) pLen)
    (Q : CallerBuffer s base size (.input .q) qLen)
    (G : CallerBuffer s base size (.input .g) pLen)
    (X : CallerBuffer s base size (.input .x) qLen)
    (N : CallerBuffer s base size (.input .nonce) qLen)
    (D : CallerBuffer s base size (.input .digest) total)
    (room : Room4 (s.gpr .esp) base size)
    (Dp : DeepBuffer s base (.input .p) pLen) (Dq : DeepBuffer s base (.input .q) qLen)
    (Dg : DeepBuffer s base (.input .g) pLen) (Dx : DeepBuffer s base (.input .x) qLen)
    (Dk : DeepBuffer s base (.input .nonce) qLen) (Dd : DeepBuffer s base (.input .digest) total)
    (hp : operandValue s base (.input .p) pLen = p)
    (hq : operandValue s base (.input .q) qLen = q)
    (hg : operandValue s base (.input .g) pLen = g)
    (hx : operandValue s base (.input .x) qLen = x)
    (hk : operandValue s base (.input .nonce) qLen = k)
    (hd : (pointerValue base s (.input .digestLen)).toNat = total)
    (hD : Spec.Rsa.bytesAt s.mem ((pointerValue base s (.input .digest)).setWidth 64) total = digest)
    (ho : pointerValue base s (.input .out) = out)
    (hc : pointerValue base s (.input .qLen) = BitVec.ofNat 32 qLen)
    (hf : out.toNat + 2 * qLen ≤ 2 ^ 32)
    (hw : ∀ e k, e + k ≤ 2 * qLen → InRegions s.wr (out.setWidth 64 + BitVec.ofNat 64 e) k)
    (ha : Region.Disjoint ⟨base, size⟩ ⟨out.setWidth 64, 2 * qLen⟩)
    (outDeep : Region.Disjoint ⟨out.setWidth 64, 2 * qLen⟩ (deepStack (s.gpr .esp)))
    (keyLen : key.length = 3 * pLen + 2 * qLen) (nonceLen : nonce.length = qLen)
    (keyValue : Spec.Dsa.privateKeyBytes pLen qLen key = ⟨⟨p, q, g⟩, y, some x⟩)
    (nonceValue : Spec.Dsa.decodeBE nonce = k)
    (valid : Spec.Dsa.validatePrivateKeyBytes pLen qLen key = true) :
    WP isa (PrevalidatedSign.sized pLen qLen) s fun sf =>
      (sf.gpr .eax).toNat = Spec.Dsa.signStatus (Spec.Dsa.signBytes pLen qLen key nonce digest) ∧
      Spec.Rsa.bytesAt sf.mem (out.setWidth 64) (2 * qLen) =
        (Spec.Dsa.signBytes pLen qLen key nonce digest).getD (List.replicate (2 * qLen) 0) ∧
      Keeps powerClob s sf ∧
      StackOutputFrame4 (s.gpr .esp) base (out.setWidth 64) usedBytes (2 * qLen) s.mem sf.mem ∧
      ∀ regs, VG.X86.Spill.Saved s.mem (off base) regs Entry.savedRegisters →
        VG.X86.Spill.Saved sf.mem (off base) regs Entry.savedRegisters := by
  have bound : 8248 ≤ size := by have H : 15712 ≤ size := extent; omega_using [H]
  have sz : 8272 ≤ size := by have H : 15712 ≤ size := extent; omega_using [H]
  have L : 20 ≤ qLen ∧ qLen ≤ 32 := by unfold Spec.Dsa.lengthsValid at widths; omega_using [widths]
  unfold PrevalidatedSign.sized
  refine WP.seq (WP.mono (shapeCalls_ok scr extent widths P Q hp hq) fun t ⟨F, Z, Mt, K, O⟩ => ?_)
  by_cases shape : shapeValid p q
  · refine WP.ite false (by simp only [eval, Z, shape, decide_true, Bool.not_true])
      (fun h => Bool.noConfusion h) (fun _ => ?_)
    obtain ⟨M, Dpre⟩ := Mt shape
    have mask : flagW base (Layout.field .mask) t = BitVec.allOnes 32 := by
      simpa only [flagW, mask32, shape, decide_true, ite_true] using F
    rw [hd] at Dpre
    have Bw := shape_digest_width shape
    have hP : pointerValue base t (.input .digestPrefixLen) =
        BitVec.ofNat 32 (min total (Spec.Dsa.bitLength q / 8)) :=
      BitVec.eq_of_toNat_eq (by rw [Dpre, BitVec.toNat_ofNat]; omega_using [hd])
    have Dt := D.keep_shapeS O K (by decide) (by decide)
    have Db := D.bytes_keep_shapeS O K (by decide) (by decide) bound
    have digestValue : operandValue t base (.input .digest)
        (min total (Spec.Dsa.bitLength q / 8)) =
          Spec.Dsa.decodeBE (digest.take (Spec.Dsa.bitLength q / 8)) := by
      unfold operandValue
      rw [bytesAt_prefix, Db, hD]
    refine WP.mono (prevalidatedSignBody_spec M
      (G.keep_shapeS O K (by decide) (by decide))
      (X.keep_shapeS O K (by decide) (by decide))
      (N.keep_shapeS O K (by decide) (by decide))
      (Dt.prefix (Nat.min_le_left _ _))
      (by rw [K.1 .esp (by decide)]; exact room)
      (Dp.keep_shapeS O K (by decide) (by decide)) (Dq.keep_shapeS O K (by decide) (by decide))
      (Dg.keep_shapeS O K (by decide) (by decide)) (Dx.keep_shapeS O K (by decide) (by decide))
      (Dk.keep_shapeS O K (by decide) (by decide))
      ((Dd.keep_shapeS O K (by decide) (by decide)).prefix (Nat.min_le_left _ _))
      (by rw [K.1 .esp (by decide)]; exact outDeep)
      (by omega_using [Bw]) hP
      ((G.value_keep_shapeS O K (by decide) (by decide) bound).trans hg)
      ((X.value_keep_shapeS O K (by decide) (by decide) bound).trans hx)
      ((N.value_keep_shapeS O K (by decide) (by decide) bound).trans hk)
      digestValue mask ((shapeFrameS_field O (by decide)).trans ho) hf
      (by intro e k he; rw [K.2.2]; exact hw e k he) ha
      shape keyLen nonceLen keyValue nonceValue Bw.1 valid)
      fun sf ⟨V, B, Kf, F, Saved⟩ => ?_
    refine ⟨V, B, (K.mono (by decide)).trans Kf, ?_, fun regs saved => Saved regs (shapeFrameS_saved O saved)⟩
    intro a hbase hout hstack
    exact (F a hbase hout (by rw [K.1 .esp (by decide)]; exact hstack)).trans
      (shapeFrameS_outside O hbase fun c => hstack (callStack_deep room.1 _ c))
  · refine WP.ite true (by simp only [eval, Z, shape, decide_false, Bool.not_false])
      (fun _ => ?_) (fun h => Bool.noConfusion h)
    have rejected : Spec.Dsa.signBytes pLen qLen key nonce digest = none :=
      signBytes_invalid_shape (by simpa only [keyValue] using shape)
    refine WP.mono (signFailure_ok (scr.of_keeps K (by decide)) (by change 8256 ≤ size; omega_using [sz])
      (by omega_using [L]) L.2 ((shapeFrameS_field O (by decide)).trans ho)
      ((shapeFrameS_field O (by decide)).trans hc) hf
      (by intro i hi; rw [K.2.2]; exact hw i 1 (by omega_using [hi]))) fun sf ⟨B, V, Of, Kf⟩ => ?_
    have F : OutputFrame base (out.setWidth 64) 0 (2 * qLen) t.mem sf.mem :=
      fun a _ hb => Of a (.inr (by omega_using [hb]))
    refine ⟨by rw [V, rejected]; rfl, by rw [rejected]; exact B,
      (K.mono (by decide)).trans (Kf.mono (by decide)), ?_, ?_⟩
    · intro a hbase hout hstack
      exact (F a (by omega_using []) hout).trans
        (shapeFrameS_outside O hbase fun c => hstack (callStack_deep room.1 _ c))
    · intro regs saved
      exact F.saved ha (by decide) sz (by have := scr.nowrap; omega_using [this]) (shapeFrameS_saved O saved)

theorem prevalidatedSigningInstalled_spec {s t : State} (A : SigningABI s) (A4 : SigningDeep s)
    (I : Installed (argumentPointer s 9) ((arg s 10).toNat * 8) Entry.signArguments 2 4 6 s t)
    (valid : Spec.Dsa.validatePrivateKeyBytes (arg s 4).toNat (arg s 6).toNat
      (Spec.Rsa.bytesAt s.mem (argumentPointer s 2) (arg s 3).toNat) = true) :
    let result := Spec.Dsa.signBytes (arg s 4).toNat (arg s 6).toNat
      (Spec.Rsa.bytesAt s.mem (argumentPointer s 2) (arg s 3).toNat)
      (Spec.Rsa.bytesAt s.mem (argumentPointer s 5) (arg s 6).toNat)
      (Spec.Rsa.bytesAt s.mem (argumentPointer s 7) (arg s 8).toNat)
    WP isa (PrevalidatedSign.sized (arg s 4).toNat (arg s 6).toNat) t fun sf =>
      (sf.gpr .eax).toNat = Spec.Dsa.signStatus result ∧
      Spec.Rsa.bytesAt sf.mem (argumentPointer s 0) (2 * (arg s 6).toNat) =
        result.getD (List.replicate (2 * (arg s 6).toNat) 0) ∧
      Keeps powerClob t sf ∧
      StackOutputFrame4 (t.gpr .esp) (argumentPointer s 9) (argumentPointer s 0) usedBytes
        (2 * (arg s 6).toNat) t.mem sf.mem ∧
      ∀ regs, VG.X86.Spill.Saved t.mem (off (argumentPointer s 9)) regs Entry.savedRegisters →
        VG.X86.Spill.Saved sf.mem (off (argumentPointer s 9)) regs Entry.savedRegisters := by
  dsimp only
  have L : 0 < (arg s 4).toNat ∧ 0 < (arg s 6).toNat := by
    have H := A.lengths; unfold Spec.Dsa.lengthsValid at H; omega_using [H]
  obtain ⟨Key, KeyBytes⟩ := I.input (by decide : (2, .p) ∈ Entry.signArguments) A.keyBound
    (by rw [A.rd, A.wr]; simp) A.keyScratch A.room
    (by rw [callStack_eq A.stackLow]; exact A.belowKey.symm)
  obtain ⟨Nonce, NonceBytes⟩ := I.input (by decide : (5, .nonce) ∈ Entry.signArguments) A.nonceBound
    (by rw [A.rd, A.wr]; simp) A.nonceScratch A.room
    (by rw [callStack_eq A.stackLow]; exact A.belowNonce.symm)
  obtain ⟨D, DigestBytes⟩ := I.input (by decide : (7, .digest) ∈ Entry.signArguments) A.digestBound
    (by rw [A.rd, A.wr]; simp) A.digestScratch A.room
    (by rw [callStack_eq A.stackLow]; exact A.belowDigest.symm)
  obtain ⟨Qptr, Gptr, Yptr, Xptr⟩ := I.pointers (by decide)
  obtain ⟨P, Q, G, Y, X, KeyValue⟩ := privateKey_buffers Key L.1 L.2
    (by have := A.keyLength; omega_using [this]) KeyBytes Qptr Gptr Yptr Xptr
  have deep := signingInstalled_deep A A4 I
  apply prevalidatedSignSized_spec (out := arg s 0) I.scr A.used A.lengths P Q G X Nonce D
    (by rw [I.keeps.1 .esp (by decide)]; exact A4.room A)
    (deep (.input .p, _) (by simp [signInputs])) (deep (.input .q, _) (by simp [signInputs]))
    (deep (.input .g, _) (by simp [signInputs])) (deep (.input .x, _) (by simp [signInputs]))
    (deep (.input .nonce, _) (by simp [signInputs])) (deep (.input .digest, _) (by simp [signInputs]))
    rfl rfl rfl rfl rfl
    (congrArg BitVec.toNat (I.arguments (8, .digestLen) (by decide))) DigestBytes
    (I.arguments (0, .out) (by decide))
    (by simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using I.arguments (6, .qLen) (by decide))
    (by have := A.outBound; have := A.outLength; omega_arith)
    ?_ (by rw [← A.outLength]; exact A.outScratch.symm)
    (by rw [I.keeps.1 .esp (by decide), deepStack_eq A4.stackLow, ← A.outLength]; exact A4.belowOut.symm)
    (by simpa only [Spec.Rsa.bytesAt, List.length_map, List.length_range] using A.keyLength)
    (by simp only [Spec.Rsa.bytesAt, List.length_map, List.length_range]) KeyValue
    (congrArg Spec.Dsa.decodeBE NonceBytes.symm) valid
  intro e k he
  rw [I.keeps.2.2, A.wr]
  refine ⟨_, List.mem_cons_self, Offset.contains_base _ (by have := A.outLength; omega_using [he, this]) ?_⟩
  have := A.outBound
  have := A.outLength
  omega_using [he]

theorem prevalidatedSigningOperation_spec {s : State} (A : SigningABI s) (A4 : SigningDeep s)
    (valid : Spec.Dsa.validatePrivateKeyBytes (arg s 4).toNat (arg s 6).toNat
      (Spec.Rsa.bytesAt s.mem (argumentPointer s 2) (arg s 3).toNat) = true) :
    let result := Spec.Dsa.signBytes (arg s 4).toNat (arg s 6).toNat
      (Spec.Rsa.bytesAt s.mem (argumentPointer s 2) (arg s 3).toNat)
      (Spec.Rsa.bytesAt s.mem (argumentPointer s 5) (arg s 6).toNat)
      (Spec.Rsa.bytesAt s.mem (argumentPointer s 7) (arg s 8).toNat)
    WP isa PrevalidatedSign.sign s fun sf =>
      (sf.gpr .eax).toNat = Spec.Dsa.signStatus result ∧
      Spec.Rsa.bytesAt sf.mem (argumentPointer s 0) (arg s 1).toNat =
        result.getD (List.replicate (arg s 1).toNat 0) ∧
      abiPreserved s sf ∧
      StackOutputFrame4 (s.gpr .esp) (argumentPointer s 9) (argumentPointer s 0) ((arg s 10).toNat * 8)
        (arg s 1).toNat s.mem sf.mem ∧
      sf.rd = s.rd ∧ sf.wr = s.wr := by
  dsimp only
  have sz : 8272 ≤ (arg s 10).toNat * 8 := by have H : 15712 ≤ (arg s 10).toNat * 8 := A.used; omega_using [H]
  refine WP.of_fp (show noFp PrevalidatedSign.sign = true by lit_decide) ?_
  unfold PrevalidatedSign.sign Core.sequence
  dsimp only [List.foldr]
  refine WP.seq (WP.mono (signingEntry_ok A) fun t I => ?_)
  refine WP.seq (generationDispatch_ok _ _ I.scr (by change 8256 ≤ _; omega_using [sz])
    (supportedWidths_member A.lengths) (by decide)
    (congrArg BitVec.toNat (I.arguments (4, .pLen) (by decide)))
    (congrArg BitVec.toNat (I.arguments (6, .qLen) (by decide))) ?_)
  intro u Ku Ou
  have J := I.compare Ku Ou
  refine WP.mono (prevalidatedSigningInstalled_spec A A4 J valid) fun v ⟨Value, Bytes, K, O, Saved⟩ => ?_
  have Ov : StackOutputFrame4 (s.gpr .esp) (argumentPointer s 9) (argumentPointer s 0)
      ((arg s 10).toNat * 8) (arg s 1).toNat s.mem v.mem := by
    intro a hb ho hstack
    have H := A.used
    exact (O a (by omega_using [hb, H]) (by rw [← A.outLength]; exact ho)
      (by rw [J.keeps.1 .esp (by decide)]; exact hstack)).trans (J.outside a (.inr (by omega_using [hb])))
  have Esp : v.gpr .esp = s.gpr .esp := (K.1 _ (by decide)).trans (J.keeps.1 _ (by decide))
  refine WP.seq (WP.mono (entryRestore_ok (J.scr.of_keeps K (by decide)) sz (Saved s.gpr J.saved))
    fun sf R => WP.block_nil ?_)
  refine fun hbp => ⟨?_, ?_, restored_abi R Esp (outputFrame4_return Ov A.retScratch A.retOut A4.stackLow) hbp, ?_, ?_, ?_⟩
  · rw [R.other .eax (by decide)]; exact Value
  · rw [R.mem, A.outLength]; exact Bytes
  · rw [R.mem]; exact Ov
  · rw [R.rd, K.2.1, J.keeps.2.1]
  · rw [R.wr, K.2.2, J.keeps.2.2]

end VG.Proof.Dsa.X86

end

end

-- separate module: the constant-time proof costs more than its imports, and the contract
-- module's satisfiability witness should not re-check it.

/-! # i686 prevalidated signing traces from public arguments

As the signer's, they branch only on the public widths and the shape of the
public domain. -/

@[expose] public section
namespace VG.Proof.Dsa.X86
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Impl.Dsa.Layout VG.Impl.Dsa.X86 VG.Proof.Ecdsa.X86

theorem maskForm_and (a : Bool) (P : Prop) [Decidable P] :
    ∃ b : Bool, (if a then BitVec.allOnes 32 else 0) &&& mask32 P = if b then BitVec.allOnes 32 else 0 := by
  refine ⟨a && decide P, ?_⟩
  cases a <;> by_cases hP : P <;> simp [mask32, hP]

theorem SignatureReady.keepE {L : CallLayout} {out : BitVec 32} {s t : State} (O : SignatureReady L out s)
    (M : Moduli L.base L.size L.pLen L.qLen L.p L.q t) (E : Execution L.base s t)
    (hm : flagW L.base (Layout.field .mask) t = flagW L.base (Layout.field .mask) s) :
    SignatureReady L out t :=
  ⟨M, by rw [hm]; exact O.mask, by rw [runFrame_pointer E.mem E.keeps (by decide) (by decide)]; exact O.pointer,
    O.fits, by intro e k h; rw [E.keeps.2.2]; exact O.write e k h, O.apart⟩

theorem SignatureReady.keepM {L : CallLayout} {out : BitVec 32} {s t : State} (O : SignatureReady L out s)
    (M : Moduli L.base L.size L.pLen L.qLen L.p L.q t) (E : Execution L.base s t)
    (hm : ∃ accepted : Bool, flagW L.base (Layout.field .mask) t = if accepted then BitVec.allOnes 32 else 0) :
    SignatureReady L out t :=
  ⟨M, hm, by rw [runFrame_pointer E.mem E.keeps (by decide) (by decide)]; exact O.pointer,
    O.fits, by intro e k h; rw [E.keeps.2.2]; exact O.write e k h, O.apart⟩

theorem SignatureReady.keep4 {L : CallLayout} {out : BitVec 32} {s t : State} (O : SignatureReady L out s)
    (M : Moduli L.base L.size L.pLen L.qLen L.p L.q t) (E : Execution4 L.base s t)
    (hm : ∃ accepted : Bool, flagW L.base (Layout.field .mask) t = if accepted then BitVec.allOnes 32 else 0) :
    SignatureReady L out t :=
  ⟨M, hm, by rw [E.pointer (by decide)]; exact O.pointer,
    O.fits, by intro e k h; rw [E.keeps.2.2]; exact O.write e k h, O.apart⟩

theorem SignatureReady.callEntry {L : CallLayout} {out : BitVec 32} {s : State} (O : SignatureReady L out s)
    (R : CallReady L s) (D : L.Deep)
    (P : (.input .p, L.pLen) ∈ L.inputs) (Q : (.input .q, L.qLen) ∈ L.inputs) :
    SignatureReady L.inner out s.callEntry := by
  have room := R.room4 D
  have nw := R.moduli.scr.nowrap
  have hz : 8256 ≤ L.size := L.saved
  refine ⟨O.moduli.callEntry room (R.deep D P) (R.deep D Q), ?_, ?_, O.fits, ?_, O.apart⟩
  · change ∃ accepted : Bool, flagW L.base (Layout.field .mask) s.callEntry = _
    rw [callEntry_flag R.moduli.scr room.room (by change 8248 ≤ L.size; omega_using [hz])]
    exact O.mask
  · exact (shapeEntry_pointer room.room nw hz _).trans O.pointer
  · intro e k h
    rw [State.callEntry_wr]
    exact O.write e k h

theorem scr_agree {s t : State} {base : Addr} {size : Nat} (hs : Scr s base size) (ht : Scr t base size) :
    VG.X86.Taint.Agree (workspaceTaint false) s t := by
  apply agree_regs (rs := [.edi])
  intro reg hr
  obtain rfl := List.mem_singleton.mp hr
  exact BitVec.eq_of_toNat_eq (hs.edi_toNat.trans ht.edi_toNat.symm)

/-- `PrevalidatedSign.start` keeps the call layout and the signature's readiness. -/
theorem callStart_relCT (L : CallLayout) (LD : L.Deep) (out : BitVec 32)
    (P : (.input .p, L.pLen) ∈ L.inputs) (Q : (.input .q, L.qLen) ∈ L.inputs)
    (K : (.input .nonce, L.qLen) ∈ L.inputs) :
    RelCT isa (fun s t => CallPair L s t ∧ SignatureReady L out s ∧ SignatureReady L out t)
      (PrevalidatedSign.start L.qLen) (fun s t => CallPair L s t ∧ SignatureReady L out s ∧ SignatureReady L out t) := by
  have W := L.lengths
  have hz : 8256 ≤ L.size := L.saved
  have Qc : CallOperand L.inner (.input .q) L.qLen := .inl ⟨_, Q, Nat.le_refl _⟩
  have Kc : CallOperand L.inner (.input .nonce) L.qLen := .inl ⟨_, K, Nat.le_refl _⟩
  unfold PrevalidatedSign.start
  have step (s : State) (R : CallReady L s) (O : SignatureReady L out s) :
      WP isa (.call s!"vg_dsa_sign_start_{L.qLen}" (Core.sequence [Validate.minus L.qLen .q 2 qMinusTwo,
        Validate.range L.qLen .q (.input .nonce)])) s (fun t => CallReady L t ∧ SignatureReady L out t) := by
    have R' := R.callEntry LD P Q
    refine wp_callDeep (R.room4 LD) R.moduli.scr.nowrap L.extent (WP.mono (startBody_ok R'.moduli
      (R'.buffers _ K) rfl) fun w ⟨_, _, Fw, Ew⟩ => ⟨Ew, fun E4 => ⟨R.keep4 LD P Q E4,
        O.keep4 (R.keep4 LD P Q E4).moduli E4 ?_⟩⟩)
    obtain ⟨a, ha⟩ := O.mask
    have Fw' : flagW L.base (Layout.field .mask) w = flagW L.base (Layout.field .mask) s.callEntry &&&
        mask32 (0 < operandValue s.callEntry L.base (.input .nonce) L.qLen ∧
          operandValue s.callEntry L.base (.input .nonce) L.qLen < L.q) := Fw
    change ∃ b : Bool, flagW L.base (Layout.field .mask) w = _
    rw [Fw', callEntry_flag R.moduli.scr (R.room4 LD).room (by change 8248 ≤ L.size; omega_using [hz]), ha]
    exact maskForm_and _ _
  refine (call_relCT (R := CallPair L.inner) (Q := fun t => CallReady L t ∧ SignatureReady L out t) ?_
    (fun _ _ H => ⟨H.1.1.callEntry LD P Q, H.1.2.callEntry LD P Q⟩)
    (fun _ _ H => H.1.1.sp.trans H.1.2.sp.symm) (fun s _ H => step s H.1.1 H.2.1)
    (fun _ t H => step t H.1.2 H.2.2)).mono (fun _ _ h => h) (fun _ _ H => ⟨⟨H.1.1, H.2.1⟩, H.1.2, H.2.2⟩)
  unfold Core.sequence
  dsimp only [List.foldr]
  exact (RelCT.seq (callMinusQ_relCT L.inner qMinusTwo Qc (by decide)
      (by change 14912 + L.qLen ≤ 15712; omega_using [W]))
    (RelCT.seq (callRange_relCT L.inner L.qLen .q (.input .nonce) false Qc Kc (by omega_using [W])
      (by omega_using [W]) L.aligned.2) (RelCT.block_nil (fun _ _ h => h)))).mono (fun _ _ h => h)
    (fun _ _ _ => trivial)

/-- `PrevalidatedSign.finish`: its body from the call layout and the signature's readiness
at its entry; on return, each run's working space as before. -/
theorem callFinish_relCT (L : CallLayout) (LD : L.Deep) (out : BitVec 32)
    (OD : Region.Disjoint ⟨out.setWidth 64, 2 * L.qLen⟩ (deepStack L.sp))
    (P : (.input .p, L.pLen) ∈ L.inputs) (Q : (.input .q, L.qLen) ∈ L.inputs)
    (X : (.input .x, L.qLen) ∈ L.inputs) (K : (.input .nonce, L.qLen) ∈ L.inputs)
    (D : ∃ full, (.input .digest, full) ∈ L.inputs ∧ L.digestPrefix ≤ full) (hd : L.digestPrefix ≤ 32) :
    RelCT isa (fun s t => CallPair L s t ∧ SignatureReady L out s ∧ SignatureReady L out t)
      (PrevalidatedSign.finish L.qLen) (fun s t => Scr s L.base L.size ∧ Scr t L.base L.size) := by
  have W := L.lengths
  have A := L.aligned
  have nq : (L.qLen + 7) / 8 ≤ 48 := by omega_using [W]
  have Qc : CallOperand L.inner (.input .q) L.qLen := .inl ⟨_, Q, Nat.le_refl _⟩
  have Kc : CallOperand L.inner (.input .nonce) L.qLen := .inl ⟨_, K, Nat.le_refl _⟩
  have Xc : CallOperand L.inner (.input .x) L.qLen := .inl ⟨_, X, Nat.le_refl _⟩
  have Dc : CallOperand L.inner (.input .digest) L.digestPrefix := .inl D
  have Ec := CallOperand.localBuffer L.inner qMinusTwo L.qLen (by decide)
    (by change 14912 + L.qLen ≤ 15712; omega_using [W])
  have Rc := CallOperand.localBuffer L.inner r L.qLen (by decide) (by change 14720 + L.qLen ≤ 15712; omega_using [W])
  have Sc := CallOperand.localBuffer L.inner VG.Impl.Dsa.Layout.s L.qLen (by decide)
    (by change 14752 + L.qLen ≤ 15712; omega_using [W])
  unfold PrevalidatedSign.finish
  have step (s : State) (R : CallReady L s) (O : SignatureReady L out s) :
      WP isa (.call s!"vg_dsa_sign_finish_{L.qLen}" (Core.sequence [
        Core.power L.qLen L.qLen .q (.input .nonce) (.local qMinusTwo) inverse,
        Core.signFinish L.qLen,
        .seq (Validate.zero L.qLen (.local r) true) (Validate.zero L.qLen (.local VG.Impl.Dsa.Layout.s) true),
        SignVerify.writeScalar L.qLen r false, SignVerify.writeScalar L.qLen VG.Impl.Dsa.Layout.s true])) s
        (fun t => Scr t L.base L.size) := by
    have R' := R.callEntry LD P Q
    have O' := O.callEntry R LD P Q
    obtain ⟨a, ha⟩ := O'.mask
    refine wp_callOut (R.room4 LD) R.moduli.scr.nowrap L.extent (by rw [R.sp]; exact OD)
      (WP.mono (finishBody_ok R'.moduli (R'.buffers _ X) (R'.buffers _ K)
        ((R'.buffers _ D.choose_spec.1).prefix D.choose_spec.2) hd R'.prefixLen rfl rfl rfl rfl rfl
        (a = true) ha O'.pointer O'.fits O'.write O'.apart)
      fun _ ⟨_, _, _, Kw, Ow, _⟩ => ⟨Kw, Ow, fun K' _ => R.moduli.scr.of_keeps K' (by decide)⟩)
  refine call_relCT (R := fun s t => CallPair L.inner s t ∧ SignatureReady L.inner out s ∧
    SignatureReady L.inner out t) (Q := fun t => Scr t L.base L.size) ?_
    (fun _ _ H => ⟨⟨H.1.1.callEntry LD P Q, H.1.2.callEntry LD P Q⟩,
      H.2.1.callEntry H.1.1 LD P Q, H.2.2.callEntry H.1.2 LD P Q⟩)
    (fun _ _ H => H.1.1.sp.trans H.1.2.sp.symm) (fun s _ H => step s H.1.1 H.2.1)
    (fun _ t H => step t H.1.2 H.2.2)
  have power (u : State) (R : CallReady L.inner u) (O : SignatureReady L.inner out u) :
      WP isa (Core.power L.qLen L.qLen .q (.input .nonce) (.local qMinusTwo) inverse) u
        (SignatureReady L.inner out) :=
    WP.mono (stagePowerQ_ok R.moduli (R.operand Kc (by omega_using [W]) nq) (R.operand Ec (by omega_using [W]) nq)
      (by decide) (R.moduli.scalarFit (by decide)))
      fun _ H => O.keepE H.1 (H.2.toStageFrame.execution (.inl ⟨by decide, R.moduli.scalarFit (by decide)⟩))
        (H.2.toStageFrame.mask_keep (by decide))
  have finish (u : State) (R : CallReady L.inner u) (O : SignatureReady L.inner out u) :
      WP isa (Core.signFinish L.qLen) u (SignatureReady L.inner out) :=
    WP.mono (signFinish_ok R.moduli (R.buffers _ X) ((R.buffers _ D.choose_spec.1).prefix D.choose_spec.2) hd
      R.prefixLen rfl rfl rfl rfl) fun _ H => O.keepE H.1 H.2.2.2.1 H.2.2.2.2
  have zeros (u : State) (R : CallReady L.inner u) (O : SignatureReady L.inner out u) :
      WP isa (.seq (Validate.zero L.qLen (.local r) true) (Validate.zero L.qLen (.local VG.Impl.Dsa.Layout.s) true)) u
        (SignatureReady L.inner out) := by
    refine WP.seq (WP.mono (stageZero_ok R.moduli (by omega_using [W]) (by omega_using [W]) A.2
      (R.moduli.scalarReady (by decide) nq) true) fun u₁ ⟨M₁, F₁, A₁⟩ => ?_)
    have O₁ : SignatureReady L.inner out u₁ := by
      refine O.keepM M₁ (A₁.execution (.inr ⟨rfl, rfl⟩)) ?_
      obtain ⟨a, ha⟩ := O.mask
      rw [F₁, ha]
      exact maskForm_and _ _
    refine WP.mono (stageZero_ok M₁ (by omega_using [W]) (by omega_using [W]) A.2
      (M₁.scalarReady (by decide) nq) true) fun u₂ ⟨M₂, F₂, A₂⟩ => ?_
    refine O₁.keepM M₂ (A₂.execution (.inr ⟨rfl, rfl⟩)) ?_
    obtain ⟨a, ha⟩ := O₁.mask
    rw [F₂, ha]
    exact maskForm_and _ _
  unfold Core.sequence
  dsimp only [List.foldr]
  refine RelCT.seq (RelCT.carry (callPowerQ_relCT L.inner (.input .nonce) (.local qMinusTwo) inverse Qc Kc Ec
      (by decide) (by change 14784 + L.qLen ≤ 15712; omega_using [W]))
      (fun s _ H O => power s H.1 O) (fun _ t H O => power t H.2 O))
    (RelCT.seq (RelCT.carry (callSignFinish_relCT L.inner Qc Xc Dc (by change L.digestPrefix < 2 ^ 32; omega_using [hd]))
      (fun s _ H O => finish s H.1 O) (fun _ t H O => finish t H.2 O))
    (RelCT.seq (RelCT.carry (RelCT.seq
        (callZero_relCT L.inner L.qLen (.local r) true Rc (by omega_using [W]) (by omega_using [W]) A.2)
        (callZero_relCT L.inner L.qLen (.local VG.Impl.Dsa.Layout.s) true Sc (by omega_using [W]) (by omega_using [W]) A.2))
      (fun s _ H O => zeros s H.1 O) (fun _ t H O => zeros t H.2 O)) ?_))
  apply RelCT.assoc
  exact RelCT.seq ((writeSignature_relCT L.inner out).mono (fun _ _ H => ⟨H.2.1, H.2.2⟩) (fun _ _ h => h))
    (RelCT.block_nil (fun _ _ _ => trivial))

theorem callPrevalidatedSignBody_relCT (L : CallLayout) (LD : L.Deep) (out : BitVec 32)
    (OD : Region.Disjoint ⟨out.setWidth 64, 2 * L.qLen⟩ (deepStack L.sp))
    (P : (.input .p, L.pLen) ∈ L.inputs) (Q : (.input .q, L.qLen) ∈ L.inputs)
    (G : (.input .g, L.pLen) ∈ L.inputs)
    (X : (.input .x, L.qLen) ∈ L.inputs) (K : (.input .nonce, L.qLen) ∈ L.inputs)
    (D : ∃ full, (.input .digest, full) ∈ L.inputs ∧ L.digestPrefix ≤ full) (hd : L.digestPrefix ≤ 32) :
    RelCT isa (fun s t => CallPair L s t ∧ SignatureReady L out s ∧ SignatureReady L out t)
      (PrevalidatedSign.body L.pLen L.qLen) (VG.X86.Taint.Agree (workspaceTaint false)) := by
  have W := L.lengths
  have np : (L.pLen + 7) / 8 ≤ 48 := by omega_using [W]
  have nq : (L.qLen + 7) / 8 ≤ 48 := by omega_using [W]
  have Pc : CallOperand L (.input .p) L.pLen := .inl ⟨_, P, Nat.le_refl _⟩
  have Qc : CallOperand L (.input .q) L.qLen := .inl ⟨_, Q, Nat.le_refl _⟩
  have Gc : CallOperand L (.input .g) L.pLen := .inl ⟨_, G, Nat.le_refl _⟩
  have Kc : CallOperand L (.input .nonce) L.qLen := .inl ⟨_, K, Nat.le_refl _⟩
  have Tc := CallOperand.localBuffer L t L.pLen (by decide) (by change 14944 + L.pLen ≤ 15712; omega_using [W])
  have power (u : State) (R : CallReady L u) (O : SignatureReady L out u) :
      WP isa (Core.power L.pLen L.qLen .p (.input .g) (.input .nonce) t) u (SignatureReady L out) :=
    WP.mono (stagePowerP_ok R.moduli (R.operand Gc (by omega_using [W]) np)
      (R.operand Kc (by omega_using [W]) np) (by decide) (R.moduli.wideFit (by decide)))
      fun _ H => O.keepE H.1 (H.2.toStageFrame.execution (.inl ⟨by decide, R.moduli.wideFit (by decide)⟩))
        (H.2.toStageFrame.mask_keep (by decide))
  have reduce (u : State) (R : CallReady L u) (O : SignatureReady L out u) :
      WP isa (Core.reduce L.qLen (.imm (BitVec.ofNat 32 L.pLen)) (.local t) r) u (SignatureReady L out) :=
    WP.mono (stageReduce_ok (LenOperand.imm _ _ _ _ _) R.moduli
      (R.stream Tc (fun _ _ => by omega_using [W]) nq) (R.stack Tc (fun _ _ => by omega_using [W]))
      (by omega_using [W]) (by decide) (R.moduli.scalarFit (by decide)))
      fun _ H => O.keepE H.1 (H.2.toStageFrame.execution (.inl ⟨by decide, R.moduli.scalarFit (by decide)⟩))
        (H.2.toStageFrame.mask_keep (by decide))
  unfold PrevalidatedSign.body Core.sequence
  dsimp only [List.foldr]
  exact RelCT.seq (callStart_relCT L LD out P Q K)
    (RelCT.seq (RelCT.carry (callPowerP_relCT L (.input .g) (.input .nonce) t Pc Gc Kc (by decide)
        (by change 14944 + L.pLen ≤ 15712; omega_using [W]))
      (fun s _ H O => power s H.1 O) (fun _ t H O => power t H.2 O))
    (RelCT.seq (RelCT.carry (callReduce_relCT (hl := fun _ _ => by omega_using [W]) L (.local t)
        (.imm (BitVec.ofNat 32 L.pLen)) L.pLen r (.inl ⟨_, rfl⟩) (fun s _ => LenOperand.imm _ _ _ s _) Qc Tc
        (by omega_using [W]) (by decide) (by change 14720 + L.qLen ≤ 15712; omega_using [W]))
      (fun s _ H O => reduce s H.1 O) (fun _ t H O => reduce t H.2 O))
    (RelCT.seq (callFinish_relCT L LD out OD P Q X K D hd)
    (RelCT.seq (result_relCT.mono (fun _ _ H => scr_agree H.1 H.2) (fun _ _ h => h))
      (RelCT.block_nil (fun _ _ h => h))))))

theorem prevalidatedSignSized_relCT (L : CallLayout) (LD : L.Deep) (digestLen : Nat) (out : BitVec 32)
    (OD : Region.Disjoint ⟨out.setWidth 64, 2 * L.qLen⟩ (deepStack L.sp))
    (P : (.input .p, L.pLen) ∈ L.inputs) (Q : (.input .q, L.qLen) ∈ L.inputs)
    (G : (.input .g, L.pLen) ∈ L.inputs)
    (X : (.input .x, L.qLen) ∈ L.inputs) (K : (.input .nonce, L.qLen) ∈ L.inputs)
    (D : (.input .digest, digestLen) ∈ L.inputs)
    (stable : ∀ input ∈ L.inputs, ShapePointer input.1)
    (hd : L.digestPrefix = min digestLen (Spec.Dsa.bitLength L.q / 8)) :
    RelCT isa (fun s t => (ShapeCallReady L digestLen s ∧ ShapeCallReady L digestLen t) ∧
      OutputCallReady L out s ∧ OutputCallReady L out t)
      (PrevalidatedSign.sized L.pLen L.qLen) (VG.X86.Taint.Agree (workspaceTaint false)) := by
  unfold PrevalidatedSign.sized
  refine RelCT.seq (signingShapeCalls_relCT L digestLen out P Q stable hd)
    (fixedChoice_relCT (!decide (shapeValid L.p L.q)) ?_)
  by_cases valid : shapeValid L.p L.q
  · simp only [valid, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    have B := shape_digest_width valid
    have CT := callPrevalidatedSignBody_relCT L LD out OD P Q
      G X K ⟨_, D, by rw [hd]; exact Nat.min_le_left _ _⟩ (by rw [hd]; omega_using [B])
    exact CT.mono (fun _ _ H => ⟨⟨(H.1.2 True.intro).1.ready, (H.1.2 True.intro).2.ready⟩,
      H.2.1.signature (H.1.2 True.intro).1, H.2.2.signature (H.1.2 True.intro).2⟩) (fun _ _ h => h)
  · simp only [valid, decide_false, Bool.not_false, ite_true]
    exact (signFailure_relCT L.base L.size L.saved).mono
      (fun _ _ H => ⟨H.2.1.scr, H.2.2.scr, H.2.1.pointer.trans H.2.2.pointer.symm,
        H.2.1.qLength.trans H.2.2.qLength.symm⟩) (fun _ _ h => h)

theorem prevalidatedSigningOperation_agrees {s t : State} (A : SigningABI s) (A4 : SigningDeep s) (B : SigningABI t)
    (args : ∀ i < 11, arg s i = arg t i) (SP : s.gpr .esp = t.gpr .esp)
    (P : (signKey s).params.p = (signKey t).params.p)
    (Q : (signKey s).params.q = (signKey t).params.q)
    {tr ur : List Leak} {sf tf : State}
    (E : Exec isa PrevalidatedSign.sign s tr sf) (F : Exec isa PrevalidatedSign.sign t ur tf) :
    tr = ur := by
  let L := signLayout s A
  have LayoutEq := signLayout_eq A B args SP P Q
  have Size := args 10 (by decide)
  have Base := congrArg (fun x : BitVec 32 => x.setWidth 64) (args 9 (by decide))
  have PL := args 4 (by decide)
  have QL := args 6 (by decide)
  have DL := args 8 (by decide)
  let R := fun u v =>
    Installed (argumentPointer s 9) ((arg s 10).toNat * 8) Entry.signArguments 2 4 6 s u ∧
    Installed (argumentPointer t 9) ((arg t 10).toNat * 8) Entry.signArguments 2 4 6 t v
  have Invariant : CompareInvariant L.base L.size R := by
    refine ⟨?_, fun _ _ _ _ H K1 K2 O1 O2 => ⟨H.1.compare K1 O1, H.2.compare K2 O2⟩⟩
    intro u v H
    refine ⟨H.1.scr, ?_⟩
    simpa only [L, signLayout, Base, Size] using H.2.scr
  have hp : ∀ u v, R u v → (pointerValue L.base u (.input .pLen)).toNat = L.pLen ∧
      (pointerValue L.base v (.input .pLen)).toNat = L.pLen := by
    intro u v H
    refine ⟨congrArg BitVec.toNat (H.1.arguments (4, .pLen) (by decide)), ?_⟩
    simpa only [L, signLayout, Base, PL] using congrArg BitVec.toNat (H.2.arguments (4, .pLen) (by decide))
  have hq : ∀ u v, R u v → (pointerValue L.base u (.input .qLen)).toNat = L.qLen ∧
      (pointerValue L.base v (.input .qLen)).toNat = L.qLen := by
    intro u v H
    refine ⟨congrArg BitVec.toNat (H.1.arguments (6, .qLen) (by decide)), ?_⟩
    simpa only [L, signLayout, Base, QL] using congrArg BitVec.toNat (H.2.arguments (6, .qLen) (by decide))
  have Sized : RelCT isa R (PrevalidatedSign.sized L.pLen L.qLen)
      (VG.X86.Taint.Agree (workspaceTaint false)) := by
    apply (prevalidatedSignSized_relCT L (signLayout_deep A A4) (arg s 8).toNat (arg s 0)
      (by
        change Region.Disjoint _ (deepStack (s.gpr .esp))
        rw [deepStack_eq A4.stackLow]
        change Region.Disjoint ⟨argumentPointer s 0, 2 * (arg s 6).toNat⟩ _
        rw [← A.outLength]; exact A4.belowOut.symm)
      (by simp [L, signLayout, signInputs])
      (by simp [L, signLayout, signInputs]) (by simp [L, signLayout, signInputs])
      (by simp [L, signLayout, signInputs]) (by simp [L, signLayout, signInputs])
      (by simp [L, signLayout, signInputs])
      (signInputs_shape _ _ _) rfl).mono ?_ (fun _ _ h => h)
    intro u v H
    refine ⟨⟨signingInstalled_ready A H.1, ?_⟩, signingInstalled_output A H.1, ?_⟩
    · simpa only [L, LayoutEq, DL] using signingInstalled_ready B H.2
    · simpa only [L, LayoutEq, args 0 (by decide)] using signingInstalled_output B H.2
  have Dispatch := generationDispatch_relCT PrevalidatedSign.sized
    [(128, 20), (256, 28), (256, 32), (384, 32), (256, 20)]
    L.pLen L.qLen L.base L.size R (VG.X86.Taint.Agree (workspaceTaint false)) Invariant L.saved
    (supportedWidths_member A.lengths) (by decide) hp hq Sized
  have Tail := RelCT.seq restore_relCT (RelCT.block_nil (M := isa) (P := fun _ _ => True) (fun _ _ h => h))
  change Exec isa (.seq (.block Entry.signEntry) (.seq _ (.seq (.block Entry.restore) (.block [])))) s tr sf at E
  change Exec isa (.seq (.block Entry.signEntry) (.seq _ (.seq (.block Entry.restore) (.block [])))) t ur tf at F
  cases E with
  | seq E1 Erest =>
    cases F with
    | seq F1 Frest =>
      obtain ⟨T1, _⟩ := installEntry_relCT 9 Entry.signArguments _ _ _ _ _ _
        ⟨SP, args 9 (by decide), (A.stackArgument (by decide : 9 < 11)).readSrc,
          (B.stackArgument (by decide : 9 < 11)).readSrc⟩ E1 F1
      have I := wp_result (signingEntry_ok A) E1
      have J := wp_result (signingEntry_ok B) F1
      cases Erest with
      | seq E2 E3 =>
        cases Frest with
        | seq F2 F3 =>
          obtain ⟨T2, Public⟩ := Dispatch _ _ _ _ _ _ ⟨I, J⟩ E2 F2
          have T3 := (Tail _ _ _ _ _ _ Public E3 F3).1
          rw [T1, T2, T3]

end VG.Proof.Dsa.X86
