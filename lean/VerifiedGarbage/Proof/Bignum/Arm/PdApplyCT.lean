module

public import VerifiedGarbage.Impl.Bignum.Arm.PdChecks
public import VerifiedGarbage.Impl.Bignum.Arm.PublicFn
public import VerifiedGarbage.Proof.Bignum.Arm.CallOp
public import VerifiedGarbage.Proof.Bignum.Arm.ConditionalExp.ExpPhaseInput
public import VerifiedGarbage.Proof.Bignum.Arm.PdArithmetic
public import VerifiedGarbage.Proof.Bignum.Arm.PdCheckState
import VerifiedGarbage.Proof.Bignum.Arm.ArrayCompare
import VerifiedGarbage.Proof.Bignum.Arm.ArrayCompareCT
import VerifiedGarbage.Proof.Bignum.Arm.ConditionalExp.ExpPhaseCT
import VerifiedGarbage.Proof.Bignum.Arm.CrtStageCT
import VerifiedGarbage.Proof.Bignum.Arm.HeaderBridge
import VerifiedGarbage.Proof.Bignum.Arm.LayoutFrameReady
import VerifiedGarbage.Proof.Bignum.Arm.MergeAcceptanceCT
import VerifiedGarbage.Proof.Bignum.Arm.MergeAcceptanceLayout
import VerifiedGarbage.Proof.Bignum.Arm.PcDimensions
import VerifiedGarbage.Proof.Bignum.Arm.PdControls
import VerifiedGarbage.Proof.Bignum.Arm.PdControlsCT
import VerifiedGarbage.Proof.Bignum.Arm.PdOddCT
import VerifiedGarbage.Proof.Bignum.Arm.SaveAcceptanceCT
import VerifiedGarbage.Proof.Bignum.Arm.SetSmallFn
import VerifiedGarbage.Proof.Bignum.Arm.SmallConstLayout
import VerifiedGarbage.Proof.Bignum.Arm.SmallConstLayoutCT
import VerifiedGarbage.Proof.Bignum.Arm.SquareOpCT
import VerifiedGarbage.Proof.Bignum.Arm.StackCT


/-! # Precomputation validation performs the same checks for every public key -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm VG.Proof.Mont

theorem pdSmall_ready (s : State) {base : BitVec 32} {len w N R : Nat}
    (h : PdCheckState base len w N R s) : WP isa (smallConst 7 1) s (PdCheckState base len w N R) := by
  refine WP.mono (smallConstLayout_ok s 1 h.ready.workspace h.ready.layout h.ready.width h.ready.ptr
    (by decide : 7 < 8) (by decide) (by decide) h.ready.stackRead h.ready.stackSep h.ready.saved) ?_
  rintro t ⟨_, _, _, outside, frame, rest, ptr⟩
  have keeps := outside_array_keeps outside (len := len) (by have := h.ready.workspace.nowrap; omega_using [this])
  exact h.after_array (h.ready.after_array keeps frame rest ptr) rest keeps (by decide) (by decide)

theorem pdSave_ready (s : State) {base : BitVec 32} {len w N R : Nat}
    (h : PdCheckState base len w N R s) : WP isa (.block saveAcceptance) s (PdCheckState base len w N R) := by
  refine WP.mono (saveAcceptanceLayout_ready s h.ready h.stackFit h.write h.separate) ?_
  rintro t ⟨ready, _, eq, _, rest, _⟩
  exact h.after_flag ready rest eq

theorem pdCompare_ready (s : State) {base : BitVec 32} {len w N R a : Nat}
    (h : PdCheckState base len w N R s) (ha : a < 8) (ne : a ≠ 3) :
    WP isa (arrayCompare a 0) s (PdCheckState base len w N R) := by
  refine WP.mono (arrayCompare_ok s h.ready ha (by decide) ne (by decide)) ?_
  rintro t ⟨ready, _, keeps, _, rest⟩
  exact h.after_array ready rest keeps (by decide) (by decide)

theorem pdMerge_ready (s : State) {base : BitVec 32} {len w N R : Nat}
    (h : PdCheckState base len w N R s) : WP isa (.block mergeAcceptance) s (PdCheckState base len w N R) := by
  refine WP.mono (mergeAcceptanceLayout_ready s h.ready h.stackFit h.write h.separate) ?_
  rintro t ⟨ready, _, eq, _, rest, _⟩
  exact h.after_flag ready rest eq

theorem pdChecks_ct {base : BitVec 32} {len w N R : Nat} :
    RelCT isa (fun s t => PdCheckState base len w N R s ∧ PdCheckState base len w N R t ∧ s.sp = t.sp)
      pdChecks (fun _ _ => True) := by
  let P := PdCheckState base len w N R
  have small : RelCT isa (fun s t => P s ∧ P t ∧ s.sp = t.sp) (smallConst 7 1) (fun _ _ => True) :=
    (smallConstLayout_ct (base := base) (len := len) (w := w) (o := 7) 1 (by decide) (by decide) (by decide)).mono
      (fun _ _ h => ⟨h.1.ready.toSelectArrayReady, h.2.1.ready.toSelectArrayReady, h.2.2⟩) (fun _ _ h => h)
  have compare (a : Nat) (ha : a < 8) :
      RelCT isa (fun s t => P s ∧ P t ∧ s.sp = t.sp) (arrayCompare a 0) (fun _ _ => True) :=
    (arrayCompare_ct (base := base) (len := len) (w := w) ha (by decide : 0 < 8)).mono
      (fun _ _ h => ⟨h.1.ready, h.2.1.ready, h.2.2⟩) (fun _ _ h => h)
  have save : RelCT isa (fun s t => P s ∧ P t ∧ s.sp = t.sp) (.block saveAcceptance) (fun _ _ => True) :=
    saveAcceptance_ct.mono (fun _ _ h => h.2.2) (fun _ _ h => h)
  have merge : RelCT isa (fun s t => P s ∧ P t ∧ s.sp = t.sp) (.block mergeAcceptance) (fun _ _ => True) :=
    mergeAcceptance_ct.mono (fun _ _ h => h.2.2) (fun _ _ h => h)
  have odd : RelCT isa (fun s t => P s ∧ P t ∧ s.sp = t.sp) pdOdd (fun _ _ => True) :=
    pdOdd_ct.mono (fun _ _ h => ⟨h.1.ready, h.2.1.ready, h.2.2⟩) (fun _ _ h => h)
  exact crt_seq_ct small (fun s h => pdSmall_ready s h) (fun s h => pdSmall_ready s h)
    (crt_seq_ct (compare 7 (by decide)) (fun s h => pdCompare_ready s h (by decide) (by decide))
      (fun s h => pdCompare_ready s h (by decide) (by decide))
      (crt_seq_ct save (fun s h => pdSave_ready s h) (fun s h => pdSave_ready s h)
        (crt_seq_ct (compare 4 (by decide)) (fun s h => pdCompare_ready s h (by decide) (by decide))
          (fun s h => pdCompare_ready s h (by decide) (by decide))
          (crt_seq_ct merge (fun s h => pdMerge_ready s h) (fun s h => pdMerge_ready s h) odd))))

end VG.Proof.Bignum.Arm

end

/-! # The complete public RSA arithmetic path is constant-time with respect to the input -/

@[expose] public section

namespace VG.Proof.Bignum.Arm
open VG VG.Arm VG.Impl.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt)

structure PdControlled (base dst np ep xp : BitVec 32) (len k eLen N R : Nat)
    (eb xb : List Byte) (s : State) : Prop where
  state : PdAccepted base dst np ep xp len k eLen N R eb xb s
  phase : ConditionalExp.ExpPhaseInput (pdGood k N R) base ep len (Spec.Rsa.modulusWords k) N (Spec.Rsa.os2ip xb) eb s

theorem pdApply_ct_of_dims (A : CallOp) {base dst np ep xp : BitVec 32} {len k eLen N R : Nat} {eb xb1 xb2 : List Byte}
    (hk : 0 < k) (he : 0 < eb.length) (fit : arrAt (Spec.Rsa.modulusWords k) 3 + 32 ≤ 8 * len) :
    RelCT isa (fun s t => PdArithmetic base dst np ep xp len k eLen N R eb xb1 s ∧
      PdArithmetic base dst np ep xp len k eLen N R eb xb2 t ∧ s.sp = t.sp)
      (PublicFn.applyInputWith A.op) (fun _ _ => True) := by
  have wpImport (s : State) {xb : List Byte} (h : PdArithmetic base dst np ep xp len k eLen N R eb xb s) :
      WP isa PublicFn.importInput s (PdOperand base dst np ep xp len k eLen N R eb xb) :=
    WP.mono (pdInputImport_ok s h) (fun _ h => h.1)
  have imported := (relCT_keep_sp (pdInputImport_ct (base := base) (dst := dst) (np := np) (ep := ep) (xp := xp)
    (len := len) (k := k) (eLen := eLen) (N := N) (R := R) (eb := eb) (xb1 := xb1) (xb2 := xb2))
    (fun _ _ h => h.2.2)).wp (fun s t h => ⟨wpImport s h.1, wpImport t h.2.1⟩)
  have wpAccept (s : State) {xb : List Byte} (h : PdOperand base dst np ep xp len k eLen N R eb xb s) :
      WP isa PublicFn.acceptInput s (PdAccepted base dst np ep xp len k eLen N R eb xb) :=
    WP.mono (pdAccept_ok s h) (fun _ h => h.1)
  have accepted := (relCT_keep_sp (pdAccept_ct.mono
    (P' := fun (s t : State) => s.sp = t.sp ∧ PdOperand base dst np ep xp len k eLen N R eb xb1 s ∧
      PdOperand base dst np ep xp len k eLen N R eb xb2 t)
    (fun _ _ h => ⟨h.2.1, h.2.2, h.1⟩) (fun _ _ h => h)) (fun _ _ h => h.1)).wp
    (fun s t h => ⟨wpAccept s h.2.1, wpAccept t h.2.2⟩)
  have wpControls (s : State) {xb : List Byte} (h : PdAccepted base dst np ep xp len k eLen N R eb xb s) :
      WP isa PublicFn.controls s (PdControlled base dst np ep xp len k eLen N R eb xb) :=
    WP.mono (pdControls_ok s h) (fun _ h => ⟨h.1, h.2.1⟩)
  have controlled := (relCT_keep_sp (pdControls_ct.mono
    (P' := fun (s t : State) => s.sp = t.sp ∧ PdAccepted base dst np ep xp len k eLen N R eb xb1 s ∧
      PdAccepted base dst np ep xp len k eLen N R eb xb2 t)
    (fun _ _ h => ⟨h.2.1, h.2.2, h.1⟩) (fun _ _ h => h)) (fun _ _ h => h.1)).wp
    (fun s t h => ⟨wpControls s h.2.1, wpControls t h.2.2⟩)
  have wpPower (s : State) {xb : List Byte} (h : PdControlled base dst np ep xp len k eLen N R eb xb s) :
      WP isa (expPhaseWith A.op) s (PdResult base dst np ep xp len k eLen N R eb xb) :=
    WP.mono (pdExponentiate_ok A s h.state h.phase) (fun _ h => h.1)
  have poweredCT : RelCT isa (fun (s t : State) => s.sp = t.sp ∧
      PdControlled base dst np ep xp len k eLen N R eb xb1 s ∧ PdControlled base dst np ep xp len k eLen N R eb xb2 t)
      (expPhaseWith A.op) (fun _ _ => True) := by
    intro s t tr1 tr2 u v h e1 e2
    rw [← A.mont_op base s.sp len (Spec.Rsa.modulusWords k)] at e1 e2
    have b := h.2.1.state.buffers
    have sepR : ∀ r ∈ [⟨State.addr base, 8 * len⟩, FrameStack.belowA s.sp 48],
        Region.Disjoint ⟨State.addr ep, eb.length⟩ r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [b.exponent.length]
      rcases hr with rfl | rfl
      · exact b.exponentSeparate
      · exact b.callExponent
    exact (ConditionalExp.expPhase_ct (ok := pdGood k N R) (A.mont base s.sp len _)
      (A.timing base s.sp len _ fit) he sepR) s t tr1 tr2 u v
      ⟨⟨h.2.1.phase, b.call, rfl⟩, ⟨h.2.2.phase, h.2.2.state.buffers.call, h.1.symm⟩, h.1⟩ e1 e2
  have powered := (relCT_keep_sp poweredCT (fun _ _ h => h.1)).wp
    (fun s t h => ⟨wpPower s h.2.1, wpPower t h.2.2⟩)
  have finished := (pdFinish_ct hk).mono
    (P' := fun (s t : State) => s.sp = t.sp ∧ PdResult base dst np ep xp len k eLen N R eb xb1 s ∧
      PdResult base dst np ep xp len k eLen N R eb xb2 t)
    (fun _ _ h => ⟨h.2.1, h.2.2, h.1⟩) (fun _ _ h => h)
  exact imported.seq (accepted.seq (controlled.seq (powered.seq finished)))

theorem pdApply_ct (A : CallOp) {base dst np ep xp : BitVec 32} {len k eLen N R : Nat} {eb xb1 xb2 : List Byte} :
    RelCT isa (fun s t => PdArithmetic base dst np ep xp len k eLen N R eb xb1 s ∧
      PdArithmetic base dst np ep xp len k eLen N R eb xb2 t ∧ s.sp = t.sp)
      (PublicFn.applyInputWith A.op) (fun _ _ => True) := by
  intro s t tr1 tr2 u v h e1 e2
  have dims := pc_dimensions h.1.buffers.minLength h.1.buffers.maxLength h.1.buffers.space
  have fit : arrAt (Spec.Rsa.modulusWords k) 3 + 32 ≤ 8 * len := by
    have bound := array_end_le (w := Spec.Rsa.modulusWords k) (by decide : 3 < 8)
    have := dims.1
    omega_using [dims, bound]
  exact pdApply_ct_of_dims A (by have := h.1.buffers.minLength; omega_using [this])
    (by rw [h.1.buffers.exponent.length]; exact h.1.buffers.exponentPositive) fit s t tr1 tr2 u v h e1 e2

end VG.Proof.Bignum.Arm
