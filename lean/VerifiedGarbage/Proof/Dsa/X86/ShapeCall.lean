module

public import VerifiedGarbage.Proof.Dsa.X86.CallTiming
public import VerifiedGarbage.Proof.Dsa.X86.ShapeModuli
import VerifiedGarbage.Proof.Dsa.X86.PowCallFrame
import VerifiedGarbage.Proof.Dsa.X86.RunBytes
public import VerifiedGarbage.Proof.Framework.X86.Call
import VerifiedGarbage.Proof.Framework.X86.RegUpd
public import VerifiedGarbage.Proof.Framework.X86.Spill
public import VerifiedGarbage.Impl.Dsa.X86.Entry
import VerifiedGarbage.Proof.Dsa.X86.SavedFrame
import VerifiedGarbage.Proof.Framework.X86.CallBody
import VerifiedGarbage.Proof.Dsa.SizeBounds
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Framework.X86.Wp
public import VerifiedGarbage.Proof.Dsa.X86.DispatchTiming
public import VerifiedGarbage.Proof.Dsa.Accepted
public import VerifiedGarbage.Proof.Dsa.X86.Checks
public import VerifiedGarbage.Proof.Dsa.X86.ShapeOperands
public import VerifiedGarbage.Impl.Dsa.X86.SignVerify
public import VerifiedGarbage.Proof.Mont.X86.DynamicTiming
import VerifiedGarbage.Proof.Dsa.X86.OutputFrame
import VerifiedGarbage.Proof.Dsa.X86.WriteScalar
import VerifiedGarbage.Proof.Dsa.X86.Persistent
import VerifiedGarbage.Proof.Dsa.X86.LocalOperand
import VerifiedGarbage.Proof.Mont.X86.ContextLayout
import VerifiedGarbage.Proof.Dsa.X86.Layout
import VerifiedGarbage.Proof.Dsa.X86.TimingBlocks
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Dsa.X86.CoreFrame
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Dsa.X86.PointerTiming
import VerifiedGarbage.Proof.Dsa.X86.BytesTiming
import VerifiedGarbage.Proof.Framework.RelCTAssoc

/-! ### `Dsa.X86.SignatureTiming`, which the modules that import this one used -/

section

/-! ### `Dsa.X86.OutputTiming`, which this module and modules that import it used -/

section

/-! # Masked signature stores reveal only public addresses -/

@[expose] public section
namespace VG.Proof.Dsa.X86
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic VG.Impl.Dsa.Layout VG.Impl.Dsa.X86

theorem outputPointer_relCT (qLen : Nat) (second : Bool) (base : Addr) (size : Nat)
    (hz : Layout.saved ≤ size) :
    RelCT isa (fun s t => Scr s base size ∧ Scr t base size ∧
      pointerValue base s (.input .out) = pointerValue base t (.input .out))
      (.block (SignVerify.outputPointer qLen second)) (VG.X86.Taint.Agree (workspaceTaint true)) := by
  unfold SignVerify.outputPointer
  apply RelCT.block_append
  refine RelCT.seq (pointer_relCT (.input .out) base size hz) ?_
  cases second
  · exact RelCT.block_nil (fun _ _ h => h)
  · apply checkedBlockInvariant (τ' := { workspaceTaint true with flags := true }) ?_ rfl
    rw [← VG.X86.Taint.checkBlock_erase _ _ (show VG.X86.Taint.noBases (workspaceTaint true) = true from rfl)]
    change taint.checkBlock (workspaceTaint true) [.alu .add .esi (.imm 0)] = _
    rfl

theorem writeScalar_relCT (qLen input : Nat) (second : Bool) (base : Addr) (size : Nat)
    (hz : Layout.saved ≤ size) (h4 : 4 ≤ qLen) (hmax : qLen ≤ 32) (hw4 : qLen % 4 = 0) :
    RelCT isa (fun s t => Scr s base size ∧ Scr t base size ∧
      OperandReady s base ((qLen + 7) / 8) (.local input) qLen ∧
      OperandReady t base ((qLen + 7) / 8) (.local input) qLen ∧
      pointerValue base s (.input .out) = pointerValue base t (.input .out))
      (SignVerify.writeScalar qLen input second) (VG.X86.Taint.Agree (workspaceTaint true)) := by
  let n := (qLen + 7) / 8
  have N : n ≤ 48 := by dsimp [n]; omega_using [hmax]
  have B := slot_bound (n := n) (i := 5) (by decide)
  have C := VG.Proof.Dsa.X86.Layout.context_bound N
  have H : 8256 ≤ size := hz
  have fit : slot n 5 + 8 * n ≤ size := by simp only [stride] at B; omega_using [B, C, H]
  unfold SignVerify.writeScalar
  dsimp only
  refine RelCT.seq (M := isa) (R := fun s t => Scr s base size ∧ Scr t base size ∧
      pointerValue base s (.input .out) = pointerValue base t (.input .out)) ?_ ?_
  · intro s t tr ur sf tf ⟨S, T, A, B, P⟩ E F
    have ptr : pointerValue base s (.local input) = pointerValue base t (.local input) := by
      have G := BitVec.eq_of_toNat_eq (S.edi_toNat.trans T.edi_toNat.symm)
      simp only [pointerValue, G]
    have trace := (coreLoad_relCT n qLen (slot n 5) (.local input) base size hz _ _ _ _ _ _ ⟨S, T, ptr⟩ E F).1
    obtain ⟨_, K1, O1⟩ := wp_result (coreLoad_ok S hz fit h4 (by dsimp [n]; omega_using []) hw4 A.toReadableComponent (A.slot (by decide))) E
    obtain ⟨_, K2, O2⟩ := wp_result (coreLoad_ok T hz fit h4 (by dsimp [n]; omega_using []) hw4 B.toReadableComponent (B.slot (by decide))) F
    exact ⟨trace, S.of_keeps K1 (by decide), T.of_keeps K2 (by decide),
      (pointerValue_keep K1 (by decide) (slotOutside_whole O1 (by decide)) (by omega_using [C]) (.input .out)).trans
        (P.trans (pointerValue_keep K2 (by decide) (slotOutside_whole O2 (by decide)) (by omega_using [C]) (.input .out)).symm)⟩
  · refine RelCT.seq (R := VG.X86.Taint.Agree (workspaceTaint true)) ?_ (storeComponent_relCT qLen (slot n 5))
    apply RelCT.block_append
    exact RelCT.seq (outputPointer_relCT qLen second base size hz)
      (checkedBlockInvariant (τ' := workspaceTaint true) rfl rfl)

theorem result_relCT :
    RelCT isa (VG.X86.Taint.Agree (workspaceTaint false)) (.block SignVerify.result)
      (VG.X86.Taint.Agree (workspaceTaint false)) :=
  checkedBlockInvariant (τ' := workspaceTaint false) rfl rfl

end VG.Proof.Dsa.X86

end

end

/-! # Constant-time release of a complete masked signature -/

@[expose] public section
namespace VG.Proof.Dsa.X86
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Impl.Mont.X86.Dynamic VG.Impl.Dsa.Layout VG.Impl.Dsa.X86

structure SignatureReady (L : CallLayout) (out : BitVec 32) (s : State) : Prop where
  moduli : Moduli L.base L.size L.pLen L.qLen L.p L.q s
  mask : ∃ accepted : Bool, flagW L.base (Layout.field .mask) s = if accepted then BitVec.allOnes 32 else 0
  pointer : pointerValue L.base s (.input .out) = out
  fits : out.toNat + 2 * L.qLen ≤ 2 ^ 32
  write : ∀ e k, e + k ≤ 2 * L.qLen → InRegions s.wr (out.setWidth 64 + BitVec.ofNat 64 e) k
  apart : Region.Disjoint ⟨L.base, L.size⟩ ⟨out.setWidth 64, 2 * L.qLen⟩

theorem signatureFirst_frame {L : CallLayout} {out : BitVec 32} {s0 : State} (R : SignatureReady L out s0) :
    WP isa (SignVerify.writeScalar L.qLen r false) s0 fun s1 =>
      Scr s1 L.base L.size ∧ pointerValue L.base s1 (.input .out) = out ∧
      OperandReady s1 L.base ((L.qLen + 7) / 8) (.local s) L.qLen := by
  have W := L.lengths
  let n := (L.qLen + 7) / 8
  have N : n ≤ 48 := by dsimp [n]; omega_using [W]
  have C := VG.Proof.Dsa.X86.Layout.context_bound N
  have B := slot_bound (n := n) (i := 5) (by decide)
  simp only [stride] at B
  have hctx := R.moduli.context N
  have slotSub : Region.Sub ⟨off L.base (slot n 5), 8 * n⟩ ⟨L.base, L.size⟩ := Offset.sub_base L.base (by omega_using [B, hctx])
  have firstSub : Region.Sub ⟨out.setWidth 64, L.qLen⟩ ⟨out.setWidth 64, 2 * L.qLen⟩ := by
    simpa only [BitVec.add_zero] using Offset.sub_base (out.setWidth 64) (d := 0) (by omega_using [] : 0 + L.qLen ≤ 2 * L.qLen)
  have A1 := R.apart.sub_right firstSub
  obtain ⟨accepted, mask⟩ := R.mask
  refine WP.mono (writeScalar_ok R.moduli.scr L.saved rfl (by omega_using [W]) (by omega_using [W]) L.aligned.2 hctx
    (R.moduli.scalarReady (by decide) N) false accepted mask (by simpa using R.pointer.symm)
    (by have := R.fits; omega_using [this]) (by intro e k h; exact R.write e k (by omega_using [h])) (A1.sub_left slotSub)) fun s1 ⟨_, K, F⟩ => ?_
  have Frame : OutputFrame L.base (out.setWidth 64) (contextBytes n) L.qLen s0.mem s1.mem := F
  have Scr1 := R.moduli.scr.of_keeps K (by decide)
  refine ⟨Scr1, ?_, localReady Scr1 (by omega_using [W]) (Nat.le_trans (R.moduli.scalarFit (by decide)) L.extent) ?_⟩
  · change s1.mem.readW (off L.base (Layout.field .out)) 32 = out
    rw [Frame.scratch_word A1 (by change contextBytes n ≤ 8224; omega_using [C])
      (by have H : 8256 ≤ L.size := L.saved; change 8228 ≤ L.size; omega_using [H])
      (by have := R.moduli.scr.nowrap; omega_using [this])]
    exact R.pointer
  · change contextBytes n ≤ 14752
    omega_using [C]

theorem writeSignature_relCT (L : CallLayout) (out : BitVec 32) :
    RelCT isa (fun s t => SignatureReady L out s ∧ SignatureReady L out t)
      (.seq (SignVerify.writeScalar L.qLen r false) (SignVerify.writeScalar L.qLen s true))
      (VG.X86.Taint.Agree (workspaceTaint true)) := by
  have W := L.lengths
  refine RelCT.seq (M := isa) (R := fun s t => Scr s L.base L.size ∧ Scr t L.base L.size ∧
    OperandReady s L.base ((L.qLen + 7) / 8) (.local VG.Impl.Dsa.Layout.s) L.qLen ∧
    OperandReady t L.base ((L.qLen + 7) / 8) (.local VG.Impl.Dsa.Layout.s) L.qLen ∧
    pointerValue L.base s (.input .out) = pointerValue L.base t (.input .out)) ?_
    (writeScalar_relCT L.qLen s true L.base L.size L.saved (by omega_using [W]) (by omega_using [W]) L.aligned.2)
  intro s t tr ur sf tf ⟨S, T⟩ E F
  have A := S.moduli.scalarReady (d := r) (by decide) (by omega_using [W] : (L.qLen + 7) / 8 ≤ 48)
  have B := T.moduli.scalarReady (d := r) (by decide) (by omega_using [W] : (L.qLen + 7) / 8 ≤ 48)
  have trace := (writeScalar_relCT L.qLen r false L.base L.size L.saved (by omega_using [W]) (by omega_using [W]) L.aligned.2
    _ _ _ _ _ _ ⟨S.moduli.scr, T.moduli.scr, A, B, S.pointer.trans T.pointer.symm⟩ E F).1
  obtain ⟨Scr1, P1, R1⟩ := wp_result (signatureFirst_frame S) E
  obtain ⟨Scr2, P2, R2⟩ := wp_result (signatureFirst_frame T) F
  exact ⟨trace, Scr1, Scr2, R1, R2, P1.trans P2.symm⟩

end VG.Proof.Dsa.X86

end

end

/-! # Caller operands before and after public shape validation -/

@[expose] public section
namespace VG.Proof.Dsa.X86
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Impl.Dsa.Layout VG.Impl.Dsa.X86 VG.Proof.Ecdsa.X86

structure ShapeCallReady (L : CallLayout) (digestLen : Nat) (s : State) : Prop where
  sp : s.gpr .esp = L.sp
  scr : Scr s L.base L.size
  buffers : ∀ input ∈ L.inputs, CallerBuffer s L.base L.size input.1 input.2
  pointers : ∀ input ∈ L.inputs, pointerValue L.base s input.1 = L.pointers input.1
  pValue : operandValue s L.base (.input .p) L.pLen = L.p
  qValue : operandValue s L.base (.input .q) L.qLen = L.q
  digest : (pointerValue L.base s (.input .digestLen)).toNat = digestLen

structure ShapedCall (L : CallLayout) (digestLen : Nat) (s : State) : Prop where
  ready : CallReady L s
  mask : flagW L.base (Layout.field .mask) s = BitVec.allOnes 32
  prefixLength : (pointerValue L.base s (.input .digestPrefixLen)).toNat = min digestLen (Spec.Dsa.bitLength L.q / 8)

theorem shapeCall_ok {L : CallLayout} {digestLen : Nat} {s : State}
    (R : ShapeCallReady L digestLen s)
    (P : (.input .p, L.pLen) ∈ L.inputs) (Q : (.input .q, L.qLen) ∈ L.inputs)
    (stable : ∀ input ∈ L.inputs, ShapePointer input.1)
    (hd : L.digestPrefix = min digestLen (Spec.Dsa.bitLength L.q / 8)) :
    WP isa (Shape.check L.pLen L.qLen) s fun t =>
      t.zf = some (!decide (shapeValid L.p L.q)) ∧
      (shapeValid L.p L.q → ShapedCall L digestLen t) ∧
      Keeps shapeClob s t ∧ Outs L.base shapeRanges s.mem t.mem := by
  refine WP.mono (shapeModuli_ok R.scr L.extent L.widths (R.buffers _ P) (R.buffers _ Q)
    R.pValue R.qValue) fun t ⟨F, Z, M, K, O⟩ => ?_
  refine ⟨Z, ?_, K, O⟩
  intro valid
  obtain ⟨Mt, D⟩ := M valid
  have Pre : (pointerValue L.base t (.input .digestPrefixLen)).toNat = min digestLen (Spec.Dsa.bitLength L.q / 8) := by
    simpa only [R.digest] using D
  refine ⟨⟨(K.1 .esp (by decide)).trans R.sp, Mt, ?_, ?_, ?_⟩, ?_, Pre⟩
  · intro input hi
    exact (R.buffers input hi).keep_shape O K (by decide) (stable input hi)
  · intro input hi
    exact (shapeFrame_pointer O K (by decide) (stable input hi)).trans (R.pointers input hi)
  · apply BitVec.eq_of_toNat_eq
    have := (pointerValue L.base t (.input .digestPrefixLen)).isLt
    rw [Pre, BitVec.toNat_ofNat, hd, Nat.mod_eq_of_lt (by omega_using [Pre])]
  · simpa only [mask32, valid, ite_true] using F

end VG.Proof.Dsa.X86

/-! # The shape check as two calls

`Shape.checkCalls` calls `vg_dsa_shape_p_{pLen}` (`inspectP`) and
`vg_dsa_shape_q_{qLen}` (`checkQ`). A call stores its return address in the 108
bytes below `esp`, apart from the working space and the caller's buffers
(`Pow.Room`, `CallerBuffer.stack`), so each call keeps what `shape_ok` reads
and leaves the memory as its body does but for those bytes (`StackOuts`). -/

@[expose] public section
namespace VG.Proof.Dsa.X86
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Impl.Mont.X86.Dynamic VG.Impl.Dsa.Layout VG.Impl.Dsa.X86 VG.Proof.Ecdsa.X86

/-- The return address's bytes lie in the 108 bytes below `sp`, past the working space. -/
theorem ret_bytes {sp : BitVec 32} {base : Addr} {size : Nat} (room : Pow.Room sp base size)
    (nw : base.toNat + size ≤ 2 ^ 32) {x : Addr} (hx : (below sp 4).Contains x 1) :
    (callStack sp).Contains x 1 ∧ size ≤ ofs base x := by
  have h : (below sp 108).Contains x 1 := VG.X86.below_sub (by decide) room.1 x hx
  exact ⟨h, Pow.zone_ofs' room nw (by decide) h⟩

/-- A call's entry changes only the return address's bytes. -/
theorem shapeEntry_frame (s : State) (h4 : 4 ≤ (s.gpr .esp).toNat) :
    Frame [below (s.gpr .esp) 4] s.mem s.callEntry.mem := by
  rw [State.callEntry_mem]
  exact (Frame.refl _ _).writeW List.mem_cons_self _ (below_top (k := 4) (b := 4) (n := 32 / 8)
    (by decide) h4 (by decide))

/-- What a call's entry keeps: the working space, and what is apart from the stack below `esp`. -/
theorem shapeEntry_keeps {s : State} {base : Addr} {size : Nat} (room : Pow.Room (s.gpr .esp) base size)
    (nw : base.toNat + size ≤ 2 ^ 32) {x : Addr}
    (hx : ofs base x < size ∨ ¬ (callStack (s.gpr .esp)).Contains x 1) : s.callEntry.mem x = s.mem x :=
  shapeEntry_frame s (by have := room.1; omega) x fun r hr hc => by
    obtain rfl := List.mem_singleton.mp hr
    obtain ⟨c, o⟩ := ret_bytes room nw hc
    rcases hx with h | h
    · omega
    · exact h c

theorem shapeEntry_stackOuts {s : State} {base : Addr} {size : Nat} (room : Pow.Room (s.gpr .esp) base size)
    (nw : base.toNat + size ≤ 2 ^ 32) (hu : usedBytes ≤ size) (rs : List (Nat × Nat)) :
    StackOuts base (s.gpr .esp) rs s.mem s.callEntry.mem := fun _ _ hx =>
  shapeEntry_keeps room nw (hx.imp (fun h => by change 15712 ≤ size at hu; change _ < 15712 at h; omega) id)

/-- A word of the working space, at a call's entry. -/
theorem shapeEntry_word {s : State} {base : Addr} {size : Nat} (room : Pow.Room (s.gpr .esp) base size)
    (nw : base.toNat + size ≤ 2 ^ 32) {d : Nat} (hd : d + 4 ≤ size) :
    s.callEntry.mem.readW (off base d) 32 = s.mem.readW (off base d) 32 :=
  Mem.readW_congr fun i hi => shapeEntry_keeps room nw (.inl (by
    rw [ofs_off base (by omega)]; change i < 4 at hi; omega))

theorem shapeEntry_pointer {s : State} {base : Addr} {size : Nat} (room : Pow.Room (s.gpr .esp) base size)
    (nw : base.toNat + size ≤ 2 ^ 32) (hz : 8256 ≤ size) (p : Pointer) :
    pointerValue base s.callEntry p = pointerValue base s p := by
  have field (f : Field) : s.callEntry.mem.readW (off base (Layout.field f)) 32 =
      s.mem.readW (off base (Layout.field f)) 32 := by
    have ub : Layout.field f + 4 ≤ 8256 := (VG.Proof.Dsa.X86.Layout.field_bounds f).2
    exact shapeEntry_word room nw (by omega)
  cases p with
  | input f => exact field f
  | «local» offset => simp only [pointerValue, State.callEntry_gpr s (show Reg.edi ≠ .esp by decide)]
  | signatureS => simp only [pointerValue, field]

theorem shapeEntry_scr {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (room : Pow.Room (s.gpr .esp) base size) : Scr s.callEntry base size := by
  obtain ⟨h108, hz⟩ := id room
  have e : (s.gpr .esp - 4).toNat = (s.gpr .esp).toNat - 4 := VG.X86.sub_toNat (by omega)
  refine ⟨by rw [State.callEntry_gpr s (show Reg.edi ≠ .esp by decide)]; exact hs.edi,
    by rw [State.callEntry_wr]; exact hs.wr, hs.nowrap, ?_⟩
  change 20 ≤ (s.callEntry.gpr .esp).toNat ∧ ((s.callEntry.gpr .esp).toNat ≤ base.toNat ∨
    base.toNat + size + 20 ≤ (s.callEntry.gpr .esp).toNat)
  rw [State.callEntry_esp, e]
  omega

theorem CallerBuffer.shapeEntry_ready {s : State} {base : Addr} {size n len : Nat} {p : Pointer}
    (B : CallerBuffer s base size p len) (nw : base.toNat + size ≤ 2 ^ 32) (hz : 8256 ≤ size)
    (hn : contextBytes n ≤ size) : OperandReady s.callEntry base n p len := by
  have R := B.ready hn
  have P := shapeEntry_pointer B.room nw hz p
  exact ⟨⟨by rw [P]; exact R.fits, by rw [P, State.callEntry_rd, State.callEntry_wr]; exact R.reads⟩,
    by rw [P]; exact R.apart⟩

theorem CallerBuffer.shapeEntry_bytes {s : State} {base : Addr} {size len : Nat} {p : Pointer}
    (B : CallerBuffer s base size p len) (nw : base.toNat + size ≤ 2 ^ 32) (hz : 8256 ≤ size) :
    Spec.Rsa.bytesAt s.callEntry.mem ((pointerValue base s.callEntry p).setWidth 64) len =
      Spec.Rsa.bytesAt s.mem ((pointerValue base s p).setWidth 64) len := by
  rw [shapeEntry_pointer B.room nw hz p]
  have hl := B.fits
  unfold Spec.Rsa.bytesAt
  apply List.map_congr_left
  intro i hi
  have hilt := List.mem_range.mp hi
  exact shapeEntry_keeps B.room nw (.inr (B.stack _
    (Offset.contains_base _ (by omega_using [hilt]) (by omega_using [hl, hilt]))))

/-- A call of code that keeps `esp` (not among `regs`) and writes only the
ranges `rs` of the working space: the state on return is the callee's with
`esp` restored. -/
theorem wp_callWs {name : String} {body : Prog isa} {s : State} {base : Addr} {size : Nat}
    {rs : List (Nat × Nat)} {regs : List Reg} {Q : State → Prop}
    (room : Pow.Room (s.gpr .esp) base size) (nw : base.toNat + size ≤ 2 ^ 32) (hu : usedBytes ≤ size)
    (hrs : ∀ r ∈ rs, r.1 + r.2 ≤ size) (hesp : Reg.esp ∉ regs)
    (h : WP isa body s.callEntry fun u => Keeps regs s.callEntry u ∧ Outs base rs s.callEntry.mem u.mem ∧
      (Keeps regs s (u.setReg .esp (s.gpr .esp)) →
        StackOuts base (s.gpr .esp) rs s.mem (u.setReg .esp (s.gpr .esp)).mem →
        Q (u.setReg .esp (s.gpr .esp)))) :
    WP isa (.call name body) s Q := by
  refine WP.callBody (WP.mono h fun u ⟨K, O, k⟩ => ⟨?_, ?_, k ?_ ?_⟩)
  · rw [K.1 _ hesp, State.callEntry_esp]
  · have hr : u.mem.readW ((s.gpr .esp - 4).setWidth 64) 32 =
        s.callEntry.mem.readW ((s.gpr .esp - 4).setWidth 64) 32 :=
      Mem.readW_congr fun i hi => O _ fun r hr => .inr (by
        have c : (below (s.gpr .esp) 4).Contains ((s.gpr .esp - 4).setWidth 64 + BitVec.ofNat 64 i) 1 :=
          Offset.contains_base _ (by change i < 4 at hi; omega) (by change i < 4 at hi; omega)
        have h₁ := (ret_bytes room nw c).2
        have h₂ := hrs r hr
        omega)
    rw [hr, State.callEntry_mem]
    exact Mem.readW_writeW_self32 _ _ _
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · by_cases hre : r = .esp
      · subst hre; rw [VG.X86.RegUpd.gpr_setReg_self]
      · rw [VG.X86.RegUpd.gpr_setReg_of_ne _ _ hre, K.1 _ hr, State.callEntry_gpr s hre]
    · rw [VG.X86.RegUpd.rd_setReg, K.2.1, State.callEntry_rd]
    · rw [VG.X86.RegUpd.wr_setReg, K.2.2, State.callEntry_wr]
  · rw [VG.X86.RegUpd.mem_setReg]
    exact (shapeEntry_stackOuts room nw hu rs).trans (StackOuts.of_outs O)

/-! ## The shape check's memory, as `StackOuts` -/

theorem shapeFrameS_field {s t : State} {base : Addr} {sp : BitVec 32} {f : Field}
    (O : StackOuts base sp shapeRanges s.mem t.mem) (hf : f ≠ .mask ∧ f ≠ .digestPrefixLen) :
    pointerValue base t (.input f) = pointerValue base s (.input f) := by
  have B := VG.Proof.Dsa.X86.Layout.field_bounds f
  have high : Layout.field f + 4 ≤ 8240 := by cases f <;> simp_all [Layout.field]
  have H : val32 t.mem base (Layout.field f) 1 = val32 s.mem base (Layout.field f) 1 := by
    apply O.val32
    · intro pair hp
      simp only [shapeRanges, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · change Layout.field f + 4 ≤ 0 ∨ 7048 ≤ Layout.field f; omega_using [B]
      · change Layout.field f + 4 ≤ 8240 ∨ 8248 ≤ Layout.field f; omega_using [high]
    · change _ ≤ 15712; omega_using [high]
  apply BitVec.eq_of_toNat_eq
  simpa only [val32, w32, pointerValue, Nat.mul_zero, Nat.add_zero] using H

theorem shapeFrameS_pointer {s t : State} {base : Addr} {sp : BitVec 32} {p : Pointer} {regs : List Reg}
    (O : StackOuts base sp shapeRanges s.mem t.mem) (K : Keeps regs s t) (hd : .edi ∉ regs) (hp : ShapePointer p) :
    pointerValue base t p = pointerValue base s p := by
  cases p with
  | input f => exact shapeFrameS_field O hp
  | «local» offset => simp only [pointerValue, K.1 _ hd]
  | signatureS =>
    have S := shapeFrameS_field (f := .signature) O (by decide)
    have Q := shapeFrameS_field (f := .qLen) O (by decide)
    change pointerValue base t (.input .signature) + pointerValue base t (.input .qLen) = _
    rw [S, Q]; rfl

theorem CallerBuffer.keep_shapeS {s t : State} {base : Addr} {size len : Nat} {p : Pointer} {regs : List Reg}
    (B : CallerBuffer s base size p len) (O : StackOuts base (s.gpr .esp) shapeRanges s.mem t.mem)
    (K : Keeps regs s t) (hd : .edi ∉ regs) (hp : ShapePointer p) (hsp : .esp ∉ regs := by decide) :
    CallerBuffer t base size p len := by
  have P := shapeFrameS_pointer O K hd hp
  exact ⟨by rw [K.1 _ hsp]; exact B.room, by rw [P]; exact B.fits,
    by rw [P, K.2.1, K.2.2]; exact B.read, by rw [P]; exact B.apart,
    by rw [P, K.1 _ hsp]; exact B.stack⟩

theorem CallerBuffer.bytes_keep_shapeS {s t : State} {base : Addr} {size len : Nat} {p : Pointer} {regs : List Reg}
    (B : CallerBuffer s base size p len) (O : StackOuts base (s.gpr .esp) shapeRanges s.mem t.mem)
    (K : Keeps regs s t) (hd : .edi ∉ regs) (hp : ShapePointer p) (hz : 8248 ≤ size) :
    Spec.Rsa.bytesAt t.mem ((pointerValue base t p).setWidth 64) len =
      Spec.Rsa.bytesAt s.mem ((pointerValue base s p).setWidth 64) len := by
  rw [shapeFrameS_pointer O K hd hp]
  apply stackOuts_bytes O (by have := B.fits; omega_using [this]) (fun x hx => .inr (B.stack x hx))
  · intro pair hr
    simp only [shapeRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  · intro pair hr
    apply B.apart.sub_right
    apply Offset.sub_base
    simp only [shapeRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · change 7048 ≤ size; omega_using [hz]
    · change 8248 ≤ size; omega_using [hz]

theorem CallerBuffer.value_keep_shapeS {s t : State} {base : Addr} {size len : Nat} {p : Pointer} {regs : List Reg}
    (B : CallerBuffer s base size p len) (O : StackOuts base (s.gpr .esp) shapeRanges s.mem t.mem)
    (K : Keeps regs s t) (hd : .edi ∉ regs) (hp : ShapePointer p) (hz : 8248 ≤ size) :
    operandValue t base p len = operandValue s base p len := by
  unfold operandValue
  rw [B.bytes_keep_shapeS O K hd hp hz]

theorem shapeFrameS_saved {base : Addr} {sp : BitVec 32} {m m' : Mem} {regs : Reg → BitVec 32}
    (O : StackOuts base sp shapeRanges m m') (S : VG.X86.Spill.Saved m (off base) regs Entry.savedRegisters) :
    VG.X86.Spill.Saved m' (off base) regs Entry.savedRegisters := by
  intro pair hp
  have B := saved_bounds hp
  have H := O.val32 (d := pair.2) (k := 1) (fun r hr => by
    simp only [shapeRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · change _ ≤ 0 ∨ 7048 ≤ pair.2; omega_using [B]
    · change _ ≤ 8240 ∨ 8248 ≤ pair.2; omega_using [B]) (by change _ ≤ 15712; omega_using [B])
  have V : m'.readW (off base pair.2) 32 = m.readW (off base pair.2) 32 := by
    apply BitVec.eq_of_toNat_eq
    simpa only [val32, w32, Nat.mul_zero, Nat.add_zero] using H
  exact V.trans (S pair hp)

/-- Memory past the working space's used bytes, apart from the stack below `esp`. -/
theorem shapeFrameS_outside {base : Addr} {sp : BitVec 32} {m m' : Mem}
    (O : StackOuts base sp shapeRanges m m') {a : Addr} (ha : usedBytes ≤ ofs base a)
    (hs : ¬ (callStack sp).Contains a 1) : m' a = m a := by
  refine O a (fun r hr => ?_) (.inr hs)
  change 15712 ≤ ofs base a at ha
  simp only [shapeRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · change _ < 0 ∨ 0 + 7048 ≤ ofs base a; omega
  · change _ < 8240 ∨ 8240 + 8 ≤ ofs base a; omega

/-! ## The two calls -/

/-- `shape_ok`'s q part, after `inspectP`: `checkQ`. -/
theorem checkQ_ok {s : State} {base : Addr} {size len p q : Nat}
    (hs : Scr s base size) (hz : VG.Impl.Dsa.X86.Layout.saved ≤ size) (h4 : 4 ≤ len) (hmax : len ≤ 384)
    (hw4 : len % 4 = 0) (R : OperandReady s base 48 (.input .q) len)
    (hq : Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem ((pointerValue base s (.input .q)).setWidth 64) len) = q)
    (P1 : shapeWord s base 32 = mask32 (Spec.Dsa.bitLength p = 1024))
    (P2 : shapeWord s base 36 = mask32 (Spec.Dsa.bitLength p = 2048))
    (P3 : shapeWord s base 40 = mask32 (Spec.Dsa.bitLength p = 3072))
    (Po : (shapeWord s base 56).toNat % 2 = p % 2) :
    WP isa (Shape.checkQ len) s fun t =>
      shapeWord t base (Layout.field .mask) = mask32 (shapeValid p q) ∧
      t.zf = some (!decide (shapeValid p q)) ∧
      (shapeValid p q → (shapeWord t base (Layout.field .digestPrefixLen)).toNat =
        min (shapeWord s base (Layout.field .digestLen)).toNat (Spec.Dsa.bitLength q / 8)) ∧
      Keeps shapeClob s t ∧
      Outs base [(0, contextBytes 48), (Layout.field .digestPrefixLen, 8)] s.mem t.mem := by
  have hsaved : 8256 ≤ size := hz
  unfold Shape.checkQ Core.sequence
  dsimp only [List.foldr]
  refine WP.seq (WP.mono (inspectQ_ok hs hz h4 hmax hw4 R hq P1 P2 P3 Po)
    fun v ⟨Vv, Q1, Q2, Q3, Kv, Ov⟩ => ?_)
  have Dv : shapeWord v base (Layout.field .digestLen) = shapeWord s base (Layout.field .digestLen) := by
    apply BitVec.eq_of_toNat_eq
    have H : val32 v.mem base (Layout.field .digestLen) 1 = val32 s.mem base (Layout.field .digestLen) 1 := by
      apply Ov.val32
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> decide
      · decide
    simpa only [val32, Nat.mul_zero, Nat.add_zero] using H
  refine WP.seq (WP.mono (digestPrefix_raw (hs.of_keeps Kv (by decide)) hsaved)
    fun w ⟨Dw, Kw, Ow⟩ => ?_)
  rw [Dv, Q1, Q2, Q3] at Dw
  have Vw : shapeWord w base (Layout.field .mask) = mask32 (shapeValid p q) := by
    rw [outside_shapeWord Ow (by decide) (.inr (by decide))]
    exact Vv
  have DP : shapeValid p q → (shapeWord w base (Layout.field .digestPrefixLen)).toNat =
      min (shapeWord s base (Layout.field .digestLen)).toNat (Spec.Dsa.bitLength q / 8) := by
    intro hv
    have widths : Spec.Dsa.bitLength q = 160 ∨ Spec.Dsa.bitLength q = 224 ∨ Spec.Dsa.bitLength q = 256 := by
      have H := hv.1
      unfold Spec.Dsa.supportedSizes at H
      omega_using [H]
    rw [Dw, digestWidth_value widths]
  have Ksw := Kv.widen Kw
  refine WP.seq (wp_movS (readSrc_sc (hs.of_keeps Ksw (by decide))
    (d := Layout.field .mask) (by change 8248 ≤ size; omega_using [hsaved])) fun x ux _ => ?_)
  refine wp_cmpS rfl fun y uy Zy => WP.block_nil ?_
  refine WP.block_nil ⟨?_, ?_, ?_, (Ksw.widen ux.keeps).widen (uy.keeps []), ?_⟩
  · simpa only [shapeWord, uy.mem, ux.mem] using Vw
  · rw [Zy, ux.gpr]
    change some (shapeWord w base (Layout.field .mask) - 0 == 0) = _
    rw [Vw]
    by_cases hv : shapeValid p q <;> simp only [mask32, hv, ite_true, ite_false, decide_true, decide_false] <;> rfl
  · intro hv
    simpa only [shapeWord, uy.mem, ux.mem] using DP hv
  · have Ov' : Outs base [(0, contextBytes 48), (Layout.field .digestPrefixLen, 8)] s.mem v.mem := by
      intro a ha
      apply Ov a
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ha _ (by simp)
      · have H := ha (Layout.field .digestPrefixLen, 8) (by simp)
        change ofs base a < 8240 ∨ 8248 ≤ ofs base a at H
        change ofs base a < 8244 ∨ 8248 ≤ ofs base a
        omega_using [H]
    rw [uy.mem, ux.mem]
    exact Ov'.trans (Outs.of_outside (Ow.mono (n' := 8) (Nat.le_refl _) (by omega_using [])) (by simp))

/-- The call of `inspectP`. -/
theorem shapeCallP_ok {s : State} {base : Addr} {size len p : Nat} (name : String)
    (hs : Scr s base size) (hu : usedBytes ≤ size) (h4 : 4 ≤ len) (hmax : len ≤ 384) (hw4 : len % 4 = 0)
    (B : CallerBuffer s base size (.input .p) len) (hp : operandValue s base (.input .p) len = p) :
    WP isa (.call name (Shape.inspectP len)) s fun t =>
      shapeWord t base 32 = mask32 (Spec.Dsa.bitLength p = 1024) ∧
      shapeWord t base 36 = mask32 (Spec.Dsa.bitLength p = 2048) ∧
      shapeWord t base 40 = mask32 (Spec.Dsa.bitLength p = 3072) ∧
      (shapeWord t base 56).toNat % 2 = p % 2 ∧
      Keeps shapeClob s t ∧ StackOuts base (s.gpr .esp) [(0, contextBytes 48)] s.mem t.mem := by
  have nw := hs.nowrap
  have sz : 15712 ≤ size := hu
  refine wp_callWs B.room nw hu (rs := [(0, contextBytes 48)]) (regs := shapeClob)
    (fun r hr => by obtain rfl := List.mem_singleton.mp hr; change 7048 ≤ size; omega) (by decide) ?_
  refine WP.mono (inspectP_ok (shapeEntry_scr hs B.room) (by change 8256 ≤ size; omega) h4 hmax hw4
    (B.shapeEntry_ready nw (by omega) (by change 7048 ≤ size; omega))
    (by rw [B.shapeEntry_bytes nw (by omega)]; exact hp))
    fun u ⟨P1, P2, P3, Po, K, O⟩ => ⟨K, Outs.of_outside O List.mem_cons_self, fun K' S' =>
      ⟨P1, P2, P3, Po, K', S'⟩⟩

/-- The call of `checkQ`. -/
theorem shapeCallQ_ok {s : State} {base : Addr} {size len p q : Nat} (name : String)
    (hs : Scr s base size) (hu : usedBytes ≤ size) (h4 : 4 ≤ len) (hmax : len ≤ 384) (hw4 : len % 4 = 0)
    (B : CallerBuffer s base size (.input .q) len) (hq : operandValue s base (.input .q) len = q)
    (P1 : shapeWord s base 32 = mask32 (Spec.Dsa.bitLength p = 1024))
    (P2 : shapeWord s base 36 = mask32 (Spec.Dsa.bitLength p = 2048))
    (P3 : shapeWord s base 40 = mask32 (Spec.Dsa.bitLength p = 3072))
    (Po : (shapeWord s base 56).toNat % 2 = p % 2) :
    WP isa (.call name (Shape.checkQ len)) s fun t =>
      shapeWord t base (Layout.field .mask) = mask32 (shapeValid p q) ∧
      t.zf = some (!decide (shapeValid p q)) ∧
      (shapeValid p q → (shapeWord t base (Layout.field .digestPrefixLen)).toNat =
        min (shapeWord s base (Layout.field .digestLen)).toNat (Spec.Dsa.bitLength q / 8)) ∧
      Keeps shapeClob s t ∧
      StackOuts base (s.gpr .esp) [(0, contextBytes 48), (Layout.field .digestPrefixLen, 8)] s.mem t.mem := by
  have nw := hs.nowrap
  have sz : 15712 ≤ size := hu
  have w (d : Nat) (hd : d + 4 ≤ 8256) : shapeWord s.callEntry base d = shapeWord s base d :=
    shapeEntry_word B.room nw (by omega)
  refine wp_callWs B.room nw hu (rs := [(0, contextBytes 48), (Layout.field .digestPrefixLen, 8)])
    (regs := shapeClob) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · change 7048 ≤ size; omega
      · change 8248 ≤ size; omega) (by decide) ?_
  refine WP.mono (checkQ_ok (p := p) (shapeEntry_scr hs B.room) (by change 8256 ≤ size; omega) h4 hmax hw4
    (B.shapeEntry_ready nw (by omega) (by change 7048 ≤ size; omega))
    (by rw [B.shapeEntry_bytes nw (by omega)]; exact hq)
    (by rw [w 32 (by decide)]; exact P1) (by rw [w 36 (by decide)]; exact P2)
    (by rw [w 40 (by decide)]; exact P3) (by rw [w 56 (by decide)]; exact Po))
    fun u ⟨V, Z, D, K, O⟩ => ⟨K, O, fun K' S' =>
      ⟨V, Z, fun hv => by rw [← w (Layout.field .digestLen) (by decide)]; exact D hv, K', S'⟩⟩

/-- `shapeModuli_ok`, for the shape check as two calls. -/
theorem shapeCalls_ok {s : State} {base : Addr} {size pLen qLen p q : Nat}
    (hs : Scr s base size) (extent : usedBytes ≤ size) (widths : Spec.Dsa.lengthsValid pLen qLen)
    (P : CallerBuffer s base size (.input .p) pLen) (Q : CallerBuffer s base size (.input .q) qLen)
    (hp : operandValue s base (.input .p) pLen = p) (hq : operandValue s base (.input .q) qLen = q) :
    WP isa (Shape.checkCalls pLen qLen) s fun t =>
      flagW base (Layout.field .mask) t = mask32 (shapeValid p q) ∧
      t.zf = some (!decide (shapeValid p q)) ∧
      (shapeValid p q → Moduli base size pLen qLen p q t ∧
        (pointerValue base t (.input .digestPrefixLen)).toNat =
          min (pointerValue base s (.input .digestLen)).toNat (Spec.Dsa.bitLength q / 8)) ∧
      Keeps shapeClob s t ∧ StackOuts base (s.gpr .esp) shapeRanges s.mem t.mem := by
  have L : 128 ≤ pLen ∧ pLen ≤ 384 ∧ 20 ≤ qLen ∧ qLen ≤ 32 := by
    unfold Spec.Dsa.lengthsValid at widths
    omega_using [widths]
  have sz : 15712 ≤ size := extent
  have A : pLen % 4 = 0 ∧ qLen % 4 = 0 := by
    unfold Spec.Dsa.lengthsValid at widths
    omega_using [widths]
  unfold Shape.checkCalls
  refine WP.seq (WP.mono (shapeCallP_ok _ hs extent (by omega) (by omega) A.1 P hp)
    fun u ⟨P1, P2, P3, Po, Ku, Ou⟩ => ?_)
  have Ou' : StackOuts base (s.gpr .esp) shapeRanges s.mem u.mem :=
    Ou.mono fun r hr => ⟨r, by obtain rfl := List.mem_singleton.mp hr; simp [shapeRanges],
      Nat.le_refl _, Nat.le_refl _⟩
  have uesp : u.gpr .esp = s.gpr .esp := Ku.1 _ (by decide)
  have Qu := Q.keep_shapeS Ou' Ku (by decide) (by decide)
  refine WP.mono (shapeCallQ_ok (p := p) _ (hs.of_keeps Ku (by decide)) extent (by omega) (by omega) A.2 Qu
    ((Q.value_keep_shapeS Ou' Ku (by decide) (by decide) (by omega)).trans hq) P1 P2 P3 Po)
    fun t ⟨F, Z, D, Kt, Ot⟩ => ?_
  rw [uesp] at Ot
  have O : StackOuts base (s.gpr .esp) shapeRanges s.mem t.mem :=
    Ou'.trans (Ot.mono fun r hr => ⟨r, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [shapeRanges], Nat.le_refl _, Nat.le_refl _⟩)
  have K := Ku.trans Kt
  refine ⟨F, Z, ?_, K, O⟩
  intro valid
  have B := VG.Proof.Dsa.supported_bounds valid.1
  have Dl : shapeWord u base (Layout.field .digestLen) = pointerValue base s (.input .digestLen) :=
    shapeFrameS_field Ou' (f := .digestLen) (by decide)
  refine ⟨⟨hs.of_keeps K (by decide), extent, widths,
    P.keep_shapeS O K (by decide) (by decide), Q.keep_shapeS O K (by decide) (by decide),
    (P.value_keep_shapeS O K (by decide) (by decide) (by omega_using [sz])).trans hp,
    (Q.value_keep_shapeS O K (by decide) (by decide) (by omega_using [sz])).trans hq,
    B.1, B.2.1, valid.2.2, valid.2.1⟩, ?_⟩
  rw [← Dl]
  exact D valid

/-- `shapeCall_ok`, for the shape check as two calls. -/
theorem shapeCalls_call_ok {L : CallLayout} {digestLen : Nat} {s : State}
    (R : ShapeCallReady L digestLen s)
    (P : (.input .p, L.pLen) ∈ L.inputs) (Q : (.input .q, L.qLen) ∈ L.inputs)
    (stable : ∀ input ∈ L.inputs, ShapePointer input.1)
    (hd : L.digestPrefix = min digestLen (Spec.Dsa.bitLength L.q / 8)) :
    WP isa (Shape.checkCalls L.pLen L.qLen) s fun t =>
      t.zf = some (!decide (shapeValid L.p L.q)) ∧
      (shapeValid L.p L.q → ShapedCall L digestLen t) ∧
      Keeps shapeClob s t ∧ StackOuts L.base (s.gpr .esp) shapeRanges s.mem t.mem := by
  refine WP.mono (shapeCalls_ok R.scr L.extent L.widths (R.buffers _ P) (R.buffers _ Q)
    R.pValue R.qValue) fun t ⟨F, Z, M, K, O⟩ => ?_
  refine ⟨Z, ?_, K, O⟩
  intro valid
  obtain ⟨Mt, D⟩ := M valid
  have Pre : (pointerValue L.base t (.input .digestPrefixLen)).toNat = min digestLen (Spec.Dsa.bitLength L.q / 8) := by
    simpa only [R.digest] using D
  refine ⟨⟨(K.1 .esp (by decide)).trans R.sp, Mt, ?_, ?_, ?_⟩, ?_, Pre⟩
  · intro input hi
    exact (R.buffers input hi).keep_shapeS O K (by decide) (stable input hi)
  · intro input hi
    exact (shapeFrameS_pointer O K (by decide) (stable input hi)).trans (R.pointers input hi)
  · apply BitVec.eq_of_toNat_eq
    have := (pointerValue L.base t (.input .digestPrefixLen)).isLt
    rw [Pre, BitVec.toNat_ofNat, hd, Nat.mod_eq_of_lt (by omega_using [Pre])]
  · simpa only [mask32, valid, ite_true] using F

end VG.Proof.Dsa.X86
