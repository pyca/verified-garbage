module

public import VerifiedGarbage.Impl.Bignum.Arm.WindowCall
public import VerifiedGarbage.Proof.Bignum.Arm.TwoExpShared
public import VerifiedGarbage.Proof.Bignum.Arm.TwoExpMontgomeryCT
public import VerifiedGarbage.Proof.Bignum.Arm.WindowPhase
public import VerifiedGarbage.Proof.Bignum.Arm.CallStack
import VerifiedGarbage.Proof.Bignum.Arm.TwoExpSharedCT
import VerifiedGarbage.Proof.Bignum.Arm.SharedWindowPhase
import VerifiedGarbage.Proof.Bignum.Arm.SharedWindowPhaseCT
import VerifiedGarbage.Proof.Bignum.Arm.StackCT
import VerifiedGarbage.Proof.Bignum.Arm.Stack
import VerifiedGarbage.Proof.Bignum.Arm.KeepsLayout
import VerifiedGarbage.Proof.Bignum.Arm.LayoutPreserved
import VerifiedGarbage.Proof.Bignum.Arm.HeaderBridge
import VerifiedGarbage.Proof.Bignum.Arm.SmallConst
import VerifiedGarbage.Proof.Framework.Arm.CallBody
import VerifiedGarbage.Proof.Framework.Arm.Frame
import VerifiedGarbage.Proof.Framework.Arm.Steps
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Inline
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.OffsetBelow
import VerifiedGarbage.Proof.Framework.Offset

/-! # `vg_rsa_window_exp<suffix>`, the window exponentiation as a function

`WindowCall.call` runs `SharedWindow.phase` in a frame of two words at `W`,
eight bytes below its caller's stack pointer `S`, each product a call of
`mul` from the frame (`WindowCall.op`), its fifth argument in the frame's
first word: so it is the window over a `TwoExp.Montgomery` whose regions are
the workspace, that word and the product's 40 bytes below `W`
(`windowMontgomery`), and the window's proofs (`sharedWindowExpPhase_ok`,
`SharedWindow.phase_ct`) hold of it. The frame's second word, the return
address, is outside them, so the window keeps it (`call_ok`, `call_ct`): the
call writes only the workspace and the 48 bytes below `S`, as the window's
copy in its callers did.
-/

@[expose] public section
namespace VG.Proof.Bignum.Arm.WindowCall
open VG VG.Arm VG.Arm.FrameStack VG.Impl.Bignum.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (arrAt numAt Operand Keeps)
open VG.Proof.X25519.Arm (Rest)

/-- The window function's frame at `W`, between its products: its first word
writable, and the product's 40 bytes below it apart from the workspace. -/
structure OpStack (base : BitVec 32) (len : Nat) (W : BitVec 32) (s : State) : Prop where
  sp : s.sp = W
  fit : 40 ≤ W.toNat
  top : W.toNat + 8 ≤ 2 ^ 32
  write : InRegions s.wr (State.addr W) 4
  separate : (belowA W 40).Disjoint ⟨State.addr base, 8 * len⟩

theorem OpStack.of_rest {base W : BitVec 32} {len : Nat} {s t : State} {rs : List Reg}
    (h : OpStack base len W s) (rest : Rest rs s t) : OpStack base len W t :=
  ⟨rest.sp.trans h.sp, h.fit, h.top, by rw [rest.wr]; exact h.write, h.separate⟩

/-- What a product called from the frame may write. -/
abbrev regions (base : BitVec 32) (len : Nat) (W : BitVec 32) : List Region :=
  [⟨State.addr base, 8 * len⟩, ⟨State.addr W, 4⟩, belowA W 40]

/-- The product's call, as `montCallInvoke_ok`, and the registers it keeps. -/
theorem invoke_ok (name : String) (callee : Prog isa)
    {base : BitVec 32} {len w o a b : Nat}
    (correct : ∀ s, CallInput base len w o a b s →
      WP isa callee s fun t => abiPreserved s t ∧ CallResult base len w o a b s t)
    (stack : armStack callee ≤ 40) (s : State) (h : CallInput base len w o a b s) :
    WP isa (.call name callee) s fun t =>
      CallResult base len w o a b s t ∧
      Frame [⟨State.addr base, 8 * len⟩, belowA s.sp 40] s.mem t.mem ∧ Rest roundClobbers s t ∧
      t.gpr .r4 = s.gpr .r4 := by
  let rd : List Region := [⟨State.addr s.sp, 4⟩]
  let wr : List Region := [⟨State.addr base, 8 * len⟩]
  let k : Contract isa := {
    pre := CallInput base len w o a b
    post := CallResult base len w o a b
    pub := fun _ _ => True }
  have pre : k.pre (s.callEntry.withRegions rd wr) := by
    refine ⟨⟨h.workspace.nowrap, by simp only [State.withRegions_wr, wr, List.mem_singleton]⟩,
      h.layout, h.width, ?_, ?_, ?_, h.bArg, h.inverse, h.operand, h.stackFit, ?_, h.stackWorkspace, h.stackArg⟩
    · exact (State.callEntry_gpr s (by decide)).trans h.ptr
    · exact (State.callEntry_gpr s (by decide)).trans h.outIndex
    · exact (State.callEntry_gpr s (by decide)).trans h.aIndex
    · exact ⟨_, List.mem_append_left _ List.mem_cons_self, Region.contains_self _ _⟩
  have coversWr : Covers wr s.wr := Covers.one ⟨_, h.workspace.writable, Region.contains_self _ _⟩
  have coversRd : Covers rd (s.rd ++ s.wr) := Covers.one h.argRead
  refine WP.callF (k := k) correct pre
    (Covers.append_left coversRd (Covers.right coversWr)) coversWr (by have := h.stackFit; omega_using [stack, this]) ?_
  intro t rdEq wrEq spEq frame keep result
  refine ⟨result, FrameStack.Frame.belowA_mono frame stack h.stackFit, ?_, keep .r4 (by decide) (by decide)⟩
  exact ⟨by intro r hr; exact False.elim (hr (by cases r <;> simp [roundClobbers])),
    rdEq, wrEq, spEq⟩

/-- `MontCall.opArgs` from the frame, its first word the fifth argument:
the product's precondition. -/
theorem args_input {s u : State} {base W : BitVec 32} {len w o a b : Nat}
    (h : ArithmeticReady base len w s) (os : OpStack base len W s) (hb : Operand b)
    (operand : numAt s.mem (State.addr base) w b < numAt s.mem (State.addr base) w 0)
    (eq : WorkspaceEq (State.addr base) (8 * len) s.mem u.mem)
    (ptrU : u.gpr .r0 = base) (outU : u.gpr .r2 = BitVec.ofNat 32 o)
    (aU : u.gpr .r3 = BitVec.ofNat 32 a)
    (memU : u.mem = s.mem.writeW (State.addr s.sp) (BitVec.ofNat 32 b))
    (restU : Rest [.r1, .r2, .r3, .r12, .lr] s u) :
    CallInput base len w o a b u := by
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_using [fits]
  have endM := array_end_le (w := w) (j := 0) (k := 8) (by decide)
  have spU : u.sp = W := restU.sp.trans os.sp
  refine ⟨h.workspace.congr restU.wr, eq.layout h.layout,
    (eq.width (by omega_using [size])).trans h.width, ptrU, outU, aU, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [restU.sp, memU]; exact Mem.readW_writeW_self32 _ _ _
  · change ((u.mem.readW (off (State.addr base) (arrAt w 0)) 64).toNat *
      (u.mem.readW (off (State.addr base) 56) 64).toNat + 1) % 2 ^ 64 = 0
    rw [eq.word (d := arrAt w 0) (bits := 64) (by omega_using [fits, endM]),
      eq.word (d := 56) (bits := 64) (by omega_using [size])]
    exact h.inverse
  · rw [eq.number fits hb.1, eq.number fits (by decide : 0 < 8)]; exact operand
  · rw [spU]; exact os.fit
  · rw [restU.rd, restU.wr, spU]
    obtain ⟨r, hr, hc⟩ := os.write
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  · rw [spU]; exact os.separate
  · rw [spU, belowA, addr_sub' os.fit]
    exact Offset.below_disjoint _ (by decide)

/-- A product called from the frame (`WindowCall.op`): as `montCallOp_ok`,
writing the frame's first word, which holds the workspace pointer again
after it, and the product's 40 bytes below the frame. -/
theorem op_ok (name : String) (callee : Prog isa)
    {base W : BitVec 32} {len w o a b : Nat}
    (correct : ∀ s, CallInput base len w o a b s →
      WP isa callee s fun t => abiPreserved s t ∧ CallResult base len w o a b s t)
    (stack : armStack callee ≤ 40) (s : State)
    (h : ArithmeticReady base len w s) (os : OpStack base len W s)
    (ho : Operand o) (ha : Operand a) (hb : Operand b) (ho0 : o ≠ 0)
    (operand : numAt s.mem (State.addr base) w b < numAt s.mem (State.addr base) w 0) :
    WP isa (WindowCall.op name callee o a b) s fun t =>
      ArithmeticReady base len w t ∧
      numAt t.mem (State.addr base) w 0 = numAt s.mem (State.addr base) w 0 ∧
      numAt t.mem (State.addr base) w o < numAt s.mem (State.addr base) w 0 ∧
      numAt t.mem (State.addr base) w o * 2 ^ (64 * w) % numAt s.mem (State.addr base) w 0 =
        numAt s.mem (State.addr base) w a * numAt s.mem (State.addr base) w b % numAt s.mem (State.addr base) w 0 ∧
      Keeps (State.addr base) len w o s.mem t.mem ∧ OpStack base len W t ∧
      Frame (regions base len W) s.mem t.mem ∧ Rest roundClobbers s t := by
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_using [fits]
  have nowrap := h.workspace.nowrap
  have wsFit : 8 * len < 2 ^ 64 := by omega_using [nowrap]
  have slotSep : (⟨State.addr base, 8 * len⟩ : Region).Disjoint ⟨State.addr W, 4⟩ := by
    rw [← os.sp]; exact h.stackSep.symm
  unfold WindowCall.op
  rw [WP.seq_iff]
  have head : WP isa (.block WindowCall.opHead) s fun s₁ => Steps.Upd s s₁ .r4 (s.gpr .r0) :=
    Steps.wp_movr fun s₁ u => WP.block_nil u
  refine WP.mono head ?_
  intro s₁ u₁
  have h₁ : ArithmeticReady base len w s₁ :=
    h.of_mem (rs := [.r4]) u₁.mem ⟨fun r hr => u₁.other r (fun e => hr (by rw [e]; simp)), u₁.rd, u₁.wr, u₁.sp⟩
      ((u₁.other .r0 (by decide)).trans h.ptr)
  have os₁ : OpStack base len W s₁ := ⟨u₁.sp.trans os.sp, os.fit, os.top, by rw [u₁.wr]; exact os.write, os.separate⟩
  rw [WP.seq_iff]
  refine WP.mono (montCallArgs_ok s₁ h₁.workspace (by omega_using [size]) h₁.ptr
    (by rw [os₁.sp]; exact os.top) (by rw [os₁.sp]; exact os₁.write) ho.1 ha.1 hb.1) ?_
  rintro u ⟨ptrU, outU, aU, memU, frameU, restU⟩
  have eqU := WorkspaceEq.of_frame wsFit frameU (by
    intro r hr; have er := List.mem_singleton.mp hr; subst r; rw [os₁.sp]; exact slotSep)
  have input := args_input h₁ os₁ hb (by rw [u₁.mem]; exact operand) eqU ptrU outU aU memU restU
  have spU : u.sp = W := restU.sp.trans os₁.sp
  have r4U : u.gpr .r4 = base := (restU.gpr .r4 (by decide)).trans (u₁.gpr.trans h.ptr)
  rw [WP.seq_iff]
  refine WP.mono (invoke_ok name callee correct stack u input) ?_
  rintro v ⟨⟨bound, value, keeps⟩, frameV, restV, r4V⟩
  have spV : v.sp = W := restV.sp.trans spU
  have writeV : InRegions v.wr (State.addr W) 4 := by
    rw [restV.wr, restU.wr]; exact os₁.write
  refine Steps.wp_movr fun v₁ m₁ => Steps.wp_addSp (by decide) fun v₂ m₂ =>
    Steps.wp_str (a := State.addr W) (by decide) ?_ (by rw [m₂.wr, m₁.wr]; exact writeV) fun t m₃ =>
      WP.block_nil ?_
  · rw [m₂.gpr, m₁.sp, spV]; simp
  have r0T : v₂.gpr .r0 = base := (m₂.other .r0 (by decide)).trans (m₁.gpr.trans (r4V.trans r4U))
  have memT : t.mem = v.mem.writeW (State.addr W) base := by rw [m₃.mem, r0T, m₂.mem, m₁.mem]
  have frameT : Frame [⟨State.addr W, 4⟩] v.mem t.mem := by
    rw [memT]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have eqT := WorkspaceEq.of_frame wsFit frameT (by
    intro r hr; have er := List.mem_singleton.mp hr; subst r; exact slotSep)
  have rest : Rest roundClobbers s t := by
    refine ⟨fun r hr => False.elim (hr (by cases r <;> simp [roundClobbers])), ?_, ?_, ?_⟩
    · rw [m₃.rd, m₂.rd, m₁.rd, restV.rd, restU.rd, u₁.rd]
    · rw [m₃.wr, m₂.wr, m₁.wr, restV.wr, restU.wr, u₁.wr]
    · rw [m₃.sp, m₂.sp, m₁.sp, spV, os.sp]
  have spT : t.sp = W := rest.sp.trans os.sp
  -- the workspace: as `s`'s but array `o`
  have keepsST : Keeps (State.addr base) len w o s.mem t.mem := by
    intro i hi sep
    have e₁ := frameT.bytes (R := ⟨State.addr base, 8 * len⟩)
      (by intro r hr; have er := List.mem_singleton.mp hr; subst r; exact slotSep)
      (by change 8 * len ≤ 2 ^ 64; omega_using [wsFit]) hi
    have e₂ := frameU.bytes (R := ⟨State.addr base, 8 * len⟩)
      (by intro r hr; have er := List.mem_singleton.mp hr; subst r; rw [os₁.sp]; exact slotSep)
      (by change 8 * len ≤ 2 ^ 64; omega_using [wsFit]) hi
    exact e₁.trans ((keeps i hi sep).trans (e₂.trans (by rw [u₁.mem])))
  have op0 : Operand 0 := by simp [Operand, Proof.Rsa.Mont.aAcc, Proof.Rsa.Mont.aTmp]
  have kl := keeps_layout h.layout (by rw [h.width]; exact keepsST)
  have oldM := keeps_array_num keepsST fits op0 (Ne.symm ho0)
  have oldLow := keeps_array_word (d := 0) (bits := 64) keepsST fits op0 (Ne.symm ho0) (by omega_using [])
  simp only [Nat.add_zero] at oldLow
  have ready : ArithmeticReady base len w t := by
    refine ⟨h.workspace.congr rest.wr, kl.2, kl.1.trans h.width,
      (m₃.gpr ▸ r0T), ?_, ?_, ?_, ?_, ?_⟩
    · change ((t.mem.readW (off (State.addr base) (arrAt w 0)) 64).toNat *
        (t.mem.readW (off (State.addr base) 56) 64).toNat + 1) % 2 ^ 64 = 0
      rw [oldLow, keeps_header_readW keepsST size (d := 56) (bits := 64) (by decide)]
      exact h.inverse
    · rw [oldM]; exact h.modulus
    · rw [rest.rd, rest.wr, rest.sp]; exact h.stackRead
    · rw [rest.sp]; exact h.stackSep
    · rw [spT, memT]; exact Mem.readW_writeW_self32 _ _ _
  have mS : s₁.mem = s.mem := u₁.mem
  rw [← eqT.number fits ho.1, eqU.number fits (by decide : 0 < 8), mS] at bound
  rw [← eqT.number fits ho.1, eqU.number fits (by decide : 0 < 8), eqU.number fits ha.1,
    eqU.number fits hb.1, mS] at value
  refine ⟨ready, oldM, bound, value, keepsST, os.of_rest rest, ?_, rest⟩
  have f₁ : Frame (regions base len W) s.mem u.mem := by
    rw [← mS]; exact frameU.mono (by intro r hr; rw [List.mem_singleton.mp hr, os₁.sp]; simp)
  have f₂ : Frame (regions base len W) u.mem v.mem := frameV.mono (by
    intro r hr; rw [spU] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp)
  have f₃ : Frame (regions base len W) v.mem t.mem := frameT.mono (by
    intro r hr; rw [List.mem_singleton.mp hr]; simp)
  exact f₁.trans (f₂.trans f₃)

/-- The window over products called from the frame at `W`. -/
def montgomery (base W : BitVec 32) (len w : Nat) (name : String) (callee : Prog isa)
    (correct : ∀ (o a b : Nat), Operand o → Operand a → Operand b →
      ∀ s, CallInput base len w o a b s →
        WP isa callee s fun t => abiPreserved s t ∧ CallResult base len w o a b s t)
    (stack : armStack callee ≤ 40) :
    TwoExp.Montgomery base len w (OpStack base len W) (regions base len W) where
  op := WindowCall.op name callee
  workspace := by simp
  stable := fun _ rest h => h.of_rest rest
  op_ok := by
    intro s o a b h hp ho ha hb ho0 operand
    exact op_ok name callee (correct o a b ho ha hb) stack s h hp ho ha hb ho0 operand

theorem head_trace (x : State) {tr : List Leak} {y : State}
    (run : Exec isa (.block WindowCall.opHead) x tr y) : tr = [] := by
  rw [Exec.block_iff] at run
  simp [WindowCall.opHead, execBlock, isa, exec, Op2.eval, addrs] at run
  exact run.2

theorem tail_trace (x : State) (write : InRegions x.wr (State.addr x.sp) 4)
    {tr : List Leak} {y : State} (run : Exec isa (.block WindowCall.opTail) x tr y) :
    tr = [.addr (State.addr x.sp)] := by
  rw [Exec.block_iff] at run
  simp only [WindowCall.opTail, execBlock, isa, exec, Op2.eval,
    show (0 < 256) = True by decide, show (0 < 4096) = True by decide,
    ↓reduceIte, State.store32, RegUpd.gpr_setReg, reduceCtorEq,
    RegUpd.sp_setReg, RegUpd.wr_setReg, write,
    BitVec.add_zero, Option.map_some, addrs, List.map_cons, List.map_nil,
    List.nil_append, Option.some.injEq, Prod.mk.injEq] at run
  exact run.2.symm

/-- The state `MontCall.opArgs` leaves from the frame, after the head. -/
theorem args_ready (s : State) {base W : BitVec 32} {len w o a b : Nat}
    (h : ArithmeticReady base len w s) (os : OpStack base len W s)
    (ho : Operand o) (ha : Operand a) (hb : Operand b)
    (operand : numAt s.mem (State.addr base) w b < numAt s.mem (State.addr base) w 0) :
    WP isa (.block (MontCall.opArgs o a b)) s (CallInput base len w o a b) := by
  have fits : arrAt w 8 ≤ 8 * len := h.width ▸ h.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_using [fits]
  have nowrap := h.workspace.nowrap
  refine WP.mono (montCallArgs_ok s h.workspace (by omega_using [size]) h.ptr
    (by rw [os.sp]; exact os.top) (by rw [os.sp]; exact os.write) ho.1 ha.1 hb.1) ?_
  rintro u ⟨ptrU, outU, aU, memU, frameU, restU⟩
  have eqU := WorkspaceEq.of_frame (by omega_using [nowrap] : 8 * len < 2 ^ 64) frameU (by
    intro r hr; have er := List.mem_singleton.mp hr; subst r; exact h.stackSep.symm)
  exact args_input h os hb operand eqU ptrU outU aU memU restU

/-- Two runs of a product called from the frame leak the same. -/
theorem op_ct (name : String) (callee : Prog isa) {base W : BitVec 32} {len w o a b : Nat}
    (ct : RelCT isa (fun s t => CallInput base len w o a b s ∧
      CallInput base len w o a b t ∧ s.sp = t.sp) callee (fun _ _ => True))
    (ho : Operand o) (ha : Operand a) (hb : Operand b) :
    RelCT isa (fun s t => TwoExp.OpInput base len w (OpStack base len W) b s ∧
      TwoExp.OpInput base len w (OpStack base len W) b t ∧ s.sp = t.sp)
      (WindowCall.op name callee o a b) (fun _ _ => True) := by
  intro s t tr1 tr2 u v hp e1 e2
  obtain ⟨⟨hs, osS, boundS⟩, ⟨ht, osT, boundT⟩, sp⟩ := hp
  have fits : arrAt w 8 ≤ 8 * len := hs.width ▸ hs.layout.2.2.1
  have size : 52 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_using [fits]
  unfold WindowCall.op at e1 e2
  cases e1 with
  | seq head1 rest1 =>
  cases e2 with
  | seq head2 rest2 =>
  cases rest1 with
  | seq args1 rest1 =>
  cases rest2 with
  | seq args2 rest2 =>
  cases rest1 with
  | seq call1 tail1 =>
  cases rest2 with
  | seq call2 tail2 =>
  obtain ⟨_, s₁, runS, uS⟩ : WP isa (.block WindowCall.opHead) s fun s₁ => Steps.Upd s s₁ .r4 (s.gpr .r0) :=
    Steps.wp_movr fun s₁ u => WP.block_nil u
  obtain ⟨_, t₁, runT, uT⟩ : WP isa (.block WindowCall.opHead) t fun t₁ => Steps.Upd t t₁ .r4 (t.gpr .r0) :=
    Steps.wp_movr fun t₁ u => WP.block_nil u
  obtain ⟨-, rfl⟩ := Exec.det runS head1
  obtain ⟨-, rfl⟩ := Exec.det runT head2
  have hs₁ : ArithmeticReady base len w s₁ :=
    hs.of_mem (rs := [.r4]) uS.mem ⟨fun r hr => uS.other r (fun e => hr (by rw [e]; simp)), uS.rd, uS.wr, uS.sp⟩
      ((uS.other .r0 (by decide)).trans hs.ptr)
  have ht₁ : ArithmeticReady base len w t₁ :=
    ht.of_mem (rs := [.r4]) uT.mem ⟨fun r hr => uT.other r (fun e => hr (by rw [e]; simp)), uT.rd, uT.wr, uT.sp⟩
      ((uT.other .r0 (by decide)).trans ht.ptr)
  have osS₁ : OpStack base len W s₁ := ⟨uS.sp.trans osS.sp, osS.fit, osS.top, by rw [uS.wr]; exact osS.write, osS.separate⟩
  have osT₁ : OpStack base len W t₁ := ⟨uT.sp.trans osT.sp, osT.fit, osT.top, by rw [uT.wr]; exact osT.write, osT.separate⟩
  obtain ⟨_, s₂, runS₂, inputS⟩ := args_ready s₁ hs₁ osS₁ ho ha hb (by rw [uS.mem]; exact boundS)
  obtain ⟨_, t₂, runT₂, inputT⟩ := args_ready t₁ ht₁ osT₁ ho ha hb (by rw [uT.mem]; exact boundT)
  have traceS := montCallArgs_trace s₁ hs₁.workspace size hs₁.ptr (by rw [osS₁.sp]; exact osS₁.write)
    ho.1 ha.1 hb.1 args1
  have traceT := montCallArgs_trace t₁ ht₁.workspace size ht₁.ptr (by rw [osT₁.sp]; exact osT₁.write)
    ho.1 ha.1 hb.1 args2
  obtain ⟨-, rfl⟩ := Exec.det runS₂ args1
  obtain ⟨-, rfl⟩ := Exec.det runT₂ args2
  have spS₂ : s₂.sp = W := (Exec.sp runS₂).trans osS₁.sp
  have spT₂ : t₂.sp = W := (Exec.sp runT₂).trans osT₁.sp
  obtain ⟨callTrace, _⟩ := montCall_rawCall_ct name callee ct _ _ _ _ _ _
    ⟨inputS, inputT, spS₂.trans spT₂.symm⟩ call1 call2
  have tailS := tail_trace _ (by
    rw [(Exec.rdwr call1).2.1, (Exec.rdwr call1).2.2, spS₂, (Exec.rdwr runS₂).2.1]; exact osS₁.write) tail1
  have tailT := tail_trace _ (by
    rw [(Exec.rdwr call2).2.1, (Exec.rdwr call2).2.2, spT₂, (Exec.rdwr runT₂).2.1]; exact osT₁.write) tail2
  refine ⟨?_, trivial⟩
  rw [head_trace _ head1, head_trace _ head2, traceS, traceT, callTrace, tailS, tailT,
    (Exec.sp call1), (Exec.sp call2), spS₂, spT₂, osS₁.sp, osT₁.sp]

/-- `montgomery`'s timing. -/
theorem montgomeryTiming (base W : BitVec 32) (len w : Nat) (name : String) (callee : Prog isa)
    (correct : ∀ (o a b : Nat), Operand o → Operand a → Operand b →
      ∀ s, CallInput base len w o a b s →
        WP isa callee s fun t => abiPreserved s t ∧ CallResult base len w o a b s t)
    (stack : armStack callee ≤ 40)
    (ct : ∀ (o a b : Nat), Operand o → Operand a → Operand b →
      RelCT isa (fun s t => CallInput base len w o a b s ∧
        CallInput base len w o a b t ∧ s.sp = t.sp) callee (fun _ _ => True)) :
    TwoExp.MontgomeryTiming (montgomery base W len w name callee correct stack) :=
  ⟨fun o a b ho ha hb => op_ct name callee (ct o a b ho ha hb) ho ha hb⟩

/-! ## The call -/

/-- The frame at `S - 8`, its second word (the return address), and the
product's 40 bytes below the frame, against the 48 bytes below `S`. -/
theorem geometry {S : BitVec 32} (fit : 48 ≤ S.toNat) :
    Region.Sub ⟨State.addr (S - BitVec.ofNat 32 8), 8⟩ (belowA S 48) ∧
    Region.Sub (belowA (S - BitVec.ofNat 32 8) 40) (belowA S 48) ∧
    (⟨State.addr (S - BitVec.ofNat 32 8 + BitVec.ofNat 32 4), 4⟩ : Region).Disjoint
      ⟨State.addr (S - BitVec.ofNat 32 8), 4⟩ ∧
    (⟨State.addr (S - BitVec.ofNat 32 8 + BitVec.ofNat 32 4), 4⟩ : Region).Disjoint
      (belowA (S - BitVec.ofNat 32 8) 40) ∧
    Region.Sub ⟨State.addr (S - BitVec.ofNat 32 8 + BitVec.ofNat 32 4), 4⟩
      ⟨State.addr (S - BitVec.ofNat 32 8), 8⟩ ∧
    (⟨State.addr S, 4⟩ : Region).Disjoint (belowA S 48) ∧
    (⟨State.addr (S - BitVec.ofNat 32 8), 8⟩ : Region).Contains
      (State.addr (S - BitVec.ofNat 32 8 + BitVec.ofNat 32 4)) 4 := by
  have hW : State.addr (S - BitVec.ofNat 32 8) = State.addr S - BitVec.ofNat 64 8 :=
    addr_sub' (by omega_using [fit])
  have h48 : State.addr (S - BitVec.ofNat 32 48) = State.addr S - BitVec.ofNat 64 48 := addr_sub' fit
  have hW40 : State.addr (S - BitVec.ofNat 32 8 - BitVec.ofNat 32 40) = State.addr S - BitVec.ofNat 64 48 := by
    rw [BitVec.sub_sub, ← BitVec.ofNat_add]; exact h48
  have hW4 : State.addr (S - BitVec.ofNat 32 8 + BitVec.ofNat 32 4) = State.addr S - BitVec.ofNat 64 4 := by
    rw [show S - BitVec.ofNat 32 8 + BitVec.ofNat 32 4 = S - BitVec.ofNat 32 4 from
      (Offset.sub_ofNat_eq S (a := 4) (b := 8) (by decide)).symm]
    exact addr_sub' (by omega_using [fit])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [belowA]; rw [hW, h48]
    exact Offset.sub_below _ (by decide) (by decide)
  · exact belowA_inner (a := 40) (k := 8) (by decide) fit
  · rw [hW4, hW]
    exact fun x h₁ h₂ => Offset.sep_below _ 8 (a := 4) (n := 4) (b := 8) (k := 4) (by decide) (by decide) (.inr (by decide))
      (by decide) (by decide) x h₁ h₂
  · simp only [belowA]; rw [hW4, hW40]
    exact fun x h₁ h₂ => Offset.sep_below _ 48 (a := 4) (n := 4) (b := 48) (k := 40) (by decide) (by decide) (.inr (by decide))
      (by decide) (by decide) x h₁ h₂
  · rw [hW4, hW]
    exact Offset.sub_below _ (by decide) (by decide)
  · simp only [belowA]; rw [h48]
    exact (Offset.below_disjoint _ (by decide)).symm
  · rw [hW4, hW]
    exact Offset.contains_below _ (by decide) (by decide) (by decide)

/-- The state the frame's push leaves, from the call's. -/
abbrev entered (s : State) : State := pushed [.r0, .lr] s.callEntry

theorem entered_sp (s : State) : (entered s).sp = s.sp - BitVec.ofNat 32 8 := rfl
theorem entered_wr (s : State) :
    (entered s).wr = ⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩ :: s.wr := rfl
theorem entered_mem (s : State) :
    (entered s).mem = storeWords s.mem (s.sp - BitVec.ofNat 32 8) [s.callEntry.gpr .r0, s.callEntry.gpr .lr] :=
  rfl

/-- What the push writes: the workspace pointer and the return address. -/
theorem entered_read (s : State) (fit : 48 ≤ s.sp.toNat) :
    (entered s).mem.readW (State.addr (s.sp - BitVec.ofNat 32 8)) 32 = s.gpr .r0 ∧
    (entered s).mem.readW (State.addr (s.sp - BitVec.ofNat 32 8 + BitVec.ofNat 32 4)) 32 =
      s.callEntry.gpr .lr := by
  have g := geometry fit
  have e : (entered s).mem = (s.mem.writeW (State.addr (s.sp - BitVec.ofNat 32 8)) (s.callEntry.gpr .r0)).writeW
      (State.addr (s.sp - BitVec.ofNat 32 8 + BitVec.ofNat 32 4)) (s.callEntry.gpr .lr) := rfl
  rw [e]
  refine ⟨?_, Mem.readW_writeW_self32 _ _ _⟩
  rw [Mem.readW_writeW_sep (g.2.2.1.symm.sep (Region.contains_self _ _) (Region.contains_self _ _)) (by decide),
    Mem.readW_writeW_self32]
  exact State.callEntry_gpr s (by decide)

theorem entered_frame (s : State) (fit : 48 ≤ s.sp.toNat) :
    Frame [⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩] s.mem (entered s).mem := by
  have hn : 4 * [Reg.r0, Reg.lr].length ≤ s.callEntry.sp.toNat := by
    change 8 ≤ s.sp.toNat; omega_using [fit]
  exact pushed_frameA (s := s.callEntry) (rs := [.r0, .lr]) hn

/-- The window's precondition, and its frame's, in the state the push leaves. -/
theorem entry_ready (s : State) {base ep : BitVec 32} {len w M x : Nat} {eb : List Byte}
    (h : ExpPhaseInput base ep len w M x eb s) (cs : CallStack base len s)
    (exponent : (belowA s.sp 48).Disjoint ⟨State.addr ep, eb.length⟩) :
    ExpPhaseInput base ep len w M x eb (entered s) ∧
      OpStack base len (s.sp - BitVec.ofNat 32 8) (entered s) := by
  have g := geometry cs.fit
  have ready := h.ready
  have fits : arrAt w 8 ≤ 8 * len := ready.width ▸ ready.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits; omega_using [fits]
  have fit0 := Nat.le_trans (array_end_le (w := w) (by decide : 0 < 8)) fits
  have nowrap := ready.workspace.nowrap
  have frame := entered_frame s cs.fit
  have wsSep : (⟨State.addr base, 8 * len⟩ : Region).Disjoint ⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩ :=
    (cs.separate.sub_left g.1).symm
  have eq := WorkspaceEq.of_frame (by omega_using [nowrap] : 8 * len < 2 ^ 64) frame (by
    intro r hr; have er := List.mem_singleton.mp hr; subst r; exact wsSep)
  have write : InRegions (entered s).wr (State.addr (s.sp - BitVec.ofNat 32 8)) 4 := by
    rw [entered_wr]
    exact ⟨_, List.mem_cons_self, by simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide⟩
  have ready' : ArithmeticReady base len w (entered s) := by
    refine ⟨⟨nowrap, List.mem_cons_of_mem _ ready.workspace.writable⟩, eq.layout ready.layout,
      (eq.width (by omega_using [size])).trans ready.width,
      (State.callEntry_gpr s (by decide)).trans ready.ptr, ?_, ?_, ?_, ?_, ?_⟩
    · change (((entered s).mem.readW (off (State.addr base) (arrAt w 0)) 64).toNat *
        ((entered s).mem.readW (off (State.addr base) 56) 64).toNat + 1) % 2 ^ 64 = 0
      rw [eq.word (d := arrAt w 0) (bits := 64) (by omega_using [fit0]),
        eq.word (d := 56) (bits := 64) (by omega_using [size])]
      exact ready.inverse
    · rw [eq.number fits (by decide : 0 < 8)]; exact ready.modulus
    · obtain ⟨r, hr, hc⟩ := write
      exact ⟨r, List.mem_append_right _ hr, hc⟩
    · exact (wsSep.sub_right (Region.sub_prefix (by decide))).symm
    · exact (entered_read s cs.fit).1.trans ready.ptr
  refine ⟨⟨ready', ?_, h.odd, ?_, ?_, ?_, ?_, ?_, h.positive, h.countFit, h.sourceFit, ?_, h.separate, ?_⟩,
    ⟨rfl, ?_, ?_, write, cs.separate.sub_left g.2.1⟩⟩
  · rw [eq.number fits (by decide : 0 < 8)]; exact h.modulus
  · rw [eq.number fits (by decide : 1 < 8)]; exact h.input
  · rw [eq.number fits (by decide : 4 < 8)]; exact h.r2bound
  · rw [eq.number fits (by decide : 4 < 8)]; exact h.r2value
  · rw [eq.word (d := 128) (bits := 32) (by omega_using [size])]; exact h.pointer
  · rw [eq.word (d := 132) (bits := 32) (by omega_using [size])]; exact h.count
  · exact InRegions_append_cons.mpr (Or.inr h.read)
  · intro i hi
    rw [frame.bytes (R := ⟨State.addr ep, eb.length⟩) (by
      intro r hr; have er := List.mem_singleton.mp hr; subst r
      exact (exponent.sub_left g.1).symm) (by change eb.length ≤ 2 ^ 64; have := h.countFit; omega_using [this]) hi]
    exact h.bytes i hi
  · rw [sub_toNat' (by have := cs.fit; omega_using [this])]; have := cs.fit; omega_using [this]
  · rw [sub_toNat' (by have := cs.fit; omega_using [this])]; have := s.sp.isLt; omega_using [this]

/-- `vg_rsa_window_exp<suffix>`: the window's result, the call writing only
the workspace and the 48 bytes below the stack pointer. -/
theorem call_ok (name : String) (callee : Prog isa)
    {base ep : BitVec 32} {len w M x : Nat} {eb : List Byte}
    (correct : ∀ (o a b : Nat), Operand o → Operand a → Operand b →
      ∀ s, CallInput base len w o a b s →
        WP isa callee s fun t => abiPreserved s t ∧ CallResult base len w o a b s t)
    (stack : armStack callee ≤ 40) (s : State)
    (h : ExpPhaseInput base ep len w M x eb s) (fits : arrAt w 16 ≤ 8 * len)
    (cs : CallStack base len s) (exponent : (belowA s.sp 48).Disjoint ⟨State.addr ep, eb.length⟩) :
    WP isa (WindowCall.call name callee) s fun t => ArithmeticReady base len w t ∧
      numAt t.mem (State.addr base) w 6 = Spec.Rsa.powMod x (Spec.Rsa.os2ip eb) M ∧
      numAt t.mem (State.addr base) w 0 = M ∧
      numAt t.mem (State.addr base) w 4 = 2 ^ (128 * w) % M ∧
      numAt t.mem (State.addr base) w 7 = 1 ∧
      Frame [⟨State.addr base, 8 * len⟩, belowA s.sp 48] s.mem t.mem ∧ Rest roundClobbers s t := by
  have g := geometry cs.fit
  have ready := h.ready
  have fits8 : arrAt w 8 ≤ 8 * len := ready.width ▸ ready.layout.2.2.1
  have size : 256 ≤ 8 * len := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes] at fits8; omega_using [fits8]
  have fit0 := Nat.le_trans (array_end_le (w := w) (by decide : 0 < 8)) fits8
  have nowrap := ready.workspace.nowrap
  obtain ⟨input, os⟩ := entry_ready s h cs exponent
  have slot : Region.Sub ⟨State.addr (s.sp - BitVec.ofNat 32 8), 4⟩ (belowA s.sp 48) :=
    fun y hy => g.1 y (Region.sub_prefix (by decide) y hy)
  have lrSub : Region.Sub ⟨State.addr (s.sp - BitVec.ofNat 32 8 + BitVec.ofNat 32 4), 4⟩ (belowA s.sp 48) :=
    fun y hy => g.1 y (g.2.2.2.2.1 y hy)
  have separate : ∀ r ∈ regions base len (s.sp - BitVec.ofNat 32 8),
      Region.Disjoint ⟨State.addr ep, eb.length⟩ r := by
    intro r hr
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h.separate
    · exact (exponent.sub_left slot).symm
    · exact (exponent.sub_left g.2.1).symm
  have phase := sharedWindowExpPhase_ok (montgomery base (s.sp - BitVec.ofNat 32 8) len w name callee correct stack)
    (entered s) input os fits separate
  unfold WindowCall.call WindowCall.body
  refine WP.callBody ?_
  refine WP.frame (rs := [.r0, .lr]) (r := .r12) (by decide)
    (by change 8 ≤ s.sp.toNat; have := cs.fit; omega_using [this]) (by decide) ?_
  rw [WP.seq_iff]
  refine WP.mono phase ?_
  rintro t ⟨readyT, value, modT, r2T, oneT, osT, frameT, restT⟩
  have lrSlot : t.mem.readW (State.addr (s.sp - BitVec.ofNat 32 8 + BitVec.ofNat 32 4)) 32 =
      s.callEntry.gpr .lr := by
    rw [frameT.readW (r := ⟨State.addr (s.sp - BitVec.ofNat 32 8 + BitVec.ofNat 32 4), 4⟩)
      (Region.contains_self _ _) ?_ (by decide)]
    · exact (entered_read s cs.fit).2
    · intro r hr
      simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact cs.separate.sub_left lrSub
      · exact g.2.2.1
      · exact g.2.2.2.1
  have wrT : t.wr = ⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩ :: s.wr := restT.wr.trans (entered_wr s)
  refine wp_loadStack (a := State.addr (s.sp - BitVec.ofNat 32 8 + BitVec.ofNat 32 4)) (by decide)
    (by rw [osT.sp]) (by rw [wrT]; exact InRegions_append_cons.mpr (Or.inl g.2.2.2.2.2.2))
    fun t₂ u₂ => WP.block_nil ?_
  intro m un hm
  have spF : t₂.sp + BitVec.ofNat 32 (4 * [Reg.r0, Reg.lr].length) = s.sp := by
    rw [u₂.sp, osT.sp]; exact BitVec.sub_add_cancel _ _
  have wsSep : (⟨State.addr base, 8 * len⟩ : Region).Disjoint ⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩ :=
    (cs.separate.sub_left g.1).symm
  have hm' : Frame [⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩] t.mem m := by rw [← u₂.mem]; exact hm
  have eqF := WorkspaceEq.of_frame (by omega_using [nowrap] : 8 * len < 2 ^ 64) hm' (by
    intro r hr; have er := List.mem_singleton.mp hr; subst r; exact wsSep)
  have f₀ : Frame [⟨State.addr base, 8 * len⟩, belowA s.sp 48] s.mem (entered s).mem :=
    (entered_frame s cs.fit).sub fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, g.1⟩
  have f₁ : Frame [⟨State.addr base, 8 * len⟩, belowA s.sp 48] (entered s).mem t.mem :=
    frameT.sub fun r hr => by
      simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self, fun _ hx => hx⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, slot⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, g.2.1⟩
  have f₂ : Frame [⟨State.addr base, 8 * len⟩, belowA s.sp 48] t.mem m :=
    hm'.sub fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, g.1⟩
  have frame := f₀.trans (f₁.trans f₂)
  have rest : Rest roundClobbers s { popped .r12 (4 * [Reg.r0, Reg.lr].length) t₂ with mem := m, unknowns := un } := by
    refine ⟨fun r hr => False.elim (hr (by cases r <;> simp [roundClobbers])), ?_, ?_, spF⟩
    · change t₂.rd = s.rd
      rw [u₂.rd, restT.rd]; rfl
    · change t₂.wr.tail = s.wr
      rw [u₂.wr, wrT]; rfl
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, frame, rest⟩⟩
  · change (popped .r12 (4 * [Reg.r0, Reg.lr].length) t₂).gpr .lr = _
    rw [popped_gpr (by decide), u₂.gpr, lrSlot]
  · refine ⟨ready.workspace.congr rest.wr, eqF.layout readyT.layout,
      (eqF.width (by omega_using [size])).trans readyT.width, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (popped .r12 (4 * [Reg.r0, Reg.lr].length) t₂).gpr .r0 = _
      rw [popped_gpr (by decide), u₂.other .r0 (by decide)]; exact readyT.ptr
    · change ((m.readW (off (State.addr base) (arrAt w 0)) 64).toNat *
        (m.readW (off (State.addr base) 56) 64).toNat + 1) % 2 ^ 64 = 0
      rw [eqF.word (d := arrAt w 0) (bits := 64) (by omega_using [fit0]),
        eqF.word (d := 56) (bits := 64) (by omega_using [size])]
      exact readyT.inverse
    · change 1 < numAt m (State.addr base) w 0
      rw [eqF.number fits8 (by decide : 0 < 8)]; exact readyT.modulus
    · rw [rest.rd, rest.wr, rest.sp]; exact ready.stackRead
    · rw [rest.sp]; exact ready.stackSep
    · rw [rest.sp]
      change m.readW (State.addr s.sp) 32 = base
      rw [frame.readW (r := ⟨State.addr s.sp, 4⟩) (Region.contains_self _ _) (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ready.stackSep
        · exact g.2.2.2.2.2.1) (by decide)]
      exact ready.saved
  · change numAt m _ _ _ = _; rw [eqF.number fits8 (by decide : 6 < 8)]; exact value
  · change numAt m _ _ _ = _; rw [eqF.number fits8 (by decide : 0 < 8)]; exact modT
  · change numAt m _ _ _ = _; rw [eqF.number fits8 (by decide : 4 < 8)]; exact r2T
  · change numAt m _ _ _ = _; rw [eqF.number fits8 (by decide : 7 < 8)]; exact oneT

/-- Two runs of `vg_rsa_window_exp<suffix>` leak the same, from the same
stack pointer and workspace, with exponents of one length. -/
theorem call_ct (name : String) (callee : Prog isa)
    {base ep : BitVec 32} {len w M1 M2 x1 x2 : Nat} {eb1 eb2 : List Byte}
    (correct : ∀ (o a b : Nat), Operand o → Operand a → Operand b →
      ∀ s, CallInput base len w o a b s →
        WP isa callee s fun t => abiPreserved s t ∧ CallResult base len w o a b s t)
    (stack : armStack callee ≤ 40)
    (ct : ∀ (o a b : Nat), Operand o → Operand a → Operand b →
      RelCT isa (fun s t => CallInput base len w o a b s ∧
        CallInput base len w o a b t ∧ s.sp = t.sp) callee (fun _ _ => True))
    (fits : arrAt w 16 ≤ 8 * len) (positive : 0 < eb1.length) (length : eb1.length = eb2.length) :
    RelCT isa (fun s t =>
      (ExpPhaseInput base ep len w M1 x1 eb1 s ∧ CallStack base len s ∧
        (belowA s.sp 48).Disjoint ⟨State.addr ep, eb1.length⟩) ∧
      (ExpPhaseInput base ep len w M2 x2 eb2 t ∧ CallStack base len t ∧
        (belowA t.sp 48).Disjoint ⟨State.addr ep, eb2.length⟩) ∧ s.sp = t.sp)
      (WindowCall.call name callee) (fun _ _ => True) := by
  intro s t tr1 tr2 u v hp e1 e2
  obtain ⟨⟨hs, csS, expS⟩, ⟨ht, csT, expT⟩, sp⟩ := hp
  have g := geometry csS.fit
  obtain ⟨inputS, osS⟩ := entry_ready s hs csS expS
  obtain ⟨inputT, osT⟩ := entry_ready t ht csT expT
  rw [← sp] at osT
  let K := montgomery base (s.sp - BitVec.ofNat 32 8) len w name callee correct stack
  have separate : ∀ r ∈ regions base len (s.sp - BitVec.ofNat 32 8),
      Region.Disjoint ⟨State.addr ep, eb1.length⟩ r := by
    intro r hr
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hs.separate
    · exact (expS.sub_left fun y hy => g.1 y (Region.sub_prefix (by decide) y hy)).symm
    · exact (expS.sub_left g.2.1).symm
  have phase := relCT_keep_sp
    (SharedWindow.phase_ct (M1 := M1) (M2 := M2) (x1 := x1) (x2 := x2) K (montgomeryTiming base (s.sp - BitVec.ofNat 32 8) len w name callee correct stack ct)
      fits positive length separate) (fun _ _ h => h.2.2)
  have inner := RelCT.seq phase (loadStack_ct .lr 4)
  have hn : ∀ x : State, 48 ≤ x.sp.toNat → 4 * [Reg.r0, Reg.lr].length ≤ x.callEntry.sp.toNat := by
    intro x hx; change 8 ≤ x.sp.toNat; omega_using [hx]
  unfold WindowCall.call WindowCall.body at e1 e2
  cases e1 with
  | call p1 b1 q1 =>
  cases e2 with
  | call p2 b2 q2 =>
  rw [call_callEntry, Option.some.injEq] at p1 p2
  subst p1 p2
  have body := RelCT.frame (rs := [.r0, .lr]) (r := .r12) (n := 8)
    (P := fun a b => a = s.callEntry ∧ b = t.callEntry) (fun _ _ h => by rw [h.1, h.2]; exact sp) (by
      rintro a b tr1 tr2 a' b' ⟨s1, s2, ⟨rfl, rfl⟩, pa, pb⟩ ea eb
      have ha : a = entered s := Option.some.inj (pa.symm.trans (push_pushed (by decide) (hn s csS.fit)))
      have hb : b = entered t := Option.some.inj (pb.symm.trans (push_pushed (by decide) (hn t csT.fit)))
      subst ha hb
      exact ⟨(inner _ _ _ _ _ _ ⟨⟨inputS, osS⟩, ⟨inputT, osT⟩, by rw [entered_sp, entered_sp, sp]⟩ ea eb).1,
        trivial⟩)
  obtain ⟨trace, _⟩ := body _ _ _ _ _ _ ⟨rfl, rfl⟩ b1 b2
  exact ⟨by simpa only [isa, List.map_nil, List.nil_append, List.append_nil] using trace, trivial⟩

/-! ## For callers that hold the window's stack as `TwoExp.CallReady` -/

/-- `call_ok` from a stack pointer `sp` (`TwoExp.CallReady`), with the
exponent apart from the regions the call writes. -/
theorem call_ok_ready (name : String) (callee : Prog isa)
    {base ep sp : BitVec 32} {len w M x : Nat} {eb : List Byte}
    (correct : ∀ (o a b : Nat), Operand o → Operand a → Operand b →
      ∀ s, CallInput base len w o a b s →
        WP isa callee s fun t => abiPreserved s t ∧ CallResult base len w o a b s t)
    (stack : armStack callee ≤ 40) (s : State)
    (h : ExpPhaseInput base ep len w M x eb s) (hp : TwoExp.CallReady base sp len s)
    (fits : arrAt w 16 ≤ 8 * len)
    (separate : ∀ r ∈ [⟨State.addr base, 8 * len⟩, belowA sp 48], Region.Disjoint ⟨State.addr ep, eb.length⟩ r) :
    WP isa (WindowCall.call name callee) s fun t => ArithmeticReady base len w t ∧
      numAt t.mem (State.addr base) w 6 = Spec.Rsa.powMod x (Spec.Rsa.os2ip eb) M ∧
      numAt t.mem (State.addr base) w 0 = M ∧
      numAt t.mem (State.addr base) w 4 = 2 ^ (128 * w) % M ∧
      numAt t.mem (State.addr base) w 7 = 1 ∧
      Frame [⟨State.addr base, 8 * len⟩, belowA sp 48] s.mem t.mem ∧ Rest roundClobbers s t := by
  have run := call_ok name callee correct stack s h fits hp.1
    (by rw [hp.2]; exact (separate _ (List.mem_cons_of_mem _ List.mem_cons_self)).symm)
  rwa [hp.2] at run

/-- Two runs of `pow` leak the same, from the window's precondition and `P`,
with exponents of one length apart from `regions`: what `SharedWindow.phase_ct`
says of the window's code, and `call_phaseCT` of its call. -/
def PhaseCT (base : BitVec 32) (len w : Nat) (P : State → Prop) (regions : List Region)
    (pow : Prog isa) : Prop :=
  ∀ {ep : BitVec 32} {M1 M2 x1 x2 : Nat} {eb1 eb2 : List Byte}, 0 < eb1.length →
    eb1.length = eb2.length → (∀ r ∈ regions, Region.Disjoint ⟨State.addr ep, eb1.length⟩ r) →
    RelCT isa (fun s t => (ExpPhaseInput base ep len w M1 x1 eb1 s ∧ P s) ∧
      (ExpPhaseInput base ep len w M2 x2 eb2 t ∧ P t) ∧ s.sp = t.sp) pow (fun _ _ => True)

/-- `call_ct` from a stack pointer `sp` (`TwoExp.CallReady`). -/
theorem call_phaseCT (name : String) (callee : Prog isa) {base sp : BitVec 32} {len w : Nat}
    (correct : ∀ (o a b : Nat), Operand o → Operand a → Operand b →
      ∀ s, CallInput base len w o a b s →
        WP isa callee s fun t => abiPreserved s t ∧ CallResult base len w o a b s t)
    (stack : armStack callee ≤ 40)
    (ct : ∀ (o a b : Nat), Operand o → Operand a → Operand b →
      RelCT isa (fun s t => CallInput base len w o a b s ∧
        CallInput base len w o a b t ∧ s.sp = t.sp) callee (fun _ _ => True))
    (fits : arrAt w 16 ≤ 8 * len) :
    PhaseCT base len w (TwoExp.CallReady base sp len) [⟨State.addr base, 8 * len⟩, belowA sp 48]
      (WindowCall.call name callee) := by
  intro ep M1 M2 x1 x2 eb1 eb2 positive length separate
  have below := (separate _ (List.mem_cons_of_mem _ List.mem_cons_self)).symm
  exact (call_ct name callee correct stack ct fits positive length).mono
    (fun _ _ h => ⟨⟨h.1.1, h.1.2.1, by rw [h.1.2.2]; exact below⟩,
      ⟨h.2.1.1, h.2.1.2.1, by rw [h.2.1.2.2, ← length]; exact below⟩, h.2.2⟩) (fun _ _ _ => trivial)

end VG.Proof.Bignum.Arm.WindowCall
