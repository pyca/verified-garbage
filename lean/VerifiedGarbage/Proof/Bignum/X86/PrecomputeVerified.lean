module

import VerifiedGarbage.Proof.Framework.X86.KeepFp
meta import VerifiedGarbage.Proof.Framework.X86.KeepFp

public import VerifiedGarbage.Impl.Bignum.X86.PrecomputeFn
public import VerifiedGarbage.Proof.Bignum.X86.PrecomputeInputs
public import VerifiedGarbage.Proof.Bignum.X86.PrecomputeInstalled
public import VerifiedGarbage.Proof.Bignum.X86.PrecomputeRt.In
public import VerifiedGarbage.Proof.Bignum.X86.PrecomputeValid
public import VerifiedGarbage.Proof.Bignum.X86.PublicArgumentTiming
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.TimeExp
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.TimeMul
public import VerifiedGarbage.Proof.Bignum.X86.R2Words.Main
public import VerifiedGarbage.Proof.Dsa.X86.VerifyingABI
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Weierstrass.PointContract
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.TCB.X86.Target
import VerifiedGarbage.Proof.Bignum.MemoryFrame
import VerifiedGarbage.Proof.Bignum.Words
import VerifiedGarbage.Proof.Bignum.X86.CrtRt.TimeBase
import VerifiedGarbage.Proof.Bignum.X86.ModulusCheck
import VerifiedGarbage.Proof.Bignum.X86.PrecomputeOperation
import VerifiedGarbage.Proof.Bignum.X86.PublicArgs
import VerifiedGarbage.Proof.Bignum.X86.PublicEntryTiming
import VerifiedGarbage.Proof.Bignum.X86.PublicReturn
import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Correct
import VerifiedGarbage.Proof.Bignum.X86.PublicSave
import VerifiedGarbage.Proof.Dsa.X86.EntrySave
import VerifiedGarbage.Proof.Dsa.X86.TimingBlocks
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.X86.RelCT
import VerifiedGarbage.Proof.Mont.X86.Sse2.AtVerified
meta import VerifiedGarbage.Proof.Bignum.X86.PrecomputeValid
meta import VerifiedGarbage.Proof.Bignum.X86.R2Words.Main

/-! # What the timing of the precomputation at a run-time width checks its pieces from

As for public RSA (`PublicRt/TimeBase.lean`): the six arguments above `esp`,
`edi` and `esp` are public (`τA`; `τF` inside the frame of a
multiplication's call), on states whose permissions are narrowed to `pre` and
the working space (`ArgsOk`). Two runs of the square `mul 4 4 4 5` leak the
same trace when each is ready for it (`MulIn`) from the same `esp`
(`mul_relCT`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PrecomputeRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.RtCall
open VG.Proof.Bignum.X86.PublicRt (Both relCT_both argByte_alloc calleeOf calleeOf_eq rtPub_of callee_pre argAt_alloc
  mulBody_noSp mulArgs_ok mulArg numAt wb nw)

/-- The arguments, `edi` and `esp`. -/
def τA : VG.X86.Taint.T := { regs := .ofList [.edi, .esp], flags := false, argLen := 28 }

/-- `τA` in the frame of a multiplication's call. -/
def τF : VG.X86.Taint.T := { regs := .ofList [.edi, .esp], flags := false, argLen := 28, stk := [some 36] }

/-- The return address and the arguments lie apart from every writable region. -/
def ArgsOk (s : State) : Prop :=
  (s.gpr .esp).toNat + 28 ≤ 2 ^ 32 ∧ ∀ r ∈ s.wr, Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 28⟩ r

theorem ArgsOk.keep {s t : State} (A : ArgsOk s) {rs : List Reg} (K : Keeps rs s t) (sp : .esp ∉ rs := by decide) :
    ArgsOk t :=
  ⟨by rw [K.1 _ sp]; exact A.1, by rw [K.2.2, K.1 _ sp]; exact A.2⟩

theorem τA_wf {s : State} (A : ArgsOk s) : VG.X86.Taint.Wf τA s :=
  VG.X86.Taint.Wf.entry rfl rfl ⟨fun h => absurd rfl h, fun _ h => (List.not_mem_nil h).elim,
    fun _ h => (List.not_mem_nil h).elim, fun _ => A, fun _ h => (List.not_mem_nil h).elim⟩

section
variable {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}

theorem agreeA {s₁ s₂ : State} (h₁ : PcIn base bytes len args s₁) (h₂ : PcIn base bytes len args s₂)
    (A₁ : ArgsOk s₁) (A₂ : ArgsOk s₂) (sp : s₁.gpr .esp = s₂.gpr .esp) : VG.X86.Taint.Agree τA s₁ s₂ := by
  have f₁ := A₁.1
  have f₂ := A₂.1
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun h => absurd rfl h, τA_wf A₁, τA_wf A₂,
    VG.X86.Taint.slotsOk_empty, VG.X86.Taint.slotsAgree_empty, fun _ => sp, fun k h4 hk => ?_⟩
  · simp only [τA, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact BitVec.eq_of_toNat_eq (h₁.edi.trans h₂.edi.symm)
    · exact sp
  · simp only [τA] at hk
    rw [show VG.X86.Taint.depth τA.stk = 0 from rfl, Nat.zero_add,
      VG.X86.Taint.argByte_eq f₁ h4 hk, VG.X86.Taint.argByte_eq f₂ h4 hk,
      Mem.readW_byte s₁.mem _ (Nat.mod_lt _ (by decide)), Mem.readW_byte s₂.mem _ (Nat.mod_lt _ (by decide))]
    exact congrArg _ (show arg s₁ _ = arg s₂ _ from
      (h₁.stack _ (by omega_using [hk])).value.trans (h₂.stack _ (by omega_using [hk])).value.symm)

theorem τF_wf {s : State} (A : ArgsOk s) (low : 36 ≤ (s.gpr .esp).toNat) :
    VG.X86.Taint.Wf τF (allocFrame 36 s) := by
  have f := A.1
  refine ⟨fun h => absurd rfl h, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ => ⟨?_, fun r hr => ?_⟩, fun _ h => (List.not_mem_nil h).elim, ?_, fun p hp => ?_, fun h => absurd h (by decide)⟩
  · show _ + 36 + 28 ≤ _
    rw [allocFrame_esp, sub_toNat low]; omega_using [f]
  · rw [show VG.X86.Taint.depth τF.stk = 36 + 0 from rfl, argByte_alloc low, VG.X86.Taint.argByte, BitVec.add_zero]
    rw [allocFrame_wr, List.mem_cons] at hr
    rcases hr with rfl | hr
    · rw [VG.X86.Taint.sub_setWidth low]
      exact (Offset.base_disjoint_below _ (by decide)).symm.symm
    · exact A.2 r hr
  · show _ + 36 < _
    rw [allocFrame_esp, sub_toNat low]; omega_using []
  · simp only [τF, VG.X86.Taint.frameList, List.mem_singleton] at hp
    subst hp
    simp only [allocFrame_wr, allocFrame_esp, List.getElem?_cons_zero, addr, BitVec.add_zero]

theorem agreeF {s₁ s₂ : State} (h₁ : PcIn base bytes len args s₁) (h₂ : PcIn base bytes len args s₂)
    (A₁ : ArgsOk s₁) (A₂ : ArgsOk s₂) (sp : s₁.gpr .esp = s₂.gpr .esp) (low : 36 ≤ (s₁.gpr .esp).toNat) :
    VG.X86.Taint.Agree τF (allocFrame 36 s₁) (allocFrame 36 s₂) := by
  have G := agreeA h₁ h₂ A₁ A₂ sp
  have low₂ : 36 ≤ (s₂.gpr .esp).toNat := sp ▸ low
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun h => absurd rfl h, τF_wf A₁ low, τF_wf A₂ low₂,
    VG.X86.Taint.slotsOk_empty, VG.X86.Taint.slotsAgree_empty, fun _ => by simp only [allocFrame_esp, sp],
    fun k h4 hk => ?_⟩
  · simp only [τF, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [allocFrame_gpr _ _ (by decide), allocFrame_gpr _ _ (by decide)]
      exact G.rf.1 _ (by simp [τA])
    · simp only [allocFrame_esp, sp]
  · rw [show VG.X86.Taint.depth τF.stk = 36 from rfl, argByte_alloc low, argByte_alloc low₂, allocFrame_mem,
      allocFrame_mem]
    have := G.argMem k h4 hk
    rwa [show VG.X86.Taint.depth τA.stk = 0 from rfl, Nat.zero_add] at this

theorem taint_both {P F : State → Prop} {c : Prog isa}
    (hag : ∀ s t, P s → P t → VG.X86.Taint.Agree τA s t)
    (hc : VG.Taint.Hint VG.X86.Taint.T) (hT : (VG.Taint.check taint τA c hc).isSome = true)
    (hw : ∀ s, P s → WP isa c s F) : RelCT isa (Both P) c (Both F) :=
  relCT_both (RelCT.taint (A := taint) τA (fun s t h => hag s t h.1 h.2) hT) hw

/-- What the square needs of a run: `PcIn`, the room for calls, the modulus `M`, its inverse and number 4
below it. -/
structure Ready (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (M : Nat) (s : State) : Prop where
  pi : PcIn base bytes len args s
  room : CallRoom (s.gpr .esp) base bytes
  top : (s.gpr .esp).toNat + 28 ≤ 2 ^ 32
  mod : val32 s.mem base numOff (nw len) = M
  inv : (M * w32 s.mem base invOff + 1) % 2 ^ 32 = 0
  lt : val32 s.mem base (numAt len 4) (nw len) < M

/-- What a run of the square needs: `Ready`, the arguments apart and `esp`. -/
def MulIn (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (s : State) : Prop :=
  (∃ M, Ready base bytes len args M s) ∧ ArgsOk s ∧ s.gpr .esp = sp

/-- The state of the call: the callee's precondition, its arguments and the regions it is given. -/
def CallOk (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (g : State) : Prop :=
  (Proof.Rsa.MontMul.mulContract abi 56).pre (calleeOf g base bytes) ∧ g.gpr .esp = sp - BitVec.ofNat 32 36 ∧
    (∀ i < 9, arg (calleeOf g base bytes) i = callArg (BitVec.ofNat 32 base.toNat) (args 5)
      (Spec.Rsa.modulusWords len) numOff invOff (numAt len 5) (numAt len 4) (numAt len 4) (numAt len 4) i) ∧
    (⟨(g.gpr .esp).setWidth 64, 36⟩ : Region) ∈ g.wr ∧ (⟨base, bytes⟩ : Region) ∈ g.wr

theorem mulArgs_call {sp : BitVec 32} {s : State} (I : MulIn base bytes len args sp s) :
    WP isa (.block (mulArgs 4 4 4 5)) (allocFrame 36 s) (CallOk base bytes len args sp) := by
  obtain ⟨⟨M, C⟩, -, hsp⟩ := I
  have h := C.pi
  have R := C.room
  have low := R.low
  have hsp' := (s.gpr .esp).isLt
  have nwr := h.scratch.nowrap
  have fEsp : (allocFrame 36 s).gpr .esp = s.gpr .esp - BitVec.ofNat 32 36 := allocFrame_esp _ _
  refine WP.mono (mulArgs_ok (f := allocFrame 36 s) (len := len) (o := 4) (a := 4) (b := 4) (wl := 5)
    (argAt_alloc h.width) (argAt_alloc (h.stack 5 (by decide)).readSrc) h.upper (by omega_using []) (by omega_using [])
    (by omega_using []) (by rw [fEsp, VG.X86.sub_toNat (by omega_using [low])]; omega_using [])
    (by rw [allocFrame_wr, fEsp]; exact List.mem_cons_self ..)) fun g ⟨Kg, Fg, Rg⟩ => ?_
  have gEsp : g.gpr .esp = s.gpr .esp - BitVec.ofNat 32 36 := by rw [Kg.1 _ (by decide), fEsp]
  have hFg : Frame [below (s.gpr .esp) 36] s.mem g.mem := by
    have := Fg; rwa [fEsp, allocFrame_mem] at this
  have hread : ∀ i < 9, g.mem.readW ((g.gpr .esp).setWidth 64 + BitVec.ofNat 64 (4 * i)) 32 =
      callArg (s.gpr .edi) (args 5) (Spec.Rsa.modulusWords len) numOff invOff (numAt len 5) (numAt len 4)
        (numAt len 4) (numAt len 4) i := by
    intro i hi; rw [Kg.1 _ (by decide), Rg i hi, mulArg_eq, allocFrame_gpr _ _ (by decide)]
  have edi : s.gpr .edi = BitVec.ofNat 32 base.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [h.edi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (h.fits (j := 0) (by decide)).1; have := VG.Proof.Bignum.X86.PublicRt.wb_ge h.lower; omega_arith)]
  refine ⟨callee_pre (callee_abi h.scratch h.hbytes R h.offs gEsp hFg hread (by rw [C.mod]; exact C.inv)
    (by rw [C.mod]; exact C.lt)) R gEsp, by rw [gEsp, hsp], fun i hi => ?_, ?_, ?_⟩
  · rw [callee_arg (base := base) (bytes := bytes) low gEsp hread hi, edi]
  · rw [Kg.2.2, allocFrame_wr, gEsp]; exact List.mem_cons_self ..
  · rw [Kg.2.2, allocFrame_wr]; exact List.mem_cons_of_mem _ h.scratch.wr

theorem mul_relCT (sp : BitVec 32)
    (hT : (VG.Taint.check taint τF (.block (mulArgs 4 4 4 5)) (.block [])).isSome = true) :
    RelCT isa (Both (MulIn base bytes len args sp)) (PublicRt.mul 4 4 4 5) (fun _ _ => True) := by
  unfold PublicRt.mul
  refine RelCT.frameAlloc (R := fun _ _ => True) ?_
  have blk := (RelCT.taint (A := taint) (P := fun f₁ f₂ => ∃ s₁ s₂, Both (MulIn base bytes len args sp) s₁ s₂ ∧
      f₁ = allocFrame 36 s₁ ∧ f₂ = allocFrame 36 s₂) τF (fun _ _ ⟨s₁, s₂, ⟨I₁, I₂⟩, q₁, q₂⟩ => by
        obtain ⟨⟨M₁, C₁⟩, A₁, e₁⟩ := I₁
        obtain ⟨⟨M₂, C₂⟩, A₂, e₂⟩ := I₂
        subst q₁ q₂
        exact agreeF C₁.pi C₂.pi A₁ A₂ (e₁.trans e₂.symm) (by have := C₁.room.low; omega_using [this])) hT).wp
    (F₁ := CallOk base bytes len args sp) (F₂ := CallOk base bytes len args sp)
    (fun _ _ ⟨s₁, s₂, ⟨I₁, I₂⟩, q₁, q₂⟩ => by
      subst q₁ q₂
      exact ⟨mulArgs_call I₁, mulArgs_call I₂⟩)
  refine VG.RelCT.seq blk ?_
  refine RelCT.call (k := Proof.Rsa.MontMul.mulContract abi 56) VG.Proof.Mont.X86.Sse2.at_correct
    VG.Proof.Mont.X86.Sse2.at_constantTime
    [⟨(sp - BitVec.ofNat 32 36).setWidth 64, 36⟩] [⟨base, bytes⟩] ?_
  rintro g₁ g₂ ⟨-, ⟨A₁, sp₁, arg₁, fr₁, sc₁⟩, ⟨A₂, sp₂, arg₂, fr₂, sc₂⟩⟩
  have c₁ := calleeOf_eq (base := base) (bytes := bytes) sp₁
  have c₂ := calleeOf_eq (base := base) (bytes := bytes) sp₂
  rw [sp₁] at fr₁
  rw [sp₂] at fr₂
  refine ⟨c₁ ▸ A₁, c₂ ▸ A₂, ?_, Covers.of_mem fun r hr => ?_, Covers.of_mem fun r hr => ?_,
    Covers.of_mem fun r hr => ?_, Covers.of_mem fun r hr => ?_, by rw [sp₁, sp₂]⟩
  · rw [← c₁, ← c₂]
    refine rtPub_of ?_ fun i hi => (arg₁ i hi).trans (arg₂ i hi).symm
    simp only [calleeOf, State.withRegions_gpr, State.callEntry_esp, sp₁, sp₂]
  · rcases List.mem_append.mp hr with hr | hr <;> rw [List.mem_singleton.mp hr]
    · exact List.mem_append_right _ fr₁
    · exact List.mem_append_right _ sc₁
  · rw [List.mem_singleton.mp hr]; exact sc₁
  · rcases List.mem_append.mp hr with hr | hr <;> rw [List.mem_singleton.mp hr]
    · exact List.mem_append_right _ fr₂
    · exact List.mem_append_right _ sc₂
  · rw [List.mem_singleton.mp hr]; exact sc₂

end

end VG.Proof.Bignum.X86.PrecomputeRt

end

/-! # The trace of the precomputation's computation, at a run-time width

`finish` and the pieces of `start` but the steps' loop are checked by the
taint analysis (`τA`): the loop, whose count is in the working area, is
related by that count, the same in both runs (`SIn`, `LIn`); the two squares
by `mul_relCT`, from what each run keeps (`MulIn`, `sq_ready`): runs from
states each meeting `CIn` (on permissions narrowed to `pre` and the working
space) leak the same trace (`compute_relCT`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PrecomputeRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86
open VG.Proof.Bignum.X86.PublicRt (Both relCT_both mulFrame_val32 mulFrame_hdr numAt wb nw count1_zf)
open VG.Proof.Bignum.X86.PublicContext (pcStart_ok pcFinish_ok PcStarted pcLoad_ok)

section
variable {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}

/-- What a run of `compute` needs. -/
def CIn (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (s : State) : Prop :=
  PcIn base bytes len args s ∧ CallRoom (s.gpr .esp) base bytes ∧ (s.gpr .esp).toNat + 28 ≤ 2 ^ 32 ∧
    ArgsOk s ∧ s.gpr .esp = sp ∧
    Spec.Rsa.modulusValid (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len)) len = true

/-- What `finish` needs. -/
def FIn (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (s : State) : Prop :=
  PcIn base bytes len args s ∧ ArgsOk s ∧ s.gpr .esp = sp

theorem sq_ready {sp : BitVec 32} {s : State} (I : MulIn base bytes len args sp s) :
    WP isa (PublicRt.mul 4 4 4 5) s fun u => MulIn base bytes len args sp u ∧ u.gpr .esi = s.gpr .esi := by
  obtain ⟨⟨M, C⟩, A, hsp⟩ := I
  have h := C.pi
  have R := C.room
  have nw' := h.scratch.nowrap
  have f5 := (h.fits (j := 5) (by decide)).2
  have f4 := (h.fits (j := 4) (by decide)).1
  have f0 := (h.fits (j := 0) (by decide)).1
  have wbe := VG.Proof.Bignum.X86.PublicRt.wb_eq len
  refine WP.mono (sq_ok h R (by rw [C.mod]; exact C.inv) (by rw [C.mod]; exact C.lt))
    fun u ⟨cs, rd, wr, F, L, _⟩ => ?_
  have Ku : Keeps [.eax, .ecx, .edx] s u :=
    ⟨fun r hr => cs r (by revert hr; cases r <;> simp [calleeSaved]), rd, wr⟩
  have Fs : Frame [⟨base, bytes⟩, below (s.gpr .esp) 96] s.mem u.mem := F.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Offset.sub_base base (by omega_using [f4])⟩
    · exact ⟨_, List.mem_cons_self .., Offset.sub_base base (by omega_using [f5])⟩
    · exact ⟨_, by simp, fun _ h => h⟩
  have sp' : u.gpr .esp = s.gpr .esp := Ku.1 _ (by decide)
  have Mu : val32 u.mem base numOff (nw len) = M := by
    rw [← C.mod, show numOff = numAt len 0 by simp [numAt]]
    exact mulFrame_val32 R nw' F (.inl (by simp only [numAt]; omega_using [wbe])) (by simp only [numAt]; omega_using [wbe])
      (by simp only [numAt] at f0 ⊢; omega_using [f0, wbe]) f4 f5
  have Iu : w32 u.mem base invOff = w32 s.mem base invOff := by
    unfold w32
    simp only [Mem.readW]
    rw [mulFrame_hdr R nw' F (d := invOff) (k := 4) (by decide) (by simp only [numAt, numOff, invOff] at f0 ⊢; omega_using [f0])
      f4 f5]
  rw [C.mod] at L
  refine ⟨⟨⟨M, h.keepF Ku (by decide) (by decide) R C.top Fs, by rw [sp']; exact R, by rw [sp']; exact C.top, Mu,
    by rw [Iu]; exact C.inv, L⟩, A.keep Ku, sp'.trans hsp⟩, Ku.1 _ (by decide)⟩

theorem squares_relCT (sp : BitVec 32) :
    RelCT isa (Both (MulIn base bytes len args sp)) PrecomputeFn.squares (Both (FIn base bytes len args sp)) := by
  let I : Nat → State → Prop := fun j t => MulIn base bytes len args sp t ∧ (t.gpr .esi).toNat = 2 - j
  have agr : ∀ {j k : Nat} {s t : State}, I j s → I k t → VG.X86.Taint.Agree τA s t :=
    fun ⟨⟨⟨_, C₁⟩, A₁, e₁⟩, _⟩ ⟨⟨⟨_, C₂⟩, A₂, e₂⟩, _⟩ => agreeA C₁.pi C₂.pi A₁ A₂ (e₁.trans e₂.symm)
  unfold PrecomputeFn.squares
  refine VG.RelCT.seq (taint_both (F := I 0) (fun s t ⟨⟨_, C₁⟩, A₁, e₁⟩ ⟨⟨_, C₂⟩, A₂, e₂⟩ =>
    agreeA C₁.pi C₂.pi A₁ A₂ (e₁.trans e₂.symm)) (.block []) (by taint_decide) fun s ⟨⟨M, C⟩, A, e⟩ =>
      wp_movS rfl fun t u _ => WP.block_nil ?_) ?_
  · refine ⟨⟨⟨M, C.pi.keep u.keeps (by decide) (by decide) (by rw [u.mem]; exact Outside.refl _ _ _ _),
      by rw [u.other _ (by decide)]; exact C.room, by rw [u.other _ (by decide)]; exact C.top, by rw [u.mem]; exact C.mod,
      by rw [u.mem]; exact C.inv, by rw [u.mem]; exact C.lt⟩, A.keep u.keeps, by rw [u.other _ (by decide)]; exact e⟩,
      by rw [u.gpr]; rfl⟩
  refine (VG.Proof.Bignum.X86.CrtRt.relCT_countLoop (N := 2) (by decide) I fun j hj => ?_).mono (fun _ _ h => h)
    fun _ _ ⟨⟨⟨⟨_, C₁⟩, A₁, e₁⟩, _⟩, ⟨⟨⟨_, C₂⟩, A₂, e₂⟩, _⟩⟩ => ⟨⟨C₁.pi, A₁, e₁⟩, ⟨C₂.pi, A₂, e₂⟩⟩
  refine VG.RelCT.seq (R := Both (I j)) (relCT_both ((mul_relCT sp (by taint_decide)).mono
    (fun _ _ h => ⟨h.1.1, h.2.1⟩) fun _ _ h => h) fun t ⟨M, e⟩ => WP.mono (sq_ready M) fun u ⟨Mu, eu⟩ =>
      ⟨Mu, by rw [eu]; exact e⟩) ?_
  refine taint_both (fun s t h₁ h₂ => agr h₁ h₂) (.block []) (by taint_decide) fun t ⟨⟨⟨M, C⟩, A, e⟩, n⟩ =>
    wp_subZ rfl fun u uu z => WP.block_nil ?_
  obtain ⟨c₁, c₂⟩ := count1_zf (N := 2) (x := t.gpr .esi) n hj
  exact ⟨⟨⟨⟨M, C.pi.keep uu.keeps (by decide) (by decide) (by rw [uu.mem]; exact Outside.refl _ _ _ _),
    by rw [uu.other _ (by decide)]; exact C.room, by rw [uu.other _ (by decide)]; exact C.top,
    by rw [uu.mem]; exact C.mod, by rw [uu.mem]; exact C.inv, by rw [uu.mem]; exact C.lt⟩, A.keep uu.keeps,
    by rw [uu.other _ (by decide)]; exact e⟩, by rw [uu.gpr]; exact c₁⟩, by rw [z, c₂]⟩

/-- What `run` needs: the modulus and its inverse. -/
def SIn (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (s : State) : Prop :=
  (∃ M, PcIn base bytes len args s ∧ R2Words.ModIn s base len M ∧ (M * w32 s.mem base invOff + 1) % 2 ^ 32 = 0) ∧
    CallRoom (s.gpr .esp) base bytes ∧ (s.gpr .esp).toNat + 28 ≤ 2 ^ 32 ∧ ArgsOk s ∧ s.gpr .esp = sp

/-- What the steps' loop keeps after `j` steps, from the state `s₃` before them. -/
def LIn (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (j : Nat) (u : State) : Prop :=
  ∃ M s₃ z, R2Words.LoopPre s₃ base bytes len args M z ∧ R2Words.StI s₃ base bytes len args M j u ∧
    val32 s₃.mem base (numAt len 0) (nw len) = M ∧
    (∀ o, numAt len 4 + 4 * R2Words.wp len ≤ o → o + 4 ≤ numAt len 5 → (o - numAt len 4) % 4 = 0 →
      w32 s₃.mem base o = 0) ∧
    (M * w32 s₃.mem base invOff + 1) % 2 ^ 32 = 0 ∧ CallRoom (s₃.gpr .esp) base bytes ∧
    (s₃.gpr .esp).toNat + 28 ≤ 2 ^ 32 ∧ ArgsOk s₃ ∧ s₃.gpr .esp = sp

theorem LIn.agree {sp : BitVec 32} {j k : Nat} {u v : State} (h₁ : LIn base bytes len args sp j u)
    (h₂ : LIn base bytes len args sp k v) : VG.X86.Taint.Agree τA u v := by
  obtain ⟨_, _, _, _, I₁, _, _, _, _, _, A₁, e₁⟩ := h₁
  obtain ⟨_, _, _, _, I₂, _, _, _, _, _, A₂, e₂⟩ := h₂
  exact agreeA I₁.pi I₂.pi (A₁.keep I₁.keep) (A₂.keep I₂.keep)
    (((I₁.keep.1 _ (by decide)).trans e₁).trans ((I₂.keep.1 _ (by decide)).trans e₂).symm)

/-- A state of `tail`'s run: `P` of it and of `u`, where the steps ended. -/
def TIn (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (P : State → State → Prop)
    (v : State) : Prop :=
  ∃ u, LIn base bytes len args sp (R2Words.nSteps len) u ∧ PcIn base bytes len args v ∧
    Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] u v ∧ P u v

theorem TIn.agree {sp : BitVec 32} {P Q : State → State → Prop} {v₁ v₂ : State}
    (h₁ : TIn base bytes len args sp P v₁) (h₂ : TIn base bytes len args sp Q v₂) : VG.X86.Taint.Agree τA v₁ v₂ := by
  obtain ⟨u₁, ⟨_, _, _, _, I₁, _, _, _, _, _, A₁, e₁⟩, p₁, K₁, -⟩ := h₁
  obtain ⟨u₂, ⟨_, _, _, _, I₂, _, _, _, _, _, A₂, e₂⟩, p₂, K₂, -⟩ := h₂
  exact agreeA p₁ p₂ ((A₁.keep I₁.keep).keep K₁) ((A₂.keep I₂.keep).keep K₂)
    (((K₁.1 _ (by decide)).trans ((I₁.keep.1 _ (by decide)).trans e₁)).trans
      ((K₂.1 _ (by decide)).trans ((I₂.keep.1 _ (by decide)).trans e₂)).symm)

/-- After `tail`: what the square needs. -/
theorem TIn.mulIn {sp : BitVec 32} {t : State}
    (h : TIn base bytes len args sp (fun u t => R2Words.TailPost u base len t) t) : MulIn base bytes len args sp t := by
  obtain ⟨u, ⟨M, s₃, z, L, I, hM₃, Z₃, inv, R, top, A, e⟩, -, -, P⟩ := h
  obtain ⟨V, Mt, O, K⟩ := (R2Words.fin_parts L I hM₃ Z₃).2 t P
  have h := L.pi
  have nw' := h.scratch.nowrap
  have f0 := (h.fits (j := 0) (by decide)).1
  have e0 : numAt len 0 = 256 := by simp [numAt, numOff]
  have sp' : t.gpr .esp = s₃.gpr .esp := K.1 _ (by decide)
  refine ⟨⟨M, h.keep K (by decide) (by decide) (O.mono (Nat.zero_le _) (by simp only [R2Words.oMask]; omega_using [f0, e0])),
    by rw [sp']; exact R, by rw [sp']; exact top, by rw [show numOff = numAt len 0 by simp [numAt]]; exact Mt, ?_,
    ?_⟩, A.keep K, sp'.trans e⟩
  · rw [O.w32 (.inl (by simp only [invOff, R2Words.oMask]; omega_using [])) (by decide)]; exact inv
  · rw [V]; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) L.hxm)

theorem compute_relCT (sp : BitVec 32) :
    RelCT isa (Both (CIn base bytes len args sp)) PrecomputeFn.compute fun _ _ => True := by
  unfold PrecomputeFn.compute PrecomputeFn.start R2Words.run R2Words.stepLoop
  -- The modulus and its inverse.
  refine VG.RelCT.seq (R := Both (MulIn base bytes len args sp)) (VG.RelCT.seq (taint_both (F := SIn base bytes len args sp)
    (fun _ _ ⟨h₁, _, _, A₁, e₁, _⟩ ⟨h₂, _, _, A₂, e₂, _⟩ => agreeA h₁ h₂ A₁ A₂ (e₁.trans e₂.symm))
    (VG.Taint.hintOf taint τA (.seq (load 0 2 3) (.block (VG.Impl.Mont.X86.Dynamic.setupInverse numOff invOff))))
    (by taint_decide) fun s ⟨h, R, top, A, e, V⟩ => WP.mono (pcLoad_ok h V) fun u L => ?_) ?_) ?_
  · have sp' : u.gpr .esp = s.gpr .esp := L.keep.1 _ (by decide)
    exact ⟨⟨_, L.pi, L.mod, L.inv⟩, by rw [sp']; exact R, by rw [sp']; exact top, A.keep L.keep, sp'.trans e⟩
  -- `prep`.
  · refine VG.RelCT.seq (R := Both (LIn base bytes len args sp 0)) (taint_both (F := LIn base bytes len args sp 0)
      (fun _ _ ⟨⟨_, h₁, _⟩, _, _, A₁, e₁⟩ ⟨⟨_, h₂, _⟩, _, _, A₂, e₂⟩ => agreeA h₁ h₂ A₁ A₂ (e₁.trans e₂.symm))
      (VG.Taint.hintOf taint τA R2Words.prep) (by taint_decide) fun s ⟨⟨M, h, Mo, inv⟩, R, top, A, e⟩ =>
        WP.mono (R2Words.prep_ok h Mo) fun u ⟨s₃, z, L, I₀, N₃, Z₃, O₃, K₃⟩ => ?lin) ?rest
    case lin =>
      have nw' := L.pi.scratch.nowrap
      have dims := L.pi.dimensions
      have f4 := (L.pi.fits (j := 4) (by decide)).1
      have wbe := VG.Proof.Bignum.X86.PublicRt.wb_eq len
      have sp' : s₃.gpr .esp = s.gpr .esp := K₃.1 _ (by decide)
      refine ⟨M, s₃, z, L, I₀, ?_, Z₃, ?_, by rw [sp']; exact R, by rw [sp']; exact top, A.keep K₃, sp'.trans e⟩
      · rw [← Mo.val]; exact val32_congr fun j hj => N₃ _ (by omega_using []) (by simp [numAt, numOff] at *; omega_using [wbe, hj])
      · rw [O₃.w32 (.inl (by simp only [invOff, R2Words.oP]; omega_using [])) (by decide)]; exact inv
    -- The steps' loop, by its count.
    case rest =>
      by_cases hb : 64 ≤ len ∧ len ≤ 1024
      swap
      · exact VG.RelCT.of_false fun _ _ ⟨⟨_, _, _, L, _⟩, _⟩ => hb ⟨L.pi.lower, L.pi.upper⟩
      refine VG.RelCT.seq (R := Both (LIn base bytes len args sp (R2Words.nSteps len)))
        ((VG.Proof.Bignum.X86.CrtRt.relCT_countLoop (N := R2Words.nSteps len) ?_
        (LIn base bytes len args sp) fun j hj => ?_).mono (fun _ _ h => h) fun _ _ h => h) ?_
      · exact R2Words.nSteps_pos hb.1 hb.2
      · refine taint_both (fun _ _ h₁ h₂ => LIn.agree h₁ h₂)
          (VG.Taint.hintOf taint τA (.seq R2Words.step (.block [.mov .eax (.mem (R2Words.hd R2Words.oSteps)),
            .alu .sub .eax (.imm 1), .store (R2Words.hd R2Words.oSteps) .eax])))
          (by taint_decide) fun u ⟨M, s₃, z, L, I, hM₃, Z₃, inv, R, top, A, e⟩ =>
            WP.mono (R2Words.stepIter_ok L hj I) fun v ⟨I', zv⟩ => ⟨⟨M, s₃, z, L, I', hM₃, Z₃, inv, R, top, A, e⟩, zv⟩
      -- `tail`: its count, and its doublings by their count.
      · unfold R2Words.tail
        refine (VG.RelCT.seq (R := Both (TIn base bytes len args sp fun u v =>
            (Spec.Rsa.modulusWords len % 2 = 1 → R2Words.TailI u base bytes len args 0 v) ∧
            (Spec.Rsa.modulusWords len % 2 = 0 → R2Words.TailPost u base len v) ∧
            v.zf = some (decide (Spec.Rsa.modulusWords len % 2 = 0))))
          (taint_both (fun _ _ h₁ h₂ => LIn.agree h₁ h₂) (VG.Taint.hintOf taint τA (.block R2Words.tailHead))
            (by taint_decide) fun u Lu => ?_) (VG.RelCT.ite (Q := Both (TIn base bytes len args sp
              fun u t => R2Words.TailPost u base len t)) ?_ ?_ ?_)).mono (fun _ _ h => h)
          fun _ _ ⟨h₁, h₂⟩ => ⟨h₁.mulIn, h₂.mulIn⟩
        · obtain ⟨_, _, _, L, I, hM₃, Z₃, -⟩ := id Lu
          exact WP.mono (R2Words.tailHead_ok I.pi (R2Words.fin_parts L I hM₃ Z₃).1) fun v ⟨p, K, o, e, zv⟩ =>
            ⟨u, Lu, p, K, o, e, zv⟩
        · rintro v₁ v₂ ⟨⟨_, _, _, _, _, _, z₁⟩, ⟨_, _, _, _, _, _, z₂⟩⟩
          show v₁.zf = v₂.zf
          rw [z₁, z₂]
        -- No doublings.
        · refine (taint_both (P := fun v => TIn base bytes len args sp (fun u v =>
              (Spec.Rsa.modulusWords len % 2 = 1 → R2Words.TailI u base bytes len args 0 v) ∧
              (Spec.Rsa.modulusWords len % 2 = 0 → R2Words.TailPost u base len v) ∧
              v.zf = some (decide (Spec.Rsa.modulusWords len % 2 = 0))) v ∧ Spec.Rsa.modulusWords len % 2 = 0)
            (fun _ _ h₁ h₂ => TIn.agree h₁.1 h₂.1) (VG.Taint.hintOf taint τA (.block ([] : List Instr))) (by taint_decide)
            fun v ⟨⟨u, Lu, p, K, _, e, _⟩, ev⟩ => WP.block_nil ⟨u, Lu, p, K, e ev⟩).mono ?_ fun _ _ h => h
          rintro v₁ v₂ ⟨⟨h₁, h₂⟩, c⟩
          obtain ev : Spec.Rsa.modulusWords len % 2 = 0 := by
            obtain ⟨_, _, _, _, _, _, zv⟩ := h₁
            have c' : v₁.zf = some true := c
            rw [zv] at c'; simpa using c'
          exact ⟨⟨h₁, ev⟩, ⟨h₂, ev⟩⟩
        -- 16 doublings.
        · refine (VG.Proof.Bignum.X86.CrtRt.relCT_countLoop (N := 16) (by decide)
            (fun j v => TIn base bytes len args sp (fun u v => R2Words.TailI u base bytes len args j v) v ∧
              Spec.Rsa.modulusWords len % 2 = 1) fun j hj => ?_).mono ?_ ?_
          · refine taint_both (fun _ _ h₁ h₂ => TIn.agree h₁.1 h₂.1) (VG.Taint.hintOf taint τA R2Words.tailBody)
              (by taint_decide) fun v ⟨⟨u, Lu, _, _, I⟩, od⟩ => ?_
            obtain ⟨_, _, _, L, I₄, hM₃, Z₃, -⟩ := id Lu
            exact WP.mono (R2Words.tailIter_ok I₄.pi (R2Words.fin_parts L I₄ hM₃ Z₃).1 hj I) fun w ⟨I', zw⟩ =>
              ⟨⟨⟨u, Lu, I'.pi, I'.keep, I'⟩, od⟩, zw⟩
          · rintro v₁ v₂ ⟨⟨⟨u₁, L₁, p₁, K₁, o₁, -, z₁⟩, ⟨u₂, L₂, p₂, K₂, o₂, -, -⟩⟩, c⟩
            obtain od : Spec.Rsa.modulusWords len % 2 = 1 := by
              have c' : v₁.zf = some false := c
              rw [z₁] at c'; simp only [Option.some.injEq, decide_eq_false_iff_not] at c'; omega_using [c']
            exact ⟨⟨⟨u₁, L₁, p₁, K₁, o₁ od⟩, od⟩, ⟨⟨u₂, L₂, p₂, K₂, o₂ od⟩, od⟩⟩
          · rintro t₁ t₂ ⟨⟨⟨u₁, L₁, p₁, K₁, I₁⟩, od⟩, ⟨⟨u₂, L₂, p₂, K₂, I₂⟩, -⟩⟩
            exact ⟨⟨u₁, L₁, p₁, K₁, I₁.post od⟩, ⟨u₂, L₂, p₂, K₂, I₂.post od⟩⟩
  refine VG.RelCT.seq (squares_relCT sp) ?_
  exact RelCT.taint (A := taint) τA (fun _ _ ⟨⟨h₁, A₁, e₁⟩, ⟨h₂, A₂, e₂⟩⟩ => agreeA h₁ h₂ A₁ A₂ (e₁.trans e₂.symm))
    (hc := VG.Taint.hintOf taint τA PrecomputeFn.finish) (by taint_decide)

end

end VG.Proof.Bignum.X86.PrecomputeRt

end

/-! ### `Bignum.X86.PrecomputePair`, which only this module used -/

section

/-! # Relate two calls with the same public lengths and pointers -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86

structure PrecomputePair (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (s t : State) : Prop where
  left : PrecomputeInputs base bytes len args s
  right : PrecomputeInputs base bytes len args t
  sp : s.gpr .esp = t.gpr .esp

theorem PrecomputePair.agree {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {s t : State}
    (H : PrecomputePair base bytes len args s t) : VG.X86.Taint.Agree argumentTaint s t := by
  apply agree_regs (rs := [.edi, .esp])
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · apply BitVec.eq_of_toNat_eq
    exact H.left.scratch.edi_toNat.trans H.right.scratch.edi_toNat.symm
  · exact H.sp

theorem PrecomputePair.keep {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {s t u v : State}
    (H : PrecomputePair base bytes len args s t) {regs : List Reg}
    (Ks : Keeps regs s u) (Kt : Keeps regs t v) (di : .edi ∉ regs) (sp : .esp ∉ regs)
    (Os : Outside base 0 bytes s.mem u.mem) (Ot : Outside base 0 bytes t.mem v.mem) :
    PrecomputePair base bytes len args u v :=
  ⟨H.left.keep Ks di sp Os, H.right.keep Kt di sp Ot, (Ks.1 _ sp).trans (H.sp.trans (Kt.1 _ sp).symm)⟩

end VG.Proof.Bignum.X86

end

end

/-! ### `Bignum.X86.PrecomputeCorrect`, which this module and modules that import it used -/

section

/-! # Functional correctness and cdecl preservation of RSA precomputation -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Dsa.X86 (argumentPointer)
open VG.Impl.Bignum.X86 PublicContext

theorem precomputeOperation_ok {s : State} (A : PrecomputeABI s) :
    WP isa PrecomputeFn.code s fun t =>
      (match Spec.Rsa.publicPrecompute (Spec.Rsa.bytesAt s.mem (argumentPointer s 2) (arg s 3).toNat) with
      | some ws => t.gpr .eax = 1 ∧ Spec.Rsa.wordsAt t.mem (argumentPointer s 0) (arg s 1).toNat = ws
      | none => t.gpr .eax = 0 ∧ Spec.Rsa.wordsAt t.mem (argumentPointer s 0) (arg s 1).toNat =
          List.replicate (arg s 1).toNat 0) ∧ abiPreserved s t := by
  refine WP.of_fp (show noFp PrecomputeFn.code = true by lit_decide) ?_
  have low : 16 ≤ (arg s 5).toNat * 8 := by have := A.used; omega_using [this]
  have high : (arg s 5).toNat * 8 ≤ 2 ^ 64 := by have := A.scratchBound; omega_using []
  unfold PrecomputeFn.code
  refine WP.seq (WP.mono (precomputeInstalled_ok A) fun u ⟨I, S, K, O⟩ => ?_)
  refine WP.seq (WP.mono (precomputeBody_ok I) fun v ⟨⟨V, F⟩, Kv⟩ => ?_)
  have espu : u.gpr .esp = s.gpr .esp := K.1 _ (by decide)
  have slot : (⟨addr (u.gpr .esp) 8, 4⟩ : Region).Disjoint
      ⟨argumentPointer s 4, (arg s 5).toNat * 8⟩ := (I.stack 1 (by decide)).stack.apart
  rw [espu] at F slot
  have Saved : VG.X86.Spill.Saved v.mem (off (argumentPointer s 4)) s.gpr PublicFn.savedRegisters := by
    intro p hp
    have B : p.2 + 4 ≤ 16 := by
      simp only [PublicFn.savedRegisters, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    refine (F.readW (r := ⟨argumentPointer s 4, 16⟩) (Offset.contains_base _ B (by omega_using [B])) ?_ (by decide)).trans
      (S p hp)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Offset.base_disjoint _ (Nat.le_refl 16) (by omega_using [])
    · exact I.outApart.sub_left (Region.sub_prefix (by omega_using [low]))
    · have := I.room.apart; rw [espu] at this; exact (this.sub_right (Region.sub_prefix (by omega_using [low]))).symm
    · exact (slot.sub_right (Region.sub_prefix (by omega_using [low]))).symm
  have Ret : v.mem.readW ((s.gpr .esp).setWidth 64) 32 =
      s.mem.readW ((s.gpr .esp).setWidth 64) 32 := by
    have Start := outside_frame O (by omega_using [])
    simp only [BitVec.add_zero] at Start
    have hlow := A.stackLow
    have hb := A.stackBound
    rw [F.readW (Region.contains_self _ 4) ?_ (by decide)]
    · refine Start.readW (Region.contains_self _ 4) ?_ (by decide)
      intro r hr
      rw [List.mem_singleton.mp hr]
      exact A.retScratch
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact A.retScratch.sub_right (Offset.sub_base _ (by omega_using [low]))
    · rw [← A.outputBytes]; exact A.retOut
    · exact VG.Proof.Bignum.X86.PublicRt.ret_below hlow
    · have e : addr (s.gpr .esp) 8 = (s.gpr .esp).setWidth 64 + BitVec.ofNat 64 8 := addr_eq (by omega_using [hb])
      rw [e]
      exact Offset.base_disjoint _ (by decide) (by omega_using [])
  refine WP.mono (entryRestore_ok (I.scratch.of_keeps Kv (by decide) (by decide)) low Saved) fun t R hbp => ?_
  refine ⟨?_, publicRestored_abi R ((Kv.1 _ (by decide)).trans (K.1 _ (by decide))) hbp Ret⟩
  rw [R.mem, R.other .eax (by decide), A.preLength]
  have N := scratch_bytes O (by have := A.lengths.2; omega_using []) A.nScratch
  change (match Spec.Rsa.publicPrecompute (Spec.Rsa.bytesAt u.mem (argumentPointer s 2) (arg s 3).toNat) with
    | some ws => v.gpr .eax = 1 ∧ Spec.Rsa.wordsAt v.mem (argumentPointer s 0) (2 * Spec.Rsa.modulusWords (arg s 3).toNat) = ws
    | none => v.gpr .eax = 0 ∧ Spec.Rsa.wordsAt v.mem (argumentPointer s 0) (2 * Spec.Rsa.modulusWords (arg s 3).toNat) =
        List.replicate (2 * Spec.Rsa.modulusWords (arg s 3).toNat) 0) at V
  rw [N] at V
  exact V

theorem precomputeCorrect (s : State) (h : (Spec.Rsa.publicPrecomputeContract abi 96).pre s) :
    ∃ trace t, Exec isa PrecomputeFn.code s trace t ∧ abiPreserved s t ∧
      (Spec.Rsa.publicPrecomputeContract abi 96).post s t := by
  obtain ⟨trace, t, E, V, A⟩ := precomputeOperation_ok (precomputeABI_of h)
  refine ⟨trace, t, E, A, ?_⟩
  sig_post [Spec.Rsa.publicPrecomputeContract, Spec.Rsa.publicPrecomputeSig, abi, argSlots, argVal, argBytes]
  rw [BitVec.setWidth_append_eq_right]
  exact V

end VG.Proof.Bignum.X86

end

end

/-! ### `Bignum.X86.PrecomputeObservations`, which this module and modules that import it used -/

section

/-! # The shared contract exposes only call geometry and the public modulus -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86
open VG.Proof.Dsa.X86 (argumentPointer)

theorem precomputeArguments {s t : State} (H : (Spec.Rsa.publicPrecomputeContract abi 96).pub s t) :
    s.gpr .esp = t.gpr .esp ∧ ∀ i < 6, arg s i = arg t i := by
  sig_pub [Spec.Rsa.publicPrecomputeContract, Spec.Rsa.publicPrecomputeSig, abi, argSlots, argVal, argBytes] at H
  sig_split H
  constructor
  · assumption
  · intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega_using [hi]
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption

theorem precomputeModulusLeak {s t : State} (H : (Spec.Rsa.publicPrecomputeContract abi 96).pub s t) :
    (Spec.Rsa.bytesAt s.mem (argumentPointer s 2) (arg s 3).toNat).map (·.toNat) =
      (Spec.Rsa.bytesAt t.mem (argumentPointer t 2) (arg t 3).toNat).map (·.toNat) := by
  sig_pub [Spec.Rsa.publicPrecomputeContract, Spec.Rsa.publicPrecomputeSig, abi, argSlots, argVal, argBytes] at H
  exact H.2.1

theorem precomputeModulusBytes {s t : State} (H : (Spec.Rsa.publicPrecomputeContract abi 96).pub s t) :
    Spec.Rsa.bytesAt s.mem (argumentPointer s 2) (arg s 3).toNat =
      Spec.Rsa.bytesAt t.mem (argumentPointer t 2) (arg t 3).toNat :=
  (List.map_inj_right (fun _ _ h => BitVec.eq_of_toNat_eq h)).mp (precomputeModulusLeak H)

end VG.Proof.Bignum.X86

end

end

/-! ### `Bignum.X86.PrecomputeOperationTiming`, which this module and modules that import it used -/

section

/-! ### `Bignum.X86.PrecomputeArgumentsEq`, which this module and modules that import it used -/

section

/-! # Only six signature arguments determine precomputation resources -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86

theorem PrecomputeInputs.argsEq {base : Addr} {bytes len : Nat} {args other : Nat → BitVec 32} {s : State}
    (H : PrecomputeInputs base bytes len args s) (eq : ∀ i < 6, args i = other i) :
    PrecomputeInputs base bytes len other s := by
  have H0 := eq 0 (by decide)
  have H1 := eq 1 (by decide)
  have H2 := eq 2 (by decide)
  have H3 := eq 3 (by decide)
  have H4 := eq 4 (by decide)
  have H5 := eq 5 (by decide)
  refine ⟨H.scratch, H.lower, H.upper, H.space, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, H.room, H.top,
    by rw [← H4]; exact H.hbase, by rw [← H5]; exact H.hbytes, H.argWrite, by rw [← H2]; exact H.nArg, by rw [← H0]; exact H.outArgs, H.spScratch,
    by rw [← H0]; exact H.spOut⟩
  · intro i hi; rw [← eq i hi]; exact H.stack i hi
  · rw [← H1]; exact H.preLen
  · rw [← H3]; exact H.nLen
  · rw [← H0]; exact H.outFit
  · rw [← H2]; exact H.nFit
  · rw [← H0]; exact H.outWrite
  · rw [← H2]; exact H.nRead
  · rw [← H0]; exact H.outApart
  · rw [← H2]; exact H.nApart

end VG.Proof.Bignum.X86

end

end

/-! ### `Bignum.X86.PrecomputeEntryTiming`, which this module and modules that import it used -/

section

/-! # Saving and restoring registers has a trace fixed by public addresses -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Impl.Bignum.X86 VG.Proof.Dsa.X86 VG.Proof.Mont.X86.Dynamic

theorem precomputeEntry_relCT :
    RelCT isa (fun s t => s.gpr .esp = t.gpr .esp ∧ stackValue s 4 = stackValue t 4 ∧
      readSrc s (.mem (PublicFn.argument 4)) = some (stackValue s 4) ∧
      readSrc t (.mem (PublicFn.argument 4)) = some (stackValue t 4))
      (.block PrecomputeFn.entry) (VG.X86.Taint.Agree argumentTaint) := by
  unfold PrecomputeFn.entry
  rw [List.append_assoc]
  apply VG.RelCT.block_append
  exact VG.RelCT.seq (scratchArgument_relCT 4)
    (checkedProgramChange (τ' := { argumentTaint with regs := .ofList [.esp, .edi, .eax] })
      (hint := .block []) (by kernel_rfl) (by kernel_rfl))

end VG.Proof.Bignum.X86

end

end

/-! ### `Bignum.X86.PrecomputeBodyTiming`, which this module and modules that import it used -/

section

/-! ### `Bignum.X86.PrecomputeFailureTiming`, which this module and modules that import it used -/

section

/-! # Invalid public keys clear a public-length output with a fixed trace -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Impl.Bignum.X86 VG.Proof.Dsa.X86

theorem precomputeFailure_relCT (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) :
    RelCT isa (PrecomputePair base bytes len args) PrecomputeFn.failure (fun _ _ => True) := by
  have Zero : RelCT isa (VG.X86.Taint.Agree loadTaint) (.block [.alu .add .ecx (.reg .ecx), .alu .add .ecx (.reg .ecx),
        .alu .add .ecx (.reg .ecx), .mov .eax (.imm 0)])
      (VG.X86.Taint.Agree loadTaint) := checkedProgramChange (hint := .block []) rfl rfl
  have Head := VG.RelCT.block_append (VG.RelCT.seq (loadArguments_relCT 0 1 (args 0) (args 1)) Zero)
  have Loop : RelCT isa (VG.X86.Taint.Agree loadTaint) (.loop (.block PublicFn.clearStep) .ne)
      (fun _ _ => True) := by
    apply RelCT.taint (A := taint) loadTaint (fun _ _ h => h)
      (hc := VG.Taint.hintOf taint loadTaint (.loop (.block PublicFn.clearStep) .ne))
    rfl
  apply (VG.RelCT.seq Head Loop).mono
  · intro s t H
    exact ⟨H.agree, (H.left.stack 0 (by decide)).readSrc, (H.right.stack 0 (by decide)).readSrc,
      (H.left.stack 1 (by decide)).readSrc, (H.right.stack 1 (by decide)).readSrc⟩
  · exact fun _ _ h => h

end VG.Proof.Bignum.X86

end

end

/-! ### `Bignum.X86.PrecomputeValidTiming`, which this module and modules that import it used -/

section

/-! # The precomputation of a valid modulus leaks only the public lengths and pointers

Argument 1's overwrite is checked by the taint analysis; the computation
after it is related on states whose permissions are narrowed to `pre` and
the working space (`compute_relCT`), and the runs from the states
themselves leak the same traces (`relCT_narrow`).
-/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Impl.Bignum.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Dsa.X86
open VG.Proof.Bignum.X86.PrecomputeRt
open VG.Proof.Bignum.X86.PublicRt (wb Both)
open VG.Proof.Bignum.X86.PublicContext (pcArgs pcSetWidth_ok pcCompute_ok pcBytesAt_frame)

def PrecomputeValidPair (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (s t : State) : Prop :=
  PrecomputePair base bytes len args s t ∧
    Spec.Rsa.modulusValid (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len)) len = true ∧
    Spec.Rsa.modulusValid (Spec.Rsa.os2ip (Spec.Rsa.bytesAt t.mem (byteAddr (args 2)) len)) len = true ∧
    Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len = Spec.Rsa.bytesAt t.mem (byteAddr (args 2)) len

section
variable {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}

/-- The permissions of `compute`'s narrowed runs: everything readable, `pre` and the working space
writable. -/
abbrev pcNarrowW (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) : List Region :=
  [⟨byteAddr (args 0), 2 * wb len⟩, ⟨base, bytes⟩]

theorem narrow_pcIn {s : State} (h : PcIn base bytes len args s) :
    PcIn base bytes len args (s.withRegions (s.rd ++ s.wr) (pcNarrowW base bytes len args)) := by
  refine ⟨⟨h.scratch.edi, by simp, h.scratch.nowrap, h.scratch.stk⟩, h.lower, h.upper, h.space,
    fun i hi => ⟨⟨?_, (h.stack i hi).stack.apart⟩, (h.stack i hi).value⟩, h.wLen, h.nLen, h.hbase, h.hbytes,
    h.outFit, h.nFit, ⟨_, List.mem_cons_self .., Region.contains_self _ _⟩, ?_, h.outApart, h.nApart, h.outArgs⟩
  · obtain ⟨r, hr, hc⟩ := (h.stack i hi).stack.read
    exact ⟨r, List.mem_append_left _ hr, hc⟩
  · obtain ⟨r, hr, hc⟩ := h.nRead; exact ⟨r, List.mem_append_left _ hr, hc⟩

/-- What the runs of `compute` from the states themselves need. -/
def PcAt (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (s : State) : Prop :=
  PcIn base bytes len args s ∧ CallRoom (s.gpr .esp) base bytes ∧ (s.gpr .esp).toNat + 28 ≤ 2 ^ 32 ∧
    s.gpr .esp = sp ∧
    Spec.Rsa.modulusValid (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len)) len = true ∧
    Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 28⟩ ⟨byteAddr (args 0), 2 * wb len⟩ ∧
    Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 28⟩ ⟨base, bytes⟩

theorem compute_narrow_relCT (sp : BitVec 32) :
    RelCT isa (Both (PcAt base bytes len args sp)) PrecomputeFn.compute fun _ _ => True := by
  have narrow : ∀ {s : State}, PcAt base bytes len args sp s →
      CIn base bytes len args sp (s.withRegions (s.rd ++ s.wr) (pcNarrowW base bytes len args)) := by
    intro s ⟨h, R, top, e, V, Do, Ds⟩
    refine ⟨narrow_pcIn h, R, top, ⟨top, fun r hr => ?_⟩, e, V⟩
    simp only [State.withRegions, pcNarrowW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Do
    · exact Ds
  refine VG.Proof.Bignum.X86.PublicRt.relCT_narrow (Pn := Both (CIn base bytes len args sp))
    (fun s => s.rd ++ s.wr) (fun _ => pcNarrowW base bytes len args) (fun s₁ s₂ ⟨S₁, S₂⟩ => ?_) (compute_relCT sp)
  have cov : ∀ {s : State}, PcAt base bytes len args sp s → Covers (pcNarrowW base bytes len args) s.wr := by
    intro s S
    rintro a n ⟨r, hr, hc⟩
    simp only [pcNarrowW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Covers.one S.1.outWrite a n ⟨_, List.mem_singleton_self _, hc⟩
    · exact ⟨_, S.1.scratch.wr, hc⟩
  have wp : ∀ {s : State}, PcAt base bytes len args sp s →
      ∃ F, WP isa PrecomputeFn.compute (s.withRegions (s.rd ++ s.wr) (pcNarrowW base bytes len args)) F := by
    intro s S
    obtain ⟨h, R, top, _, _, V⟩ := narrow S
    exact ⟨_, pcCompute_ok h R top V⟩
  exact ⟨Covers.append_left (Covers.refl _) (Covers.right (cov S₁)), cov S₁,
    Covers.append_left (Covers.refl _) (Covers.right (cov S₂)), cov S₂, wp S₁, wp S₂, narrow S₁, narrow S₂⟩

theorem pcAt_of {s u : State} (h : PrecomputeInputs base bytes len args s)
    (valid : Spec.Rsa.modulusValid (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len)) len = true)
    (P : PcIn base bytes len (pcArgs len args) u) (F : Frame [⟨addr (s.gpr .esp) 8, 4⟩] s.mem u.mem)
    (K : Keeps [.eax] s u) : PcAt base bytes len (pcArgs len args) (s.gpr .esp) u := by
  have esp : u.gpr .esp = s.gpr .esp := K.1 _ (by decide)
  have a0 : pcArgs len args 0 = args 0 := by simp [pcArgs]
  have a2 : pcArgs len args 2 = args 2 := by simp [pcArgs]
  have W : 2 * wb len = 16 * Spec.Rsa.modulusWords len := by simp only [wb]; omega_using []
  have N : Spec.Rsa.bytesAt u.mem (byteAddr (args 2)) len = Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len := by
    refine pcBytesAt_frame F (fun r hr => ?_) (by have := h.upper; omega_using [this])
    rw [List.mem_singleton.mp hr]
    have := h.nArg
    simpa only [stackAddress] using this
  refine ⟨P, by rw [esp]; exact h.room, by rw [esp]; exact h.top, esp, by rw [a2, N]; exact valid,
    by rw [esp, a0, W]; exact h.spOut, by rw [esp]; exact h.spScratch⟩

end

theorem precomputeValid_relCT (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) :
    RelCT isa (PrecomputeValidPair base bytes len args) PrecomputeFn.valid (fun _ _ => True) := by
  intro s t tr ur sf tf H E F
  unfold PrecomputeFn.valid at E F
  cases E with
  | @seq _ _ _ u _ _ _ E1 E2 =>
    cases F with
    | @seq _ _ _ v _ _ _ F1 F2 =>
      have CT : RelCT isa (VG.X86.Taint.Agree argumentTaint) (.block PrecomputeFn.setWidth)
          (VG.X86.Taint.Agree argumentTaint) := checkedProgramChange (hint := .block []) rfl rfl
      have T1 := (CT _ _ _ _ _ _ H.1.agree E1 F1).1
      obtain ⟨Pu, Fu, Ku⟩ := wp_result (pcSetWidth_ok H.1.left) E1
      obtain ⟨Pv, Fv, Kv⟩ := wp_result (pcSetWidth_ok H.1.right) F1
      have Cu := pcAt_of H.1.left H.2.1 Pu Fu Ku
      have Cv := pcAt_of H.1.right H.2.2.1 Pv Fv Kv
      rw [← H.1.sp] at Cv
      have T2 := (compute_narrow_relCT (s.gpr .esp) _ _ _ _ _ _ ⟨Cu, Cv⟩ E2 F2).1
      exact ⟨by rw [T1, T2], trivial⟩

end VG.Proof.Bignum.X86

end

end

/-! ### `Bignum.X86.PrecomputeModulusTiming`, which this module and modules that import it used -/

section

/-! # Loading and validating the public modulus preserves all call inputs -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Impl.Bignum.X86 VG.Proof.Mont.X86 VG.Proof.Dsa.X86

theorem precomputeModulus_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (H : PrecomputeInputs base bytes len args s) :
    WP isa (.seq (.block PublicFn.modulusArgs) (.block modulusCheck)) s fun t =>
      t.zf = some (Spec.Rsa.modulusValid (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len)) len) ∧
      t.mem = s.mem ∧ Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  refine WP.seq (WP.mono (argumentPair_ok (c := BitVec.ofNat 32 len) (by decide) (by decide)
    (H.stack 2 (by decide)).readSrc (by rw [← H.nLen]; exact (H.stack 3 (by decide)).readSrc))
    fun u ⟨P, C, M, K⟩ => ?_)
  refine WP.mono (modulusCheck_ok u H.lower H.upper (by rw [P]; exact H.nFit)
    (by rw [P, K.2.1, K.2.2]; exact H.nRead) C) fun t ⟨Z, Mt, Kt⟩ => ?_
  rw [P, M] at Z
  exact ⟨Z, Mt.trans M, (K.mono (by decide)).trans (Kt.mono (by decide))⟩

theorem precomputeModulus_relCT (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) :
    RelCT isa (PrecomputePair base bytes len args) (.seq (.block PublicFn.modulusArgs) (.block modulusCheck))
      (fun _ _ => True) := by
  have Check : RelCT isa (VG.X86.Taint.Agree loadTaint) (.block modulusCheck) (fun _ _ => True) := by
    apply RelCT.taint (A := taint) loadTaint (fun _ _ h => h) (hc := .block [])
    rfl
  apply (VG.RelCT.seq (loadArguments_relCT 2 3 (args 2) (args 3)) Check).mono
  · intro s t H
    exact ⟨H.agree, (H.left.stack 2 (by decide)).readSrc, (H.right.stack 2 (by decide)).readSrc,
      (H.left.stack 3 (by decide)).readSrc, (H.right.stack 3 (by decide)).readSrc⟩
  · exact fun _ _ h => h

end VG.Proof.Bignum.X86

end

end

/-! # Checked public RSA branches only on public key validation -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Impl.Bignum.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Dsa.X86

theorem precomputeBody_relCT (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) :
    RelCT isa (fun s t => PrecomputePair base bytes len args s t ∧
      Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len = Spec.Rsa.bytesAt t.mem (byteAddr (args 2)) len)
      PrecomputeFn.body (fun _ _ => True) := by
  let R := fun s t => PrecomputePair base bytes len args s t ∧
    ∃ b : Bool, s.zf = some b ∧ t.zf = some b ∧ (b = true → PrecomputeValidPair base bytes len args s t)
  have Branch : RelCT isa R (.ite .e PrecomputeFn.valid PrecomputeFn.failure) (fun _ _ => True) := by
    apply VG.RelCT.ite (M := isa) (c := .e) (P := R)
    · intro s t ⟨_, b, Zs, Zt, _⟩
      exact Zs.trans Zt.symm
    · intro s t tr ur sf tf ⟨H, Z⟩ E F
      obtain ⟨b, Zs, _, Valid⟩ := H.2
      have B : b = true := by
        change s.zf = some true at Z
        exact Option.some.inj (Zs.symm.trans Z)
      exact ⟨(precomputeValid_relCT base bytes len args _ _ _ _ _ _ (Valid B) E F).1, trivial⟩
    · exact (precomputeFailure_relCT base bytes len args).mono (fun _ _ H => H.1.1) (fun _ _ h => h)
  apply VG.RelCT.assoc
  intro s t tr ur sf tf ⟨H, N⟩ E F
  cases E with
  | @seq _ _ _ u _ _ _ E1 E2 =>
    cases F with
    | @seq _ _ _ v _ _ _ F1 F2 =>
      have T1 := (precomputeModulus_relCT base bytes len args _ _ _ _ _ _ H E1 F1).1
      obtain ⟨Zs, Ms, Ks⟩ := wp_result (precomputeModulus_ok H.left) E1
      obtain ⟨Zt, Mt, Kt⟩ := wp_result (precomputeModulus_ok H.right) F1
      have Next := H.keep Ks Kt (by decide) (by decide)
        (by rw [Ms]; exact Outside.refl _ _ _ _) (by rw [Mt]; exact Outside.refl _ _ _ _)
      have Relation : R u v := by
        refine ⟨Next, _, Zs, ?_, ?_⟩
        · rw [N]; exact Zt
        · intro V
          refine ⟨Next, ?_, ?_, ?_⟩
          · rw [Ms]; exact V
          · rw [Mt, ← N]; exact V
          · rw [Ms,Mt];exact N
      have T2 := (Branch _ _ _ _ _ _ Relation E2 F2).1
      exact ⟨by rw [T1, T2], trivial⟩

end VG.Proof.Bignum.X86

end

end

/-! # The cdecl checked-public operation leaks only its public key and geometry -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Impl.Bignum.X86 VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Dsa.X86 (argumentPointer wp_result)

theorem precomputeOperation_trace {s t : State} (A : PrecomputeABI s) (B : PrecomputeABI t)
    (args : ∀ i < 6, arg s i = arg t i) (SP : s.gpr .esp = t.gpr .esp)
    (N : Spec.Rsa.bytesAt s.mem (argumentPointer s 2) (arg s 3).toNat =
      Spec.Rsa.bytesAt t.mem (argumentPointer t 2) (arg t 3).toNat)
    {tr ur : List Leak} {sf tf : State}
    (E : Exec isa PrecomputeFn.code s tr sf) (F : Exec isa PrecomputeFn.code t ur tf) : tr = ur := by
  have A2 := args 2 (by decide)
  have A3 := args 3 (by decide)
  have A4 := args 4 (by decide)
  have A5 := args 5 (by decide)
  cases E with
  | @seq _ _ _ u _ _ _ E1 Erest =>
    cases F with
    | @seq _ _ _ v _ _ _ F1 Frest =>
      have T1 := (precomputeEntry_relCT _ _ _ _ _ _
        ⟨SP, A4, (A.stackArgument (by decide : 4 < 6)).readSrc,
          (B.stackArgument (by decide : 4 < 6)).readSrc⟩ E1 F1).1
      obtain ⟨Is, _, Ks, Os⟩ := wp_result (precomputeInstalled_ok A) E1
      obtain ⟨It, _, Kt, Ot⟩ := wp_result (precomputeInstalled_ok B) F1
      have Iv : PrecomputeInputs (argumentPointer s 4) ((arg s 5).toNat * 8) (arg s 3).toNat (arg s) v := by
        have J := It.argsEq (fun i hi => (args i hi).symm)
        simpa only [argumentPointer, ← A4, ← A5, ← A3] using J
      have Ov : VG.Proof.Mont.Outside (argumentPointer s 4) 0 ((arg s 5).toNat * 8) t.mem v.mem := by
        simpa only [argumentPointer, ← A4, ← A5] using Ot
      have Pair : PrecomputePair (argumentPointer s 4) ((arg s 5).toNat * 8) (arg s 3).toNat (arg s) u v :=
        ⟨Is, Iv, (Ks.1 _ (by decide)).trans (SP.trans (Kt.1 _ (by decide)).symm)⟩
      have Ns := scratch_bytes Os (by have := A.lengths.2; omega_using []) Is.nApart
      have Nt := scratch_bytes Ov (by have := A.lengths.2; omega_using []) Iv.nApart
      have NN : Spec.Rsa.bytesAt u.mem (byteAddr (arg s 2)) (arg s 3).toNat =
          Spec.Rsa.bytesAt v.mem (byteAddr (arg s 2)) (arg s 3).toNat := by
        rw [Ns, Nt]
        simpa only [argumentPointer, byteAddr, ← A2, ← A3] using N
      cases Erest with
      | @seq _ _ _ w _ _ _ E2 E3 =>
        cases Frest with
        | @seq _ _ _ z _ _ _ F2 F3 =>
          have T2 := (precomputeBody_relCT _ _ _ _ _ _ _ _ _ _ ⟨Pair, NN⟩ E2 F2).1
          obtain ⟨_, Ksu⟩ := wp_result (PublicContext.precomputeBody_ok Is) E2
          obtain ⟨_, Ktv⟩ := wp_result (PublicContext.precomputeBody_ok Iv) F2
          have Agree : VG.X86.Taint.Agree (VG.Proof.Mont.X86.Dynamic.workspaceTaint false) w z :=
            agree_regs (by
              intro r hr
              obtain rfl := List.mem_singleton.mp hr
              rw [Ksu.1 _ (by decide), Ktv.1 _ (by decide)]
              exact Pair.agree.rf.1 _ (by decide))
          have T3 := (publicRestore_relCT _ _ _ _ _ _ Agree E3 F3).1
          rw [T1, T2, T3]

end VG.Proof.Bignum.X86

end

end

/-! # Complete i686 certificate for public RSA precomputation -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Impl.Bignum.X86

theorem precomputeConstantTime : ConstantTime isa (Spec.Rsa.publicPrecomputeContract abi 96).pre
    (Spec.Rsa.publicPrecomputeContract abi 96).pub PrecomputeFn.code := by
  intro s t tr ur sf tf S T H E F
  have Args := precomputeArguments H
  exact precomputeOperation_trace (precomputeABI_of S) (precomputeABI_of T) Args.2 Args.1
    (precomputeModulusBytes H) E F

/-- Disjoint buffers for a 512-bit modulus, rejected because its bytes are zero. -/
def precomputeSatState : State where
  gpr r := if r = .esp then 0x20000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x20005 then 16 else if a = 0x20008 then 16 else if a = 0x2000d then 32
    else if a = 0x20010 then 64 else if a = 0x20015 then 128 else if a = 0x20018 then 128 else 0
  rd := [⟨0x2000, 64⟩]
  wr := [⟨0x1000, 128⟩, ⟨0x8000, 1024⟩, ⟨0x20004, 24⟩]

theorem precomputeSatisfiable : ∃ s, (Spec.Rsa.publicPrecomputeContract abi 96).pre s := by
  have a0 : arg precomputeSatState 0 = 4096 := by decide
  have a1 : arg precomputeSatState 1 = 16 := by decide
  have a2 : arg precomputeSatState 2 = 8192 := by decide
  have a3 : arg precomputeSatState 3 = 64 := by decide
  have a4 : arg precomputeSatState 4 = 32768 := by decide
  have a5 : arg precomputeSatState 5 = 128 := by decide
  have e : argAddr precomputeSatState 0 = 0x20004 := by decide
  have esp : precomputeSatState.gpr .esp = 0x20000 := rfl
  sig_implies_sat [Spec.Rsa.publicPrecomputeContract, Spec.Rsa.publicPrecomputeSig, abi, argSlots, argVal, argBytes, stackBelow]
    [a0, a1, a2, a3, a4, a5, e, esp, precomputeSatState, Spec.Rsa.lenValid,
      Spec.Rsa.publicScratchWords, Spec.Rsa.precomputedWords, Spec.Rsa.modulusWords] using precomputeSatState

theorem precompute_verified : Verified target PrecomputeFn.code (Spec.Rsa.publicPrecomputeContract abi 96) :=
  ⟨precomputeCorrect, precomputeConstantTime, precomputeSatisfiable⟩

end VG.Proof.Bignum.X86
