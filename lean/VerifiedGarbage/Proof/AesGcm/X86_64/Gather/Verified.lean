module

public import VerifiedGarbage.Proof.Gcm.PrecomputedContract
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Proof.AesGcm.Rounds
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.FrontFast
import VerifiedGarbage.Proof.AesGcm.X86_64.VerifiedP
import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
import VerifiedGarbage.Proof.AesSiv.X86_64.Verified
import VerifiedGarbage.Proof.AesGcm.ScratchGather
public import Aesop.BuiltinRules
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.CopyCT
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.ChaCha20Poly1305.X86_64.Gather.LoopCT
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.FrontFast
meta import VerifiedGarbage.Proof.ChaCha20Poly1305.X86_64.Gather.LoopCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.CopyCT
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Impl.AesGcm.X86_64
meta import VerifiedGarbage.Impl.AesGcm.X86_64.SealGather
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.TCB.X86_64.Isa
meta import VerifiedGarbage.TCB.X86_64.State
import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Sse
meta import VerifiedGarbage.Impl.Gcm.X86_64
meta import VerifiedGarbage.Proof.Aes.X86_64.Vaes.Rounds
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Loops
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Run
meta import VerifiedGarbage.Proof.Cmac.Spec
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.RegSetOrder
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx512
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Masked
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.X86_64.Sse
meta import VerifiedGarbage.Proof.Gcm.Ctr
meta import VerifiedGarbage.Proof.Gcm.Spec
meta import VerifiedGarbage.Proof.Gcm.Stream

/-! ### `AesGcm.X86_64.Gather.FrontCT`, which only this module used -/

section

/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: constant time of the test of a TLS record's text

Untrusted: everything here is checked by Lean. Two runs from entry states with
the same public arguments and descriptors take the same path through
`frontTest` (`frontTest_rel`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.SealGather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.ChaCha20Poly1305.X86_64.Gather (Eq2 TT rel_seq rel_ite rel_skip)
open VG.Proof.AesGcm.X86_64 (rel_block_split)
open VG.Proof.AesGcm.X86_64.Short (CopyPre)

theorem frontLen_check : ∃ hc, (taint.check (Taint.ofRegs [.rsp]) (.block (frontLen 256)) hc).isSome = true :=
  ⟨_, by simp only [frontLen]; taint_decide⟩

theorem frontArgs_check : ∃ hc, (taint.check (Taint.ofRegs [.rsp]) (.block frontArgs) hc).isSome = true :=
  ⟨_, by simp only [frontArgs]; taint_decide⟩

theorem ldSrc_check : ∃ hc, (taint.check (Taint.ofRegs [.rsp]) (.block [.mov .r10 (.mem (at_ .rsp 8))]) hc).isSome =
    true := ⟨_, by taint_decide⟩

theorem frontSlice_check (long : Bool) : ∃ hc, (taint.check (Taint.ofRegs [.r10, .rsp])
    (.block (frontSlice long).tail) hc).isSome = true := by
  cases long <;>
    exact ⟨_, by
      simp only [frontSlice, List.cons_append, List.nil_append, List.tail, Bool.false_eq_true, ↓reduceIte, imm]
      taint_decide⟩

theorem fZero_check : ∃ hc, (taint.check (Taint.ofRegs []) (.block [.alu .test .r11 (.reg .r11)]) hc).isSome =
    true := ⟨_, by taint_decide⟩

section
variable {s : State} (hp : FrontRead s)
include hp

/-- The first descriptor's address into `r10`, from a state `Same` as the entry. -/
theorem ldSrc_ok {st : State} (hs : Same s st) :
    WP isa (.block [.mov .r10 (.mem (at_ .rsp 8))]) st fun t => Same s t ∧ t.gpr .r10 = Src s := by
  obtain ⟨a₀, e₀⟩ := same_a hp hs (i := 0) (by decide)
  apply WP.of_runBlock
  refine ⟨_, by xrun [a₀, e₀], ?_, by simp [gpr_setReg]⟩
  exact hs.step (fun r _ b _ => by simp [gpr_setReg, b]) (by simp [mem_setReg]) (by simp [rd_setReg])
    (by simp [wr_setReg])

end

section
variable {s₀ s₀' : State} (hp : FrontRead s₀) (hp' : FrontRead s₀') (pb : Pub s₀ s₀')
include hp hp' pb

/-- The tests of `frontCore`, from two states `Same` as the entry states. -/
theorem frontCore_eq2 (long : Bool) {σ₁ σ₂ : State} (S₁ : Same s₀ σ₁) (S₂ : Same s₀' σ₂) :
    RelCT isa (Eq2 σ₁ σ₂) (frontCore long) TT := by
  have sp : ∀ {a b : State}, Same s₀ a → Same s₀' b → a.gpr .rsp = b.gpr .rsp := fun A B => by
    rw [same_rsp A, same_rsp B]; exact pb.rsp.symm
  unfold frontCore
  refine rel_seq (ChaCha20Poly1305.X86_64.Gather.rel_regs [.rsp] (by simp [sp S₁ S₂]) frontArgs_check)
    (fArgs_ok hp S₁) (fArgs_ok hp' S₂) fun υ₁ υ₂ ⟨U₁, cf₁', r11₁⟩ ⟨U₂, cf₂', r11₂⟩ => ?_
  refine rel_seq ?_ (fMid_wp hp long U₁ cf₁' r11₁) (fMid_wp hp' long U₂ cf₂' r11₂)
    fun _ _ _ _ => ChaCha20Poly1305.X86_64.Gather.rel_regs [] (by simp) fZero_check
  refine rel_ite (b := !decide ((stackArg s₀ 1 - 1#64).toNat < (2#64).toNat))
    (by simp only [eval, cf₁', Option.map_some]) (by simp only [eval, cf₂', Option.map_some, pb.a 1 (by decide)])
    (fun _ => rel_skip) fun _ => ?_
  rw [show frontSlice long = [.mov .r10 (.mem (at_ .rsp 8))] ++ (frontSlice long).tail from rfl]
  refine rel_block_split (rel_seq (ChaCha20Poly1305.X86_64.Gather.rel_regs [.rsp] (by simp [sp U₁ U₂]) ldSrc_check)
    (ldSrc_ok hp U₁) (ldSrc_ok hp' U₂) fun ω₁ ω₂ ⟨W₁, r10₁⟩ ⟨W₂, r10₂⟩ => ?_)
  exact ChaCha20Poly1305.X86_64.Gather.rel_regs [.r10, .rsp] (by simp [r10₁, r10₂, pb.src, sp W₁ W₂])
    (frontSlice_check long)

/-- The test, from two states `Same` as the entry states. -/
theorem frontTest_eq2 (long : Bool) {σ₁ σ₂ : State} (S₁ : Same s₀ σ₁) (S₂ : Same s₀' σ₂) :
    RelCT isa (Eq2 σ₁ σ₂) (frontTest long) TT := by
  cases long
  · simp only [frontTest, Bool.false_eq_true, ↓reduceIte]; exact frontCore_eq2 hp hp' pb false S₁ S₂
  simp only [frontTest, ↓reduceIte]
  refine rel_seq (ChaCha20Poly1305.X86_64.Gather.rel_regs [.rsp]
      (by simp [same_rsp S₁, same_rsp S₂, pb.rsp]) frontLen_check) (fLen_ok hp S₁) (fLen_ok hp' S₂)
    fun τ₁ τ₂ ⟨T₁, cf₁, _⟩ ⟨T₂, cf₂, _⟩ => ?_
  exact rel_ite (b := decide ((stackArg s₀ 3).toNat < (256#64).toNat))
    (by simp only [eval, cf₁]) (by simp only [eval, cf₂, pb.a 3 (by decide)]) (fun _ => rel_skip)
    fun _ => frontCore_eq2 hp hp' pb true T₁ T₂

/-- The test, in two runs from the entry states. -/
theorem frontTest_rel (long : Bool) :
    RelCT isa (fun s₁ s₂ => s₁ = s₀ ∧ s₂ = s₀') (frontTest long) fun s₁ s₂ =>
      (Same s₀ s₁ ∧ s₁.zf = some (frontGo long s₀)) ∧ (Same s₀' s₂ ∧ s₂.zf = some (frontGo long s₀')) :=
  pstep (F₁ := (· = s₀)) (F₂ := (· = s₀'))
    (rel_of_eq2 fun _ _ h => by
      obtain ⟨rfl, rfl⟩ := h; exact frontTest_eq2 hp hp' pb long (Same.refl _) (Same.refl _))
    (fun _ h => by rw [h]; exact frontTest_wp hp long) (fun _ h => by rw [h]; exact frontTest_wp hp' long)


end

end VG.Proof.AesGcm.X86_64.Gather

end

end

/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: states satisfying the contracts

Untrusted: everything here is checked by Lean. States satisfying the
precondition of `vg_aes_gcm_seal_gather` with its working space
(`gatherSat`) and without it (`gatherFrameSat`), and so its contract with
5128 bytes of stack (`gatherFrameSat_pre`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64 VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.SealGather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.ChaCha20Poly1305.X86_64.Gather (Eq2 TT)
open VG.Proof.AesSiv.X86_64 (filter_true' filter_false' filterMap_some' filterMap_none' pairFacts_ro)

/-! ## The contracts -/

theorem stackArgs_six (s : State) : List.map (stackArg s) (List.range 6) =
    [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3, stackArg s 4, stackArg s 5] := rfl

/-- A state satisfying the precondition of `vg_aes_gcm_seal_gather` with its
working space: no slices, no nonce, additional data or text; the tag at
`0x5000`, the working space at `0x6000`. -/
def gatherSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 10 | .rdx => 0x2000 | .r8 => 0x3000 | .rsp => 0x9000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if 0x9000 ≤ a.toNat then
    (if a = 0x9009 then 0x40 else if a = 0x9029 then 0x50 else if a = 0x9031 then 0x60 else 0) else 0
  rd := [⟨0x1000, 256⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩, ⟨0x9008, 48⟩]
  wr := [⟨0, 0⟩, ⟨0x5000, 16⟩, ⟨0x6000, 184⟩]

/-- The key context at `0x1000` is below the stack arguments. -/
theorem ctx_low {i : Nat} (hi : i < 128 * 8) : ¬ (0x9000 ≤ (0x1000 + BitVec.ofNat 64 i : Addr).toNat) := by
  have h : (0x1000 : Addr).toNat = 4096 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega_using [hi]), h]
  omega_using [hi]

/-! ## In its frame -/

/-- A state satisfying the precondition of `vg_aes_gcm_seal_gather`, without
the working space. -/
def gatherFrameSat : State :=
  { gatherSat with rd := [⟨0x1000, 256⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩, ⟨0x9008, 40⟩]
                   wr := [⟨0, 0⟩, ⟨0x5000, 16⟩] }

theorem stackArgs_five (s : State) : List.map (stackArg s) (List.range 5) =
    [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3, stackArg s 4] := rfl

theorem gatherFrameSat_pre : ∃ s, (Proof.AesGcm.sealGatherRoundsContract X86_64.abi 5128).pre s := by
  sig_implies_sat [Proof.AesGcm.sealGatherRoundsContract, Spec.Gcm.sealGatherSig, Spec.Gcm.sealGatherPre,
    X86_64.abi, X86_64.argRegs, stackArgs_five, List.append_eq]
    [gatherFrameSat, gatherSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using gatherFrameSat

end VG.Proof.AesGcm.X86_64.Gather
