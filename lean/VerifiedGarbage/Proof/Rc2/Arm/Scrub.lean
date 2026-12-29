module

public import VerifiedGarbage.Impl.Rc2.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Rc2.Arm.Cbc.Chained
public import VerifiedGarbage.Proof.Rc2.Arm.Stream.Common
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.StackScratchWipe
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TaintSum
import VerifiedGarbage.Proof.Rc2.Arm.Lit
import VerifiedGarbage.Proof.Rc2.Arm.Stream.Verified
import VerifiedGarbage.Proof.Rc2.CbcScratch
import VerifiedGarbage.Proof.Rc2.Scratch
meta import VerifiedGarbage.Impl.Rc2.Arm.Fn
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Rc2.Arm.Cbc.Chained
meta import VerifiedGarbage.Proof.Rc2.Arm.Lit
meta import VerifiedGarbage.Proof.Rc2.CbcScratch
meta import VerifiedGarbage.Proof.Rc2.Scratch

/-!
# RC2-CBC's `init` on ARMv7, with its working space on the stack

`init` runs its code, proved with the working space as an argument
(`Verified.lean`), in a frame of 592 bytes that allocates it and copies its
two other stack arguments (`Verified.stackScratchC`, as it reads PITABLE's
table), which its function's cleanup (`scrubAll`) zeroes.
-/

@[expose] public section

namespace VG.Proof.Rc2.Arm.Stream

open VG VG.Arm
open VG.Impl.Rc2 (piSym piQuads piConsts)

/-- A state satisfying `vg_rc2_cbc_init`'s precondition, without the working
space. -/
def initFrameSat : State :=
  { initSatState with rd := [⟨0x1000, 0⟩, ⟨0x2000, 0⟩, ⟨0x6000, 8⟩], wr := [⟨0x3000, 144⟩] }

/-- `initFrameSat` with the table. -/
def initFrameSatC : State :=
  { initFrameSat with
    mem := initSatMem, rd := [⟨0x1000, 0⟩, ⟨0x2000, 0⟩, ⟨0x6000, 8⟩, ⟨0x100000, 256⟩], syms := fun _ => 0x100000 }

theorem initFrameSatC_arg {i : Nat} (hi : i < 3) : stackArg initFrameSatC i = stackArg initSatState i := by
  apply Mem.readW_congr
  intro j hj
  apply initSatMem_eq
  have h : ∀ i < 3, ∀ j < 4, ¬ (stackArgAddr initSatState i + BitVec.ofNat 64 j - 0x100000).toNat < 256 := by
    decide
  exact h i hi j hj

theorem initFrameSatC_pre : ∃ s, (Spec.Rc2.cbcInitContract (Arm.abi.withConsts piConsts) 600).pre s := by
  refine ⟨initFrameSatC, ?_⟩
  have hl : piQuads.length = 32 := piQuads_length
  have held := initSatMem_held
  have a0 := initFrameSatC_arg (i := 0) (by decide)
  have a1 := initFrameSatC_arg (i := 1) (by decide)
  rw [piConsts_eq]
  generalize piQuads = W at hl held ⊢
  generalize e : initFrameSatC = s at a0 a1
  sig_pre [Spec.Rc2.cbcInitContract, Spec.Rc2.cbcInitSig, Spec.Rc2.cbcInitPost, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow]
  subst e
  have v0 : stackArg initSatState 0 = 0 := by decide
  have v1 : stackArg initSatState 1 = 0x3000 := by decide
  rw [a0, a1, v0, v1, hl]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [hl]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x3000, 144⟩] : List Region) at hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | rfl | decide | exact Region.disjoint_of_sep (by decide)

theorem init_framed :
    Verified Arm.target
      (Impl.StackScratch.Arm.withStackScratch 592 2 Impl.Rc2.Arm.Stream.init)
      (Spec.Rc2.cbcInitContract (Arm.abi.withConsts piConsts) 600) :=
  Arm.Verified.stackScratchC (c₀ := (piSym, piQuads)) (cs := []) (sig := Spec.Rc2.cbcInitSig)
    (nm := "scratch") (e := .u64) (n := 72) (post := Spec.Rc2.cbcInitPost Arm.abi.ptrBits) (wa := true)
    (stack := 8) (bytes := 592) (m := 2) init_verified (by decide) (by decide) (by decide)
    (by decide)
    (fun vs _ m₂ _ _ _ => (congrFun (Curry.apply_const (fun _ : Mem => True) (Spec.Rc2.cbcInitSig.words abi.ptrBits)
      vs) m₂).mpr trivial)
    (cbcInitPost_local _) (cbcInitPostOut_local _) initFrameSatC_pre

end VG.Proof.Rc2.Arm.Stream

end

/-!
# RC2 on ARMv7, without secret residue

RC2's three public functions on ARMv7 keep their working space in a frame
(`withStackScratch`: `init`'s 592 bytes, CBC's 528), call the key
expansion and the block functions by name, and make no indirect call. Their
postconditions read the memory on return only within their buffers
(`Arm.Scrub.PostOut`, from the lemmas of `Proof/Rc2/Scratch.lean` and
`Proof/Rc2/CbcScratch.lean` that the other targets use too). Each leaves its
working space as it is, and is emitted followed by a loop that zeroes the
whole stack its contract reserves (`Impl.Scrub.Arm.scrubAll`), and by
instructions that set the registers a callee may change, but the result, and
the flags to constants (`Impl.Rc2.Arm.Fn`). `Fn` below states that each
returns without secret residue (`Arm.Scrub.verifiedScrubbedAll`, from its
frames' size and that it makes no indirect call, `CodeOk`, which the kernel
evaluates here: `lit_decide`), which is what its registration binds. The
functions they call are internal, so they keep their code as it is verified.
-/

@[expose] public section

namespace VG.Proof.Rc2.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack
open VG.Impl.Rc2 (piConsts)

/-! ## The postconditions -/

theorem cbcInitOut :
    PostOut (Spec.Rc2.cbcInitContract (Arm.abi.withConsts piConsts) 600) (Spec.Rc2.cbcInitSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts piConsts) (Proof.Rc2.cbcInitPostOut_local _)

theorem cbcEncryptChainedOut :
    PostOut (Spec.Rc2.cbcEncryptChainedContract Arm.abi 528) (Spec.Rc2.cbcChainedSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Rc2.cbcEncChainedPostOut_local (pb := 32))

theorem cbcDecryptChainedOut :
    PostOut (Spec.Rc2.cbcDecryptChainedContract Arm.abi 528) (Spec.Rc2.cbcChainedSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Rc2.cbcDecChainedPostOut_local (pb := 32))

/-! ## The stack the functions zeroed in a loop use (`scrubAll`, `Arm.Scrub.CodeOk`) -/

theorem cbcInit_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 592 2 Impl.Rc2.Arm.Stream.init) 600 := by
  lit_decide

theorem cbcEncryptChained_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 528 0 Impl.Rc2.Arm.Cbc.encrypt) 528 := by
  lit_decide

theorem cbcDecryptChained_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 528 0 Impl.Rc2.Arm.Cbc.decrypt) 528 := by
  lit_decide

end VG.Proof.Rc2.Arm.Scrub

namespace VG.Proof.Rc2.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Arm.Rec
open VG.Impl.Rc2 (piConsts)

theorem cbcInit_local : LocalContract (Arm.abi.withConsts piConsts) Spec.Rc2.cbcInitSig fun n =>
    Spec.Rc2.cbcInitContract (Arm.abi.withConsts piConsts) n := by
  arm_entry_local [Spec.Rc2.cbcInitSig]

theorem cbcEncryptChained_local : LocalContract Arm.abi Spec.Rc2.cbcChainedSig fun n => Spec.Rc2.cbcEncryptChainedContract Arm.abi n := by
  arm_entry_local [Spec.Rc2.cbcChainedSig]

theorem cbcDecryptChained_local : LocalContract Arm.abi Spec.Rc2.cbcChainedSig fun n => Spec.Rc2.cbcDecryptChainedContract Arm.abi n := by
  arm_entry_local [Spec.Rc2.cbcChainedSig]

/-- `vg_rc2_cbc_init`. -/
theorem cbcInit :
    VerifiedScrubbed target Impl.Rc2.Arm.Fn.cbcInit (Spec.Rc2.cbcInitContract (Arm.abi.withConsts piConsts) (600 + 16)) 32 :=
  framedOf cbcInit_local (by arm_frame_sat) (verifiedScrubbedAll (api := Spec.Rc2.cbcInitApi)
    { code := Impl.StackScratch.Arm.withStackScratch 592 2 Impl.Rc2.Arm.Stream.init
      verified := Proof.Rc2.Arm.Stream.init_framed }
    Scrub.cbcInitOut
    (scrubSideF_of Scrub.cbcInit_code (by decide) _))

/-- `vg_rc2_cbc_encrypt_chained`. -/
theorem cbcEncryptChained :
    VerifiedScrubbed target Impl.Rc2.Arm.Fn.cbcEncryptChained (Spec.Rc2.cbcEncryptChainedContract Arm.abi (528 + 8)) 0 :=
  framedOf cbcEncryptChained_local (by arm_frame_sat) (verifiedScrubbedAll (api := Spec.Rc2.cbcEncryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 528 0 Impl.Rc2.Arm.Cbc.encrypt
      verified := Proof.Rc2.Arm.Cbc.encryptChained_framed }
    Scrub.cbcEncryptChainedOut
    (scrubSideF_of Scrub.cbcEncryptChained_code (by decide) _))

/-- `vg_rc2_cbc_decrypt_chained`. -/
theorem cbcDecryptChained :
    VerifiedScrubbed target Impl.Rc2.Arm.Fn.cbcDecryptChained (Spec.Rc2.cbcDecryptChainedContract Arm.abi (528 + 8)) 0 :=
  framedOf cbcDecryptChained_local (by arm_frame_sat) (verifiedScrubbedAll (api := Spec.Rc2.cbcDecryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 528 0 Impl.Rc2.Arm.Cbc.decrypt
      verified := Proof.Rc2.Arm.Cbc.decryptChained_framed }
    Scrub.cbcDecryptChainedOut
    (scrubSideF_of Scrub.cbcDecryptChained_code (by decide) _))

end VG.Proof.Rc2.Arm.Fn
