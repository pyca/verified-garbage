module

public import VerifiedGarbage.Impl.Md5.Arm.Stream
public import VerifiedGarbage.Impl.StackScratch.Arm
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Md5.Contract
public import VerifiedGarbage.Proof.Md5.Local
public import VerifiedGarbage.Proof.Md5.PostOut
public import VerifiedGarbage.Proof.MdStream.Arm.Finalize
public import VerifiedGarbage.Proof.MdStream.Arm.Update
public import VerifiedGarbage.Spec.Md5.Contract
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.StackScratch
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Md5.Arm.Lit
import VerifiedGarbage.Proof.Md5.Arm.Stream.Md
import VerifiedGarbage.Proof.Md5.Scratch
meta import VerifiedGarbage.Impl.Md5.Arm.Stream
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Md5.Arm.Lit
meta import VerifiedGarbage.Proof.Md5.PostOut

/-!
# Md5 on Arm: the shared contracts

The proofs are written against per-target contracts
(`Proof/Md5/Arm/Compress.lean`); these theorems move them to the shared
contracts of `Spec/Md5/Contract.lean`, which the artifacts are emitted with.

`update` and `finalize` keep their working space in a frame of their own:
they are `updateScratch` and `finalizeScratch` (the shared contracts with
the working space as an argument, which HMAC's and PBKDF2's code calls) run
in a frame that allocates it (`Verified.stackScratch`).
-/

@[expose] public section

namespace VG.Proof.Md5.Arm.Shared

theorem compress :
    Verified Arm.target Impl.Md5.Arm.compress (Proof.Md5.compressContract Arm.abi) :=
  Proof.Md5.Arm.compress_verified.of_implies (by
    sig_implies [Proof.Md5.compressContract, Proof.Md5.compressSig,
      Proof.Md5.compressArm, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
      [Proof.Md5.Arm.satState, Arm.stackArg, Arm.stackArgAddr, Mem.readW,
      Mem.read] using Proof.Md5.Arm.satState)

theorem init : Verified Arm.target Impl.Md5.Arm.Stream.init (Spec.Md5.initContract Arm.abi) :=
  Proof.Md5.Arm.Stream.init_verified.of_implies (by
    contract_implies [Spec.Md5.initContract, Spec.Md5.initSig, Proof.Md5.initArm, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
      [Proof.Md5.Arm.Stream.initSat, Arm.stackArg, Arm.stackArgAddr, Mem.readW,
      Mem.read] using Proof.Md5.Arm.Stream.initSat)

theorem updateScratch :
    Verified Arm.target Impl.Md5.Arm.Stream.update (Proof.Md5.updateScratchContract Arm.abi) :=
  Proof.Md5.Arm.Stream.Update.update_verified.of_implies (by
    sig_implies [Proof.Md5.updateScratchContract, Proof.Md5.updateScratchSig, Proof.Md5.updateArm,
      Proof.Md5.countArm, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
      [Proof.Md5.Arm.Stream.Update.sat, MdStream.Arm.Update.sat, Impl.Md5.Arm.Stream.params, Arm.stackArg, Arm.stackArgAddr, Mem.readW,
      Mem.read] using Proof.Md5.Arm.Stream.Update.sat)

theorem finalizeScratch :
    Verified Arm.target Impl.Md5.Arm.Stream.finalize (Proof.Md5.finalizeScratchContract Arm.abi) :=
  Proof.Md5.Arm.Stream.Finalize.finalize_verified.of_implies (by
    contract_implies [Proof.Md5.finalizeScratchContract, Proof.Md5.finalizeScratchSig,
      Proof.Md5.finalizeArm, Proof.Md5.countArm, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val, Arm.State.addr]
      [Proof.Md5.Arm.Stream.Finalize.sat, MdStream.Arm.Finalize.sat, MdStream.Arm.Finalize.satBase,
        Impl.Md5.Arm.Stream.params, Arm.stackArg, Arm.stackArgAddr, Mem.readW,
      Mem.read] using Proof.Md5.Arm.Stream.Finalize.sat)

/-- A state satisfying `update`'s precondition. -/
def updateFrameSat : Arm.State :=
  { MdStream.Arm.Update.sat Impl.Md5.Arm.Stream.params with
    rd := [⟨0, 0⟩, ⟨0x4000, 8⟩], wr := [⟨0x1000, 80⟩] }

theorem update : Verified Arm.target
    (Impl.StackScratch.Arm.withStackScratch 128 2 Impl.Md5.Arm.Stream.update)
    (Spec.Md5.updateContract Arm.abi 128) :=
  Arm.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 14) (stack := 0) (bytes := 128) (m := 2)
    updateScratch (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Md5.updatePost_local _)
    (fun vs mm m₁ m₂ r hl _ hb h => Proof.Md5.updatePostOut_local _ vs mm m₁ m₂ r hl hb h)
    (by implies_sat [Spec.Md5.updateContract, Spec.Md5.updateSig, Arm.abi, Arm.argRegs,
        Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
      [updateFrameSat, MdStream.Arm.Update.sat, Impl.Md5.Arm.Stream.params, Arm.stackArg,
        Arm.stackArgAddr, Mem.readW, Mem.read] using updateFrameSat)

/-- A state satisfying `finalize`'s precondition. -/
def finalizeFrameSat : Arm.State :=
  { MdStream.Arm.Finalize.satBase with rd := [⟨0x5000, 4⟩], wr := [⟨0x1000, 80⟩, ⟨0x2000, 16⟩] }

theorem finalize : Verified Arm.target
    (Impl.StackScratch.Arm.withStackScratch 128 1 Impl.Md5.Arm.Stream.finalize)
    (Spec.Md5.finalizeContract Arm.abi 128) :=
  Arm.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 14) (stack := 0) (bytes := 128) (m := 1)
    finalizeScratch (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Md5.finalizePost_local _)
    (fun vs mm m₁ m₂ r hl _ hb h => Proof.Md5.finalizePostOut_local _ vs mm m₁ m₂ r hl hb h)
    (by implies_sat [Spec.Md5.finalizeContract, Spec.Md5.finalizeSig, Arm.abi, Arm.argRegs,
        Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
      [finalizeFrameSat, MdStream.Arm.Finalize.satBase, Arm.stackArg, Arm.stackArgAddr, Mem.readW,
        Mem.read] using finalizeFrameSat)

end VG.Proof.Md5.Arm.Shared

end

/-!
# MD5's functions on ARMv7, as emitted

`vg_md5_init`, `vg_md5_update` and `vg_md5_finalize` are MD5's streaming
functions with their cleanup (`Impl.Md5.Arm.Fn`): each returns with the
registers a callee may change set to constants, and `update` and `finalize`,
which keep their working space, and their caller's registers, in a frame of
128 bytes (`Impl.StackScratch.Arm.withStackScratch`), the `stack` of their
contracts, with those bytes zeroed. `Fn` below has the theorem of each, which
is what its registration binds.

`init` has no frame (`Arm.Scrub.verifiedScrubbed`). `update` and `finalize`
make no indirect call and use at most those 128 bytes (`CodeOk`, by
`lit_decide`), and their postconditions read the memory on return only within
their buffers (`Proof/Md5/PostOut.lean`). HMAC-MD5 and PBKDF2 call the
streaming code under internal names of their own (`vg_md5_init_core`,
`vg_md5_update_scratch`, `vg_md5_finalize_scratch`), not these functions.
-/

@[expose] public section

namespace VG.Proof.Md5.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack

theorem init_side : VG.Arm.Scrub.scrubSide Impl.Md5.Arm.Stream.init = true := by lit_decide

theorem frameOk_128 : FrameOk 128 := by decide

/-- MD5's compression function and its streaming `update` and `finalize`
use no stack and make no indirect call, as HMAC-MD5 and PBKDF2 call them
(`Proof/Hmac/Stream/Arm/CodeOk.lean`). -/
theorem compress_ok : CodeOk Impl.Md5.Arm.compress 0 := by lit_decide

theorem stream_update_ok : CodeOk Impl.Md5.Arm.Stream.update 0 := by lit_decide

theorem stream_finalize_ok : CodeOk Impl.Md5.Arm.Stream.finalize 0 := by lit_decide

theorem update_ok :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 128 2 Impl.Md5.Arm.Stream.update) 128 := by
  lit_decide

theorem finalize_ok :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 128 1 Impl.Md5.Arm.Stream.finalize) 128 := by
  lit_decide

end VG.Proof.Md5.Arm.Scrub

namespace VG.Proof.Md5.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec

/-- `vg_md5_init`. -/
theorem init : VerifiedScrubbed target Impl.Md5.Arm.Fn.init (Spec.Md5.initContract abi) 0 :=
  verifiedScrubbed (api := Spec.Md5.initApi)
    { code := Impl.Md5.Arm.Stream.init, verified := Shared.init } Scrub.init_side

/-- `vg_md5_update`. -/
theorem update : VerifiedScrubbed target Impl.Md5.Arm.Fn.update (Spec.Md5.updateContract abi (128 + 16)) 0 :=
  framedAll (api := Spec.Md5.updateApi)
    { code := Impl.StackScratch.Arm.withStackScratch 128 2 Impl.Md5.Arm.Stream.update
      verified := Shared.update }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Md5.updatePost_out _))
    (scrubSideF_of Scrub.update_ok Scrub.frameOk_128 _) (Proof.Md5.update_local abi)

/-- `vg_md5_finalize`. -/
theorem finalize :
    VerifiedScrubbed target Impl.Md5.Arm.Fn.finalize (Spec.Md5.finalizeContract abi (128 + 16)) 0 :=
  framedAll (api := Spec.Md5.finalizeApi)
    { code := Impl.StackScratch.Arm.withStackScratch 128 1 Impl.Md5.Arm.Stream.finalize
      verified := Shared.finalize }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Md5.finalizePost_out _))
    (scrubSideF_of Scrub.finalize_ok Scrub.frameOk_128 _) (Proof.Md5.finalize_local abi)

end VG.Proof.Md5.Arm.Fn
