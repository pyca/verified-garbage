module

public import VerifiedGarbage.Impl.Blake2.Arm.CompressS
public import VerifiedGarbage.Impl.StackScratch.Arm
public import VerifiedGarbage.Proof.Blake2.Arm.Blake2b
public import VerifiedGarbage.Proof.Blake2.Arm.Stream.Verified
public import VerifiedGarbage.Proof.Blake2.Contract
public import VerifiedGarbage.Proof.Blake2.Local
public import VerifiedGarbage.Proof.Blake2.PostOut
public import VerifiedGarbage.Proof.Blake2.Scratch
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
import VerifiedGarbage.Proof.Blake2.Arm.CompressB
import VerifiedGarbage.Proof.Blake2.Arm.CompressS.Compress
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.StackScratch
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Blake2.Arm.Blake2b
meta import VerifiedGarbage.Proof.Blake2.Arm.CompressB
meta import VerifiedGarbage.Proof.Blake2.Arm.CompressS.Compress
meta import VerifiedGarbage.Proof.Blake2.PostOut
meta import VerifiedGarbage.Proof.Blake2.Scratch
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# BLAKE2s on ARMv7: the streaming functions

The streaming layer (`Proof/Blake2/Arm/Stream/`) instantiated with BLAKE2s and
its compression function (`Proof/Blake2/Arm/CompressS/`), against the shared
contracts of `Spec/Blake2/Contract.lean`.
-/

@[expose] public section

namespace VG.Proof.Blake2.Arm.Blake2s

open VG VG.Arm
open VG.Proof.Blake2.Arm.Stream

theorem calleeS : CalleeOk Spec.Blake2.s Impl.Blake2.Arm.S.compress :=
  ⟨Proof.Blake2.ArmS.compress_verified', Proof.Blake2.ArmS.compress_noCalls⟩

theorem initS_verified :
    Verified Arm.target (Impl.Blake2.Arm.Stream.init Spec.Blake2.s) (Spec.Blake2.initSContract Arm.abi) :=
  init_verified okS init_check_s initS_implies

theorem updateS_verified :
    Verified Arm.target
      (Impl.Blake2.Arm.Stream.update (w := 32) "vg_blake2s_compress" Impl.Blake2.Arm.S.compress)
      (Proof.Blake2.updateSScratchContractW 30 Arm.abi 16) :=
  update_verifiedN okS calleeS updateS_impliesW

theorem finalizeS_verified :
    Verified Arm.target
      (Impl.Blake2.Arm.Stream.finalize (w := 32) "vg_blake2s_compress" Impl.Blake2.Arm.S.compress)
      (Proof.Blake2.finalizeSScratchContractW 30 Arm.abi 16) :=
  finalize_verifiedN okS calleeS finalizeS_impliesW

/-! ## `update` and `finalize` with their working space in a frame of their own

The theorems above are of the streaming functions with their working space
as an argument (`update_scratch`, `finalize_scratch`); `update` and
`finalize` run them in a frame that allocates it (`Verified.stackScratch`).
-/

/-- A state satisfying `update`'s precondition. -/
def updateFrameSat : Arm.State :=
  { Proof.Blake2.Arm.Stream.updateSat 32 with rd := [⟨0x2000, 0⟩, ⟨0x5000, 8⟩], wr := [⟨0x1000, 96⟩] }

theorem updateS_framed : Verified Arm.target
    (Impl.StackScratch.Arm.withStackScratch 256 2 (Impl.Blake2.Arm.Stream.update (w := 32) "vg_blake2s_compress" Impl.Blake2.Arm.S.compress))
    (Spec.Blake2.updateSContract Arm.abi (16 + 256)) :=
  Arm.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 30) (stack := 16) (bytes := 256) (m := 2)
    updateS_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Blake2.updateSPost_local _)
    (fun vs mm m₁ m₂ r hl _ hb h => Proof.Blake2.updateSPost_out _ vs mm m₁ m₂ r hl hb h)
    (by implies_sat [Spec.Blake2.updateSContract, Spec.Blake2.updateSSig, Arm.abi, Arm.argRegs,
        Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
      [updateFrameSat, Proof.Blake2.Arm.Stream.updateSat, Arm.stackArg, Arm.stackArgAddr, Mem.readW,
        Mem.read] using updateFrameSat)

/-- A state satisfying `finalize`'s precondition. -/
def finalizeFrameSat : Arm.State :=
  { Proof.Blake2.Arm.Stream.finalizeSat 32 with rd := [⟨0x5000, 4⟩], wr := [⟨0x1000, 96⟩, ⟨0x2000, 32⟩] }

theorem finalizeS_framed : Verified Arm.target
    (Impl.StackScratch.Arm.withStackScratch 256 1 (Impl.Blake2.Arm.Stream.finalize (w := 32) "vg_blake2s_compress" Impl.Blake2.Arm.S.compress))
    (Spec.Blake2.finalizeSContract Arm.abi (16 + 256)) :=
  Arm.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 30) (stack := 16) (bytes := 256) (m := 1)
    finalizeS_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Blake2.finalizeSPost_local _)
    (fun vs mm m₁ m₂ r hl _ hb h => Proof.Blake2.finalizeSPost_out _ vs mm m₁ m₂ r hl hb h)
    (by implies_sat [Spec.Blake2.finalizeSContract, Spec.Blake2.finalizeSSig, Arm.abi, Arm.argRegs,
        Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
      [finalizeFrameSat, Proof.Blake2.Arm.Stream.finalizeSat, Arm.stackArg, Arm.stackArgAddr, Mem.readW,
        Mem.read] using finalizeFrameSat)

end VG.Proof.Blake2.Arm.Blake2s

end

/-!
# BLAKE2b and BLAKE2s on ARMv7, as emitted

BLAKE2b's and BLAKE2s's streaming functions with their cleanup
(`Impl.Blake2.Arm.Fn`): `init` has no frames, and its cleanup sets the
registers a callee may change, and the flags, to constants
(`Arm.Scrub.verifiedScrubbed`). `update` and `finalize` keep their working
space in a frame of 256 bytes, the 240 bytes of scratch their code uses
(the compression function's 200 and the caller's registers: they are proven
against `Proof.Blake2.updateBScratchContractW 30`, …) after the copies of
their stack arguments, under the 16 bytes of the compression function's
stack arguments, and make no indirect call (`CodeOk`, by
`lit_decide`). Their postconditions read the memory on return only within
their buffers (`Proof/Blake2/Scratch.lean`), so their cleanup zeroes the 272
bytes of stack their contracts reserve too
(`Arm.Scrub.verifiedScrubbedAll`). `Fn` below has the theorem of each, which
is what its registration binds.
-/

@[expose] public section

namespace VG.Proof.Blake2.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack

theorem initB_side : VG.Arm.Scrub.scrubSide (Impl.Blake2.Arm.Stream.init Spec.Blake2.b) = true := by lit_decide

theorem initS_side : VG.Arm.Scrub.scrubSide (Impl.Blake2.Arm.Stream.init Spec.Blake2.s) = true := by lit_decide

theorem updateB_ok : CodeOk (Impl.StackScratch.Arm.withStackScratch 256 2
    (Impl.Blake2.Arm.Stream.update (w := 64) "vg_blake2b_compress" Impl.Blake2.Arm.B.compress)) (16 + 256) := by
  lit_decide

theorem finalizeB_ok : CodeOk (Impl.StackScratch.Arm.withStackScratch 256 1
    (Impl.Blake2.Arm.Stream.finalize (w := 64) "vg_blake2b_compress" Impl.Blake2.Arm.B.compress)) (16 + 256) := by
  lit_decide

theorem updateS_ok : CodeOk (Impl.StackScratch.Arm.withStackScratch 256 2
    (Impl.Blake2.Arm.Stream.update (w := 32) "vg_blake2s_compress" Impl.Blake2.Arm.S.compress)) (16 + 256) := by
  lit_decide

theorem finalizeS_ok : CodeOk (Impl.StackScratch.Arm.withStackScratch 256 1
    (Impl.Blake2.Arm.Stream.finalize (w := 32) "vg_blake2s_compress" Impl.Blake2.Arm.S.compress)) (16 + 256) := by
  lit_decide

theorem frameOk_272 : FrameOk (16 + 256) := by decide

end VG.Proof.Blake2.Arm.Scrub

namespace VG.Proof.Blake2.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec

/-- `vg_blake2b_init`. -/
theorem initB : VerifiedScrubbed target Impl.Blake2.Arm.Fn.initB (Spec.Blake2.initBContract abi) 0 :=
  verifiedScrubbed (api := Spec.Blake2.initBApi)
    { code := Impl.Blake2.Arm.Stream.init Spec.Blake2.b
      verified := Proof.Blake2.ArmB.initB_verified }
    Scrub.initB_side

/-- `vg_blake2b_update`. -/
theorem updateB :
    VerifiedScrubbed target Impl.Blake2.Arm.Fn.updateB (Spec.Blake2.updateBContract abi (16 + 256 + 16)) 0 :=
  framedAll (api := Spec.Blake2.updateBApi)
    { code := Impl.StackScratch.Arm.withStackScratch 256 2
        (Impl.Blake2.Arm.Stream.update (w := 64) "vg_blake2b_compress" Impl.Blake2.Arm.B.compress)
      verified := Proof.Blake2.ArmB.updateB_framed }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Blake2.updateBPost_out 32))
    (scrubSideF_of Scrub.updateB_ok Scrub.frameOk_272 _) (Proof.Blake2.updateB_local abi)

/-- `vg_blake2b_finalize`. -/
theorem finalizeB :
    VerifiedScrubbed target Impl.Blake2.Arm.Fn.finalizeB (Spec.Blake2.finalizeBContract abi (16 + 256 + 16)) 0 :=
  framedAll (api := Spec.Blake2.finalizeBApi)
    { code := Impl.StackScratch.Arm.withStackScratch 256 1
        (Impl.Blake2.Arm.Stream.finalize (w := 64) "vg_blake2b_compress" Impl.Blake2.Arm.B.compress)
      verified := Proof.Blake2.ArmB.finalizeB_framed }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Blake2.finalizeBPost_out 32))
    (scrubSideF_of Scrub.finalizeB_ok Scrub.frameOk_272 _) (Proof.Blake2.finalizeB_local abi)

/-- `vg_blake2s_init`. -/
theorem initS : VerifiedScrubbed target Impl.Blake2.Arm.Fn.initS (Spec.Blake2.initSContract abi) 0 :=
  verifiedScrubbed (api := Spec.Blake2.initSApi)
    { code := Impl.Blake2.Arm.Stream.init Spec.Blake2.s
      verified := Proof.Blake2.Arm.Blake2s.initS_verified }
    Scrub.initS_side

/-- `vg_blake2s_update`. -/
theorem updateS :
    VerifiedScrubbed target Impl.Blake2.Arm.Fn.updateS (Spec.Blake2.updateSContract abi (16 + 256 + 16)) 0 :=
  framedAll (api := Spec.Blake2.updateSApi)
    { code := Impl.StackScratch.Arm.withStackScratch 256 2
        (Impl.Blake2.Arm.Stream.update (w := 32) "vg_blake2s_compress" Impl.Blake2.Arm.S.compress)
      verified := Proof.Blake2.Arm.Blake2s.updateS_framed }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Blake2.updateSPost_out 32))
    (scrubSideF_of Scrub.updateS_ok Scrub.frameOk_272 _) (Proof.Blake2.updateS_local abi)

/-- `vg_blake2s_finalize`. -/
theorem finalizeS :
    VerifiedScrubbed target Impl.Blake2.Arm.Fn.finalizeS (Spec.Blake2.finalizeSContract abi (16 + 256 + 16)) 0 :=
  framedAll (api := Spec.Blake2.finalizeSApi)
    { code := Impl.StackScratch.Arm.withStackScratch 256 1
        (Impl.Blake2.Arm.Stream.finalize (w := 32) "vg_blake2s_compress" Impl.Blake2.Arm.S.compress)
      verified := Proof.Blake2.Arm.Blake2s.finalizeS_framed }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Blake2.finalizeSPost_out 32))
    (scrubSideF_of Scrub.finalizeS_ok Scrub.frameOk_272 _) (Proof.Blake2.finalizeS_local abi)

end VG.Proof.Blake2.Arm.Fn
