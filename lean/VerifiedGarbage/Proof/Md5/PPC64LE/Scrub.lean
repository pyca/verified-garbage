module

public import VerifiedGarbage.Impl.Md5.PPC64LE.Fn
public import VerifiedGarbage.Impl.Md5.PPC64LE.Stream
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Md5.Contract
public import VerifiedGarbage.Proof.Md5.PPC64LE.Stream.Init
public import VerifiedGarbage.Proof.Md5.Scratch
public import VerifiedGarbage.Spec.Md5.Contract
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratch
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-!
# MD5 on PPC64LE: the shared contracts

The proofs are written against per-target contracts
(`Proof/Md5/PPC64LE/Compress.lean`); these theorems move them to the shared
contracts of `Spec/Md5/Contract.lean`, which the artifacts are emitted with.

`update` and `finalize` keep their working space in a frame of their own:
they are `updateScratch` and `finalizeScratch` (the shared contracts with
the working space as an argument, which HMAC's and PBKDF2's code calls) run
in a frame that allocates it (`Verified.stackScratch`), 112 bytes after the
frame's 32-byte header.
-/

@[expose] public section

namespace VG.Proof.Md5.PPC64LE.Shared

theorem init :
    Verified PPC64LE.target Impl.Md5.PPC64LE.Stream.init (Spec.Md5.initContract PPC64LE.abi) :=
  Proof.Md5.PPC64LE.Stream.init_verified.of_implies (by
    contract_implies [Spec.Md5.initContract, Spec.Md5.initSig, Proof.Md5.initPPC64LE,
      PPC64LE.abi, PPC64LE.argRegs]
      [Proof.Md5.PPC64LE.Stream.initSat] using Proof.Md5.PPC64LE.Stream.initSat)

theorem updateScratch :
    Verified PPC64LE.target Impl.Md5.PPC64LE.Stream.update (Proof.Md5.updateScratchContract PPC64LE.abi 48) :=
  Proof.Md5.PPC64LE.Stream.Update.update_verified.of_implies (by
    contract_implies [Proof.Md5.updateScratchContract, Proof.Md5.updateScratchSig, Proof.Md5.updatePPC64LE,
      PPC64LE.abi, PPC64LE.argRegs]
      [Proof.Md5.PPC64LE.Stream.Update.sat,
        MdStream.PPC64LE.Update.sat, Impl.Md5.PPC64LE.Stream.params] using Proof.Md5.PPC64LE.Stream.Update.sat)

theorem finalizeScratch :
    Verified PPC64LE.target Impl.Md5.PPC64LE.Stream.finalize (Proof.Md5.finalizeScratchContract PPC64LE.abi 48) :=
  Proof.Md5.PPC64LE.Stream.Finalize.finalize_verified.of_implies (by
    contract_implies [Proof.Md5.finalizeScratchContract, Proof.Md5.finalizeScratchSig,
      Proof.Md5.finalizePPC64LE, PPC64LE.abi, PPC64LE.argRegs]
      [Proof.Md5.PPC64LE.Stream.Finalize.sat,
        MdStream.PPC64LE.Finalize.satD, Impl.Md5.PPC64LE.Stream.params]
      using Proof.Md5.PPC64LE.Stream.Finalize.sat)

/-- `update`: `updateScratch` with its working space in a frame of its own. -/
theorem update : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch 144 .r7 Impl.Md5.PPC64LE.Stream.update)
    (Spec.Md5.updateContract PPC64LE.abi (48 + 144)) :=
  PPC64LE.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 14) (stack := 48) (bytes := 144)
    updateScratch (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Md5.updatePost_local _)
    (fun vs m m₁ m₂ r hl _ hb h => Proof.Md5.updatePostOut_local _ vs m m₁ m₂ r hl hb h)
    (PPC64LE.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

/-- `finalize`: `finalizeScratch` with its working space in a frame of its own. -/
theorem finalize : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch 144 .r6 Impl.Md5.PPC64LE.Stream.finalize)
    (Spec.Md5.finalizeContract PPC64LE.abi (48 + 144)) :=
  PPC64LE.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 14) (stack := 48) (bytes := 144)
    finalizeScratch (by decide) (by decide)
    (fun _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Md5.finalizePost_local _)
    (fun vs m m₁ m₂ r hl _ hb h => Proof.Md5.finalizePostOut_local _ vs m m₁ m₂ r hl hb h)
    (PPC64LE.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

end VG.Proof.Md5.PPC64LE.Shared

end

/-!
# MD5 on PPC64LE, without secret residue

The streaming functions with frames, followed by
`Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`), which clears the
volatile registers and the stack their frames used. Their postconditions
read the memory on return only within their buffers. HMAC, PBKDF2 and the
other functions built on the hash call their code as internal functions of
their own (`*_scratch`), not these. The `init` functions read no memory, and
need no clearing (`Proof/Md5/PPC64LE/Stream/Init.lean`).
-/

@[expose] public section

namespace VG.Proof.Md5.PPC64LE

open VG.PPC64LE VG.PPC64LE.Scrub

/-- `vg_md5_update` as emitted (`Impl.Md5.PPC64LE.Fn.update`) meets its contract
in constant time and returns without secret residue. -/
theorem update_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Md5.PPC64LE.Fn.update
      (Spec.Md5.updateContract PPC64LE.abi (48 + 144 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Md5.updateApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 144 .r7 Impl.Md5.PPC64LE.Stream.update
      verified := Shared.update }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Md5.updatePostOut_local 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_md5_finalize` as emitted (`Impl.Md5.PPC64LE.Fn.finalize`) meets its
contract in constant time and returns without secret residue. -/
theorem finalize_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Md5.PPC64LE.Fn.finalize
      (Spec.Md5.finalizeContract PPC64LE.abi (48 + 144 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Md5.finalizeApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 144 .r6 Impl.Md5.PPC64LE.Stream.finalize
      verified := Shared.finalize }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Md5.finalizePostOut_local 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_md5_init` needs no cleanup: it reads no memory, so what it leaves is a function of its
arguments. It meets its contract in constant time and returns without secret residue. -/
theorem init_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Md5.PPC64LE.Stream.init
      (Spec.Md5.initContract PPC64LE.abi) 0 :=
  ⟨Proof.Md5.PPC64LE.Shared.init, Proof.Md5.PPC64LE.Stream.init_noResidue _ _, (fun _ _ _ h => by cases h),
    Code.fpSafe_of_forall (fun _ => rfl) _⟩

end VG.Proof.Md5.PPC64LE
