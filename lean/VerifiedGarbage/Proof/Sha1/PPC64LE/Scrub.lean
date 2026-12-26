module

public import VerifiedGarbage.Impl.Hmac.Stream.PPC64LE.Fn
public import VerifiedGarbage.Impl.Sha1.PPC64LE.Fn
public import VerifiedGarbage.Impl.Sha1.PPC64LE.Stream
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha1
public import VerifiedGarbage.Proof.MdStream.DigestScratch
public import VerifiedGarbage.Proof.Sha1.Contract
public import VerifiedGarbage.Proof.Sha1.PPC64LE.Stream.Init
public import VerifiedGarbage.Proof.Sha1.Scratch
public import VerifiedGarbage.Spec.Sha1.Contract
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratch
import VerifiedGarbage.Proof.Sha1.PPC64LE.Stream.Md
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-!
# SHA-1 on PPC64LE: the shared contracts

The proofs are written against per-target contracts
(`Proof/Sha1/PPC64LE/Compress.lean`); these theorems move them to the shared
contracts of `Spec/Sha1/Contract.lean`, which the artifacts are emitted with.

`update` and `finalize` keep their working space in a frame of their own:
they are `updateScratch` and `finalizeScratch` (the shared contracts with
the working space as an argument, which HMAC's and PBKDF2's code calls) run
in a frame that allocates it (`Verified.stackScratch`), 160 bytes after the
frame's 32-byte header.
-/

@[expose] public section

namespace VG.Proof.Sha1.PPC64LE.Shared

theorem init :
    Verified PPC64LE.target Impl.Sha1.PPC64LE.Stream.init (Spec.Sha1.initContract PPC64LE.abi) :=
  Proof.Sha1.PPC64LE.Stream.init_verified.of_implies (by
    contract_implies [Spec.Sha1.initContract, Spec.Sha1.initSig, Proof.Sha1.initPPC64LE,
      PPC64LE.abi, PPC64LE.argRegs]
      [Proof.Sha1.PPC64LE.Stream.initSat] using Proof.Sha1.PPC64LE.Stream.initSat)

theorem updateScratch :
    Verified PPC64LE.target Impl.Sha1.PPC64LE.Stream.update (Proof.Sha1.updateScratchContract PPC64LE.abi 48) :=
  Proof.Sha1.PPC64LE.Stream.Update.update_verified.of_implies (by
    contract_implies [Proof.Sha1.updateScratchContract, Proof.Sha1.updateScratchSig, Proof.Sha1.updatePPC64LE,
      PPC64LE.abi, PPC64LE.argRegs]
      [Proof.Sha1.PPC64LE.Stream.Update.sat,
        MdStream.PPC64LE.Update.sat, Impl.Sha1.PPC64LE.Stream.params] using Proof.Sha1.PPC64LE.Stream.Update.sat)

theorem finalizeScratch :
    Verified PPC64LE.target Impl.Sha1.PPC64LE.Stream.finalize (Proof.Sha1.finalizeScratchContract PPC64LE.abi 48) :=
  Proof.Sha1.PPC64LE.Stream.Finalize.finalize_verified.of_implies (by
    contract_implies [Proof.Sha1.finalizeScratchContract, Proof.Sha1.finalizeScratchSig,
      Proof.Sha1.finalizePPC64LE, PPC64LE.abi, PPC64LE.argRegs]
      [Proof.Sha1.PPC64LE.Stream.Finalize.sat,
        MdStream.PPC64LE.Finalize.satD, Impl.Sha1.PPC64LE.Stream.params]
      using Proof.Sha1.PPC64LE.Stream.Finalize.sat)

/-- `update`: `updateScratch` with its working space in a frame of its own. -/
theorem update : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch 192 .r7 Impl.Sha1.PPC64LE.Stream.update)
    (Spec.Sha1.updateContract PPC64LE.abi (48 + 192)) :=
  PPC64LE.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 20) (stack := 48) (bytes := 192)
    updateScratch (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Sha1.updatePost_local _)
    (fun vs m m₁ m₂ r hl _ hb h => Proof.Sha1.updatePostOut_local _ vs m m₁ m₂ r hl hb h)
    (PPC64LE.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

/-- `finalize`: `finalizeScratch` with its working space in a frame of its own. -/
theorem finalize : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch 192 .r6 Impl.Sha1.PPC64LE.Stream.finalize)
    (Spec.Sha1.finalizeContract PPC64LE.abi (48 + 192)) :=
  PPC64LE.Verified.stackScratch (nm := "scratch") (e := .u64) (n := 20) (stack := 48) (bytes := 192)
    finalizeScratch (by decide) (by decide)
    (fun _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Sha1.finalizePost_local _)
    (fun vs m m₁ m₂ r hl _ hb h => Proof.Sha1.finalizePostOut_local _ vs m m₁ m₂ r hl hb h)
    (PPC64LE.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

end VG.Proof.Sha1.PPC64LE.Shared

end

/-!
# SHA-1 on PPC64LE, without secret residue

The streaming functions with frames and the one-shot digest, followed by
`Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`), which clears the
volatile registers and the stack their frames used. Their postconditions
read the memory on return only within their buffers. HMAC, PBKDF2 and the
other functions built on the hash call their code as internal functions of
their own (`*_scratch`), not these. The `init` functions read no memory, and
need no clearing (`Proof/Sha1/PPC64LE/Stream/Init.lean`).
-/

@[expose] public section

namespace VG.Proof.Sha1.PPC64LE

open VG.PPC64LE VG.PPC64LE.Scrub

/-- `vg_sha1_update` as emitted (`Impl.Sha1.PPC64LE.Fn.update`) meets its contract
in constant time and returns without secret residue. -/
theorem update_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sha1.PPC64LE.Fn.update
      (Spec.Sha1.updateContract PPC64LE.abi (48 + 192 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sha1.updateApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 192 .r7 Impl.Sha1.PPC64LE.Stream.update
      verified := Shared.update }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sha1.updatePostOut_local 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_sha1_finalize` as emitted (`Impl.Sha1.PPC64LE.Fn.finalize`) meets its
contract in constant time and returns without secret residue. -/
theorem finalize_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sha1.PPC64LE.Fn.finalize
      (Spec.Sha1.finalizeContract PPC64LE.abi (48 + 192 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sha1.finalizeApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 192 .r6 Impl.Sha1.PPC64LE.Stream.finalize
      verified := Shared.finalize }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sha1.finalizePostOut_local 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_sha1_digest` as emitted (`Impl.Sha1.PPC64LE.Fn.digest`) meets its
contract in constant time and returns without secret residue. -/
theorem digest_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sha1.PPC64LE.Fn.digest
      (Spec.Sha1.digestContract PPC64LE.abi
        (96 + Impl.MdStream.PPC64LE.Digest.frameBytes Impl.Hmac.Stream.PPC64LE.sha1Hash + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sha1.digestApi) {
      code := Impl.MdStream.PPC64LE.Digest.code Impl.Hmac.Stream.PPC64LE.sha1Hash
      verified := Proof.Hmac.Stream.PPC64LE.Sha1.digest }
    496 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.MdStream.Digest.digestPostOut_local 20 Spec.Sha1.hash 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_sha1_init` needs no cleanup: it reads no memory, so what it leaves is a function of its
arguments. It meets its contract in constant time and returns without secret residue. -/
theorem init_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sha1.PPC64LE.Stream.init
      (Spec.Sha1.initContract PPC64LE.abi) 0 :=
  ⟨Proof.Sha1.PPC64LE.Shared.init, Proof.Sha1.PPC64LE.Stream.init_noResidue _ _, (fun _ _ _ h => by cases h),
    Code.fpSafe_of_forall (fun _ => rfl) _⟩

end VG.Proof.Sha1.PPC64LE
