module

public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSel
public import VerifiedGarbage.Impl.Md5.X86_64.Fn
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Spec.Md5.Contract
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Md5.X86_64.Shared
public import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
import VerifiedGarbage.Proof.Md5.Stream
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Md5.X86_64.Lit
meta import VerifiedGarbage.Spec.Md5.Contract
meta import VerifiedGarbage.Proof.Framework.X86_64.Scrub
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Md5.X86_64.Shared
meta import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
meta import VerifiedGarbage.Proof.Md5.Stream
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Md5.X86_64.Lit
import VerifiedGarbage.Proof.Md5.PostOut
meta import VerifiedGarbage.Proof.Md5.PostOut

/-!
# MD5's streaming functions on x86-64, without secret residue

`vg_md5_init`, `vg_md5_update` and `vg_md5_finalize`, each followed by
`Impl.Scrub.X86_64.scrubSel` (`X86_64.Scrub.verifiedScrubbedSel`), which clears
every caller-saved register and the granules of its stack that the residue
analysis (`X86_64.RTaint`) finds may hold secrets. HMAC-MD5 and PBKDF2-HMAC-MD5
call `vg_md5_init`'s code as the internal `vg_md5_init_core`
(`Proof.Pbkdf2.Md.X86_64.Md5.hash`), which clears what it leaves itself. Their
postconditions read the memory on return only within the buffers
(`X86_64.Scrub.PostOut`): the streaming state (`Stream.repr_congr`) and the
digest.
-/

@[expose] public section

namespace VG.Proof.Md5.X86_64

open VG.Spec.Md5 VG.X86_64 VG.X86_64.Scrub

theorem initOut : PostOut (initContract X86_64.abi) (initSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Md5.initPost_out 64)

theorem updateOut (stack : Nat) : PostOut (updateContract X86_64.abi stack) (updateSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Md5.updatePost_out 64)

theorem finalizeOut (stack : Nat) : PostOut (finalizeContract X86_64.abi stack) (finalizeSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Md5.finalizePost_out 64)

/-! ## The registrations -/

/-- `vg_md5_update`'s code. -/
abbrev updateCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 56 .r8
    (.call "vg_md5_update_scratch" Impl.Md5.X86_64.Stream.update)

/-- `vg_md5_finalize`'s code. -/
abbrev finalizeCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 56 .rcx
    (.call "vg_md5_finalize_scratch" Impl.Md5.X86_64.Stream.finalize)

/-! ## The functions as emitted -/

theorem init_codeSp : (Impl.Md5.X86_64.Stream.init).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Md5.initApi`'s function as emitted (`Impl.Md5.X86_64.Fn.init`) meets its contract in
constant time and returns without secret residue. -/
theorem init_scrubbed :
    VerifiedScrubbed target Impl.Md5.X86_64.Fn.init (Spec.Md5.initApi.contract X86_64.abi 0) 0 :=
  verifiedScrubbedSel (api := Spec.Md5.initApi)
    { code := Impl.Md5.X86_64.Stream.init
      verified := Shared.init
      spSafe := init_codeSp }
    .sse [] initOut (RScrub.pubOk_nil _) (by taint_decide)

theorem init_spSafe : Impl.Md5.X86_64.Fn.init.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  scrubKs_spSafe init_codeSp

theorem update_codeSp : (Impl.StackScratch.X86_64.withStackScratch 56 .r8
    (.call "vg_md5_update_scratch" Impl.Md5.X86_64.Stream.update)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Md5.updateApi`'s function as emitted (`Impl.Md5.X86_64.Fn.update`) meets its contract in
constant time and returns without secret residue. -/
theorem update_scrubbed.body :
    VerifiedScrubbed target Impl.Md5.X86_64.Fn.update.body (Spec.Md5.updateApi.contract X86_64.abi 72) 0 :=
  verifiedScrubbedSel (api := Spec.Md5.updateApi)
    { code := updateCode
      stack := 8 + 8 + 56
      verified := Shared.update
      spSafe := update_codeSp }
    .sse [] (updateOut _) (RScrub.pubOk_nil _) (by taint_decide)

/-- `update_scrubbed.body` in a frame with a record. -/
theorem update_scrubbed :
    VerifiedScrubbed target Impl.Md5.X86_64.Fn.update (Spec.Md5.updateApi.contract X86_64.abi 88) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := updateCode) (n := 8 + 8 + 56) update_scrubbed.body (updateOut _)
    update_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem update_spSafe : Impl.Md5.X86_64.Fn.update.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe update_codeSp)

theorem finalize_codeSp : (Impl.StackScratch.X86_64.withStackScratch 56 .rcx
    (.call "vg_md5_finalize_scratch" Impl.Md5.X86_64.Stream.finalize)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Md5.finalizeApi`'s function as emitted (`Impl.Md5.X86_64.Fn.finalize`) meets its contract in
constant time and returns without secret residue. -/
theorem finalize_scrubbed.body :
    VerifiedScrubbed target Impl.Md5.X86_64.Fn.finalize.body (Spec.Md5.finalizeApi.contract X86_64.abi 72) 0 :=
  verifiedScrubbedSel (api := Spec.Md5.finalizeApi)
    { code := finalizeCode
      stack := 8 + 8 + 56
      verified := Shared.finalize
      spSafe := finalize_codeSp }
    .sse [] (finalizeOut _) (RScrub.pubOk_nil _) (by taint_decide)

/-- `finalize_scrubbed.body` in a frame with a record. -/
theorem finalize_scrubbed :
    VerifiedScrubbed target Impl.Md5.X86_64.Fn.finalize (Spec.Md5.finalizeApi.contract X86_64.abi 88) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := finalizeCode) (n := 8 + 8 + 56) finalize_scrubbed.body (finalizeOut _)
    finalize_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem finalize_spSafe : Impl.Md5.X86_64.Fn.finalize.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe finalize_codeSp)
end VG.Proof.Md5.X86_64
