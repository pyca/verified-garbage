module

import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSel
public import VerifiedGarbage.Impl.Rc2.X86_64.Fn
public import VerifiedGarbage.Spec.Rc2.Contract
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Rc2.X86_64.Stream.Frame
public import VerifiedGarbage.Proof.Rc2.X86_64.Cbc.Chained
public import VerifiedGarbage.Proof.Framework.X86_64.Recorded
import VerifiedGarbage.Proof.Rc2.Scratch
import VerifiedGarbage.Proof.Rc2.CbcScratch
import VerifiedGarbage.Proof.Rc2.X86_64.Cbc.Lit
import VerifiedGarbage.Proof.Rc2.X86_64.Lit
import VerifiedGarbage.Proof.Rc2.X86_64.Stream.Lit
import VerifiedGarbage.Proof.Rc2.X86_64.SharedLit
import VerifiedGarbage.Proof.Rc2.X86_64.FnLit
import VerifiedGarbage.Proof.Framework.EntryLocal
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
meta import VerifiedGarbage.Spec.Rc2.Contract
meta import VerifiedGarbage.Proof.Framework.X86_64.Scrub
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Rc2.X86_64.Stream.Frame
meta import VerifiedGarbage.Proof.Rc2.X86_64.Cbc.Chained
meta import VerifiedGarbage.Proof.Rc2.Scratch
meta import VerifiedGarbage.Proof.Rc2.CbcScratch
meta import VerifiedGarbage.Proof.Rc2.X86_64.Cbc.Lit
meta import VerifiedGarbage.Proof.Rc2.X86_64.Lit
meta import VerifiedGarbage.Proof.Rc2.X86_64.Stream.Lit
meta import VerifiedGarbage.Proof.Rc2.X86_64.SharedLit
meta import VerifiedGarbage.Proof.Rc2.X86_64.FnLit
meta import VerifiedGarbage.Proof.Framework.EntryLocal

/-!
# RC2 on x86-64, without secret residue

`vg_rc2_cbc_init`, `vg_rc2_cbc_encrypt_chained` and
`vg_rc2_cbc_decrypt_chained`, each followed by `Impl.Scrub.X86_64.scrubSel`
(`X86_64.Scrub.verifiedScrubbedSel`), which clears every caller-saved register
and the granules of its stack that the residue analysis (`X86_64.RTaint`) finds
may hold secrets. Their postconditions read the memory on return only within
their buffers (`X86_64.Scrub.PostOut`), as their frames already show
(`X86_64.Verified.stackArgScratchWiped`'s and
`X86_64.Verified.stackScratchWiped`'s `hpost`).
-/

@[expose] public section

namespace VG.Proof.Rc2.X86_64.Scrub

open VG.X86_64 VG.X86_64.Scrub

/-! ## Postconditions -/

theorem cbcInitOut : PostOut (Spec.Rc2.cbcInitContract X86_64.abi 608) (Spec.Rc2.cbcInitSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Rc2.cbcInitPostOut_local _)

theorem cbcEncryptChainedOut :
    PostOut (Spec.Rc2.cbcEncryptChainedContract X86_64.abi 528) (Spec.Rc2.cbcChainedSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Rc2.cbcEncChainedPostOut_local (pb := 64))

theorem cbcDecryptChainedOut :
    PostOut (Spec.Rc2.cbcDecryptChainedContract X86_64.abi 528) (Spec.Rc2.cbcChainedSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Rc2.cbcDecChainedPostOut_local (pb := 64))

/-! ## The functions as emitted -/

/-- `vg_rc2_cbc_init` before its key expansion takes a frame record
(`Impl.Rc2.X86_64.Fn.cbcInit.body`) meets its contract in constant time and
returns without secret residue. -/
theorem cbcInit_scrubbed.body :
    VerifiedScrubbed target Impl.Rc2.X86_64.Fn.cbcInit.body (Spec.Rc2.cbcInitApi.contract X86_64.abi 608) 32 :=
  verifiedScrubbedSel (api := Spec.Rc2.cbcInitApi)
    { code := Impl.StackScratch.X86_64.withStackArgScratchWiped 592 0 72
        (Impl.Rc2.X86_64.Shared.init Impl.Rc2.X86_64.Shared.piCall)
      stack := 608
      verified := Proof.Rc2.X86_64.Stream.init_framed } .sse [(8, 2)] cbcInitOut (RScrub.pubOk_nil _)
    (by taint_decide)

theorem cbcInit_local : LocalContract X86_64.abi Spec.Rc2.cbcInitSig fun n => Spec.Rc2.cbcInitContract X86_64.abi n := by
  entry_local [Spec.Rc2.cbcInitSig]
  all_goals (rename_i hi; rw [BitVec.setWidth_eq] at hi; omega)

/-- A state satisfying `vg_rc2_cbc_init`'s precondition with the stack of its
records. -/
def cbcInitSat : State :=
  { Proof.Rc2.X86_64.Stream.initSatState with rd := [⟨0x1000, 0⟩, ⟨0x2000, 0⟩], wr := [⟨0x3000, 144⟩] }

theorem cbcInitSat_pre : ∃ s, (Spec.Rc2.cbcInitContract X86_64.abi (608 + 8 * 1 + 16)).pre s := by
  implies_sat [Spec.Rc2.cbcInitContract, Spec.Rc2.cbcInitSig, Spec.Rc2.cbcInitPost, X86_64.abi,
    X86_64.argRegs] [cbcInitSat, Proof.Rc2.X86_64.Stream.initSatState] using cbcInitSat

/-- `vg_rc2_cbc_init` as emitted (`Impl.Rc2.X86_64.Fn.cbcInit`), its key
expansion in a frame with a record, meets its contract in constant time and
returns without secret residue. -/
theorem cbcInit_scrubbed :
    VerifiedScrubbed target Impl.Rc2.X86_64.Fn.cbcInit (Spec.Rc2.cbcInitApi.contract X86_64.abi (608 + 8 + 16)) 32 :=
  recordedFramed (K := fun n => Spec.Rc2.cbcInitContract X86_64.abi n) (stack := 608) (d := 1) (skip := [])
    RecAbi.abi FrameAbi.plain cbcInit_local cbcInit_scrubbed.body (by lit_decide) (by lit_decide) (by lit_decide)
    (fun _ _ _ n hn => absurd (List.isEmpty_iff.mp (by lit_decide : (UpperLock.inames Impl.Rc2.X86_64.Fn.cbcInit.body).isEmpty = true) ▸ hn) (List.not_mem_nil))
    (by decide) cbcInitSat_pre (by decide)

/-- `vg_rc2_cbc_encrypt_chained` as emitted (`Impl.Rc2.X86_64.Fn.cbcEncryptChained`). -/
theorem cbcEncryptChained_scrubbed.body :
    VerifiedScrubbed target Impl.Rc2.X86_64.Fn.cbcEncryptChained.body
      (Spec.Rc2.cbcEncryptChainedContract X86_64.abi 528) 0 :=
  verifiedScrubbedSel (api := Spec.Rc2.cbcEncryptChainedApi)
    { code := Impl.StackScratch.X86_64.withStackScratchWiped 520 .r8 64 Impl.Rc2.X86_64.Cbc.encrypt
      stack := 528
      verified := Proof.Rc2.X86_64.Cbc.encryptChained_framed } .sse [(8, 1)] cbcEncryptChainedOut
    (RScrub.pubOk_nil _) (by taint_decide)

theorem cbcEncryptChained_scrubbed :
    VerifiedScrubbed target Impl.Rc2.X86_64.Fn.cbcEncryptChained
      (Spec.Rc2.cbcEncryptChainedContract X86_64.abi (528 + 16)) 0 :=
  framed_scrubbedS FrameAbi.plain cbcEncryptChained_scrubbed.body
    (fun _ _ _ n hn => absurd (List.isEmpty_iff.mp (by lit_decide : (UpperLock.inames Impl.Rc2.X86_64.Fn.cbcEncryptChained.body).isEmpty = true) ▸ hn) (List.not_mem_nil))
    (by decide) (by lit_decide) (by lit_decide) cbcEncryptChainedOut
    (VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

/-- `vg_rc2_cbc_decrypt_chained` as emitted (`Impl.Rc2.X86_64.Fn.cbcDecryptChained`). -/
theorem cbcDecryptChained_scrubbed.body :
    VerifiedScrubbed target Impl.Rc2.X86_64.Fn.cbcDecryptChained.body
      (Spec.Rc2.cbcDecryptChainedContract X86_64.abi 528) 0 :=
  verifiedScrubbedSel (api := Spec.Rc2.cbcDecryptChainedApi)
    { code := Impl.StackScratch.X86_64.withStackScratchWiped 520 .r8 64 Impl.Rc2.X86_64.Cbc.decrypt
      stack := 528
      verified := Proof.Rc2.X86_64.Cbc.decryptChained_framed } .sse [(8, 1)] cbcDecryptChainedOut
    (RScrub.pubOk_nil _) (by taint_decide)

theorem cbcDecryptChained_scrubbed :
    VerifiedScrubbed target Impl.Rc2.X86_64.Fn.cbcDecryptChained
      (Spec.Rc2.cbcDecryptChainedContract X86_64.abi (528 + 16)) 0 :=
  framed_scrubbedS FrameAbi.plain cbcDecryptChained_scrubbed.body
    (fun _ _ _ n hn => absurd (List.isEmpty_iff.mp (by lit_decide : (UpperLock.inames Impl.Rc2.X86_64.Fn.cbcDecryptChained.body).isEmpty = true) ▸ hn) (List.not_mem_nil))
    (by decide) (by lit_decide) (by lit_decide) cbcDecryptChainedOut
    (VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

end VG.Proof.Rc2.X86_64.Scrub
