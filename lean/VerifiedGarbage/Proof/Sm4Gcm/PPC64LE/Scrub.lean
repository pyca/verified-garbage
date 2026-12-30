module

public import VerifiedGarbage.Impl.Sm4Gcm.PPC64LE.Fn
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Sm4Gcm.PPC64LE.Frame
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.Frame
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedArgs
import VerifiedGarbage.Proof.Sm4Gcm.Scratch
import VerifiedGarbage.Proof.AesGcm.Scratch
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Sm4.PPC64LE.Ctr32Lit
import VerifiedGarbage.Proof.Sm4.PPC64LE.Lit
import VerifiedGarbage.Proof.Gcm.PPC64LE.Vpmsum.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-!
# SM4-GCM on PPC64LE, without secret residue

Each function keeps its working space in two frames, one inside the other
(the GHASH space `W` and SM4's `X`), which it does not
zero: the tail after it wipes the whole stack its frames use, its contract's
`stack`, and clears the volatile registers it may write
(`PPC64LE.Scrub.verifiedScrubbedAll`). Their postconditions read the memory on return
only within their buffers, by the target-independent lemmas the frames'
proofs use (`Proof/Sm4Gcm/Scratch.lean`, `Proof/AesGcm/Scratch.lean`).

The registrations take GHASH's law (`Proof.Gcm.PPC64LE.GhashLaw`) as an
instance, as the frames' proofs do, so that only the registration file
imports its proof and the algebra it needs.
-/

@[expose] public section

namespace VG.Proof.Sm4Gcm.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub

/-! ## Postconditions -/

theorem initOut (stack : Nat) :
    PostOut (Spec.Sm4.Gcm.initContract PPC64LE.abi stack) (Spec.Sm4.Gcm.initSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4Gcm.initPostOut_local _)

theorem sealOut (stack : Nat) :
    PostOut (Spec.Sm4.Gcm.sealContract PPC64LE.abi stack) (Spec.Sm4.Gcm.sealSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4Gcm.sealPostOut_local _)

theorem openOut (stack : Nat) :
    PostOut (Spec.Sm4.Gcm.openContract PPC64LE.abi stack) (Spec.Sm4.Gcm.openSig.retBits 64) :=
  postOut_of_local (leak := some _) ScrubAbi.plain (Proof.Sm4Gcm.openPostOut_local _)

theorem streamEncryptOut (stack : Nat) :
    PostOut (Spec.Sm4.Gcm.streamCryptSig.contract PPC64LE.abi
        (post := Spec.Sm4.Gcm.streamEncryptPost PPC64LE.abi.ptrBits) (writeArgs := true) (stack := stack))
      (Spec.Sm4.Gcm.streamCryptSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4Gcm.streamEncryptPostOut_local _)

theorem streamDecryptOut (stack : Nat) :
    PostOut (Spec.Sm4.Gcm.streamCryptSig.contract PPC64LE.abi
        (post := Spec.Sm4.Gcm.streamDecryptPost PPC64LE.abi.ptrBits) (writeArgs := true) (stack := stack))
      (Spec.Sm4.Gcm.streamCryptSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4Gcm.streamDecryptPostOut_local _)

theorem streamFinishOut (stack : Nat) :
    PostOut (Spec.Sm4.Gcm.streamFinishSig.contract PPC64LE.abi
        (post := Spec.Sm4.Gcm.streamFinishPost PPC64LE.abi.ptrBits) (writeArgs := true) (stack := stack))
      (Spec.Sm4.Gcm.streamFinishSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4Gcm.streamFinishPostOut_local _)

theorem streamVerifyOut (stack : Nat) :
    PostOut (Spec.Sm4.Gcm.streamVerifySig.contract PPC64LE.abi
        (post := Spec.Sm4.Gcm.streamVerifyPost PPC64LE.abi.ptrBits) (writeArgs := true) (stack := stack))
      (Spec.Sm4.Gcm.streamVerifySig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4Gcm.streamVerifyPostOut_local _)

/-! ## The functions as emitted -/

variable [VG.Proof.Gcm.PPC64LE.GhashLaw]

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] in
/-- `vg_sm4_gcm_init` as emitted (`Impl.Sm4Gcm.PPC64LE.Fn.init`) meets its
contract in constant time and returns without secret residue. -/
theorem init_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sm4Gcm.PPC64LE.Fn.init
      (Spec.Sm4.Gcm.initContract PPC64LE.abi (784 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sm4.Gcm.initApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r5
        (Impl.StackScratch.PPC64LE.withStackScratch 464 .r6 Impl.Sm4Gcm.PPC64LE.init)
      verified := init_framed }
    784 Impl.Sm4Gcm.PPC64LE.Fn.written
    (initOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] in
/-- `vg_sm4_gcm_seal` as emitted (`Impl.Sm4Gcm.PPC64LE.Fn.seal`) meets its
contract in constant time and returns without secret residue. -/
theorem seal_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.Sm4Gcm.PPC64LE.Fn.seal
      (Spec.Sm4.Gcm.sealContract PPC64LE.abi (944 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sm4.Gcm.sealApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchArgs 400 0
        (Impl.StackScratch.PPC64LE.withStackScratchArgs 544 1 Impl.Sm4Gcm.PPC64LE.«seal»)
      verified := seal_framed }
    944 Impl.Sm4Gcm.PPC64LE.Fn.written (sealOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] in
/-- `vg_sm4_gcm_open`'s contract reads the memory only within its buffers. -/
private theorem open_local {M : ISA} (A : Abi M) : LocalContract A Spec.Sm4.Gcm.openSig
    fun n => Spec.Sm4.Gcm.openContract A n := by
  entry_local [Spec.Sm4.Gcm.openSig, Spec.Sm4.Gcm.openPost, Spec.Sm4.Gcm.openLeak]

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] in
/-- A state that meets `vg_sm4_gcm_open`'s contract with the stack its frame record and the copy of
its stack argument take (`framedArgs`). -/
theorem openArgsSat : ∃ s, (Spec.Sm4.Gcm.openContract PPC64LE.abi 1128).pre s := by
  implies_sat [Spec.Sm4.Gcm.openContract, Spec.Sm4.Gcm.openSig, Spec.Sm4.Gcm.openPost, Spec.Sm4.Gcm.openLeak,
    PPC64LE.abi, PPC64LE.argRegs, stackArg, stackArgAddr, List.getD, List.range, List.range.loop]
    [openFrameSat, openSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using openFrameSat

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] in
/-- `vg_sm4_gcm_open` as emitted (`Impl.Sm4Gcm.PPC64LE.Fn.open`) meets its
contract in constant time and returns without secret residue. -/
theorem open_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.Sm4Gcm.PPC64LE.Fn.open
      (Spec.Sm4.Gcm.openContract PPC64LE.abi 1128) 32 :=
  (fun hs => framedArgsScrubbedAll (ts := []) (open_local PPC64LE.abi)
    (verifiedScrubbedAll (api := Spec.Sm4.Gcm.openApi) {
        code := Impl.StackScratch.PPC64LE.withStackScratchArgs 400 1
          (Impl.StackScratch.PPC64LE.withStackScratchArgs 560 2 Impl.Sm4Gcm.PPC64LE.«open»)
        verified := open_framed }
      960 Impl.Sm4Gcm.PPC64LE.Fn.written (openOut _) hs) hs openArgsSat)
    (by dsimp only; lit_decide)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] in

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] in

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] in
/-- `vg_sm4_gcm_stream_encrypt` as emitted
(`Impl.Sm4Gcm.PPC64LE.Fn.streamEncrypt`) meets its contract in constant time
and returns without secret residue. -/
theorem streamEncrypt_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.Sm4Gcm.PPC64LE.Fn.streamEncrypt
      (Sig.contract PPC64LE.abi Spec.Sm4.Gcm.streamCryptSig (Curry.const (fun _ => True) (Spec.Sm4.Gcm.streamCryptSig.words PPC64LE.abi.ptrBits)) (Spec.Sm4.Gcm.streamEncryptPost PPC64LE.abi.ptrBits) true (784 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sm4.Gcm.streamEncryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r9
        (Impl.StackScratch.PPC64LE.withStackScratch 464 .r10 Impl.Sm4Gcm.PPC64LE.streamEncrypt)
      verified := streamEncrypt_framed }
    784 Impl.Sm4Gcm.PPC64LE.Fn.written (streamEncryptOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] in
/-- `vg_sm4_gcm_stream_decrypt` as emitted
(`Impl.Sm4Gcm.PPC64LE.Fn.streamDecrypt`) meets its contract in constant time
and returns without secret residue. -/
theorem streamDecrypt_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.Sm4Gcm.PPC64LE.Fn.streamDecrypt
      (Sig.contract PPC64LE.abi Spec.Sm4.Gcm.streamCryptSig (Curry.const (fun _ => True) (Spec.Sm4.Gcm.streamCryptSig.words PPC64LE.abi.ptrBits)) (Spec.Sm4.Gcm.streamDecryptPost PPC64LE.abi.ptrBits) true (784 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sm4.Gcm.streamDecryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r9
        (Impl.StackScratch.PPC64LE.withStackScratch 464 .r10 Impl.Sm4Gcm.PPC64LE.streamDecrypt)
      verified := streamDecrypt_framed }
    784 Impl.Sm4Gcm.PPC64LE.Fn.written (streamDecryptOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] in
/-- `vg_sm4_gcm_stream_finish` as emitted (`Impl.Sm4Gcm.PPC64LE.Fn.streamFinish`)
meets its contract in constant time and returns without secret residue. -/
theorem streamFinish_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.Sm4Gcm.PPC64LE.Fn.streamFinish
      (Sig.contract PPC64LE.abi Spec.Sm4.Gcm.streamFinishSig (Curry.const (fun _ => True) (Spec.Sm4.Gcm.streamFinishSig.words PPC64LE.abi.ptrBits)) (Spec.Sm4.Gcm.streamFinishPost PPC64LE.abi.ptrBits) true (784 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sm4.Gcm.streamFinishApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r8
        (Impl.StackScratch.PPC64LE.withStackScratch 464 .r9 Impl.Sm4Gcm.PPC64LE.streamFinish)
      verified := streamFinish_framed }
    784 Impl.Sm4Gcm.PPC64LE.Fn.written (streamFinishOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] in
/-- `vg_sm4_gcm_stream_verify` as emitted (`Impl.Sm4Gcm.PPC64LE.Fn.streamVerify`)
meets its contract in constant time and returns without secret residue. -/
theorem streamVerify_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.Sm4Gcm.PPC64LE.Fn.streamVerify
      (Sig.contract PPC64LE.abi Spec.Sm4.Gcm.streamVerifySig (Curry.const (fun _ => True) (Spec.Sm4.Gcm.streamVerifySig.words PPC64LE.abi.ptrBits)) (Spec.Sm4.Gcm.streamVerifyPost PPC64LE.abi.ptrBits) true (784 + 56)) 32 :=
  framedScrubbedAll (api := Spec.Sm4.Gcm.streamVerifyApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r9
        (Impl.StackScratch.PPC64LE.withStackScratch 464 .r10 Impl.Sm4Gcm.PPC64LE.streamVerify)
      verified := streamVerify_framed }
    784 Impl.Sm4Gcm.PPC64LE.Fn.written (streamVerifyOut _) (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

end VG.Proof.Sm4Gcm.PPC64LE.Scrub
