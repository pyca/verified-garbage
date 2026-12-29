module

public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Sha256.Local
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Sha256.X86.Shared
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86.ScrubSel
public import VerifiedGarbage.Impl.Sha256.X86.Fn
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.X86.ScrubCall
public import VerifiedGarbage.Proof.MdStream.X86.DigestInstances
public import VerifiedGarbage.Proof.Sha256.X86.Variants.Interface
public import VerifiedGarbage.Spec.Sha256.Contract
import VerifiedGarbage.Proof.Sha256.X86.Lit
import VerifiedGarbage.Proof.Sha256.PostOut
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Sha256.X86.Shared
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Impl.Sha256.X86.Fn
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.X86.ScrubCall
meta import VerifiedGarbage.Proof.MdStream.X86.DigestInstances
meta import VerifiedGarbage.Proof.Sha256.X86.Variants.Interface
meta import VerifiedGarbage.Spec.Sha256.Contract
meta import VerifiedGarbage.Proof.Sha256.X86.Lit
meta import VerifiedGarbage.Proof.Sha256.PostOut
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# SHA-224's and SHA-256's `init` and one-shot digests on x86 (32-bit), without secret residue

The `init`s of SHA-224 and SHA-256, which call nothing and have no frame,
each followed by the clearing of the registers a callee may change
(`X86.Scrub.verifiedScrubbed`). HMAC, PBKDF2, RSA and the one-shot digests call their
code as the internal `vg_sha224_init_core` and `vg_sha256_init_core`
(`Variants.hmacHash`), whose code is not scrubbed.

The one-shot digests, for every backend, with the doublewords of the stack
they and their callees may leave secret zeroed first
(`X86.Scrub.SelScrub.scrubbed`), given that their
postconditions read the memory on return only within the buffers
(`Proof.Sha256.PostOut`). The streaming `update` and `finalize` are scrubbed
where each backend defines them (`Variants.Backend.update_scrubbed`, …).
-/

@[expose] public section

namespace VG.Proof.Sha256.X86.Scrub

open VG.X86 VG.X86.Scrub

/-- `vg_sha224_init` as emitted (`Impl.Sha256.X86.Fn.init224`) meets its contract in
constant time and returns without secret residue. -/
theorem init224_scrubbed :
    VerifiedScrubbed target Impl.Sha256.X86.Fn.init224 (Spec.Sha256.init224Contract X86.abi) 0 :=
  verifiedScrubbed (api := Spec.Sha256.init224Api)
    { code := Impl.Sha256.X86.Stream.init224, verified := Proof.Sha256.X86.Shared.init224 }

/-- `vg_sha256_init` as emitted (`Impl.Sha256.X86.Fn.init`) meets its contract in constant
time and returns without secret residue. -/
theorem init_scrubbed :
    VerifiedScrubbed target Impl.Sha256.X86.Fn.init (Spec.Sha256.initContract X86.abi) 0 :=
  verifiedScrubbed (api := Spec.Sha256.initApi)
    { code := Impl.Sha256.X86.Stream.init, verified := Proof.Sha256.X86.Shared.init }

/-! ## The one-shot digests, for every backend

A digest calls the backend's streaming `update` and `finalize`
(`Impl.MdStream.X86.Digest`), and is followed by the zeroing of only the
doublewords the residue analysis finds it may leave different in two runs
(`Impl.MdStream.X86.Digest.selWords`, `X86.Scrub.SelScrub.scrubbed`). The
analysis of its code with a backend is evaluated where the backend is
defined, once (`Backend.digestSel`, …): no backend's code is evaluated
again here. -/

open VG.Impl.MdStream.X86.Digest (digest dframe)
open VG.Proof.Sha256.X86.Variants (Backend)

/-- What the frame needs of the digest's code, with stub streaming functions. -/
theorem digestSide : scrubFSide (digest (Proof.Sha256.X86.Variants.hmacHash "" (.block []) (.block []))) []
    (28 + dframe (Proof.Sha256.X86.Variants.hmacHash "" (.block []) (.block []))) = true := by
  lit_decide

theorem digestFill (sfx : String) (u f : Prog isa) (hu : calleeSide u 20 = true) (hf : calleeSide f 20 = true) :
    Fill 20 (digest (Proof.Sha256.X86.Variants.hmacHash "" (.block []) (.block []))) (digest (Proof.Sha256.X86.Variants.hmacHash sfx u f)) := by
  fill_calls

theorem digestFrameable (v : Backend) :
    Frameable (digest (Proof.Pbkdf2.Stream.X86.sha256H v.stream)) []
      (48 + dframe (Proof.Pbkdf2.Stream.X86.sha256H v.stream)) :=
  .of_scrub (scrubFSide_of_fill (digestFill _ _ _ (calleeSide_of_le v.stream.updSU v.updScrub)
    (calleeSide_of_le v.stream.finSU v.finScrub)) digestSide
    (hW := show 28 + dframe (Proof.Sha256.X86.Variants.hmacHash "" (.block []) (.block [])) + 20 ≤ 48 + dframe (Proof.Sha256.X86.Variants.hmacHash "" (.block []) (.block [])) ∧
      (48 + dframe (Proof.Sha256.X86.Variants.hmacHash "" (.block []) (.block []))) % 4 = 0 by decide)) (Proof.MdStream.X86.Digest.sha256_digestSp v.stream)

/-- What the frame needs of the digest's code, with stub streaming functions. -/
theorem digest224Side : scrubFSide (digest (Proof.Sha256.X86.Variants.hmacHash224 "" (.block []) (.block []))) []
    (28 + dframe (Proof.Sha256.X86.Variants.hmacHash224 "" (.block []) (.block []))) = true := by
  lit_decide

theorem digest224Fill (sfx : String) (u f : Prog isa) (hu : calleeSide u 20 = true) (hf : calleeSide f 20 = true) :
    Fill 20 (digest (Proof.Sha256.X86.Variants.hmacHash224 "" (.block []) (.block []))) (digest (Proof.Sha256.X86.Variants.hmacHash224 sfx u f)) := by
  fill_calls

theorem digest224Frameable (v : Backend) :
    Frameable (digest (Proof.Pbkdf2.Stream.X86.sha224H v.stream)) []
      (48 + dframe (Proof.Pbkdf2.Stream.X86.sha224H v.stream)) :=
  .of_scrub (scrubFSide_of_fill (digest224Fill _ _ _ (calleeSide_of_le v.stream.updSU v.updScrub)
    (calleeSide_of_le v.stream.finSU v.finScrub)) digest224Side
    (hW := show 28 + dframe (Proof.Sha256.X86.Variants.hmacHash224 "" (.block []) (.block [])) + 20 ≤ 48 + dframe (Proof.Sha256.X86.Variants.hmacHash224 "" (.block []) (.block [])) ∧
      (48 + dframe (Proof.Sha256.X86.Variants.hmacHash224 "" (.block []) (.block []))) % 4 = 0 by decide)) (Proof.MdStream.X86.Digest.sha224_digestSp v.stream)

theorem digestRegOut (stack : Nat) : PostOut (Spec.Sha256.digestContract X86.abi 32 Spec.Sha256.hash stack) ((Spec.Sha256.digestSig 32).retBits 32) :=
  postOut_of_local ScrubAbi.plain (Proof.Sha256.digestPost_out 32 Spec.Sha256.hash 32 (by decide))

/-- `vg_sha256_digest` with the backend `v`, as emitted (`Impl.Sha256.X86.Fn.digest`),
meets its contract in constant time and returns without secret residue. -/
theorem digest_scrubbed (v : Backend) :
    VerifiedScrubbed target (Impl.Sha256.X86.Fn.digest (Proof.Pbkdf2.Stream.X86.sha256H v.stream))
      (Spec.Sha256.digestContract X86.abi 32 Spec.Sha256.hash (48 + dframe (Proof.Pbkdf2.Stream.X86.sha256H v.stream) + 32)) 0 :=
  framedOf (Proof.Sha256.digest_local X86.abi 32 Spec.Sha256.hash)
    (by
      show ∃ s, (Spec.Sha256.digestContract X86.abi 32 Spec.Sha256.hash (48 + dframe (Proof.Sha256.X86.Variants.hmacHash "" (.block []) (.block [])) + 32)).pre s
      x86_frame_sat)
    (hc := (digestFrameable v).scrubSel (Nat.le_refl _) _ _) (hN := rfl) <|
    SelScrub.scrubbed (api := Spec.Sha256.digest256Api)
      { suffix := v.suffix
        code := digest (Proof.Pbkdf2.Stream.X86.sha256H v.stream)
        stack := 48 + dframe (Proof.Pbkdf2.Stream.X86.sha256H v.stream)
        verified := Proof.MdStream.X86.Digest.sha256_digest v.stream
        spSafe := Proof.MdStream.X86.Digest.sha256_digestSp v.stream }
      v.digestSel (digestRegOut _)

/-- No instruction of `vg_sha256_digest` with the backend `v`, as emitted, writes `esp`
but in its frames and calls. -/
theorem digest_spSafe (v : Backend) :
    (Impl.Sha256.X86.Fn.digest (Proof.Pbkdf2.Stream.X86.sha256H v.stream)).all
      (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framed_spSafe <|
    scrubSel_spSafe (Proof.MdStream.X86.Digest.sha256_digestSp v.stream)

theorem digest224RegOut (stack : Nat) : PostOut (Spec.Sha256.digestContract X86.abi 28 Spec.Sha256.sha224 stack) ((Spec.Sha256.digestSig 28).retBits 32) :=
  postOut_of_local ScrubAbi.plain (Proof.Sha256.digestPost_out 28 Spec.Sha256.sha224 32 (by decide))

/-- `vg_sha224_digest` with the backend `v`, as emitted (`Impl.Sha256.X86.Fn.digest`),
meets its contract in constant time and returns without secret residue. -/
theorem digest224_scrubbed (v : Backend) :
    VerifiedScrubbed target (Impl.Sha256.X86.Fn.digest (Proof.Pbkdf2.Stream.X86.sha224H v.stream))
      (Spec.Sha256.digestContract X86.abi 28 Spec.Sha256.sha224 (48 + dframe (Proof.Pbkdf2.Stream.X86.sha224H v.stream) + 32)) 0 :=
  framedOf (Proof.Sha256.digest_local X86.abi 28 Spec.Sha256.sha224)
    (by
      show ∃ s, (Spec.Sha256.digestContract X86.abi 28 Spec.Sha256.sha224 (48 + dframe (Proof.Sha256.X86.Variants.hmacHash224 "" (.block []) (.block [])) + 32)).pre s
      x86_frame_sat)
    (hc := (digest224Frameable v).scrubSel (Nat.le_refl _) _ _) (hN := rfl) <|
    SelScrub.scrubbed (api := Spec.Sha256.digest224Api)
      { suffix := v.suffix
        code := digest (Proof.Pbkdf2.Stream.X86.sha224H v.stream)
        stack := 48 + dframe (Proof.Pbkdf2.Stream.X86.sha224H v.stream)
        verified := Proof.MdStream.X86.Digest.sha224_digest v.stream
        spSafe := Proof.MdStream.X86.Digest.sha224_digestSp v.stream }
      v.digest224Sel (digest224RegOut _)

/-- No instruction of `vg_sha224_digest` with the backend `v`, as emitted, writes `esp`
but in its frames and calls. -/
theorem digest224_spSafe (v : Backend) :
    (Impl.Sha256.X86.Fn.digest (Proof.Pbkdf2.Stream.X86.sha224H v.stream)).all
      (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framed_spSafe <|
    scrubSel_spSafe (Proof.MdStream.X86.Digest.sha224_digestSp v.stream)

end VG.Proof.Sha256.X86.Scrub
