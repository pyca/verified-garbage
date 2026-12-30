module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Shake
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Verify
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Sha2
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Thash4Sha2
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.CallLr.PPC64LE

/-! # SLH-DSA on PPC64LE: the functions as emitted

`vg_slhdsa_shake_*_keygen` of the parameter set `p` over the functions `f`
it calls, then its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`): every volatile
register cleared (`Clear.all`), `r3` with them as it returns nothing; it
uses no stack (the two-way permutation `thash4` calls makes no frame).
`vg_slhdsa_shake_*_verify` likewise, but for the 32 bits of its result, with
the 48 bytes below the stack pointer, the frame of the sponge functions it
calls, zeroed. `vg_slhdsa_shake_*_sign` calls signing's body
(`vg_slhdsa_shake_*_sign_body`, signing without its cleanup, which
deterministic signing calls too) in a frame of 48 bytes that keeps the return
address (`Impl.CallLr.PPC64LE.callLr`), so that the body's code is emitted
once; its cleanup zeroes the 96 bytes below the stack pointer, the frame and
signing's.

`vg_slhdsa_shake_*_sign_deterministic(sk = r3, msg = r4, msg_len = r5,
ctx = r6, ctx_len = r7, sig = r8, scratch = r9)` (`signDetBody`) saves its
return address in a frame of 48 bytes and calls signing's body
(`vg_slhdsa_shake_*_sign_body`, signing without its cleanup) with `sig` and `scratch` moved to `r9` and `r10` and `addrnd = r8 = sk + 2n`,
the private key's `PK.seed`; its cleanup zeroes the 96 bytes below the
stack pointer, the frame and signing's. `vg_slhdsa_shake_*_public_key(sk =
r3, pk = r4)` (`publicKeyBody`) copies the private key's last `2n` bytes to
`pk` through `r7`, with no stack, and clears `r7`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAll scrubAllShared Clear)
open VG.Impl.CallLr.PPC64LE (callLr)

/-- `vg_slhdsa_*_keygen`, as emitted. -/
def keyGen (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  framed (scrubAllShared 0 0 (Shake.keyGen p f))

/-- `vg_slhdsa_shake_*_sign`, as emitted: a call of signing's body,
`vg_slhdsa_shake_{set}_sign_body`. -/
def sign (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  framed (scrubAllShared 32 112 (callLr s!"vg_slhdsa_shake_{set}_sign_body" (Shake.sign p f)))

/-- `vg_slhdsa_shake_*_verify`, as emitted. -/
def verify (p : Spec.SlhDsa.Params) (f : Shake.Fns) (g : Verify.VFns) : Prog isa :=
  framed (scrubAllShared 32 112 (Verify.verify p f g))

/-- The arguments of signing, from those of deterministic signing: `sig` and
`scratch` one register up, and `addrnd = sk + 2n`. -/
def signDetArgs (p : Spec.SlhDsa.Params) : List Instr :=
  [.addi .r10 .r9 0, .addi .r9 .r8 0, .addi .r8 .r3 (2 * p.n)]

/-- Deterministic signing by a call of `body`, signing, named `name`, with
the return address saved in a frame. -/
def signDetBody (p : Spec.SlhDsa.Params) (name : String) (body : Prog isa) : Prog isa :=
  .seq (.block [.mflr .r0])
    (.seq (.frame (.push .r0) (.seq (.block (signDetArgs p)) (.call name body)) (.pop .r0))
      (.block [.mtlr .r0]))

/-- `vg_slhdsa_shake_*_sign_deterministic`, as emitted: a call of
signing's body, `vg_slhdsa_shake_{set}_sign_body`, an internal function
(signing without its cleanup, which makes frames of its own). -/
def signDeterministic (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  framed (scrubAllShared 32 112 (signDetBody p s!"vg_slhdsa_shake_{set}_sign_body" (Shake.sign p f)))

/-- `vg_slhdsa_sha2_*_sign`, as emitted: a call of signing's body,
`vg_slhdsa_sha2_{set}_sign_body` (SHA2's hashes of the message, `Sha2.lean`,
whose streaming functions' frames are within the body's 48 bytes). -/
def signSha2 (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  framed (scrubAllShared 32 112 (callLr s!"vg_slhdsa_sha2_{set}_sign_body" (Sha2.sign p f)))

/-- `vg_slhdsa_sha2_*_verify`, as emitted. -/
def verifySha2 (p : Spec.SlhDsa.Params) (f : Shake.Fns) (g : Verify.VFns) : Prog isa :=
  framed (scrubAllShared 32 112 (Sha2.verify p f g))

/-- `vg_slhdsa_sha2_*_sign_deterministic`, as emitted: a call of signing's
body, `vg_slhdsa_sha2_{set}_sign_body`. -/
def signDeterministicSha2 (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  framed (scrubAllShared 32 112 (signDetBody p s!"vg_slhdsa_sha2_{set}_sign_body" (Sha2.sign p f)))

/-- The private key's last `2n` bytes, the public key, copied to `pk`. -/
def publicKeyBody (p : Spec.SlhDsa.Params) : Prog isa :=
  .block (copyWords .r4 0 .r3 (2 * p.n) (p.n / 4))

/-- `vg_slhdsa_*_public_key`, as emitted. -/
def publicKey (p : Spec.SlhDsa.Params) : Prog isa :=
  scrubAll 0 0 ⟨false, false, [.r7], false, [], []⟩ (publicKeyBody p)

end VG.Impl.SlhDsa.PPC64LE.Fn
