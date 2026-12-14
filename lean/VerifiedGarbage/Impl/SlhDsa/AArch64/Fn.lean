module

public import VerifiedGarbage.Impl.SlhDsa.AArch64.Shake
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Verify
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Sha2
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes

/-! # SLH-DSA (SHAKE) on AArch64: the functions as emitted

`vg_slhdsa_shake_*_keygen` of the parameter set `p` over the functions `f`
it calls, then its cleanup (`Impl.Scrub.AArch64.scrubAll`): every register
the calling convention does not preserve cleared (`Clear.all`), `x0` with
them as it returns nothing, and the 32 bytes below the stack pointer, which
the two-way permutation that `thash4` calls uses, zeroed (its calls, `bl`,
store nothing on the stack). `vg_slhdsa_shake_*_sign` and
`vg_slhdsa_shake_*_verify` likewise, but for the 32 bits of their result,
with the 48 bytes below the stack pointer, the frame of the sponge functions
they call and their permutation's, zeroed.

`vg_slhdsa_shake_*_sign_deterministic(sk = x0, msg = x1, msg_len = x2,
ctx = x3, ctx_len = x4, sig = x5, scratch = x6)` (`signDetBody`) saves `x30`
in a frame of 16 bytes and calls `vg_slhdsa_shake_*_sign` with `sig` and
`scratch` moved to `x6` and `x7` and `addrnd = x5 = sk + 2n`, the private
key's `PK.seed`; its cleanup zeroes the 64 bytes below the stack pointer,
the frame and signing's. `vg_slhdsa_shake_*_public_key(sk = x0, pk = x1)`
(`publicKeyBody`) copies the private key's last `2n` bytes to `pk` through
`v16`, with no stack, and clears the registers it writes (`scrubOf 0`).
-/

@[expose] public section

namespace VG.Impl.SlhDsa.AArch64.Fn

open VG.AArch64
open VG.Impl.Scrub.AArch64 (scrubAll scrubOf Clear)

/-- `vg_slhdsa_shake_*_keygen`, as emitted. -/
def keyGen (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  scrubAll 32 0 Clear.all (Shake.keyGen p f)

/-- `vg_slhdsa_shake_*_sign`, as emitted. -/
def sign (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  scrubAll 48 32 Clear.all (Shake.sign p f)

/-- `vg_slhdsa_shake_*_verify`, as emitted. -/
def verify (p : Spec.SlhDsa.Params) (f : Shake.Fns) (g : Verify.VFns) : Prog isa :=
  scrubAll 48 32 Clear.all (Verify.verify p f g)

/-- The arguments of signing, from those of deterministic signing: `sig` and
`scratch` one register up, and `addrnd = sk + 2n`. -/
def signDetArgs (p : Spec.SlhDsa.Params) : List Instr :=
  [.addImm .x .x7 .x6 0, .addImm .x .x6 .x5 0, .addImm .x .x5 .x0 (2 * p.n)]

/-- Deterministic signing by a call of `body`, signing, named `name`, with
`x30` saved in a frame. -/
def signDetBody (p : Spec.SlhDsa.Params) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.push .x30) (.seq (.block (signDetArgs p)) (.call name body)) (.pop .x30)

/-- `vg_slhdsa_shake_*_sign_deterministic`, as emitted: a call of
`vg_slhdsa_shake_{set}_sign{sfx}` as emitted. -/
def signDeterministic (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set sfx : String) : Prog isa :=
  scrubAll 64 32 Clear.all (signDetBody p s!"vg_slhdsa_shake_{set}_sign{sfx}" (sign p f))

/-- `vg_slhdsa_sha2_*_sign`, as emitted: the SHAKE code's cleanup, over SHA2's
hashes of the message (`Sha2.lean`), whose streaming functions' frames are
within the 48 bytes. -/
def signSha2 (p : Spec.SlhDsa.Params) (f : Sha2.Fns) : Prog isa :=
  scrubAll 48 32 Clear.all (Sha2.sign p f)

/-- `vg_slhdsa_sha2_*_verify`, as emitted. -/
def verifySha2 (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (g : Verify.VFns) : Prog isa :=
  scrubAll 48 32 Clear.all (Sha2.verify p f g)

/-- `vg_slhdsa_sha2_*_sign_deterministic`, as emitted: a call of
`vg_slhdsa_sha2_{set}_sign{sfx}` as emitted. -/
def signDeterministicSha2 (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (set sfx : String) : Prog isa :=
  scrubAll 64 32 Clear.all (signDetBody p s!"vg_slhdsa_sha2_{set}_sign{sfx}" (signSha2 p f))

/-- The private key's last `2n` bytes, the public key, copied to `pk`. -/
def publicKeyBody (p : Spec.SlhDsa.Params) : Prog isa :=
  .block (copyWords .x1 0 .x0 (2 * p.n) (p.n / 4))

/-- `vg_slhdsa_shake_*_public_key`, as emitted. -/
def publicKey (p : Spec.SlhDsa.Params) : Prog isa := scrubOf 0 0 (publicKeyBody p)

end VG.Impl.SlhDsa.AArch64.Fn
