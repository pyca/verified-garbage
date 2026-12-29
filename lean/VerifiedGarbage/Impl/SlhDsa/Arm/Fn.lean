module

public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.Scrub.Arm
public import VerifiedGarbage.Impl.SlhDsa.Arm.Sha2

/-!
# SLH-DSA on ARMv7: the functions as emitted

`vg_slhdsa_*_keygen` of the parameter set `p` over the functions `f` it
calls, then its cleanup (`Impl.Scrub.Arm.scrub`): the registers a callee may
change set to constants. Nothing it calls uses the stack (`thash4`'s
permutation and compression function work in `scratch`), so there is no
stack to zero. `vg_slhdsa_*_sign` and `vg_slhdsa_*_verify` likewise, but
for the 32 bits of their result, with the `signStack` bytes below the stack
pointer, the frames of the hash functions' calls and theirs, zeroed
(`scrubAll`).

`vg_slhdsa_*_sign_deterministic(sk = r0, msg = r1, msg_len = r2, ctx = r3,
ctx_len = [sp], sig = [sp, #4], scratch = [sp, #8])` (`signDetBody`) opens a
frame of 24 bytes, in which it saves `lr` and passes `ctx_len`,
`addrnd = sk + 2n`, the private key's `PK.seed`, `sig` and `scratch` to
`vg_slhdsa_*_sign` on the stack; its cleanup zeroes that frame and
signing's. `vg_slhdsa_*_public_key(sk = r0, pk = r1)` (`publicKeyBody`)
copies the private key's last `2n` bytes to `pk` through `r12`, with no
stack.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.Arm.Fn

open VG.Arm
open VG.Impl.Scrub.Arm (scrub scrubAll)

/-- The bytes of stack signing and verification use below the stack pointer:
the frames around the hash functions' calls (8 bytes for SHAKE's sponge
functions' stack arguments, 16 for SHA-256's `update`), which push nothing
further. -/
def signStack : Nat := 16

/-- `signStack` with the frame record of signing and the copies of its stack
arguments (`Impl.Frame.Arm.framed`): what deterministic signing's call of it uses. -/
def framedStack : Nat := signStack + 24

/-- `vg_slhdsa_*_keygen`, as emitted. -/
def keyGen (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  Impl.Frame.Arm.framed 0 (scrub 0 (Shake.keyGen p f))

/-- `vg_slhdsa_shake_*_sign`, as emitted. -/
def sign (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  Impl.Frame.Arm.framed 4 (scrubAll 32 signStack (Shake.sign p f))

/-- `vg_slhdsa_shake_*_verify`, as emitted. -/
def verify (p : Spec.SlhDsa.Params) (f : Shake.Fns) (g : Verify.VFns) : Prog isa :=
  Impl.Frame.Arm.framed 4 (scrubAll 32 signStack (Verify.verify p f g))

/-- The arguments of signing, in a frame of 24 bytes, from those of
deterministic signing: `ctx_len`, `addrnd = sk + 2n`, `sig` and `scratch`
on the stack, through `lr`, which is saved at `sp + 16` first. -/
def signDetArgs (p : Spec.SlhDsa.Params) : List Instr :=
  [.addSp .r12 0, .str .lr .r12 16, .ldrSp .lr 24, .str .lr .r12 0,
    .dp .add .lr .r0 (.imm (BitVec.ofNat 32 (2 * p.n))), .str .lr .r12 4,
    .ldrSp .lr 28, .str .lr .r12 8, .ldrSp .lr 32, .str .lr .r12 12]

/-- Deterministic signing by a call of `body`, signing, named `name`. -/
def signDetBody (p : Spec.SlhDsa.Params) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.alloc 24) (.seq (.block (signDetArgs p)) (.seq (.call name body) (.block [.ldrSp .lr 16])))
    (.free 24)

/-- `vg_slhdsa_shake_*_sign_deterministic`, as emitted: a call of
`vg_slhdsa_shake_{set}_sign` as emitted. -/
def signDeterministic (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  Impl.Frame.Arm.framed 3 (scrubAll 32 (framedStack + 24) (signDetBody p s!"vg_slhdsa_shake_{set}_sign" (sign p f)))

/-- `vg_slhdsa_sha2_*_keygen`, as emitted. -/
def keyGenSha2 (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  Impl.Frame.Arm.framed 0 (scrub 0 (Sha2.keyGen p f))

/-- `vg_slhdsa_sha2_*_sign`, as emitted. -/
def signSha2 (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  Impl.Frame.Arm.framed 4 (scrubAll 32 signStack (Sha2.sign p f))

/-- `vg_slhdsa_sha2_*_verify`, as emitted. -/
def verifySha2 (p : Spec.SlhDsa.Params) (f : Shake.Fns) (g : Verify.VFns) : Prog isa :=
  Impl.Frame.Arm.framed 4 (scrubAll 32 signStack (Sha2.verify p f g))

/-- `vg_slhdsa_sha2_*_sign_deterministic`, as emitted: a call of
`vg_slhdsa_sha2_{set}_sign` as emitted. -/
def signDeterministicSha2 (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set : String) : Prog isa :=
  Impl.Frame.Arm.framed 3 (scrubAll 32 (framedStack + 24) (signDetBody p s!"vg_slhdsa_sha2_{set}_sign" (signSha2 p f)))

/-- The private key's last `2n` bytes, the public key, copied to `pk`. -/
def publicKeyBody (p : Spec.SlhDsa.Params) : Prog isa :=
  .block (copyWords .r1 0 .r0 (2 * p.n) (p.n / 2))

/-- `vg_slhdsa_*_public_key`, as emitted. -/
def publicKey (p : Spec.SlhDsa.Params) : Prog isa := scrub 0 (publicKeyBody p)

end VG.Impl.SlhDsa.Arm.Fn
