module

public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Shake
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Verify
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Sha2
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Thash4Sha2
public import VerifiedGarbage.Impl.Scrub.RISCV64
public import VerifiedGarbage.Impl.Words.RISCV64.Bytes
public import VerifiedGarbage.Impl.Frame.RISCV64
public import VerifiedGarbage.Impl.CallRa.RISCV64

/-! # SLH-DSA on RISC-V: the functions as emitted

`vg_slhdsa_shake_*_keygen` of the parameter set `p` over the functions `f`
it calls, then its cleanup (`Impl.Scrub.RISCV64.scrubAll`): every
caller-saved register cleared, `a0` with them as it returns nothing, and
the 608 bytes below the stack pointer, the permutation's frame, zeroed.
`vg_slhdsa_shake_*_sign` and `vg_slhdsa_shake_*_verify` likewise, but for
the 32 bits of their result, with the 1168 bytes below the stack pointer,
the frames of the sponge functions and of their permutation, zeroed. The
SHA2 parameter sets' functions use less (their `thash` calls the compression
function, which takes no frame, and SHA-256's streaming functions, which
signing and verification call, take 144 bytes), but their proofs are those
of the SHAKE code, whose contracts allow `thash` 608 bytes below the stack
pointer: their cleanups zero 608.

`vg_slhdsa_*_sign_deterministic(sk = a0, msg = a1, msg_len = a2,
ctx = a3, ctx_len = a4, sig = a5, scratch = a6)` (`signDetBody`) saves `ra`
in a frame of 16 bytes and calls `vg_slhdsa_*_sign` with `sig` and
`scratch` moved to `a6` and `a7` and `addrnd = a5 = sk + 2n`, the private
key's `PK.seed`; its cleanup zeroes that frame and signing's stack too.
`vg_slhdsa_*_public_key(sk = a0, pk = a1)` (`publicKeyBody`) copies the
private key's last `2n` bytes to `pk` a byte at a time in a loop, with no
stack.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.RISCV64.Fn

open VG.Impl.Frame.RISCV64 (framed)

open VG.RISCV64
open VG.Impl.Scrub.RISCV64 (scrubAll)
open VG.Impl.CallRa.RISCV64 (callRa)

/-- The SHAKE functions of the parameter set `p`, named `set`. -/
def shakeFns (p : Spec.SlhDsa.Params) (set : String) : Shake.Fns := Shake.Fns.ofShake p set

/-- The SHA2 functions of the parameter set `p`, named `set`. -/
def sha2Fns (p : Spec.SlhDsa.Params) (set : String) : Shake.Fns := Shake.Fns.ofSha2 p set

/-- `vg_slhdsa_shake_*_keygen`, as emitted. -/
def keyGen (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  framed (scrubAll 0 608 (Shake.keyGen p f))

/-- `vg_slhdsa_shake_*_sign`, as emitted. -/
def sign (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  framed (scrubAll 32 1184 (callRa f.signName (Shake.sign p f)))

/-- `vg_slhdsa_shake_*_verify`, as emitted. -/
def verify (p : Spec.SlhDsa.Params) (f : Shake.Fns) (g : Verify.VFns) : Prog isa :=
  framed (scrubAll 32 1168 (Verify.verify p f g))

/-- The arguments of signing, from those of deterministic signing: `sig` and
`scratch` one register up, and `addrnd = sk + 2n`. -/
def signDetArgs (p : Spec.SlhDsa.Params) : List Instr :=
  [.addi .a7 .a6 0, .addi .a6 .a5 0, .addi .a5 .a0 (2 * p.n)]

/-- Deterministic signing by a call of `body`, signing, named `name`, with
`ra` saved in a frame. -/
def signDetBody (p : Spec.SlhDsa.Params) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.push .ra) (.seq (.block (signDetArgs p)) (.call name body)) (.pop .ra)

/-- `vg_slhdsa_shake_*_sign_deterministic`, as emitted: a call of signing
without its cleanup (`f.signName`), which signing calls too. -/
def signDeterministic (p : Spec.SlhDsa.Params) (f : Shake.Fns) (_set : String) : Prog isa :=
  framed (scrubAll 32 1184 (signDetBody p f.signName (Shake.sign p f)))

/-- `vg_slhdsa_sha2_*_keygen`, as emitted. -/
def keyGenSha2 (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  framed (scrubAll 0 608 (Shake.keyGen p f))

/-- `vg_slhdsa_sha2_*_sign`, as emitted. -/
def signSha2 (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  framed (scrubAll 32 624 (callRa f.signName (Sha2.sign p f)))

/-- `vg_slhdsa_sha2_*_verify`, as emitted. -/
def verifySha2 (p : Spec.SlhDsa.Params) (f : Shake.Fns) (g : Verify.VFns) : Prog isa :=
  framed (scrubAll 32 608 (Sha2.verify p f g))

/-- `vg_slhdsa_sha2_*_sign_deterministic`, as emitted: a call of signing
without its cleanup (`f.signName`), which signing calls too. -/
def signDeterministicSha2 (p : Spec.SlhDsa.Params) (f : Shake.Fns) (_set : String) : Prog isa :=
  framed (scrubAll 32 624 (signDetBody p f.signName (Sha2.sign p f)))

/-- The private key's last `2n` bytes, the public key, copied to `pk` a byte
at a time in a loop (`copyLoop`, through `t0`, with `a0` and `a1` advanced
and the end in `a7`). -/
def publicKeyBody (p : Spec.SlhDsa.Params) : Prog isa :=
  .seq (.block [.addi .a0 .a0 (2 * p.n), .addi .a7 .a1 (2 * p.n)]) (copyLoop .a0 .a1 .a7 .t0)

/-- `vg_slhdsa_*_public_key`, as emitted. -/
def publicKey (p : Spec.SlhDsa.Params) : Prog isa := scrubAll 0 0 (publicKeyBody p)

end VG.Impl.SlhDsa.RISCV64.Fn
