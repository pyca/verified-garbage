module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Shake
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Sha2
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Verify
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Save.X86_64
public import VerifiedGarbage.Impl.Save.X86_64Args

/-! # SLH-DSA (SHAKE) on x86-64: the functions as emitted

`vg_slhdsa_shake_*_keygen` of the parameter set `p` over the functions `f`
it calls, then its cleanup (`Impl.Scrub.X86_64.scrubAll v 0 48`): every
vector register at the level `v` and every caller-saved register cleared,
and the 48 bytes below the stack pointer, which its calls use, wiped;
`vg_slhdsa_shake_*_sign` likewise, with the 120 bytes below the stack pointer
(its frame of 72 bytes and its calls') wiped, and `vg_slhdsa_shake_*_verify`
with the 112 bytes below the stack pointer wiped. Each runs, cleanup
included, in a frame that saves `rbp` (`Impl.Save.X86_64.withSave [.rbp]`),
for the unwind information: key generation's takes 8 bytes more of stack
(56), and signing's and verification's, which have two arguments on the
stack, also copy them below it (`Impl.Save.X86_64.withSaveArgs 24 2`), 32
bytes more (152 and 144).

`vg_slhdsa_shake_*_sign_deterministic(sk = rdi, msg = rsi, msg_len = rdx,
ctx = rcx, ctx_len = r8, sig = r9, scratch = [rsp + 8])` calls
`vg_slhdsa_shake_*_sign` with `addrnd` the private key's `PK.seed`, its
bytes `2n` to `3n - 1` (`signDetBody`): a frame of 16 bytes holds `sign`'s
stack arguments, `sig` and `scratch`. It wipes the 176 bytes below the
stack pointer: its frame, the call's return address and `sign`'s 152. It
runs in a frame that saves `rbp` and copies its stack argument
(`withSaveArgs 24 1`), 32 bytes more (208).
`vg_slhdsa_shake_*_public_key(sk = rdi, pk = rsi)` copies the last `2n`
bytes of the private key, a quadword at a time through `rax`
(`publicKeyBody`), and uses no stack.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)

/-- `vg_slhdsa_shake_*_keygen`, as emitted. -/
def keyGen (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  Impl.Save.X86_64.withSave [.rbp] <| scrubAll v 0 48 (Shake.keyGen p f)

/-- `vg_slhdsa_shake_*_sign`, as emitted. -/
def sign (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  Impl.Save.X86_64.withSaveArgs 24 2 <| scrubAll v 32 120 (Shake.sign p f)

/-- `vg_slhdsa_shake_*_verify`, as emitted. -/
def verify (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) (g : Verify.VFns) : Prog isa :=
  Impl.Save.X86_64.withSaveArgs 24 2 <| scrubAll v 32 112 (Verify.verify p f g)

/-- `sign`'s arguments, in a frame of 16 bytes: `scratch` (at `rsp + 24`)
and `sig` (`r9`) as its stack arguments, and `addrnd = sk + 2n` in `r9`. -/
def signDetArgs (p : Spec.SlhDsa.Params) : List Instr :=
  [.mov .rax (.mem (Shake.stk 24)), .store (Shake.stk 8) .rax, .store (Shake.stk 0) .r9,
    .mov .r9 (.reg .rdi), .alu .add .r9 (.imm (BitVec.ofNat 32 (2 * p.n)))]

/-- Deterministic signing: `sign` (`body`, named `name`) with `sig` and
`scratch` as its stack arguments and `addrnd = sk + 2n`. -/
def signDetBody (p : Spec.SlhDsa.Params) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.subRsp 16) (.seq (.block (signDetArgs p)) (.call name body)) (.addRsp 16)

/-- `vg_slhdsa_shake_{set}_sign_deterministic{sfx}`, as emitted: it calls
`vg_slhdsa_shake_{set}_sign{sfx}`, as emitted. -/
def signDeterministic (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set sfx : String) : Prog isa :=
  Impl.Save.X86_64.withSaveArgs 24 1 <| scrubAll v 32 176 (signDetBody p s!"vg_slhdsa_shake_{set}_sign{sfx}" (sign v p f))

/-- The public key of a private key: its last `2n` bytes, `n / 4` quadwords. -/
def publicKeyBody (p : Spec.SlhDsa.Params) : Prog isa :=
  .block (copyWords .rsi 0 .rdi (2 * p.n) (p.n / 4))

/-- `vg_slhdsa_shake_*_public_key`, as emitted. -/
def publicKey (p : Spec.SlhDsa.Params) : Prog isa :=
  scrubAll .sse 0 0 (publicKeyBody p)

/-- `vg_slhdsa_sha2_*_keygen`, as emitted: as SHAKE's. -/
def keyGenSha2 (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Sha2.Fns) : Prog isa :=
  Impl.Save.X86_64.withSave [.rbp] <| scrubAll v 0 48 (Sha2.keyGen p f)

/-- `vg_slhdsa_sha2_*_sign`, as emitted: as SHAKE's. -/
def signSha2 (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Sha2.Fns) : Prog isa :=
  Impl.Save.X86_64.withSaveArgs 24 2 <| scrubAll v 32 120 (Sha2.sign p f)

/-- `vg_slhdsa_sha2_*_verify`, as emitted: as SHAKE's. -/
def verifySha2 (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (g : Verify.VFns) : Prog isa :=
  Impl.Save.X86_64.withSaveArgs 24 2 <| scrubAll v 32 112 (Sha2.verify p f g)

/-- `vg_slhdsa_sha2_{set}_sign_deterministic{sfx}`, as emitted: as SHAKE's,
calling `vg_slhdsa_sha2_{set}_sign{sfx}`, as emitted. -/
def signDeterministicSha2 (v : VecLevel) (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (set sfx : String) : Prog isa :=
  Impl.Save.X86_64.withSaveArgs 24 1 <| scrubAll v 32 176 (signDetBody p s!"vg_slhdsa_sha2_{set}_sign{sfx}" (signSha2 v p f))

end VG.Impl.SlhDsa.X86_64.Fn
