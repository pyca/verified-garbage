module

public import VerifiedGarbage.Impl.Frame.X86
public import VerifiedGarbage.Impl.SlhDsa.X86.Shake
public import VerifiedGarbage.Impl.SlhDsa.X86.Verify
public import VerifiedGarbage.Impl.Scrub.X86

/-! # SLH-DSA (SHAKE) on x86 (32-bit): the functions as emitted

`vg_slhdsa_shake_*_keygen` of the parameter set `p` over the functions `f`
it calls, then its cleanup (`Impl.Scrub.X86.scrubAll 0 128`): the
caller-saved registers cleared, and the 128 bytes below the stack pointer,
which its frames and calls use, wiped; `vg_slhdsa_shake_*_sign` likewise,
with its 32-bit result kept, and `vg_slhdsa_shake_*_verify` with the 92
bytes below the stack pointer wiped.

`vg_slhdsa_shake_*_sign_deterministic(sk, msg, msg_len, ctx, ctx_len, sig,
scratch)` calls `vg_slhdsa_shake_*_sign` with `addrnd` the private key's
`PK.seed`, its bytes `2n` to `3n - 1` (`signDetBody`): a frame of 32 bytes
holds `sign`'s arguments. It wipes the 212 bytes below the stack pointer:
its frame, the call's return address and `sign`'s 176.
`vg_slhdsa_shake_*_public_key(sk, pk)` copies the last `2n` bytes of the
private key (`copyWords`, 16 bytes at a time through `xmm1`; `publicKeyBody`), and
uses no stack.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86.Fn

open VG.X86
open VG.Impl.Scrub.X86 (scrubAll scrub)

/-- The bytes of stack below the stack pointer that key generation and
signing use, and verification. -/
def stackKs : Nat := 128
def stackV : Nat := 92

/-- `keyGen` without its frame record. -/
def keyGenBody (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  scrubAll 0 stackKs (Shake.keyGen p f)

/-- `vg_slhdsa_shake_*_keygen`, as emitted. -/
def keyGen (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa := Impl.Frame.X86.framedWiped 4 (keyGenBody p f)

/-- `sign` without its frame record. -/
def signBody (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa :=
  scrubAll 32 stackKs (Shake.sign p f)

/-- `vg_slhdsa_shake_*_sign`, as emitted. -/
def sign (p : Spec.SlhDsa.Params) (f : Shake.Fns) : Prog isa := Impl.Frame.X86.framedWiped 8 (signBody p f)

/-- `verify` without its frame record. -/
def verifyBody (p : Spec.SlhDsa.Params) (f : Shake.Fns) (g : Verify.VFns) : Prog isa :=
  scrubAll 32 stackV (Verify.verify p f g)

/-- `vg_slhdsa_shake_*_verify`, as emitted. -/
def verify (p : Spec.SlhDsa.Params) (f : Shake.Fns) (g : Verify.VFns) : Prog isa := Impl.Frame.X86.framedWiped 8 (verifyBody p f g)

/-- Argument `j` of the caller, in a frame of 32 bytes, as argument `k`. -/
def copyArg (j k : Nat) : List Instr :=
  [.mov .eax (.mem (at_ .esp (36 + 4 * j))), .store (at_ .esp (4 * k)) .eax]

/-- `sign`'s arguments, in a frame of 32 bytes: the caller's `sk`, `msg`,
`msg_len`, `ctx` and `ctx_len`, `addrnd = sk + 2n`, and the caller's `sig`
and `scratch`. -/
def signDetArgs (p : Spec.SlhDsa.Params) : List Instr :=
  copyArg 0 0 ++ copyArg 1 1 ++ copyArg 2 2 ++ copyArg 3 3 ++ copyArg 4 4 ++
    [.mov .eax (.mem (at_ .esp 36)), .alu .add .eax (.imm (BitVec.ofNat 32 (2 * p.n))), .store (at_ .esp 20) .eax] ++
    copyArg 5 6 ++ copyArg 6 7

/-- Deterministic signing: `sign` (`body`, named `name`) with
`addrnd = sk + 2n`. -/
def signDetBody (p : Spec.SlhDsa.Params) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.alloc 32) (.seq (.block (signDetArgs p)) (.call name body)) (.free 32)

/-- `signDeterministic` without its frame record. -/
def signDeterministicBody (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set sfx : String) : Prog isa :=
  scrubAll 32 (36 + (stackKs + 48)) (signDetBody p s!"vg_slhdsa_shake_{set}_sign{sfx}" (sign p f))

/-- `vg_slhdsa_shake_{set}_sign_deterministic{sfx}`, as emitted: it calls
`vg_slhdsa_shake_{set}_sign{sfx}`, as emitted. -/
def signDeterministic (p : Spec.SlhDsa.Params) (f : Shake.Fns) (set sfx : String) : Prog isa := Impl.Frame.X86.framedWiped 7 (signDeterministicBody p f set sfx)

/-- The public key of a private key: its last `2n` bytes, `n / 2`
doublewords. -/
def publicKeyBody (p : Spec.SlhDsa.Params) : Prog isa :=
  .block ([.mov .ecx (.mem (at_ .esp 4)), .mov .edx (.mem (at_ .esp 8))] ++ copyWords .edx 0 .ecx (2 * p.n) (p.n / 2))

/-- `vg_slhdsa_shake_*_public_key`, as emitted. -/
def publicKey (p : Spec.SlhDsa.Params) : Prog isa :=
  scrub 0 (publicKeyBody p)

end VG.Impl.SlhDsa.X86.Fn
