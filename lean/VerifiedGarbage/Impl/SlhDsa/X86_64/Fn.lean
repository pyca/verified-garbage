module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Shake
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Sha2
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Verify
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn

/-! # SLH-DSA on x86-64: what the functions as emitted share

The functions as emitted call code shared by the implementations of the
hashes (`Shared.lean`). Deterministic signing's shared code calls signing
with `addrnd` the private key's `PK.seed`, its bytes `2n` to `3n - 1`
(`signDetBody`): a frame of 16 bytes holds signing's stack arguments, `sig`
and `scratch`. `vg_slhdsa_*_public_key(sk = rdi, pk = rsi)` copies the last
`2n` bytes of the private key, a quadword at a time through `rax`
(`publicKeyBody`), and uses no stack.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)

/-- `sign`'s arguments, in a frame of 16 bytes: `scratch` (at `rsp + 24`)
and `sig` (`r9`) as its stack arguments, and `addrnd = sk + 2n` in `r9`. -/
def signDetArgs (p : Spec.SlhDsa.Params) : List Instr :=
  [.mov .rax (.mem (Shake.stk 24)), .store (Shake.stk 8) .rax, .store (Shake.stk 0) .r9,
    .mov .r9 (.reg .rdi), .alu .add .r9 (.imm (BitVec.ofNat 32 (2 * p.n)))]

/-- Deterministic signing: `sign` (`body`, named `name`) with `sig` and
`scratch` as its stack arguments and `addrnd = sk + 2n`. -/
def signDetBody (p : Spec.SlhDsa.Params) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.subRsp 16) (.seq (.block (signDetArgs p)) (.call name body)) (.addRsp 16)

/-- The public key of a private key: its last `2n` bytes, `n / 4` quadwords. -/
def publicKeyBody (p : Spec.SlhDsa.Params) : Prog isa :=
  .block (copyWords .rsi 0 .rdi (2 * p.n) (p.n / 4))

/-- `vg_slhdsa_*_public_key`, as emitted. -/
def publicKey (p : Spec.SlhDsa.Params) : Prog isa :=
  scrubAll .sse 0 0 (publicKeyBody p)

end VG.Impl.SlhDsa.X86_64.Fn
