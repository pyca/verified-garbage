module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Fn

/-!
# ML-DSA on x86-64: deterministic message signing

`sign_message_deterministic(sk = rdi, msg = rsi, msg_len = rdx, ctx = rcx,
ctx_len = r8, sig = r9, scratch = [rsp + 8]) -> eax` (and
`sign_message_prepared_deterministic`, the same with a prepared key): FIPS
204's deterministic variant of `ML-DSA.Sign` (Algorithm 2, line 5,
`rnd ← {0}³²`), as a call of the hedged function's code (`sign_message`,
`Message.signMessage`) with `rnd` pointing at 32 zero bytes of its own frame.

`wrap` allocates a frame of 56 bytes: at `rsp` and `rsp + 8` the hedged
function's two stack arguments, `sig` (from `r9`) and `scratch` (copied from
the caller's frame), and at `rsp + 16` the 32 zero bytes, whose address it
passes in `r9`. The other argument registers are as the caller gave them.
Every address it accesses is `rsp` plus a constant.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Deterministic

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)

/-- `[rsp + d]`. -/
def stk (d : Nat) : MemOp := { base := .rsp, disp := d }

/-- The frame's setup: `scratch` from the caller's frame (`rsp + 64`) to
`rsp + 8`, `sig` to `rsp`, 32 zero bytes at `rsp + 16`, and their address in
`r9`. -/
def setup : List Instr :=
  [.mov .rax (.mem (stk 64)), .store (stk 8) .rax, .store (stk 0) .r9,
    .mov32 .rax (.imm 0), .store (stk 16) .rax, .store (stk 24) .rax, .store (stk 32) .rax,
    .store (stk 40) .rax, .mov .r9 (.reg .rsp), .alu .add .r9 (.imm 16)]

/-- A call of `name`, whose code is `body`, with the arguments of the hedged
function: this function's, `rnd` 32 zero bytes. -/
def wrap (name : String) (body : Prog isa) : Prog isa :=
  .frame (.subRsp 56) (.seq (.block setup) (.call name body)) (.addRsp 56)

/-- `vg_mldsa*_sign_message_deterministic` (`flag = 0`) or
`vg_mldsa*_sign_message_prepared_deterministic` (`flag = 1`) as emitted: the
hedged function's code (`Fn.signMessage` without its cleanup), named `d`,
called by `wrap`, then the cleanup. Its frame (56 bytes), its call (8) and
the hedged code's (272) use 336 bytes of stack. -/
def signMessage (v : VecLevel) (d n b : String) (P : Sign.Prims) (p : Spec.MlDsa.Params) (flag : Nat) :
    Prog isa :=
  scrubAll v 32 336 (wrap d (Message.signMessage n (Fn.signShared b P p) p flag))

end VG.Impl.MlDsa.X86_64.Deterministic
