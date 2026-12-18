module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Fn
public import VerifiedGarbage.Impl.Save.X86_64Args

/-!
# ML-DSA on x86-64: deterministic message signing

`sign_message_deterministic(sk = rdi, msg = rsi, msg_len = rdx, ctx = rcx,
ctx_len = r8, sig = r9, scratch = [rsp + 8]) -> eax` (and
`sign_message_prepared_deterministic`, the same with a prepared key): FIPS
204's deterministic variant of `ML-DSA.Sign` (Algorithm 2, line 5,
`rnd ← {0}³²`), as a call of the message signing (`Message.signMessage`),
the internal function the hedged function calls too (`Fn.signMessage`), so
that its code is emitted once, with `rnd` the address of a table of 32 zero
bytes (`VG_MLDSA_ZERO_RND`).

`wrap` allocates a frame of 24 bytes, which with the call's return address
keeps `rsp` as aligned as on entry: at `rsp` and `rsp + 8` the hedged
function's two stack arguments, `sig` (from `r9`) and `scratch` (copied from
the caller's frame); the table's address goes in `r9`. The other argument
registers are as the caller gave them. Every address it accesses is `rsp`
plus a constant.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Deterministic

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll loopMin loopMinCold)

/-- `[rsp + d]`. -/
def stk (d : Nat) : MemOp := { base := .rsp, disp := d }

/-- The frame's setup: `scratch` from the caller's frame (`rsp + 32`) to
`rsp + 8`, `sig` to `rsp`, and the address of the 32 zero bytes in `r9`. -/
def setup : List Instr :=
  [.mov .rax (.mem (stk 32)), .store (stk 8) .rax, .store (stk 0) .r9, .leaSym .r9 "VG_MLDSA_ZERO_RND"]

/-- A call of `name`, whose code is `body`, with the arguments of the hedged
function: this function's, `rnd` 32 zero bytes. -/
def wrap (name : String) (body : Prog isa) : Prog isa :=
  .frame (.subRsp 24) (.seq (.block setup) (.call name body)) (.addRsp 24)

/-- The fewest granules a loop of `signMessage`'s cleanup zeroes:
`loopMinCold`, but `loopMin` for ML-DSA-87's unprepared one over AVX-512
(level `evex`), whose `mldsa87_sign_deterministic` was 1.43% slower with it
on a Xeon 6973P (Benchmarks run 49358053940, `avx,avx2,avx512bw,avx512f,avx512vl`). -/
def signLm (p : Spec.MlDsa.Params) (v : VecLevel) (flag : Nat) : Nat :=
  match p.k, v, flag with
  | 8, .evex, 0 => loopMin
  | _, _, _ => loopMinCold

/-- `vg_mldsa*_sign_message_deterministic` (`flag = 0`) or
`vg_mldsa*_sign_message_prepared_deterministic` (`flag = 1`) as emitted: a
call by `wrap` of the message signing as the internal function `d`, as the
hedged function calls it (`Fn.signMessage`), then the cleanup, in a frame that
saves `rbp` and copies its stack argument (`Impl.Save.X86_64.withSaveArgs`).
Its frame (24 bytes), its call (8) and `d` (272) use 304 bytes of stack, as
the hedged function's, and the frame that saves `rbp` 32 more. -/
def signMessage (v : VecLevel) (d n b : String) (P : Sign.Prims) (p : Spec.MlDsa.Params) (flag : Nat) :
    Prog isa :=
  Impl.Save.X86_64.withSaveArgs 24 1 <| scrubAll v 32 304 (wrap d (Message.signMessage n (Fn.signShared b P p) p flag))
    (lm := signLm p v flag)

end VG.Impl.MlDsa.X86_64.Deterministic
