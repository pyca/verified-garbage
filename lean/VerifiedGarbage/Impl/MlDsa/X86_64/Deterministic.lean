module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Fn
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.ForwardCall.X86_64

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
def signLm (p : Spec.MlDsa.Params) (v : VecLevel) (key : KeyForm) : Nat :=
  match p.k, v, key with
  | 8, .evex, .encoded => loopMin
  | _, _, _ => loopMinCold

/-- `vg_mldsa*_sign_message_deterministic` or
`vg_mldsa*_sign_message_prepared_deterministic_matrix` (by the form of the key, `key`) as emitted: a
frame record in Go's shape, then a forwarding call that copies its stack
argument to where the code reads it, of the internal function `name`: a call
by `wrap` of the message signing as the internal function `d`, as the hedged
function calls it (`Fn.signShared`), then the cleanup. `wrap`'s frame (24
bytes), its call (8) and `d` (272) use 304 bytes of stack, as the hedged
function's, and the forwarding call 16 more. -/
def signMessage (v : VecLevel) (d n b : String) (P : Sign.Prims) (p : Spec.MlDsa.Params) (key : KeyForm)
    (name : String) : Prog isa :=
  Impl.Frame.X86_64.goFramed <| scrubAll v 32 (304 + 8 + 8)
    (ForwardCall.X86_64.forwardG 8 16 1 name (wrap d (Message.signMessage (.ofPrims P) n (Fn.signShared b P p) p key)))
    (lm := signLm p v key)

end VG.Impl.MlDsa.X86_64.Deterministic
