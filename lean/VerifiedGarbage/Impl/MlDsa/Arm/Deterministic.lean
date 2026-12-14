module

public import VerifiedGarbage.Impl.MlDsa.Arm.Fn

/-!
# ML-DSA on ARMv7: deterministic message signing

`sign_message_deterministic(sk = r0, msg = r1, msg_len = r2, ctx = r3,
ctx_len, sig, scratch) -> r0`, the last three on the stack (and
`sign_message_prepared_deterministic`, the same with a prepared key):
FIPS 204's deterministic variant of `ML-DSA.Sign` (Algorithm 2, line 5,
`rnd ← {0}³²`). Its code is `sign_message`'s (`Message.signMessage`),
inlined in a frame of 56 bytes, which `setup` fills with `sign_message`'s
stack arguments: `ctx_len`, the address of 32 zero bytes of the frame (at 16)
as `rnd`, `sig` and `scratch` (at 0, 4, 8 and 12), keeping `lr`, which it
uses to copy them, at 48.
-/

@[expose] public section

namespace VG.Impl.MlDsa.Arm.Deterministic

open VG.Arm
open VG.Impl.Scrub.Arm (scrubAll)
open VG.Impl.MlDsa.Arm.Fn (signEntryName signPreparedEntryName)

/-- The frame's setup, from `sp` (in `r12`): `lr` saved at 48, the stack
arguments copied from the caller's frame (at 56), the address of the zero
bytes as `rnd`, the 32 bytes at 16 zeroed, and `lr` restored. -/
def setup : List Instr :=
  [.addSp .r12 0, .str .lr .r12 48,
    .ldrSp .lr 56, .str .lr .r12 0, .ldrSp .lr 60, .str .lr .r12 8, .ldrSp .lr 64, .str .lr .r12 12,
    .addSp .lr 16, .str .lr .r12 4,
    .mov .lr (.imm 0), .str .lr .r12 16, .str .lr .r12 20, .str .lr .r12 24, .str .lr .r12 28,
    .str .lr .r12 32, .str .lr .r12 36, .str .lr .r12 40, .str .lr .r12 44,
    .ldr .lr .r12 48]

/-- `body`, the code of a hedged `sign_message`, with the arguments of the
deterministic one, in a frame of 56 bytes. -/
def wrap (body : Prog isa) : Prog isa := .frame (.alloc 56) (.seq (.block setup) body) (.free 56)

/-- `vg_<module>_sign_message_deterministic`, as emitted: `sign_message`'s
code (56 bytes of stack) in `wrap`'s frame (56), then the cleanup. -/
def signMessage (p : Spec.MlDsa.Params) (module : String) : Prog isa :=
  scrubAll 32 112 (wrap (Message.signMessage (signEntryName module) (Sign.sign Sign.prims p) p))

/-- `vg_<module>_sign_message_prepared_deterministic`, as emitted. -/
def preparedSignMessage (p : Spec.MlDsa.Params) (module : String) : Prog isa :=
  scrubAll 32 112 (wrap (Message.signMessage (signPreparedEntryName module) (Sign.signPrepared Sign.prims p) p))

end VG.Impl.MlDsa.Arm.Deterministic
