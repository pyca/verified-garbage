module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Fn

/-!
# ML-DSA on AArch64: deterministic message signing

`sign_message_deterministic(sk = x0, msg = x1, msg_len = x2, ctx = x3,
ctx_len = x4, sig = x5, scratch = x6) -> w0` (and
`sign_message_prepared_deterministic_matrix`, the same with a matrix key): FIPS
204's deterministic variant of `ML-DSA.Sign` (Algorithm 2, line 5,
`rnd ← {0}³²`). It moves `scratch` to `x7` and `sig` to `x6`, where
`sign_message` takes them, and puts in `x5`, its `rnd`, the address of a
table of 32 zero bytes (`VG_MLDSA_ZERO_RND`); then its code is
`sign_message`'s (`Fn.signMessage`): the same entry, which keeps `x0`–`x7`,
and the same call of its core, `vg_<module>_sign_message_core`, so that the
core is emitted once and the stack is the same. Like `sign_message`, it then
wipes `scratch` (`wiped`).
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Deterministic

open VG.AArch64
open VG.Spec.MlDsa (Params)
open VG.Impl.MlDsa.AArch64.Fn (emitted signMessageEntry wiped bodyName messageScratch)

/-- `scratch` to `x7`, `sig` to `x6`, and the address of the 32 zero bytes
to `x5`. -/
def setup : List Instr :=
  [.addImm .x .x7 .x6 0, .addImm .x .x6 .x5 0, .adrSym .x5 "VG_MLDSA_ZERO_RND"]

/-- `vg_<module>_sign_message_deterministic`, or
`vg_<module>_sign_message_prepared_deterministic_matrix`: `setup`, then
`Fn.signMessage`'s entry and call of its core. -/
def signMessage (c : Impl.Sha3.AArch64.Callee) (p : Params) (module : String) (key : KeyForm) (frames : Impl.Frame.AArch64.Frames := .rust) :
    Prog isa :=
  emitted frames 272 (wiped .x6 (messageScratch p key) (bodyName c s!"vg_{module}_sign_message_deterministic" key)
    (Impl.Frame.AArch64.framedData frames (.seq (.block setup) (signMessageEntry frames c p module key))))

end VG.Impl.MlDsa.AArch64.Deterministic
