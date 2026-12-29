module

public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.MlDsa.Arm.Fn

/-!
# ML-DSA on ARMv7: deterministic message signing

`sign_message_deterministic(sk = r0, msg = r1, msg_len = r2, ctx = r3,
ctx_len, sig, scratch) -> r0`, the last three on the stack (and
`sign_message_prepared_deterministic_matrix`, the same with a matrix key):
FIPS 204's deterministic variant of `ML-DSA.Sign` (Algorithm 2, line 5,
`rnd ← {0}³²`). It calls, as the internal function
`Fn.messageWipedName`, the code of the hedged `sign_message` (`Fn.messageWiped`,
which calls `Fn.messageCoreName` then wipes `scratch`), in frames
(`push {r4, r5, r6, lr}`, then 16 bytes), which `setArgs` fills with that
function's stack arguments: `ctx_len`, the address of a table of 32 zero
bytes (`VG_MLDSA_ZERO_RND`) as `rnd`, `sig` and `scratch`, copied through
`lr`, which the push saved. Every instruction is the same in A32 and Thumb.
-/

@[expose] public section

namespace VG.Impl.MlDsa.Arm.Deterministic

open VG.Arm
open VG.Impl.Scrub.Arm (scrubAll)

/-- The table of 32 zero bytes. -/
def zeroName : String := "VG_MLDSA_ZERO_RND"

/-- The inner frame's stack arguments, from `sp` (in `r12`): the caller's,
above both frames (at 32), with the table's address inserted as the second. -/
def setArgs : List Instr :=
  [.addSp .r12 0, .ldrSp .lr 32, .str .lr .r12 0, .adrSym .lr zeroName, .str .lr .r12 4,
    .ldrSp .lr 36, .str .lr .r12 8, .ldrSp .lr 40, .str .lr .r12 12]

/-- A call of `name`, whose code is `body`, a hedged `sign_message`'s, with
the deterministic one's arguments and the table's address as `rnd`. -/
def wrap (name : String) (body : Prog isa) : Prog isa :=
  .frame (.push [.r4, .r5, .r6, .lr])
    (.seq (.frame (.alloc 16) (.seq (.block setArgs) (.call name body)) (.free 16)) (.block [.ldrSp .lr 12]))
    (.pop .r4 16)

/-- `vg_<module>_sign_message_deterministic`, as emitted: a call of
`sign_message`'s code (88 bytes of stack) in `wrap`'s frames (32), then the
cleanup. -/
def signMessage (p : Spec.MlDsa.Params) (module : String) : Prog isa :=
  Impl.Frame.Arm.framed 3 (scrubAll 32 120 (wrap (Fn.messageWipedName module) (Fn.messageWiped p module)))

/-- `vg_<module>_sign_message_prepared_deterministic_matrix`, as emitted. -/
def preparedSignMessage (p : Spec.MlDsa.Params) (module : String) : Prog isa :=
  Impl.Frame.Arm.framed 3 (scrubAll 32 120 (wrap (Fn.preparedMessageWipedName module) (Fn.preparedMessageWiped p module)))

end VG.Impl.MlDsa.Arm.Deterministic
