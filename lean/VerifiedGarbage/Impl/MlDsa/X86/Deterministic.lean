module

public import VerifiedGarbage.Impl.MlDsa.X86.Fn

/-!
# ML-DSA on x86 (32-bit): deterministic message signing

`sign_message_deterministic(sk, msg, msg_len, ctx, ctx_len, sig, scratch) ->
eax` (and `sign_message_prepared_deterministic_matrix`, the same with a matrix
key), all its arguments on the stack: FIPS 204's deterministic variant of
`ML-DSA.Sign` (Algorithm 2, line 5, `rnd ← {0}³²`). It calls the internal
function the hedged `sign_message` calls (`Fn.messageCoreName`), as
`Fn.signMessage` does (`callFwd`), in a frame of the same 44 bytes, which
holds that function's eight arguments: its own seven, with the address of a
table of 32 zero bytes (`VG_MLDSA_ZERO_RND`) inserted as `rnd` (`setArgs`,
then the table's address, taken with a CALL frame of 4 bytes, `zeroAddr`).
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86.Deterministic

open VG.X86
open VG.Impl.Scrub.X86 (scrubAll)
open VG.Impl.CallWipe.X86 (copyArgs)

/-- The table of 32 zero bytes. -/
def zeroName : String := "VG_MLDSA_ZERO_RND"

/-- The table's address in `eax` (`ecx` changed too): a CALL frame of 4
bytes (`symPush`). -/
def zeroAddr : Prog isa := .frame (.symPush .eax zeroName) (.block []) (.pop .ecx 1)

/-- The caller's seven argument slots copied to the frame's first seven
(`copyArgs`, through `eax`), then slots 6 and 5 moved up one, through `ecx`:
the frame holds the hedged arguments but `rnd`. -/
def setArgs : List Instr :=
  copyArgs 44 7 ++ [.mov .ecx (.mem ⟨.esp, 24⟩), .store ⟨.esp, 28⟩ .ecx, .mov .ecx (.mem ⟨.esp, 20⟩),
    .store ⟨.esp, 24⟩ .ecx]

/-- A call of `name`, whose code is `body`, a hedged `sign_message`'s, with
the deterministic one's arguments and the table's address as `rnd`, in a
frame of 44 bytes (`Impl.CallWipe.X86.frameSize 8`). -/
def wrap (name : String) (body : Prog isa) : Prog isa :=
  .frame (.alloc 44)
    (.seq (.block setArgs) (.seq zeroAddr (.seq (.block [.store ⟨.esp, 20⟩ .eax]) (.call name body))))
    (.free 44)

/-- `vg_<module>_sign_message_deterministic`, as emitted: a call of
`sign_message`'s code (176 bytes of stack) in `wrap`'s frame (48 with the
return address), then the cleanup. -/
def signMessage (p : Spec.MlDsa.Params) (module : String) : Prog isa :=
  scrubAll 32 224 (wrap (Fn.messageCoreName module)
    (Message.signMessage (Sign.entryName module) (Sign.signOf p module) p))

/-- `vg_<module>_sign_message_prepared_deterministic_matrix`, as emitted. -/
def preparedSignMessage (p : Spec.MlDsa.Params) (module : String) : Prog isa :=
  scrubAll 32 224 (wrap (Fn.preparedMessageCoreName module)
    (Message.signMessage (Sign.preparedEntryName module) (Sign.signPreparedOf p module) p .matrix))

end VG.Impl.MlDsa.X86.Deterministic
