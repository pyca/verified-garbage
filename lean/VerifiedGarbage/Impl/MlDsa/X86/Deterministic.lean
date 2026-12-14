module

public import VerifiedGarbage.Impl.MlDsa.X86.Fn
public import VerifiedGarbage.Impl.StackScratch.X86

/-!
# ML-DSA on x86 (32-bit): deterministic message signing

`sign_message_deterministic(sk, msg, msg_len, ctx, ctx_len, sig, scratch) ->
eax` (and `sign_message_prepared_deterministic`, the same with a prepared
key), all its arguments on the stack: FIPS 204's deterministic variant of
`ML-DSA.Sign` (Algorithm 2, line 5, `rnd ← {0}³²`). Its code is
`sign_message`'s (`Message.signMessage`), inlined in a frame of 68 bytes
(`withStackScratch`), which holds the seven arguments, copied, and a buffer
of 32 bytes, whose address follows them, as an eighth. `fix` moves `sig` and
`scratch` one slot up, to where `sign_message` takes them, puts the buffer's
address in the slot of `rnd`, and zeroes the buffer (through `eax`, its
address, and `ecx`).
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86.Deterministic

open VG.X86
open VG.Impl.Scrub.X86 (scrubAll)
open VG.Impl.StackScratch.X86 (withStackScratch)

/-- From the arguments of `sign_message_deterministic` and the buffer's
address (slots 0–7, at `esp + 4`), those of `sign_message`: `scratch` (slot 6)
to slot 7, `sig` (slot 5) to slot 6, the buffer's address to slot 5, and the
buffer zeroed. -/
def fix : List Instr :=
  [.mov .eax (.mem ⟨.esp, 32⟩), .mov .ecx (.mem ⟨.esp, 28⟩), .store ⟨.esp, 32⟩ .ecx,
    .mov .ecx (.mem ⟨.esp, 24⟩), .store ⟨.esp, 28⟩ .ecx, .store ⟨.esp, 24⟩ .eax,
    .mov .ecx (.imm 0), .store ⟨.eax, 0⟩ .ecx, .store ⟨.eax, 4⟩ .ecx, .store ⟨.eax, 8⟩ .ecx,
    .store ⟨.eax, 12⟩ .ecx, .store ⟨.eax, 16⟩ .ecx, .store ⟨.eax, 20⟩ .ecx, .store ⟨.eax, 24⟩ .ecx,
    .store ⟨.eax, 28⟩ .ecx]

/-- `body`, the code of a hedged `sign_message`, with the arguments of the
deterministic one: a frame of 68 bytes (`8 + 4 · 7 + 32`) holding the
arguments and the buffer, then `fix`. -/
def wrap (body : Prog isa) : Prog isa := withStackScratch 68 7 (.seq (.block fix) body)

/-- `vg_<module>_sign_message_deterministic`, as emitted: `sign_message`'s
code (176 bytes of stack) in `wrap`'s frame (68), then the cleanup. -/
def signMessage (p : Spec.MlDsa.Params) (module : String) : Prog isa :=
  scrubAll 32 244 (wrap (Message.signMessage (Sign.entryName module) (Sign.signOf p module) p))

/-- `vg_<module>_sign_message_prepared_deterministic`, as emitted. -/
def preparedSignMessage (p : Spec.MlDsa.Params) (module : String) : Prog isa :=
  scrubAll 32 244 (wrap (Message.signMessage (Sign.preparedEntryName module) (Sign.signPreparedOf p module) p))

end VG.Impl.MlDsa.X86.Deterministic
