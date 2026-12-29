module

public import VerifiedGarbage.Impl.Frame.X86
public import VerifiedGarbage.Impl.SlhDsa.X86.FnSha2
public import VerifiedGarbage.Impl.CallFwd.X86Slots

/-! # SLH-DSA (SHA2) on x86 (32-bit): one copy of the code for every implementation of SHA-256

SHA2's code calls three functions of its implementation of SHA-256: the
compression function and the streaming `update` and `finalize` (`init` is
the same for every implementation, and `thash4` and `thash1` differ only in
the compression function they call); key generation, only the compression
function. Each implementation has its own entry
for each function, which copies its arguments into a frame, stores the
addresses of those three functions above them (`Impl.CallFwd.X86.callFwdS`)
and calls code that is the same for every implementation, which calls them
through those words (`Impl.CallFwd.X86.slotted`). The entry's cleanup is the
one of the function it replaces, over the stack its frame and its call add.

The functions above them keep the names of `Sha2.Fns.ofVariant` without the
implementation's suffix (`stripSfx`), and with `_s` and how far their stack
pointer on entry is below the first slot: their code depends on that and on
nothing else of where they are called from. Key generation, whose
arguments take four words, puts its slot where signing's and verification's,
whose arguments take eight, have their first (a frame of `frameSize 8` bytes,
`Impl.CallFwd.X86.callFwdS 4 8`), so that it calls the same code of the
trees (`xmss`, `levels`, `wots4`, `thash4`) as signing does.

Deterministic signing stays a function of each implementation: it calls
that implementation's entry of signing, as before.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86.SharedSha2

open VG.X86
open VG.Impl.Scrub.X86 (scrubAll)
open VG.Impl.CallWipe.X86 (frameSize)
open VG.Impl.CallFwd.X86 (callFwdS slotted)

/-- `n` without the suffix `sfx`. -/
def stripSfx (sfx n : String) : String :=
  if n.toList.drop (n.length - sfx.length) == sfx.toList then String.ofList (n.toList.take (n.length - sfx.length)) else n

/-- The functions of SHA-256's implementation that SHA2's code calls through
slots, in the order of their slots: the compression function, `update` and
`finalize`. -/
def slotNames (f : Sha2.Fns) : List String := [f.cName, f.hs.updN, f.hs.finN]

/-- Those that key generation calls: the compression function. -/
def slotNamesKg (f : Sha2.Fns) : List String := [f.cName]

/-- The functions `ns` and their slots, above `m` argument slots, by their
offsets from the stack pointer on entry to the shared code. -/
def slotTargets (ns : List String) (m : Nat) : List (String × Nat) :=
  ns.zipIdx.map fun p => (p.1, 4 * (m + 1 + p.2))

/-- The name of a function the shared code calls, whose stack pointer on
entry is `e` bytes below the shared code's, whose first slot is `j₀` bytes
above it. -/
def rename (sfx : String) (j₀ : Nat) (n : String) (e : Nat) : String :=
  stripSfx sfx n ++ "_s" ++ toString (e + j₀)

/-- `c`, whose arguments take `m` slots, with its calls of the functions
`ns` made through the slots. -/
def share (ns : List String) (sfx : String) (m : Nat) (c : Prog isa) : Prog isa :=
  slotted (slotTargets ns m) (rename sfx (4 * (m + 1))) 0 c

variable (p : Spec.SlhDsa.Params) (f : Sha2.Fns) (set sfx : String)

/-- The stack of each entry: the shared code's, the frame and the return address. -/
def stackKg : Nat := FnSha2.stackKgSha2 + frameSize 8 + 4
def stackS : Nat := FnSha2.stackSSha2 + frameSize 8 + 4
def stackV : Nat := FnSha2.stackVSha2 + frameSize 8 + 4
def stackSd : Nat := 36 + (stackS + 48)

/-- `keyGen` without its frame record. -/
def keyGenBody : Prog isa :=
  scrubAll 0 stackKg (callFwdS 4 8 (slotNamesKg f) s!"vg_slhdsa_sha2_{set}_keygen_shared"
    (share (slotNamesKg f) sfx 8 (FnSha2.keyGenBody p f)))

/-- `vg_slhdsa_sha2_{set}_keygen{sfx}`, as emitted. -/
def keyGen : Prog isa := Impl.Frame.X86.framedWiped 4 (keyGenBody p f set sfx)

/-- `sign` without its frame record. -/
def signBody : Prog isa :=
  scrubAll 32 stackS (callFwdS 8 8 (slotNames f) s!"vg_slhdsa_sha2_{set}_sign_shared"
    (share (slotNames f) sfx 8 (FnSha2.signCode p f)))

/-- `vg_slhdsa_sha2_{set}_sign{sfx}`, as emitted. -/
def sign : Prog isa := Impl.Frame.X86.framedWiped 8 (signBody p f set sfx)

/-- `verify` without its frame record. -/
def verifyBody (g : Verify.VFns) : Prog isa :=
  scrubAll 32 stackV (callFwdS 8 8 (slotNames f) s!"vg_slhdsa_sha2_{set}_verify_shared"
    (share (slotNames f) sfx 8 (FnSha2.verifyCode p f g)))

/-- `vg_slhdsa_sha2_{set}_verify{sfx}`, as emitted, with the names `g` of
the functions verification calls besides `f`'s. -/
def verify (g : Verify.VFns) : Prog isa := Impl.Frame.X86.framedWiped 8 (verifyBody p f set sfx g)

/-- `signDeterministic` without its frame record. -/
def signDeterministicBody : Prog isa :=
  scrubAll 32 stackSd (Fn.signDetBody p s!"vg_slhdsa_sha2_{set}_sign{sfx}" (sign p f set sfx))

/-- `vg_slhdsa_sha2_{set}_sign_deterministic{sfx}`, as emitted: it calls
`vg_slhdsa_sha2_{set}_sign{sfx}`, as emitted. -/
def signDeterministic : Prog isa := Impl.Frame.X86.framedWiped 7 (signDeterministicBody p f set sfx)

end VG.Impl.SlhDsa.X86.SharedSha2
