module

public import VerifiedGarbage.Impl.CallWipe.X86

/-!
# A call with the caller's arguments (x86, 32-bit)

`callFwd m name body` calls the function `name`, whose code is `body`, with
the arguments its caller was given, which take `m` four-byte slots on the
stack, and returns what it returned, in `edx:eax`: it copies them into a
frame of `frameSize m` bytes at `esp` (`Impl.CallWipe.X86.copyArgs`), padded
so that the callee is entered with `esp` as aligned as the caller was.
-/

@[expose] public section

namespace VG.Impl.CallFwd.X86

open VG.X86
open VG.Impl.CallWipe.X86 (frameSize copyArgs)

/-- A call of `name`, whose code is `body`, with the `m` argument slots
the caller was given. -/
def callFwd (m : Nat) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.alloc (frameSize m)) (.seq (.block (copyArgs (frameSize m) m)) (.call name body)) (.free (frameSize m))

end VG.Impl.CallFwd.X86
