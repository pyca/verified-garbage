module

public import VerifiedGarbage.Impl.Frame.X86
public import VerifiedGarbage.Impl.Seed.X86.AesNiWide
public import VerifiedGarbage.Impl.Modes.X86.Ecb
public import VerifiedGarbage.Impl.StackScratch.X86
public import VerifiedGarbage.Impl.Scrub.X86
public import VerifiedGarbage.Impl.Scrub.X86.Sel

/-!
# SEED-ECB by the AES S-box on x86 (32-bit)

`ecb d`: ECB for any core (`Impl.Modes.X86.Core.ecbLevels`) over SEED's
core for four blocks in the direction `d` (`AesNiWide.lean`), by groups of
four and of two blocks, then one block at a time, with its scratch buffer as
the fourth argument. `Fn.ecbEncrypt` and `Fn.ecbDecrypt` are the functions
as emitted: with that working space in a frame on the stack, which they
wipe, then their cleanup (`Impl.Scrub.X86.scrubSel`). The frame is larger
than the working space and its header need (736 bytes for 732), so that
the working space, which `withStackScratchWiped` puts 20 bytes above the
frame's base for three arguments, is at a multiple of 16 when `esp` is one
at the call: the core's 16-byte loads and stores then cross no page, or
line of the cache.
-/

@[expose] public section

namespace VG.Impl.Seed.X86.AesNiWide

open VG.X86
open VG.Spec.Seed (Direction)

/-- ECB's core in the direction `d`: for encryption with the block function
inlined (`coreInline`), for decryption calling it (`core`). -/
def ecbCore : Direction → Impl.Modes.X86.Core
  | .encrypt => coreInline .encrypt
  | .decrypt => core .decrypt

/-- `vg_seed_ecb_encrypt` or `vg_seed_ecb_decrypt`, with its scratch buffer
as the fourth argument. -/
def ecb (d : Direction) : Prog isa := (ecbCore d).ecbLevels levels

namespace Fn

/-- The doublewords of the 740 bytes of stack below `esp` that the residue
analysis finds ECB encryption may leave different in two runs: the header of
its working space's frame, and the frame's last doubleword, which nothing
writes. -/
def ecbEncWords : List Nat := [1, 2, 3, 4, 5, 184]

/-- And ECB decryption: where the core calls the block function, too. -/
def ecbDecWords : List Nat := [0, 1, 2, 3, 4, 5, 184]

/-- `ecbEncrypt` without its frame record. -/
def ecbEncryptBody : Prog isa :=
  Impl.Scrub.X86.scrubSel 0 740 ecbEncWords (Impl.StackScratch.X86.withStackScratchWiped 736 3 178 (ecb .encrypt))

/-- `Spec.Seed.ecbEncryptApi`'s function as emitted. -/
def ecbEncrypt : Prog isa := Impl.Frame.X86.framedWiped 3 ecbEncryptBody

/-- `ecbDecrypt` without its frame record. -/
def ecbDecryptBody : Prog isa :=
  Impl.Scrub.X86.scrubSel 0 740 ecbDecWords (Impl.StackScratch.X86.withStackScratchWiped 736 3 178 (ecb .decrypt))

/-- `Spec.Seed.ecbDecryptApi`'s function as emitted. -/
def ecbDecrypt : Prog isa := Impl.Frame.X86.framedWiped 3 ecbDecryptBody

end Fn

end VG.Impl.Seed.X86.AesNiWide
