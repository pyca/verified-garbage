module

public import VerifiedGarbage.Impl.Frame.PPC64LE.Args

/-!
# A frame record and arguments on the stack that are not all public doublewords (64-bit little-endian PowerPC)

`framedArgsWiped k c` is `framedArgs k c` for a function whose arguments on
the stack are not all public doublewords: a 32-bit argument's doubleword
holds, in its high half, whatever its caller left there (ELFv2 ABI §2.2.3.1:
a word in the parameter save area occupies a doubleword, and only its low
word is the argument). The copies of the arguments would leave those bytes
below the caller's stack pointer, and in `r11`, which holds the last copy, so
`r11` is cleared before `c` runs, and the copies are overwritten with zeros
after it.
-/

@[expose] public section

namespace VG.Impl.Frame.PPC64LE

open VG.PPC64LE

/-- Overwrite the copies of the first `k` arguments, in the frame whose
stack pointer is in `r12`, with `r11`. -/
def wipeArgs : Nat → List Instr
  | 0 => []
  | k + 1 => wipeArgs k ++ [.store .d .r11 .r12 (96 + 8 * k)]

/-- `framedArgs k c`, which clears `r11` before `c` and overwrites the copies
with zeros after it. -/
def framedArgsWiped (k : Nat) (c : Prog isa) : Prog isa :=
  framed (.frame (.alloc (argBytes k))
    (.seq (.seq (.block (.addSp .r12 0 :: copyArgs (argBytes k) k ++ [.li .r11 0])) c)
      (.block (.addSp .r12 0 :: .li .r11 0 :: wipeArgs k)))
    (.free (argBytes k)))

end VG.Impl.Frame.PPC64LE
