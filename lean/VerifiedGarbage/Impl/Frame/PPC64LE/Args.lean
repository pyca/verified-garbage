module

public import VerifiedGarbage.Impl.Frame.PPC64LE

/-!
# A function with a frame record and arguments on the stack (64-bit little-endian PowerPC)

`framedArgs k c` runs `c`, whose last `k` arguments are on the stack, in a
frame that holds the function's frame record (`framed`). `c` expects its
arguments in its caller's parameter save area, after the eight doublewords
of the arguments in registers (ELFv2 ABI §2.2.3.1, "Parameter Save Area"),
96 bytes above its stack pointer on entry, which is below the record, so
they are copied to a frame of their own between the two, at the same
offsets.
-/

@[expose] public section

namespace VG.Impl.Frame.PPC64LE

open VG.PPC64LE

/-- The bytes of the frame that holds copies of `k` arguments: a header and
the eight doublewords of a parameter save area, then the `k` arguments,
rounded up to 16 bytes. -/
def argBytes (k : Nat) : Nat := (96 + 8 * k + 15) / 16 * 16

/-- Copy argument `i` to a frame of `b` bytes below the frame record, whose
stack pointer is in `r12`, by the temporary `r11`; neither holds an
argument. The argument is `b` bytes higher, and 32 more for the record's
frame. -/
def copyArg (b i : Nat) : List Instr :=
  [.load .d .r11 .r12 (b + 32 + 96 + 8 * i), .store .d .r11 .r12 (96 + 8 * i)]

/-- Copy the first `k` arguments. -/
def copyArgs (b : Nat) : Nat → List Instr
  | 0 => []
  | k + 1 => copyArgs b k ++ copyArg b k

/-- `c`, with copies of its `k` arguments on the stack, in a frame that holds
its frame record. -/
def framedArgs (k : Nat) (c : Prog isa) : Prog isa :=
  framed (.frame (.alloc (argBytes k)) (.seq (.block (.addSp .r12 0 :: copyArgs (argBytes k) k)) c)
    (.free (argBytes k)))

end VG.Impl.Frame.PPC64LE
