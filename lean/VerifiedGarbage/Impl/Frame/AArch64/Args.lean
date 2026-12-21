module

public import VerifiedGarbage.Impl.Frame.AArch64

/-!
# A function with a frame record and arguments on the stack (AArch64)

`framedArgs k c` runs `c`, whose last `k` arguments are on the stack, in a
frame that holds the function's frame record (`framed`). `c` expects its
arguments at its stack pointer, which is below the record, so they are copied
to a frame of their own between the two.
-/

@[expose] public section

namespace VG.Impl.Frame.AArch64

open VG.AArch64

/-- The bytes of the frame that holds copies of `k` arguments. -/
def argBytes (k : Nat) : Nat := (8 * k + 15) / 16 * 16

/-- Copy argument `i` to a frame of `b` bytes below the frame record, by the
scratch register `x16` (AAPCS64 6.1.1), which no argument is in. -/
def copyArg (b i : Nat) : List Instr := [.ldrSp .x16 (b + 16 + 8 * i), .strSp .x16 (8 * i)]

/-- Copy the first `k` arguments. -/
def copyArgs (b : Nat) : Nat → List Instr
  | 0 => []
  | k + 1 => copyArgs b k ++ copyArg b k

/-- `c`, with copies of its `k` arguments on the stack, in a frame that holds
its frame record. -/
def framedArgs (k : Nat) (c : Prog isa) : Prog isa :=
  framed (.frame (.alloc (argBytes k)) (.seq (.block (copyArgs (argBytes k) k)) c) (.free (argBytes k)))

end VG.Impl.Frame.AArch64
