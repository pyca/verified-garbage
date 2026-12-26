module

public import VerifiedGarbage.Impl.Frame.RISCV64

/-!
# A function with a frame record and arguments on the stack (64-bit RISC-V)

`framedArgs k c` runs `c`, whose last `k` arguments are on the stack, in a
frame that holds the function's frame record (`framed`). `c` expects its
arguments at its stack pointer ("The first argument passed on the stack is
located at offset zero of the stack pointer on function entry"), which is
below the record, so they are copied to a frame of their own between the two.
-/

@[expose] public section

namespace VG.Impl.Frame.RISCV64

open VG.RISCV64

/-- The bytes of the frame that holds copies of `k` arguments. -/
def argBytes (k : Nat) : Nat := (8 * k + 15) / 16 * 16

/-- Copy argument `i` to a frame of `b` bytes below the frame record, whose
stack pointer is in `t0`, by the temporary `t1`; neither holds an argument.
-/
def copyArg (b i : Nat) : List Instr := [.load .d .t1 .t0 (b + 16 + 8 * i), .store .d .t1 .t0 (8 * i)]

/-- Copy the first `k` arguments. -/
def copyArgs (b : Nat) : Nat → List Instr
  | 0 => []
  | k + 1 => copyArgs b k ++ copyArg b k

/-- `c`, with copies of its `k` arguments on the stack, in a frame that holds
its frame record. -/
def framedArgs (k : Nat) (c : Prog isa) : Prog isa :=
  framed (.frame (.alloc (argBytes k)) (.seq (.block (.addSp .t0 0 :: copyArgs (argBytes k) k)) c)
    (.free (argBytes k)))

end VG.Impl.Frame.RISCV64
