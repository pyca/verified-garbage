module

public import VerifiedGarbage.TCB.Arm.Isa

/-!
# A function that calls a body shared by its variants, on ARMv7

A function whose variants differ only in a function `n` they call can be one
body, the same code for every `n`, that calls `n` by an address its caller
leaves it, and a wrapper per variant that calls the body with `n`'s address.
`sigWrap k n bodyN body` is that wrapper for a body that takes `k` words of
stack arguments: it saves `r10` and `lr` in a frame of 8 bytes, allocates
`wrapBytes k` bytes (the `k` words, rounded up to a multiple of 8) and copies
its own stack arguments there, through `r12 = sp` and `lr`, as the body's;
then it puts `n`'s address in `r10`, which the body keeps (a callee-saved
register: a call's veneer may change `r12`), calls the body with the
registers `r0`–`r3` as they came, and returns what it returns.
-/

@[expose] public section

namespace VG.Impl.Arm

open VG.Arm

/-- The bytes of `k` words of stack arguments, rounded up to a multiple of 8. -/
def wrapBytes (k : Nat) : Nat := (4 * k + 7) / 8 * 8

/-- Copy the words `j`, …, `j + k - 1` of the stack from `sp + src` to `sp`,
through `lr`, with `r12 = sp`. -/
def copyArgs (src : Nat) : Nat → Nat → List Instr
  | _, 0 => []
  | j, k + 1 => .ldrSp .lr (src + 4 * j) :: .str .lr .r12 (4 * j) :: copyArgs src (j + 1) k

/-- The wrapper's code between its frames and the call: `r12 = sp`, the `k`
stack arguments copied, and `n`'s address in `r10`. -/
def wrapArgs (k : Nat) (n : String) : List Instr :=
  .addSp .r12 0 :: copyArgs (wrapBytes k + 8) 0 k ++ [.adrSym .r10 n]

/-- The call of `bodyN`, whose code is `body`, with the `k` stack arguments
copied below the frame that keeps `r10` and `lr`, and `n`'s address in
`r10`. -/
def sigWrap (k : Nat) (n bodyN : String) (body : Prog isa) : Prog isa :=
  .frame (.push [.r10, .lr])
    (.seq (.frame (.alloc (wrapBytes k)) (.seq (.block (wrapArgs k n)) (.call bodyN body)) (.free (wrapBytes k)))
      (.block [.ldrSp .lr 4]))
    (.pop .r10 8)

end VG.Impl.Arm
