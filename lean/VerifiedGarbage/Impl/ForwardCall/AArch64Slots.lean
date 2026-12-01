module

public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# A call that leaves its callee the addresses of functions (AArch64)

`forwardSlots bytes fns name body` calls `name`, whose code is `body`, with
this function's arguments as they are, and the addresses of the functions
`fns` in the words of a frame of `bytes` bytes from `sp` up: the callee, which
calls them indirectly through those words (`slotCall`), finds them at `sp` on
its entry. The word above them keeps this function's return address.
-/

@[expose] public section

namespace VG.Impl.ForwardCall.AArch64

open VG.AArch64

/-- `adrp`, `add` and `str`: the address of the function `n` into word `j` of
this frame, through `x16`. -/
def storeAddr (j : Nat) (n : String) : List Instr := [.adrSym .x16 n, .strSp .x16 (8 * j)]

/-- The addresses of the functions `fns` into the words of this frame from
word `j` up. -/
def storeAddrs : Nat → List String → List Instr
  | _, [] => []
  | j, n :: ns => storeAddr j n ++ storeAddrs (j + 1) ns

/-- A call of `name`, whose code is `body`, with the addresses of `fns` in the
words of a frame of `bytes` bytes. -/
def forwardSlots (bytes : Nat) (fns : List String) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.alloc bytes) (.seq (.block (.strSp .x30 (8 * fns.length) :: storeAddrs 0 fns))
    (.seq (.call name body) (.block [.ldrSp .x30 (8 * fns.length)]))) (.free bytes)

/-- A call of `n`, whose code is `b`, through the slot at `sp + d`:
`ldr x16, [sp, #d]; blr x16`. -/
def slotCall (d : Nat) (n : String) (b : Prog isa) : Prog isa :=
  .seq (.block [.ldrSp .x16 d]) (.icall (.blr .x16) n b (.block []))

end VG.Impl.ForwardCall.AArch64
