module

public import VerifiedGarbage.Impl.CallFwd.X86

/-!
# A call that forwards a function's arguments and the addresses of functions (x86, 32-bit)

`callFwdS m k fns name body` is `callFwd m name body`, in the frame of
`callFwd k` (`m ≤ k`), that also stores the addresses of the functions `fns`
in the frame's words from word `k` up, above the copies of the `m` argument
slots: the callee, which calls them indirectly through those words
(`slotCall`), finds them there, `4 (k + 1)` bytes above its stack pointer on
entry. Callers whose arguments take fewer words than others' can so put the
slots where the others do, and call the same code. Each
address is taken by the balanced frame of `symPush` (`storeAddr`) and stored
from `eax`, as the copies are.

`slotCall d n b` is the call of the function `n`, whose code is `b`, through
the word `[esp + d]`: `mov eax, [esp + d]; call eax`. The x86 model has no
call through memory, so the address goes through `eax`, which a function
called so must not read before it writes it
(`Proof/Framework/X86/ForwardSlots.lean`).
-/

@[expose] public section

namespace VG.Impl.CallFwd.X86

open VG.X86
open VG.Impl.CallWipe.X86 (frameSize copyArgs)

/-- `mov eax, [esp + d]; call eax`: the call of `n`, whose code is `b`,
through the word `[esp + d]`. -/
def slotCall (d : Nat) (n : String) (b : Prog isa) : Prog isa :=
  .seq (.block [.mov .eax (.mem ⟨.esp, d⟩)]) (.icall (.callr .eax) n b (.block []))

/-- The address of the function `n` into `eax` (the balanced frame of
`symPush`, whose word `pop ecx` discards), then `mov [esp + 4j], eax`: into
word `j` of this frame. -/
def storeAddr (j : Nat) (n : String) : Prog isa :=
  .seq (.frame (.symPush .eax n) (.block []) (.pop .ecx 1)) (.block [.store ⟨.esp, 4 * j⟩ .eax])

/-- The addresses of the functions `fns` into the words of this frame from
word `j` up. -/
def storeAddrs : Nat → List String → Prog isa
  | _, [] => .block []
  | j, n :: ns => .seq (storeAddr j n) (storeAddrs (j + 1) ns)

/-- A call of `name`, whose code is `body`, with the `m` argument slots
the caller was given copied into a frame of `frameSize k` bytes (`m ≤ k`),
and from its word `k` up the addresses of `fns`, which must fit in the
frame: callers with fewer arguments than `k` thus place the slots where
callers with `k` do, so that they can call the same code. -/
def callFwdS (m k : Nat) (fns : List String) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.alloc (frameSize k))
    (.seq (.block (copyArgs (frameSize k) m)) (.seq (storeAddrs k fns) (.call name body)))
    (.free (frameSize k))

/-- Whether reading `src` reads `eax`. -/
def srcFree : Src → Bool
  | .reg r => r != .eax
  | .imm _ => true
  | .mem m => m.base != .eax

/-- The source of `i` if it is `mov eax, src`. -/
def movEax? : Instr → Option Src
  | .mov .eax src => some src
  | _ => none

/-- Whether `c` starts with `mov eax, src`, for a `src` that does not read
`eax`: so that it runs alike whatever `eax` holds on entry. -/
def eaxFirst : Prog isa → Bool
  | .block (i :: _) => match movEax? i with
    | some src => srcFree src
    | none => false
  | .seq a _ => eaxFirst a
  | _ => false

/-- The bytes of stack the push of a frame takes, for the frames `slotted`
goes into: `push` of registers and `alloc`. -/
def pushBytes : Instr → Option Nat
  | .push rs => some (4 * rs.length)
  | .alloc b => some b
  | _ => none

/-- Whether `c` calls one of the functions `ns`, directly or through the
functions it calls. -/
def callsAny (ns : List String) : Prog isa → Bool
  | .block _ => false
  | .seq a b | .ite _ a b => callsAny ns a || callsAny ns b
  | .loop b _ => callsAny ns b
  | .call n b => ns.contains n || callsAny ns b
  | .frame _ b _ => callsAny ns b
  | .icall .. => false

/-- `c`, `d` bytes below the stack pointer on entry to the shared code, with
its calls of each function `(t, j)` of `ts` (whose code writes `eax` first)
made through its slot `j` bytes above that (`slotCall`), and its other calls
of functions that call one of them renamed `rn n e`, `e` how far the stack
pointer on entry to the callee is below that: the callee's code depends on
`e` and on nothing else of where it is called from. Frames other than
`push` and `alloc`, and code that calls none of `ts`, stay as they are. -/
def slotted (ts : List (String × Nat)) (rn : String → Nat → String) : Nat → Prog isa → Prog isa
  | _, .block is => .block is
  | d, .seq a b => .seq (slotted ts rn d a) (slotted ts rn d b)
  | d, .ite k a b => .ite k (slotted ts rn d a) (slotted ts rn d b)
  | d, .loop b k => .loop (slotted ts rn d b) k
  | d, .call n b =>
    match ts.find? (·.1 == n) with
    | some (_, j) => if eaxFirst b then slotCall (d + j) n b else .call n b
    | none =>
      if callsAny (ts.map (·.1)) b then .call (rn n (d + 4)) (slotted ts rn (d + 4) b) else .call n b
  | d, .frame i b k =>
    match pushBytes i with
    | some e => .frame i (slotted ts rn (d + e) b) k
    | none => .frame i b k
  | _, .icall i n b nx => .icall i n b nx

end VG.Impl.CallFwd.X86
