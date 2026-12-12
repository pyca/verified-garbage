module

public import VerifiedGarbage.TCB.Mem

/-!
# Structured assembly programs and their semantics

**Trusted.** Every architecture model instantiates `ISA`: a machine state, a
type of straight-line instructions with a partial semantics, and a type of
branch conditions.

Programs are `Code`: straight-line blocks of real instructions glued together
with structured control flow (`ite` and do-while `loop`), calls of other
functions (`call`) and stack frames (`frame`). The printer
(`TCB/Print.lean`) lowers the structured control flow to labels and
conditional jumps, a call to a call instruction naming the function, which
is emitted separately, and a frame to its push, its body and its pop.

## Calls

`call name body` is a call of the function `name`, whose code is `body`: its
semantics is that of the call instruction (`ISA.call`), then `body`, then the
function's return instruction (`ISA.ret`). The emitter checks that the
function it calls by that name is exactly `body` (`VG.Rust.files`).

A call instruction stores a return address (in memory or in a register),
which is where the code of the caller is loaded: the model does not know it.
On the ARM targets, a veneer that the linker may put between the call
instruction and the function (to reach it, or to switch between ARM and
Thumb code) may also change the intra-procedure-call scratch registers. So
the machine state supplies the values the model does not know, for all the
calls to come, and a contract never constrains them, so that a proof covers
every value.
The return instruction faults in the model unless it returns to that
address. The stack pointer is only changed by calls and returns and by
frames (`ISA.writesSp`, `Artifact.spSafe`), which are nested, so that the
memory a call instruction or a push stores to is below the stack pointer on
entry: never memory that the caller of the function uses.

## Indirect calls

`icall i name body next` is an indirect call: the instruction `i` (e.g.
x86-64's `call r64`) calls the function at the address it reads
(`ISA.icall`), which the model knows only as an address. Each function
emitted is at the address of its symbol (`ISA.fnAddr`, which the linker
resolves, fixed for the run as a static's address is). If the address is
that of the function `name`, the call is a call of `name`, whose code is
`body`, as for `call`, observed with the address it calls (which the
precondition must make public); otherwise it is `next`, which must be
another indirect call by the same instruction `i`, of another function:
the code is a chain of the functions the call may reach, and a call to any
other address faults (`next` of the last is never run: any code but an
indirect call). The printer prints only `i`; the emitter checks, as for
`call`, that the function emitted as each `name` is `body`. So on a machine
where distinct functions are at distinct addresses, the model runs the code
of the function the processor calls.

## Tail jumps and selectors

A *tail jump* is the code `Code.tail i body`, which is `.seq (.block [i])
body` for an instruction `i` that the ISA says is a direct jump to the
function `f` (`ISA.tailJump i = some (f, taken)`, e.g. x86-64's `jmp f`),
and `body`, the code of `f`. Its semantics is `.seq`'s: that of `i` (what
the jump may change: nothing on x86-64; on AArch64, what a linker veneer
may leave in `x16`, `x17` and the flags, as for a call), then `body`, as
the processor runs the code of `f` after the jump. Unlike a call, it stores
no return address and moves no stack pointer: `f` returns to the caller of
the function that jumped, as that function's own return would have. So the
emitter (`VG.Rust.files`) requires that the shape is the end of its
function's code: nothing of the function runs after it, and it is inside
no `loop` and no `frame` (whose pop would never run), and an instruction
`i` occurs in no other place. The printer (`TCB/Print.lean`) prints it as
the jump alone, and prints anything else in place of an `i` it finds in
another place, which the emitter refuses; as for `call`, the emitter
checks that the function it emits as `f` is exactly `body`.

When `taken` is `false`, `i`'s semantics faults: the code jumps to `f` on
no run the model has, and `body` is never run. The shape is otherwise the
same, printed as the same jump.

A *selector* is a function whose code compares an address it is given
with the address of each function it may jump to (`ISA.fnAddr`, which code
forms as a static's, e.g. x86-64's `leaSym`), with `ite`s whose branches are
to local labels, and leaves by a tail jump to the function whose address it
is given. A *call through a selector* is a `call` of it (`Code.call sel
code`), in place of an indirect call: the processor makes only direct
calls and jumps, and the model runs the code of the selector and of the one
function it jumps to. Every call of a selector has every function it may
jump to as the body of a tail jump, as the selector's printed code names
them all: those that the call cannot reach (the address it passes is never
theirs) are tail jumps with `taken` false, so that only the functions a
call may run count toward the CPU features the caller needs
(`Code.requiresDedup`), while each call of a selector prints as the same
function, and takes the same stack (`Rust.stackSeen`). Whether a function
needs Intel's mitigation of MCDT (`Rust.mcdtOpen`) counts every function of
its selectors' tail jumps, taken or not, as the emitter keeps that answer
for each function by its name.

A selector is no construct of the model or of the emitter: it is a function
like any other, an internal function of its target (`Rust.internalsOf`)
whose code the proof of every caller runs, so nothing of it is trusted but
its tail jumps. Its code is built (`Impl/`) from the list of the variants of
the interface it selects among (`Proof/Variants/<Iface>/<Target>.lean`), the
one list every caller maps over, so that every call of a selector names the
same functions in the same order and prints the same, as the emitter checks
of every function (`Rust.checkCalls`): no registration chooses it, and a
selector that compared with another list, or jumped elsewhere, would fail
the proof of a caller that passes it an address it does not handle. Where
the address reaches the selector is the code's choice too, which the model
of the call checks: in a register the call leaves as it is (on x86-64 not
the flags or a register the selector's comparisons write; on AArch64 one of
`x9`–`x15`, not `x16` or `x17`, which a veneer, and so the model's call,
may change), or, on a target whose call leaves unknown values in every
scratch register that is not an argument, in the caller's frame.

## Stack frames

`frame push body pop` saves registers on the stack around `body`, or passes
arguments on the stack to the functions `body` calls: its semantics is that
of the push instruction (`ISA.push`), then `body`, then the pop instruction
(`ISA.pop`). The push moves the stack pointer down, stores registers there
and makes those bytes a new region at the head of the writable regions `wr`
(so that `body`, and the functions it calls, may read and write them). The
pop faults unless the stack pointer and the writable regions are those the
push left, and the frame has the size popped; it loads one register from the
frame, moves the stack pointer back up and removes the region. So frames are
nested, the stack pointer is back where it was after each one, and code may
access a frame only while it lies at or above the stack pointer (memory
below the stack pointer may be overwritten at any time, e.g. by a signal
handler). Push and pop instructions fault outside a frame (`ISA.exec`).

## Semantics, safety and leakage

`Exec M c s t s'` means: running `c` from `s` terminates in `s'` without
faulting, producing the leakage trace `t`. An instruction faults (`exec`
returns `none`) on any memory access outside the regions the state permits,
and on reading an undefined flag; so a proof of `∃ t s', Exec M c s t s' ∧ …`
establishes termination, memory safety and functional correctness at once.

The leakage trace records every memory address accessed and every branch
decision: the standard constant-time leakage model. Instructions whose timing
depends on their operand values (e.g. division) must not be part of any ISA
model.
-/

@[expose] public section

namespace VG

/-- One observation of the constant-time attacker. -/
inductive Leak where
  | addr (a : Addr)
  | branch (taken : Bool)
  deriving DecidableEq, Repr

/-- Structured code. -/
inductive Code (I C : Type) where
  | block (is : List I)
  | seq (c₁ c₂ : Code I C)
  /-- `if c then t else e` -/
  | ite (c : C) (t e : Code I C)
  /-- `do body while c` -/
  | loop (body : Code I C) (c : C)
  /-- A call of the function `name`, whose code is `body`. -/
  | call (name : String) (body : Code I C)
  /-- `push; body; pop`: a stack frame around `body`. -/
  | frame (push : I) (body : Code I C) (pop : I)
  /-- An indirect call by the instruction `i`: of the function `name`,
  whose code is `body`, if `i` calls its address, and otherwise `next`, an
  indirect call by `i` of another function (see the module docs). -/
  | icall (i : I) (name : String) (body : Code I C) (next : Code I C)

/-- The interface between an architecture model and the generic framework. -/
structure ISA where
  State : Type
  Instr : Type
  Cond : Type
  /-- Semantics of a straight-line instruction; `none` means the machine faults. -/
  exec : Instr → State → Option State
  /-- The addresses of the memory accessed by an instruction. -/
  addrs : Instr → State → List Addr
  /-- Evaluate a branch condition; `none` if it depends on an undefined flag. -/
  eval : Cond → State → Option Bool
  /-- Semantics of a call instruction, up to the transfer of control to the
  called function: storing the return address, moving the stack pointer if
  it is stored in memory, and what a linker veneer may do. The values the
  model does not know are the next of the state's. `none` if it faults. -/
  call : State → Option State
  /-- The addresses of the memory a call instruction accesses. -/
  callAddrs : State → List Addr
  /-- Semantics of the return instruction of a called function, in the state
  `s₂`, given the state `s₁` in which the function was entered (just after
  the call instruction): `none` unless it returns to the return address that
  the call instruction stored. -/
  ret : State → State → Option State
  /-- The addresses of the memory a return instruction accesses, in the state
  it is executed in. -/
  retAddrs : State → List Addr
  /-- Whether an instruction may write the stack pointer (other than as the
  push or pop of a frame). -/
  writesSp : Instr → Bool
  /-- Semantics of the push instruction of a frame: moving the stack pointer
  down, storing registers there, and adding those bytes as a region at the
  head of the writable regions. `none` if it faults (or is not a push). -/
  push : Instr → State → Option State
  /-- Semantics of the pop instruction of a frame, in the state `s₂`, given
  the state `s₁` just after the push: `none` unless the stack pointer and
  the writable regions are those the push left, and the frame (the region at
  their head) has the size popped; otherwise loading a register from the
  frame, moving the stack pointer back up and removing the region. -/
  pop : Instr → State → State → Option State
  /-- The CPU features beyond the target's baseline ISA that an instruction
  needs, by their Rust `target_feature` names (e.g. `sha`), as the vendor
  manual lists them for it (the Intel SDM's "CPUID Feature Flag"; the Arm
  ARM's `FEAT_*`). On a CPU without them the instruction is undefined
  (#UD), which `exec` does not model: `Artifact.features` makes their
  presence the caller's obligation instead. -/
  requires : Instr → List String
  /-- Semantics of an indirect call instruction, up to the transfer of
  control: the address of the function it calls (read from a register, or
  from the memory `addrs` gives). `none` if it faults or is not an indirect
  call instruction; none is, on a target that does not set it. The rest of
  the call is a call instruction's (`call`, `ret`). -/
  icall : Instr → State → Option Addr := fun _ _ => none
  /-- The function a direct tail jump instruction jumps to, and whether the
  model takes the jump (see "Tail jumps and selectors" in the module docs):
  `some (f, true)` for an instruction whose `exec` is what the jump to `f`
  may change, which occurs only as the instruction of a tail jump
  (`Code.tail`), whose code is then that of `f`; `some (f, false)` for one
  whose `exec` faults. `none` for every other instruction; for every
  instruction of a target that does not set it. -/
  tailJump : Instr → Option (String × Bool) := fun _ => none
  /-- The address of the function of each name: its symbol, which the
  linker resolves, fixed for the run of the program (as no instruction
  changes it). -/
  fnAddr : State → String → Addr := fun _ _ => 0
  /-- `withPtrEq` at this ISA's code: `k ()`, which the compiled code
  returns at once if `a` and `b` are the same value in memory. The checks of
  the emitter that compare the code of many calls use it
  (`Code.distinctCalls`, `badCall`). Each ISA sets it to `withPtrEq`, at the
  concrete type of its code: Lean 4.36 compiles `withPtrEq` only where it
  can check that equal pointers are equal values, which it is there, and not
  at a type variable (`Code I C`). -/
  ptrEq : (a b : Code Instr Cond) → (k : Unit → Bool) → (a = b → k () = true) → Bool
  /-- `withPtrEqDecEq` at this ISA's code, for the same reason: whether
  `a = b`, at once if they are the same value in memory, else by `k`
  (`Code.dec`). Each ISA sets it to `withPtrEqDecEq` with its `withPtrEq`,
  which Lean's `withPtrEqDecEq` takes since it is polymorphic. -/
  ptrEqDec : (a b : Code Instr Cond) → (Unit → Decidable (a = b)) → Decidable (a = b)

/-- `if c then t else e`, with `t` laid out after the function's return
(cold): `Code.ite c (.seq (.seq (.block []) (.block [])) t) e`. It is an
`ite`, whose `then` branch runs two empty blocks (which do nothing and leak
nothing) before `t`, so its semantics are `ite`'s by construction; the two
empty blocks are only the mark by which the printer (`Printer.lower`) places
`t` out of line, so that the code around the `ite` keeps its addresses
whatever `t`'s size. -/
def Code.iteCold {I C : Type} (c : C) (t e : Code I C) : Code I C :=
  .ite c (.seq (.seq (.block []) (.block [])) t) e

/-- A tail jump by the instruction `i` to the function whose code is
`body` (see "Tail jumps and selectors" in the module docs): `.seq (.block
[i]) body`, whose semantics are `seq`'s by construction. The printer
(`Printer.lower`) and the emitter key on that shape where the ISA says `i`
is a tail jump (`ISA.tailJump`). -/
def Code.tail {I C : Type} (i : I) (body : Code I C) : Code I C :=
  .seq (.block [i]) body

/-- Whether every instruction of `c`, and of the functions it calls, satisfies `p`. -/
def Code.all {I C : Type} (p : I → Bool) : Code I C → Bool
  | .block is => is.all p
  | .seq a b => a.all p && b.all p
  | .ite _ t e => t.all p && e.all p
  | .loop b _ => b.all p
  | .call _ b => b.all p
  | .frame i b j => p i && b.all p && p j
  | .icall i _ b n => p i && b.all p && n.all p

/-- The calls in `c`, and in the functions it calls: each function's name
and code, those an indirect call may reach included. -/
def Code.calls {I C : Type} : Code I C → List (String × Code I C)
  | .block _ => []
  | .seq a b => a.calls ++ b.calls
  | .ite _ t e => t.calls ++ e.calls
  | .loop b _ => b.calls
  | .call n b => (n, b) :: b.calls
  | .frame _ b _ => b.calls
  | .icall _ n b nx => (n, b) :: b.calls ++ nx.calls

variable (M : ISA)

abbrev Prog := Code M.Instr M.Cond

/-- Run a straight-line block. -/
def execBlock : List M.Instr → M.State → Option (M.State × List Leak)
  | [], s => some (s, [])
  | i :: is, s =>
    match M.exec i s with
    | none => none
    | some s₁ => (execBlock is s₁).map fun p => (p.1, (M.addrs i s).map Leak.addr ++ p.2)

/-- Big-step semantics: terminating, non-faulting executions with their leakage traces. -/
inductive Exec : Prog M → M.State → List Leak → M.State → Prop
  | block {is s s' t} : execBlock M is s = some (s', t) → Exec (.block is) s t s'
  | seq {c₁ c₂ s₁ s₂ s₃ t₁ t₂} :
      Exec c₁ s₁ t₁ s₂ → Exec c₂ s₂ t₂ s₃ → Exec (.seq c₁ c₂) s₁ (t₁ ++ t₂) s₃
  | iteT {c th el s s' t} :
      M.eval c s = some true → Exec th s t s' → Exec (.ite c th el) s (.branch true :: t) s'
  | iteF {c th el s s' t} :
      M.eval c s = some false → Exec el s t s' → Exec (.ite c th el) s (.branch false :: t) s'
  | loopExit {body c s s' t} :
      Exec body s t s' → M.eval c s' = some false →
      Exec (.loop body c) s (t ++ [.branch false]) s'
  | loopNext {body c s s' s'' t t'} :
      Exec body s t s' → M.eval c s' = some true → Exec (.loop body c) s' t' s'' →
      Exec (.loop body c) s (t ++ .branch true :: t') s''
  | call {name body s s₁ s₂ s' t} :
      M.call s = some s₁ → Exec body s₁ t s₂ → M.ret s₁ s₂ = some s' →
      Exec (.call name body) s ((M.callAddrs s).map .addr ++ t ++ (M.retAddrs s₂).map .addr) s'
  | frame {i j body s s₁ s₂ s' t} :
      M.push i s = some s₁ → Exec body s₁ t s₂ → M.pop j s₁ s₂ = some s' →
      Exec (.frame i body j) s ((M.addrs i s).map .addr ++ t ++ (M.addrs j s₂).map .addr) s'
  | icall {i name body next s s₁ s₂ s' t} :
      M.icall i s = some (M.fnAddr s name) → M.call s = some s₁ → Exec body s₁ t s₂ →
      M.ret s₁ s₂ = some s' →
      Exec (.icall i name body next) s ((M.addrs i s).map .addr ++ .addr (M.fnAddr s name) ::
        ((M.callAddrs s).map .addr ++ t ++ (M.retAddrs s₂).map .addr)) s'
  | icallNext {i name body name' body' next s s' t a} :
      M.icall i s = some a → a ≠ M.fnAddr s name →
      Exec (.icall i name' body' next) s t s' →
      Exec (.icall i name body (.icall i name' body' next)) s t s'

/-- `c` is constant-time with respect to `Pub` ("the two initial states agree
on all public data") under the precondition `Pre`: any two terminating runs
from states that agree on public data produce identical leakage traces. -/
def ConstantTime (Pre : M.State → Prop) (Pub : M.State → M.State → Prop) (c : Prog M) : Prop :=
  ∀ s₁ s₂ t₁ t₂ s₁' s₂', Pre s₁ → Pre s₂ → Pub s₁ s₂ →
    Exec M c s₁ t₁ s₁' → Exec M c s₂ t₂ s₂' → t₁ = t₂

end VG
