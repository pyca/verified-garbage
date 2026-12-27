module

public import VerifiedGarbage.TCB.Go
public import VerifiedGarbage.TCB.AArch64.Go.Print

/-!
# Go on arm64: what the Go emitter writes that depends on the architecture

**Trusted.** The architecture (`Go.Arch`) the Go emitter (`TCB/Go.lean`)
writes the artifacts of the Go ABI0 target on arm64 with
(`TCB/AArch64/Go/Target.lean`): its printer (`TCB/AArch64/Go/Print.lean`),
its stubs, and what it refuses: a function any of whose lines names `R28`
(a branch on `x28`, which the printer's check of instructions does not see:
`namesR28`), and one with arguments on the stack (`refuseWords`).

Each verified function is a file-local `NOSPLIT` function. One that calls
nothing declares no bytes (`$0`), for which Go's assembler writes no frame
(`cmd/internal/obj/arm64/obj7.go`, `preprocess`: "A leaf function with no
locals has no frame"), so the function is the code. Its code writes the stack
pointer only in its frames (`alloc` and `free`, and `strLrPre` and `ldrLrPost`,
which save the return address too; the printer refuses the other forms), which
the printer writes as `SUB`/`ADD` of `RSP`, which the assembler records in its
`pcsp` table.

The code of one that calls others is a frame as Go's own functions have ("Go's
frames" at `push` in `TCB/AArch64/Isa.lean`): `strLrPre n`, `sturFp`, `subSp
.x29 8`, a body, `ldurFp` and `ldrLrPost n`. Those are the instructions Go's
assembler writes for a `TEXT` that declares `n - 16` bytes and whose function
makes a call (`cmd/internal/obj/arm64/obj7.go`, `preprocess`, which adds 8
bytes for `R30` and 8 "to save FP"), so the function is that `TEXT` with the
body under it (`frame`). The proofs are about the whole code, those
instructions included. `sturFp` and `ldurFp` are refused elsewhere
(`refuseCode`). So is a body with no call in such a frame, for which the
assembler writes a different one: a function that calls nothing and needs a
frame opens it in its code (`strLrPre` alone). And so is a call in code that is
not in such a frame, to which the assembler would add one of its own.

Who sets PSTATE.DIT, the mode of the target (`AArch64.abi`'s `mode`), for
code Go calls is Go's runtime ("The timing modes are
Go's" in `TCB/Go.lean`; `TCB/AArch64/Go/Target.lean`, "PSTATE.DIT is the runtime's"): no function
that sets it is emitted, and no stub runs one.

## Tracebacks

Go's unwinder (`runtime`'s `unwinder.resolveInternal`) finds the return
address of a function that has moved the stack pointer at `0(RSP)`, and that of
the innermost function, if it has not, in `R30`. Every function that calls
others has a frame of Go's, which holds it there; one that calls nothing leaves
it in `R30`, or stores it at `0(RSP)` when it opens its frame. So a CPU
profile's sample taken in the code has the stub and its Go callers above it,
and the frame pointers a system-wide profiler follows lead there too.

That a function that calls nothing and overwrites `R30` has opened such a frame
is not checked here (its proof puts it there): for one that had not, a traceback
would be wrong, but no result of the code would. Between the two instructions
that open such a frame, `0(RSP)` is not written yet: the profiler, which reads
the stack in a signal handler, then ends or garbles that sample's traceback, and
never fails (`unwindSilentErrors`). No other unwinding starts inside the code:
the garbage collector never stops a goroutine in assembly (`isAsyncSafePoint`
refuses `abi.FuncFlagAsm`), the code calls no Go code, and a panic needs a
fault, which the contracts exclude.

## Stack

The stub's prologue, which Go's assembler writes, checks that the stack has
room for its frame and `StackNosplitBase` (800) bytes below it ("The stack" in
`TCB/Go.lean`). The linker's `NOSPLIT` check adds up the heights of the `pcsp`
tables of every chain of `NOSPLIT` functions a stub calls, which are exact:
the printer prints every write of the stack pointer as an instruction the
assembler tracks. It does not add what the stub moves the stack pointer down
by in its body (step 2 below). So the emitter checks each function's stack
with that (`stubStack`) against 792 bytes: those 800, less 8 for the frame
pointer Go's functions save below their stack pointer, as `doStackCheck`
counts them on arm64 (`limit -= 8`).

## Stubs

A stub is the Go ABI0 function Go code calls. It declares no bytes (`$0`).
As it makes a call, Go's assembler gives it the frame of 16 bytes every such
function has, in which its prologue saves the link register (`0(RSP)`) and,
below its stack pointer, the caller's frame pointer (`-8(RSP)`)
(`cmd/internal/obj/arm64/obj7.go`, `preprocess`). It has no local variables,
so it needs no `NO_LOCAL_POINTERS`, which Go's assembler guide asks of an
assembly function with a local frame that makes calls (`doc/asm.html`,
"Runtime Coordination").

Go's own functions leave the word below their stack pointer to their
caller, by reserving the top of their frames; the verified code's
contracts let it write anything below its stack pointer
(`Abi.reserved`). So the stub:

1. loads the arguments from the argument frame (`name+off(FP)`) into the
   AAPCS64 argument registers, in the order of the signature's words
   (`AArch64.argRegs`, `AArch64.abi`), a 32-bit one with `MOVWU`, which clears
   the upper half of the register. All of them before the stack pointer
   moves: the assembler turns an offset of `FP` into one of `RSP` by the
   frame's size alone, not by the moves of the stack pointer in the body
   (`cmd/internal/obj/arm64/asm7.go`, `aclass`, `NAME_PARAM`:
   `c.autosize + a.Offset + 8`);
2. moves the stack pointer down 16 bytes (`SUB $16, RSP`), below the saved
   frame pointer, as Go's ABI keeps it aligned to 16 bytes ("The stack
   pointer, RSP, grows down and is always aligned to 16 bytes",
   `cmd/compile/abi-internal.md`, "arm64 architecture", "Stack layout");
3. stores its return address at the new stack pointer (`MOVD R30, 0(RSP)`),
   where Go's unwinder reads it (`runtime/traceback.go`, `resolveInternal`:
   `lrPtr = frame.sp`), since the copy Go's prologue stored is now 16 bytes
   higher;
4. calls the function (`BL`);
5. moves the stack pointer back (`ADD $16, RSP`), and stores the result, if
   the function returns one (`MOVW R0, ret+off(FP)`).

A function with more arguments than those registers has no stub (`refuseWords`):
AAPCS64 passes the ninth at the function's stack pointer
(`AArch64.stackArgAddr`), which is where step 3 stores the return address.
With the argument there, a profile's traceback would lose every caller of the
stub.

What the function leaves below the stack pointer is what its caller left
there and public data (`AArch64.NoResidue`). It leaves `x28` (`g`), `x29`
(which the model has not), `x30`, the stub's return into itself, and
PSTATE.DIT as it found them (`AArch64Go.abiPreserved`).
-/

@[expose] public section

namespace VG.AArch64Go

open VG.Go VG.AArch64

/-- Whether a line of Go text names `R28` (`Reg.go`), which Go's assembler
calls `g`. -/
def namesR28 (s : String) : Bool :=
  ((s.map fun c => if c.isAlphanum then c else ' ').splitOn " ").any (· == "R28")

/-- The stack a stub uses below the frame its prologue checks: what it moves
the stack pointer down by (see "Stubs"). -/
def stubStack (_ : Nat) : Nat := 16

/-- See "Stack". -/
def nosplitLimit : Nat := 792

/-- Why a stub cannot pass `n` words of arguments (some on the stack: see
"Stubs"), or `none`. -/
def refuseWords (n : Nat) : Option String :=
  if n ≤ argRegs.length then none else
    some s!"takes {n} words of arguments, more than the {argRegs.length} registers that carry \
      them: the next would be where Go's unwinder reads the stub's return address"

/-- The body of the stub of the file-local function `fn` (see "Stubs"). -/
def stub (fn : String) (frame : Frame) : String :=
  let loads := (frame.args.zip argRegs).map fun ((w, o), reg) =>
    s!"\t{if w.size == 4 then "MOVWU" else "MOVD"} {w.name}+{o}(FP), {reg.go}\n"
  String.join loads ++
  s!"\tSUB $16, RSP\n\tMOVD R30, 0(RSP)\n\tBL {local_ fn}\n\tADD $16, RSP\n" ++
  (match frame.ret with | some r => s!"\tMOVW R0, ret+{r}(FP)\n" | none => "") ++ "\tRET\n"

/-- The frame a `TEXT` declares, and the code in it (see the module docs). -/
def frame : Prog AArch64.isa → Option (Nat × Prog AArch64.isa)
  | .frame (.strLrPre n) (.frame .sturFp (.seq (.block [.subSp .x29 8]) body) .ldurFp) (.ldrLrPost _) =>
    some (n - 16, body)
  | _ => none

/-- Why code cannot be under a `TEXT`, or in the frame it declares (see the
module docs), or `none`. -/
def refuseCode (framed : Bool) (c : Prog AArch64.isa) : Option String :=
  if framed && c.calls.isEmpty then some "has a frame of Go's, but calls nothing"
  else if !framed && !c.calls.isEmpty then some "calls a function, but is not in a frame of Go's"
  else VG.Rust.ownFirstSome? (fun
    | .sturFp | .ldurFp => some "has a part of a frame of Go's elsewhere"
    | _ => none) c

/-- Go's ABI0 on arm64, for the Go emitter. -/
def arch : Arch where
  target := .of AArch64Go.target AArch64Go.emitter
  goarch := "arm64"
  cpu := "ARM64"
  textFlags _ := "NOSPLIT"
  frame := frame
  refuseCode := refuseCode
  symLine reg sym := s!"MOVD ${sym}, {reg}"
  argRegs := argRegs.length
  stubFrame _ := 0
  stub := stub
  stubStack := stubStack
  nosplitLimit := nosplitLimit
  refuse a := refuseWords (a.sig.words 64).length
  refuseLine l := if namesR28 l then
    some "names x28, which holds Go's g at every instruction" else none

end VG.AArch64Go
