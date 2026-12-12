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
`namesR28`), and one whose stack is over what the linker allows a `NOSPLIT`
chain (`checkStackBudget`).

Each verified function is a file-local `NOSPLIT|NOFRAME|TOPFRAME` function.
Its code writes the stack pointer only in its frames (`alloc`, `free`; the
printer refuses the other forms), which the printer writes as `SUB`/`ADD`
of `RSP`, which the assembler records in its `pcsp` table.

Who sets PSTATE.DIT, the mode of the target (`AArch64.abi`'s `mode`), for
code Go calls is Go's runtime (`Rust.ModeOwner.runtime`;
`TCB/AArch64/Go/Target.lean`, "PSTATE.DIT is the runtime's"): no function
that sets it is emitted, and no stub runs one.

## Tracebacks: `TOPFRAME`

Each file-local function is marked `TOPFRAME`: Go's unwinder (`runtime`'s
`unwinder.resolveInternal`) stops at a function so marked, at once, without
reading a return address (`frame.lr = 0`, and the traceback ends without an
error). The code keeps its return address in `x30`, a vector lane, a
register or its frame, wherever its proof put it, not where Go's unwinder
would look for it (at `0(RSP)` with a frame open, in `R30` without one:
`cmd/compile/abi-internal.md`, "arm64 architecture"): an unwinder that
followed it would read a word of the frame or a register as a return
address, which could be secret, and Go 1.27's throws "traceback stuck"
where it reads the address of the instruction it is at, which a sample
taken right after a `BL` made with no frame open does. With `TOPFRAME`, a
CPU profile's sample taken in the code has the function it is in and
nothing above it; the stub and its Go callers are in every other sample.
No other unwinding starts inside the code: the garbage collector never
stops a goroutine in assembly (`isAsyncSafePoint` refuses
`abi.FuncFlagAsm`), the code calls no Go code, and a panic needs a fault,
which the contracts exclude.

## Stack

The linker's `NOSPLIT` check adds up the heights of the `pcsp` tables of
every chain of `NOSPLIT` functions from a stub, which are exact: the
printer prints every write of the stack pointer as an instruction the
assembler tracks. It allows a chain `StackNosplitBase` (800) bytes, less
the call into the stub; the emitter refuses a function whose stack, with
the stub's frame and the 16 bytes it reserves below it (`stubStack`), is
over 792 bytes (`checkStackBudget`), so that the error is the emitter's,
not the linker's.

## Stubs

A stub is the Go ABI0 function Go code calls. It declares a frame of 16
bytes, in which Go's prologue saves the link register (`0(RSP)`) and,
below its stack pointer, the caller's frame pointer (`-8(RSP)`), as every
Go arm64 function does (`cmd/internal/obj/arm64/obj7.go`, `preprocess`).
Go's own functions leave the word below their stack pointer to their
caller, by reserving the top of their frames; the verified code's
contracts let it write anything below its stack pointer
(`Abi.reserved`). So the stub:

1. loads the arguments from the argument frame (`name+off(FP)`) into the
   AAPCS64 argument registers, in the order of the signature's words
   (`AArch64.argRegs`, `AArch64.abi`), a 32-bit one with `MOVWU`;
2. moves the stack pointer down 16 bytes (`SUB $16, RSP`), below the saved
   frame pointer, which the function's stack then does not reach;
3. calls the function (`BL`);
4. moves the stack pointer back (`ADD $16, RSP`), and stores the result, if
   the function returns one (`MOVW R0, ret+off(FP)`).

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

/-- The stack the stub uses below its caller's stack pointer: its frame, of
16 bytes of locals, 8 for the link register and 8 more for the frame
pointer (`preprocess`'s `extrasize`), and the 16 it reserves below it. -/
def stubStack : Nat := 48

/-- The most stack a chain of `NOSPLIT` functions from a stub may use on
arm64: `StackNosplitBase` (800 bytes), less the call into the stub, as the
linker's check counts it (`cmd/link/internal/ld/stackcheck.go`). -/
def nosplitLimit : Nat := 792

/-- Why `a`'s stack and its stub's do not fit what the linker allows (see
"Stack"), or `none`. -/
def checkStackBudget (a : EmitArtifact) : Option String :=
  if a.stack + stubStack ≤ nosplitLimit then none else
    some s!"uses {a.stack} bytes of stack, which with its stub's {stubStack} is over the \
      {nosplitLimit} bytes the Go linker allows a NOSPLIT chain"

/-- The body of the stub of the file-local function `fn` (see "Stubs"). -/
def stub (fn : String) (frame : Frame) (_enter : Option String) : String :=
  let loads := (frame.args.zip argRegs).map fun ((w, o), reg) =>
    if w.size == 4 then s!"\tMOVWU {w.name}+{o}(FP), {reg.go}\n"
    else s!"\tMOVD {w.name}+{o}(FP), {reg.go}\n"
  String.join loads ++
  s!"\tSUB $16, RSP\n\tBL {local_ fn}\n\tADD $16, RSP\n" ++
  (match frame.ret with | some r => s!"\tMOVW R0, ret+{r}(FP)\n" | none => "") ++ "\tRET\n"

/-- Go's ABI0 on arm64, for the Go emitter. -/
def arch : Arch where
  target := .of AArch64Go.target AArch64Go.emitter
  goarch := "arm64"
  cpu := "ARM64"
  mode := .runtime
  textFlags := "NOSPLIT|NOFRAME|TOPFRAME"
  symLine reg sym := s!"MOVD ${sym}, {reg}"
  argRegs := argRegs.length
  stubFrame := 16
  stub := stub
  refuse := checkStackBudget
  refuseLine l := if namesR28 l then
    some "names x28, which holds Go's g at every instruction" else none

end VG.AArch64Go
