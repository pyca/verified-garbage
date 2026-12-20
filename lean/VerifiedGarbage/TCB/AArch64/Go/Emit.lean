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
`namesR28`), and one with more arguments on the stack than the stub has
registers to copy them by (`stackRegs`).

Each verified function is a file-local `NOSPLIT|NOFRAME` function, and
`TOPFRAME` too unless Go's unwinder can go through it (`unwinds`, below).
Its code writes the stack pointer only in its frames (`alloc`, `free`; the
printer refuses the other forms), which the printer writes as `SUB`/`ADD`
of `RSP`, which the assembler records in its `pcsp` table.

Who sets PSTATE.DIT, the mode of the target (`AArch64.abi`'s `mode`), for
code Go calls is Go's runtime (`Rust.ModeOwner.runtime`;
`TCB/AArch64/Go/Target.lean`, "PSTATE.DIT is the runtime's"): no function
that sets it is emitted, and no stub runs one.

## Tracebacks: `TOPFRAME`

Go's unwinder (`runtime`'s `unwinder.resolveInternal`) looks for a function's
return address at `0(RSP)` with a frame open (a stack pointer that the `pcsp`
table says has moved), and in `R30` without one, if a signal stopped the
goroutine in it (`cmd/compile/abi-internal.md`, "arm64 architecture").

* **A leaf that keeps it there** (`unwinds`) has no `TOPFRAME`: a function
  that calls nothing, and none of whose lines names `R30` or `RSP`. It opens no
  frame, and `R30` holds the return address its caller's `BL` put there at each
  of its instructions, so a CPU profile's sample taken in it has its caller
  too. Not one with an argument on the stack, whose stub has that argument
  where the unwinder would look for the stub's own return address ("Stubs").
* **Every other function** is marked `TOPFRAME`: the unwinder stops at a
  function so marked, at once, without reading a return address
  (`frame.lr = 0`, and the traceback ends without an error). The code keeps
  its return address in `x30`, a vector lane, a register or its frame,
  wherever its proof put it, not where Go's unwinder would look for it: an
  unwinder that followed it would read a word of the frame or a register as a
  return address, which could be secret, and Go 1.27's throws "traceback
  stuck" where it reads the address of the instruction it is at, which a
  sample taken right after a `BL` made with no frame open does. With
  `TOPFRAME`, a sample taken in the code, or in a leaf it calls, has nothing
  above it.

The stub and its Go callers are in every other sample.
No other unwinding starts inside the code: the garbage collector never
stops a goroutine in assembly (`isAsyncSafePoint` refuses
`abi.FuncFlagAsm`), the code calls no Go code, and a panic needs a fault,
which the contracts exclude.

## Stack

The stub's prologue, which Go's assembler writes, checks that the stack has
room for its frame and `StackNosplitBase` (800) bytes below it ("The stack" in
`TCB/Go.lean`). The linker's `NOSPLIT` check adds up the heights of the `pcsp`
tables of every chain of `NOSPLIT` functions a stub calls, which are exact:
the printer prints every write of the stack pointer as an instruction the
assembler tracks. It does not add what the stub moves the stack pointer down
by in its body (step 3 below). So the emitter checks each function's stack
with that (`stubStack`, which grows with the number of stack arguments)
against 792 bytes: those 800, less 8 for the frame pointer Go's functions
save below their stack pointer, as `doStackCheck` counts them on arm64
(`limit -= 8`).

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
   (`AArch64.argRegs`, `AArch64.abi`), and the `n` after the eighth, which
   AAPCS64 passes on the stack, into `R9`, `R10`, … (`stackRegs`); a 32-bit
   one with `MOVWU`, which clears the upper half of the register.
   All of them before the stack pointer moves: the assembler turns an
   offset of `FP` into one of `RSP` by the frame's size alone, not by the
   moves of the stack pointer in the body (`cmd/internal/obj/arm64/asm7.go`,
   `aclass`, `NAME_PARAM`: `c.autosize + a.Offset + 8`);
2. with no argument on the stack, stores its return address (`R30`, which
   its prologue leaves as it was) at `-16(RSP)`, which the next step makes
   `0(RSP)`, where Go's unwinder looks for it from then on
   ("Tracebacks"): the word below the caller's frame pointer, which the
   function does not reach (it is above its stack pointer);
3. moves the stack pointer down `S = 8 n + 8` bytes rounded up to 16
   (`stackBelow`: `SUB $S, RSP`; 16 with no stack argument), as Go's ABI
   keeps it aligned to 16 bytes ("The stack pointer, RSP, grows down and is
   always aligned to 16 bytes", `cmd/compile/abi-internal.md`, "arm64
   architecture", "Stack layout");
4. stores the stack arguments at the new stack pointer, the `i`-th (from 0)
   at `8i(RSP)` (`MOVD`, the whole 8-byte slot), where AAPCS64 passes them
   (`AArch64.stackArgAddr`: stage C puts each at the next stacked argument
   address, which stage A sets to `sp`, each in a slot of 8 bytes, and
   Apple's arm64 ABI puts the layouts `AArch64.abi` models at the same
   offsets: `pairedNarrowStack`);
5. calls the function (`BL`);
6. moves the stack pointer back (`ADD $S, RSP`), and stores the result, if
   the function returns one (`MOVW R0, ret+off(FP)`).

The stack arguments end at `8 n` bytes above the function's stack pointer,
at most `S - 8` and so below the saved frame pointer at `-8(RSP)` of the
stub, which the function then does not reach: it may only read its stack
arguments (`AArch64.abi`'s `argArea` is read-only), and its calls and frames
use only the stack below its stack pointer (`Abi.reserved`).

What the function leaves below the stack pointer is what its caller left
there and public data (`AArch64.NoResidue`). It leaves `x28` (`g`), `x29`
(which the model has not), `x30`, the stub's return into itself, and
PSTATE.DIT as it found them (`AArch64Go.abiPreserved`).
-/

@[expose] public section

namespace VG.AArch64Go

open VG.Go VG.AArch64

/-- Whether a line of Go text has one of the words `ws`. -/
def names (ws : List String) (s : String) : Bool :=
  ((s.map fun c => if c.isAlphanum then c else ' ').splitOn " ").any ws.contains

/-- Whether a line of Go text names `R28` (`Reg.go`), which Go's assembler
calls `g`. -/
def namesR28 (s : String) : Bool := names ["R28"] s

/-- Whether Go's unwinder finds the return address of a function with these
lines in `R30` at each of its instructions (see "Tracebacks"): none is a call,
direct or indirect, or names the link register or the stack pointer, in Go's
syntax or, in the comment of an instruction printed as its machine code
(`WORD`), in Arm's. -/
def unwinds (lines : List Line) : Bool :=
  lines.all fun
    | .call _ => false
    | .text s | .code s _ | .sym s _ _ =>
      !names ["R30", "RSP", "CALL", "BL", "x30", "w30", "sp", "wsp", "bl", "blr"] s

/-- The registers a stub copies the arguments it passes on the stack by
(see "Stubs"): `R9`–`R15`, which carry no argument and have no fixed meaning
in Go's ABI on arm64 (not `R16`/`R17`, which the linker's trampolines may
overwrite, nor `R18`, the platform register). A function with more
arguments on the stack has no stub. -/
def stackRegs : List Reg := [.x9, .x10, .x11, .x12, .x13, .x14, .x15]

/-- How far the stub moves the stack pointer down before the call, for `n`
arguments on the stack: their `8 n` bytes, and 8 for the frame pointer Go
saved below the stub's stack pointer, rounded up to 16 (see "Stubs"). -/
def stackBelow (n : Nat) : Nat := roundUp (8 * n + 8) 16

/-- The stack the stub of a function with `n` arguments on the stack uses
below the frame it declares, which its prologue checks: what it moves the
stack pointer down by (`stackBelow`: 16 with no stack argument). -/
def stubStack (n : Nat) : Nat := stackBelow n

/-- See "Stack". -/
def nosplitLimit : Nat := 792

/-- Why the stub cannot pass `a`'s arguments (more on the stack than
`stackRegs`), or `none`. -/
def refuse (a : EmitArtifact) : Option String :=
  let n := (a.sig.words 64).length - argRegs.length
  if n ≤ stackRegs.length then none else
    some s!"takes {n} arguments on the stack, more than the {stackRegs.length} \
      registers its stub copies them by"

/-- The body of the stub of the file-local function `fn` (see "Stubs"). -/
def stub (fn : String) (frame : Frame) (_enter : Option String) : String :=
  let load (w : Word) (o : Nat) (reg : Reg) :=
    if w.size == 4 then s!"\tMOVWU {w.name}+{o}(FP), {reg.go}\n"
    else s!"\tMOVD {w.name}+{o}(FP), {reg.go}\n"
  let loads := (frame.args.zip argRegs).map fun ((w, o), reg) => load w o reg
  let stack := (frame.args.drop argRegs.length).zip stackRegs
  let below := stackBelow stack.length
  let link := if stack.isEmpty then s!"\tMOVD R30, -{below}(RSP)\n" else ""
  String.join loads ++ String.join (stack.map fun ((w, o), reg) => load w o reg) ++
  link ++ s!"\tSUB ${below}, RSP\n" ++
  String.join (stack.zipIdx.map fun ((_, reg), i) => s!"\tMOVD {reg.go}, {8 * i}(RSP)\n") ++
  s!"\tBL {local_ fn}\n\tADD ${below}, RSP\n" ++
  (match frame.ret with | some r => s!"\tMOVW R0, ret+{r}(FP)\n" | none => "") ++ "\tRET\n"

/-- Go's ABI0 on arm64, for the Go emitter. -/
def arch : Arch where
  target := .of AArch64Go.target AArch64Go.emitter
  goarch := "arm64"
  cpu := "ARM64"
  mode := .runtime
  textFlags lines n :=
    if n == 0 && unwinds lines then "NOSPLIT|NOFRAME" else "NOSPLIT|NOFRAME|TOPFRAME"
  symLine reg sym := s!"MOVD ${sym}, {reg}"
  argRegs := argRegs.length
  stubFrame _ := 16
  stub := stub
  stubStack := stubStack
  nosplitLimit := nosplitLimit
  refuse := refuse
  refuseLine l := if namesR28 l then
    some "names x28, which holds Go's g at every instruction" else none

end VG.AArch64Go
