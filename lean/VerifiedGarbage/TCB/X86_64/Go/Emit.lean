module

public import VerifiedGarbage.TCB.Go
public import VerifiedGarbage.TCB.X86_64.Go.Print

/-!
# Go on amd64: what the Go emitter writes that depends on the architecture

**Trusted.** The architecture (`Go.Arch`) the Go emitter (`TCB/Go.lean`)
writes the artifacts of the Go ABI0 target on amd64 with
(`TCB/X86_64/Go/Target.lean`): its printer (`TCB/X86_64/Go/Print.lean`), and
its stubs.

Each verified function is a file-local `NOSPLIT|NOFRAME` function. Its code
writes the stack pointer only in its frames' pushes and pops
(`Artifact.spSafe`), which the printer writes as `PUSHQ`/`POPQ` and `ADJSP`,
and in its calls (`CALL`, `RET`): the assembler records each of them in the
function's `pcsp` table, so that Go's tracebacks unwind through the
function.

## Stack

Go's linker checks that no chain of `NOSPLIT` functions from a function that
checks its own stack takes more than `StackNosplit` bytes, less the call into
the chain (`cmd/link/internal/ld/stackcheck.go`, `doStackCheck`: `limit :=
objabi.StackNosplit(*flagRace) - sc.callSize`, 800 − 8 = 792 bytes on amd64;
more with `-race` and on AIX and OpenBSD, `objabi.stackGuardMultiplier`).
But it follows only the direct calls it sees: an indirect call's target is
taken to be a function that checks its own stack ("Assume that
indirect/closure calls are always to splittable functions, so they just need
enough room to call morestack", `stackCheckEdges`), whose frame it does not
count. The code makes indirect calls (`callr`: through tables of
functions and slots), so the linker's check would pass a chain over the limit.
The emitter checks it instead (`checkStackBudget`): a function's stack
(`Artifact.stack`, which `Rust.checkStack` checks covers every call and frame
its code may make, through each candidate of each indirect call:
`Rust.stackSeen`'s `.icall` case takes the most of them), with its stub's
(`stubStack`), must be at most 792 bytes, which Go guarantees below the stack
pointer of a function it calls. That takes the chain to start at the stub,
whose callers check their own stacks, which `TCB/Go.lean` makes sure of ("The
callers of the stubs").

## Stubs

A stub is the Go ABI0 function Go code calls. It declares a frame of
`8 n + 8` bytes (`stubFrame`), where `n` is the number of the function's
arguments that System V passes on the stack, those after the six in
registers (`X86_64.argRegs`): its words `0(SP)` to `8 n - 1(SP)` hold them,
and `8 n(SP)` MXCSR. A bare offset of `SP` is the hardware stack pointer
(Go's "A Quick Guide to Go's Assembler", `doc/asm.html`: "On architectures
with a hardware register named SP, … x-8(SP) and -8(SP) are different
memory locations: the first refers to the virtual stack pointer
pseudo-register, while the second refers to the hardware's SP register"),
and the frame is at the bottom of the stub's stack, below its saved `RBP`
and return PC (`cmd/compile/abi-internal.md`, "amd64 architecture", "Stack
layout": "On entry, a function subtracts from RSP to open its stack frame
and saves the value of RBP directly below the return PC", the frame's
locals below it). The stub:

1. saves MXCSR in its frame (`STMXCSR 8n(SP)`): Go's ABI makes its status
   bits callee-save, and `vg_mcdt_enter` sets them;
2. if the function's code, or a function it calls, has an instruction
   MXCSR-configuration-dependent timing affects (`Rust.needsMcdtAll`, as the
   System V dispatchers decide), calls `vg_mcdt_enter`, and if it returns
   other than 1, restores MXCSR and returns `ok = false` without calling the
   function (the dispatcher panics, as `verified_garbage_cpu::mcdt_entered`
   asserts on System V);
3. copies the arguments after the sixth from the argument frame
   (`name+off(FP)`) to its frame, the `i`-th (from 0) to `8i(SP)` (by `AX`,
   a 32-bit one loaded with `MOVL`, which clears the upper half of its
   eightbyte), and loads the first six into the System V argument
   registers, in the order of the signature's words (`X86_64.argRegs`,
   `X86_64.abi`), a 32-bit one with `MOVL`;
4. calls the function: `CALL` pushes the return address, so the function
   finds the `i`-th stack argument at `8i+8(%rsp)` on entry, where System V
   passes it (`X86_64.stackArgAddr`: psABI §3.2.3, "Parameter Passing", and
   Figure 3.3, "memory argument eightbyte n" at `8n+16(%rbp)`, which is
   `8n+8(%rsp)` on entry, before the callee pushes `rbp`);
5. runs `LFENCE`, restores MXCSR (`LDMXCSR 8n(SP)`), and stores the result,
   if the function returns one, and `ok = true`.

Steps 1, 2 and 5 are Intel's prologue and epilogue for the instructions
MXCSR-configuration-dependent timing affects ("MCDT" in
`TCB/X86_64/Isa.lean`): `stmxcsr`, MXCSR made `0x1FBF` and `lfence` (both in
`vg_mcdt_enter`), the code, then `lfence` and `ldmxcsr` of the saved value.
The `LFENCE` of step 5 keeps the restored MXCSR from the affected
instructions still in flight when the function returns. The stub runs it
whatever the function's code is, so that the sequence rests on no
classification of the code: a function that calls `vg_mcdt_enter` itself on
some paths (`Rust.mcdtOpen`) needs it as one whose stub calls it does. It
costs tens of cycles, once for each call from Go. On the path that did not
run the function (step 2), no affected instruction ran, and there is none.

Who sets MXCSR is the stub (`Rust.ModeOwner.stub`): `vg_mcdt_enter` is
emitted, as a file-local function only the stubs call, and has no stub of
its own. Go's internal ABI makes all of MXCSR the callee's to keep: "At
calls, the MXCSR control bits are always set as follows: …" and "The MXCSR
status bits are callee-save" (`cmd/compile/abi-internal.md`, "amd64
architecture", "Flags"; `TCB/X86_64/Go/Target.lean`), where System V leaves
the status flags, which `vg_mcdt_enter` sets, to the caller. A process whose
C code changed the control bits (a host built with `-ffast-math` that loads
Go code) breaks that, and the stub then refuses.

The function may only read its stack arguments (`X86_64.abi`'s `argArea`
is read-only), nor reach the saved MXCSR, which is no region of its
contract, and its calls and frames use only the return address and the
stack below it (`Abi.reserved`): so the stub's frame is as the stub left it
when the function returns. The frame is public memory: the stack arguments
are copies of the stub's own arguments, and what the function leaves below
its stack pointer is what its caller left there and public data
(`X86_64.NoResidue`).
-/

@[expose] public section

namespace VG.X86_64Go

open VG.Go VG.X86_64

/-- The stack the stub of a function with `n` arguments on the stack uses
below its caller's stack pointer, and the most a call it makes may take
beyond the function's own stack: its frame (`stubFrame`, `8 n + 8` bytes), the
frame pointer Go saves above it and the return address of its call of the
function (8 bytes each), and the 8 bytes the retpoline thunk pushes in a
build with `-spectre=ret`, where Go's assembler makes each `CALL reg` a call
of `runtime·retpoline<reg>` (`cmd/internal/obj/x86/asm6.go`), which makes a
call of its own and, by its return, jumps to the register's address
(`RETPOLINE`, `runtime/asm_amd64.s`): 8 bytes below the stack pointer the
function called through it starts from, for as long as the thunk runs. -/
def stubStack (n : Nat) : Nat := (8 * n + 8) + 8 + 8 + 8

/-- The most stack a chain of `NOSPLIT` functions from a stub may use on
amd64: `StackNosplitBase` (800 bytes), less the call into the stub (see
"Stack"). -/
def nosplitLimit : Nat := 792

/-- Whether a function whose stack is `stack` bytes, with `n` arguments on the
stack, fits with its stub in what the linker allows (see "Stack"). -/
def fitsBudget (stack n : Nat) : Bool := stack + stubStack n ≤ nosplitLimit

/-- Why `a`'s stack and its stub's do not fit what the linker allows (see
"Stack"), or `none`. -/
def checkStackBudget (a : EmitArtifact) : Option String :=
  let n := (a.sig.words 64).length - argRegs.length
  let st := stubStack n
  if fitsBudget a.stack n then none else
    some s!"uses {a.stack} bytes of stack, which with its stub's {st} is over the \
      {nosplitLimit} bytes the Go linker allows a NOSPLIT chain"

/-- The body of the stub of the file-local function `fn` (see "Stubs"). -/
def stub (fn : String) (frame : Frame) (enter : Option String) : String :=
  let call (n : String) := s!"\tCALL {local_ n}\n"
  let load (w : Word) (o : Nat) (reg : String) :=
    if w.size == 4 then s!"\tMOVL {w.name}+{o}(FP), {reg}\n"
    else s!"\tMOVQ {w.name}+{o}(FP), {reg}\n"
  let stack := frame.args.drop argRegs.length
  -- Each stack argument at `8i(SP)`, by `AX`, which no argument is in.
  let stores := stack.zipIdx.map fun ((w, o), i) => load w o "AX" ++ s!"\tMOVQ AX, {8 * i}(SP)\n"
  -- MXCSR above them.
  let mx := s!"{8 * stack.length}(SP)"
  -- The result `ret` is stored only if the function returns one; `ok` is
  -- always in the frame (`Frame.of`, with `Arch.hasOk`).
  let ret (v : String) := match frame.ret with
    | some r => s!"\tMOVL {v}, ret+{r}(FP)\n"
    | none => ""
  let ok := frame.ok.getD 0
  let loads := (frame.args.zip argRegs).map fun ((w, o), reg) => load w o (Reg.go reg)
  s!"\tSTMXCSR {mx}\n" ++
  (match enter with
    | some e => call e ++ "\tCMPL AX, $1\n\tJNE mode_failed\n"
    | none => "") ++
  String.join stores ++ String.join loads ++ call fn ++
  s!"\tLFENCE\n\tLDMXCSR {mx}\n" ++ ret "AX" ++ s!"\tMOVB $1, ok+{ok}(FP)\n\tRET\n" ++
  (if enter.isSome then
    s!"mode_failed:\n\tLDMXCSR {mx}\n" ++ ret "$0" ++ s!"\tMOVB $0, ok+{ok}(FP)\n\tRET\n"
  else "")

/-- Go's ABI0 on amd64, for the Go emitter. -/
def arch : Arch where
  target := .of X86_64Go.target X86_64Go.emitter
  goarch := "amd64"
  cpu := "X86"
  mode := .stub
  textFlags := "NOSPLIT|NOFRAME"
  symLine reg sym := s!"LEAQ {sym}, {reg}"
  argRegs := argRegs.length
  stubFrame n := 8 * n + 8
  stub := stub
  modeDoc := "MXCSR's control bits are not the default"
  refuse := checkStackBudget

end VG.X86_64Go
