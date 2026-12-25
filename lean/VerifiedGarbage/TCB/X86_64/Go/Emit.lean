module

public import VerifiedGarbage.TCB.Go
public import VerifiedGarbage.TCB.X86_64.Go.Print

/-!
# Go on amd64: what the Go emitter writes that depends on the architecture

**Trusted.** The architecture (`Go.Arch`) the Go emitter (`TCB/Go.lean`)
writes the artifacts of the Go ABI0 target on amd64 with
(`TCB/X86_64/Go/Target.lean`): its printer (`TCB/X86_64/Go/Print.lean`), and
its stubs.

Each verified function is a file-local `NOSPLIT` function. Its code
writes the stack pointer only in its frames' pushes and pops
(`Artifact.spSafe`), which the printer writes as `PUSHQ`/`POPQ` and `ADJSP`,
and in its calls (`CALL`, `RET`): the assembler records each of them in the
function's `pcsp` table, so that Go's tracebacks unwind through the
function.

Most are `NOFRAME` and declare no bytes (`$0`), for which Go's assembler
writes no frame (`cmd/internal/obj/x86/obj6.go`, `preprocess`, which saves
`BP` only in a function that is not `NOFRAME`, and declares bytes or makes a
call), so the function is the code.

The code of one whose caller a profiler should see is a frame as Go's own
functions have: `push [rbp]`, `mov rbp, rsp`, `subRsp n`, a body, `addRsp n`
and `pop rbp 1`. Those are the instructions Go's assembler writes for a
`NOSPLIT` `TEXT` that declares `n` bytes and is not `NOFRAME` (`preprocess`:
`PUSHQ BP`, `MOVQ SP, BP` and `ADJSP $n` on entry, `ADJSP $-n` and `POPQ BP`
before the `RET`; `ADJSP` as `SUBQ`/`ADDQ`, and `ADDQ $-128` and `SUBQ $-128`
for 128 bytes, as the model encodes `subRsp` and `addRsp`), so the function
is that `TEXT` with the
body under it (`frame`). The proofs are about the whole code, those
instructions included. `addRsp` sets the flags the function returns
(`addRspFlags`, `TCB/X86_64/Isa.lean`); the System V printer's probe after
`subRsp` ("Probes" in `TCB/X86_64/Print.lean`) is not written, as in every
frame of Go's code (`TCB/X86_64/Go/Print.lean`). `rbp` then points to the
record of `BP` and the return address, so the frame pointers a system-wide
profiler follows lead to the function's caller.

## Stack

The stub's prologue, which Go's assembler writes, checks that the stack has
room for its frame and `StackNosplit` (800) bytes below it ("The stack" in
`TCB/Go.lean`). The emitter checks each function's stack, with the 8 bytes a
retpoline thunk takes (`stubStack`), against 792 bytes: those 800 less the
return address of the stub's call, as Go's linker counts them
(`cmd/link/internal/ld/stackcheck.go`, `doStackCheck`).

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

/-- The 8 bytes `-spectre=ret`'s retpoline thunk pushes (`RETPOLINE`,
`runtime/asm_amd64.s`). The stub's frame and saved `BP` are above what its
prologue leaves (see "Stack"), and `nosplitLimit` is without the return
address of its call. -/
def stubStack (_ : Nat) : Nat := 8

/-- See "Stack". -/
def nosplitLimit : Nat := 792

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

/-- The frame a `TEXT` declares, and the code in it (see the module docs).
Its bytes are not 0: for a `TEXT` of `$0`, Go's assembler writes no `ADJSP`
(`preprocess`, `localoffset`), so no `add rsp` sets the flags. -/
def frame : Prog X86_64.isa → Option (Nat × Prog X86_64.isa)
  | .frame (.push [.rbp]) (.seq (.block [.mov .rbp (.reg .rsp)]) (.frame (.subRsp n) body (.addRsp m)))
      (.pop .rbp 1) => if n = m ∧ 0 < n then some (n, body) else none
  | _ => none

/-- Go's ABI0 on amd64, for the Go emitter. -/
def arch : Arch where
  target := .of X86_64Go.target X86_64Go.emitter
  goarch := "amd64"
  cpu := "X86"
  mode := .stub
  textFlags framed := if framed then "NOSPLIT" else "NOSPLIT|NOFRAME"
  frame := frame
  symLine reg sym := s!"LEAQ {sym}, {reg}"
  argRegs := argRegs.length
  stubFrame n := 8 * n + 8
  stub := stub
  modeDoc := "MXCSR's control bits are not the default"
  stubStack := stubStack
  nosplitLimit := nosplitLimit

end VG.X86_64Go
