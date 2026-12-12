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
function, and the linker's `NOSPLIT` check (`StackNosplitBase`, 800 bytes)
adds up the stack of every chain of calls from a stub, every call being
direct.

## Stubs

A stub is the Go ABI0 function Go code calls. It declares a frame of 8
bytes, and:

1. saves MXCSR in its frame (`STMXCSR 0(SP)`): Go's ABI makes its status
   bits callee-save, and `vg_mcdt_enter` sets them;
2. if the function's code, or a function it calls, has an instruction
   MXCSR-configuration-dependent timing affects (`Rust.needsMcdtAll`, as the
   System V dispatchers decide), calls `vg_mcdt_enter`, and if it returns
   other than 1, restores MXCSR and returns `ok = false` without calling the
   function (the dispatcher panics, as `verified_garbage_cpu::mcdt_entered`
   asserts on System V);
3. loads the arguments from the argument frame (`name+off(FP)`) into the
   System V argument registers, in the order of the signature's words
   (`X86_64.argRegs`, `X86_64.abi`), a 32-bit one with `MOVL`;
4. calls the function;
5. runs `LFENCE`, restores MXCSR (`LDMXCSR 0(SP)`), and stores the result,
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

The frame is public memory: what the function leaves below its stack
pointer is what its caller left there and public data (`X86_64.NoResidue`),
and the frame is the caller's of it.
-/

@[expose] public section

namespace VG.X86_64Go

open VG.Go VG.X86_64

/-- The body of the stub of the file-local function `fn` (see "Stubs"). -/
def stub (fn : String) (frame : Frame) (enter : Option String) : String :=
  let loads := (frame.args.zip argRegs).map fun ((w, o), reg) =>
    if w.size == 4 then s!"\tMOVL {w.name}+{o}(FP), {Reg.go reg}\n"
    else s!"\tMOVQ {w.name}+{o}(FP), {Reg.go reg}\n"
  let call (n : String) := s!"\tCALL {local_ n}\n"
  -- The result `ret` is stored only if the function returns one; `ok` is
  -- always in the frame (`Frame.of`, with `Arch.hasOk`).
  let ret (v : String) := match frame.ret with
    | some r => s!"\tMOVL {v}, ret+{r}(FP)\n"
    | none => ""
  let ok := frame.ok.getD 0
  s!"\tSTMXCSR 0(SP)\n" ++
  (match enter with
    | some e => call e ++ "\tCMPL AX, $1\n\tJNE mode_failed\n"
    | none => "") ++
  String.join loads ++ call fn ++
  "\tLFENCE\n\tLDMXCSR 0(SP)\n" ++ ret "AX" ++ s!"\tMOVB $1, ok+{ok}(FP)\n\tRET\n" ++
  (if enter.isSome then
    "mode_failed:\n\tLDMXCSR 0(SP)\n" ++ ret "$0" ++ s!"\tMOVB $0, ok+{ok}(FP)\n\tRET\n"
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
  stubFrame := 8
  stub := stub
  modeDoc := "MXCSR's control bits are not the default"

end VG.X86_64Go
