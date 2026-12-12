module

public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.TCB.Artifact
public import VerifiedGarbage.TCB.X86_64.Residue
public import VerifiedGarbage.TCB.X86_64.Target

/-!
# The x86-64 Go ABI0 target

**Trusted.** Functions are emitted as Go (Plan 9) assembly for `GOARCH=amd64`
(`TCB/X86_64/Go/Print.lean`): each verified function is a file-local
`TEXT name<>(SB)`, and each exported one is reached from Go through a
generated ABI0 stub (`TEXT ·name(SB)`), which loads the arguments from the
Go argument frame (`FP`) into the System V argument registers, calls the
function, and stores its result. So the code is the same code, with the
same ISA model (`X86_64.isa`), argument registers and result register
(`X86_64.abi`), as the System V target (`TCB/X86_64/Target.lean`), and
returns without secret residue in the same sense (`X86_64.NoResidue`): only
what it must preserve differs (`abiPreserved`).

The rules come from Go's internal ABI specification,
`src/cmd/compile/abi-internal.md` of the Go tree the code is emitted for
(here, reaperhulk/go at 62657d68), section "amd64 architecture", and from
`src/cmd/internal/obj/x86/obj6.go` of the same tree:

* **Callee-saved general-purpose registers: `rsp` and `rbp` only.** "There
  are no callee-save registers, so a call may overwrite any register that
  doesn't have a fixed meaning" (§ "Function call argument and result
  passing"). The registers with a fixed meaning at a call and on return are
  `RSP` ("Stack pointer"), `RBP` ("Frame pointer"), `R14` ("Current
  goroutine") and `R15` ("GOT reference temporary if dynlink"), and `X15`
  ("Zero value"); `RDX`, `R12` and `R13` are scratch (the table under
  "Special-purpose registers").
* **`R14` and `X15` are not preserved.** The functions are ABI0 functions
  (assembly functions are ABI0 unless marked otherwise), and "In ABI0, these
  are undefined, so transitions from ABIInternal to ABI0 can ignore these
  registers"; the ABI wrapper the toolchain generates for an ABIInternal
  caller restores them on return ("will have to be restored on transitions
  from ABI0 code to ABIInternal code").
* **`R15` is not preserved.** It is "a scratch register except in
  dynamically linked binaries", where the assembler uses it as a temporary
  to load a global symbol's address from the GOT. The code names no global
  symbol: its calls are of its own file-local functions (`name<>`), and its
  tables of constants are file-local symbols (`name<>`), which `-dynlink`
  does not rewrite (the printer refuses any other symbol).
* **`rbp` may be written, if restored.** The ABI says only that `RBP` is the
  frame pointer at a call and on return ("Same"), and that "On entry, a
  function subtracts from RSP to open its stack frame and saves the value of
  RBP directly below the return PC". Assembly that uses `BP` as a scratch
  register in between is Go's own practice, which its assembler relies on:
  `obj6.go` (`preprocess`, at the return) says "We can't use LEAVE with ABI0
  assembly because the go asm promise it will insert save and restores for
  BP. Thus many pieces of code use BP as a scratch register.", and Go's own
  assembly in the same tree does so between a save and a restore
  (`crypto/internal/fips140/nistec/p256_asm_amd64.s`'s `p256MulInternal`,
  `sha3_amd64.s`'s `keccakF1600`, `sha512block_amd64.s`'s `blockAVX2`).
  `go vet`'s `framepointer` analyzer reports only a write of `BP` before
  any read of it in a frameless function ("frame pointer is clobbered
  before saving"). Go's own frame-pointer unwinding (the execution
  tracer's `fpTracebackPCs`, `runtime/tracestack.go`) starts only from
  `getfp()` in Go code or a goroutine's saved `sched.bp`/`syscallbp`, never
  from inside an assembly function: assembly functions are never
  asynchronously preempted (`isAsyncSafePoint`, `runtime/preempt.go`,
  rejects `abi.FuncFlagAsm`), and the CPU profiler's `SIGPROF` handler
  unwinds with the PC/SP tables. So `rbp` is callee-saved, as on System V:
  its value on return is its value on entry, whatever it holds in between.
  (An external profiler that follows frame pointers, such as Linux `perf`,
  may see a broken chain while the code runs, as it may in Go's own
  assembly above.)
* **The stack pointer and the return address.** As on System V: the stub
  `CALL`s the function, which returns with `ret`.
* **MXCSR.** "At calls, the MXCSR control bits are always set as follows:
  …" (`0x1F80`), and "The MXCSR status bits are callee-save". The model
  requires of the code that it keep the control bits (15:6), as on System
  V. The status bits are kept by the stub instead, which is generated
  trusted code (`TCB/X86_64/Go/Emit.lean`, "Stubs"), as the Rust dispatchers are on
  the System V target: it saves MXCSR with `stmxcsr` before it calls
  anything and, after the function returns, runs `lfence` and loads the
  saved value with `ldmxcsr` (`Rust.ModeOwner.stub`, `X86_64Go.arch`), so
  that `vg_mcdt_enter` (`Spec/Mcdt.lean`), which sets the status flags, and
  the code may change them.
* **Flags.** "The direction flag (D) is always cleared … at a call. The
  arithmetic status flags are treated like scratch registers and not
  preserved across calls." No modelled instruction changes the direction
  flag.
* **x87 and MMX.** "At function calls and returns, the CPU is in x87 mode
  (not MMX technology mode)"; the model has no MMX instruction.

The vector registers are all scratch (`X15` above; the others have no
fixed meaning), so `abiPreserved` says nothing about them, as on System V.

No red zone: as on System V, no contract grants a region below `rsp`. A Go
signal handler runs on the signal stack (`sigaltstack`), not below `rsp`.

How much stack the code may use below `rsp` is the emitter's business: the
stub and every function are `NOSPLIT`, and Go guarantees `StackNosplitBase`
(800 bytes), less a call's, below the stack pointer of any function it calls.
Go's linker checks the chains of direct calls it sees against that limit, but
not what an indirect call reaches, so the emitter checks that a function's
stack with its stub's fits (`checkStackBudget`, `TCB/X86_64/Go/Emit.lean`,
"Stack"). The contract's `stack` is what the code's calls and frames take
(`Rust.checkStack`).
-/

@[expose] public section

namespace VG.X86_64Go

open VG.X86_64

/-- The registers a Go ABI0 function must preserve (see the module docs). -/
def calleeSaved : List Reg := [.rbp, .rsp]

/-- Calling-convention obligations on return: `rbp` and `rsp`, the return
address, and MXCSR's control bits. -/
def abiPreserved (s s' : State) : Prop :=
  (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
  s'.mem.readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64 ∧
  s'.mxcsr.extractLsb' 6 10 = s.mxcsr.extractLsb' 6 10

/-- Reducible, as `X86_64.target` is, but not inlined (see there). The ISA
model, the calling convention of the code (`X86_64.abi`: the stub puts the
arguments where it says) and `noResidue` are the System V target's. -/
@[reducible] def target : Target where
  name := "x86_64_go"
  isa := X86_64.isa
  abiPreserved := abiPreserved
  abi := X86_64.abi
  noResidue := some X86_64.NoResidue

end VG.X86_64Go
