module

public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.TCB.Artifact
public import VerifiedGarbage.TCB.AArch64.Residue
public import VerifiedGarbage.TCB.AArch64.Target

/-!
# The AArch64 Go ABI0 target

**Trusted.** Functions are emitted as Go (Plan 9) assembly for
`GOARCH=arm64` (`TCB/AArch64/Go/Print.lean`): each verified function is a
file-local `TEXT name<>(SB)`, and each exported one is reached from Go
through a generated ABI0 stub (`TEXT ·name(SB)`), which loads the arguments
from the Go argument frame (`FP`) into the AAPCS64 argument registers, calls
the function with `BL`, and stores its result. So the code is the same code,
with the same ISA model (`AArch64.isa`), argument registers and result
register (`AArch64.abi`), as the AAPCS64 target (`TCB/AArch64/Target.lean`),
and returns without secret residue in the same sense (`AArch64.NoResidue`):
only what it must preserve differs (`abiPreserved`), and the code may not
name `x28` at all (below).

The rules come from Go's internal ABI specification,
`src/cmd/compile/abi-internal.md` of the Go tree the code is emitted for
(here, reaperhulk/go at 49becd3f), section "arm64 architecture", and from
`src/runtime/sys_linux_arm64.s` and `src/runtime/signal_unix.go` of the
same tree:

* **Callee-saved: `RSP`, `R28` and `R29` only.** "Registers R19 – R25 are
  permanent scratch registers. In addition, R27 is a permanent scratch
  register used by the assembler when expanding instructions", R16 and R17
  are "permanent scratch registers", and "Floating-point registers F16 –
  F31 are also permanent scratch registers"; F0–F15 carry arguments and
  results. The table of special-purpose registers gives `RSP` ("Stack
  pointer"), `R29` ("Frame pointer") and `R28` ("Current goroutine") the
  meaning "Same" on return, and `R26` (the closure context) and `R27`
  "Scratch". So, unlike AAPCS64, `x19`–`x27` and the low halves of
  `v8`–`v15` need not be preserved.
* **`R28` is never written, not even in between.** It holds the current
  goroutine `g` at every instruction, not only at calls: "R28 | Current
  goroutine | Same | Same", the last column being the body. On linux/arm64
  (and freebsd, netbsd) without cgo, the signal handler takes `g` from `R28`
  as it finds it: `runtime·sigtramp` calls `runtime·load_g` only if
  `runtime·iscgo` (`sys_linux_arm64.s`), and `sigtrampgo` reads `g` with
  `sigFetchG`, which returns `getg()`, `R28` itself (`signal_unix.go`).
  A signal taken while `R28` holds anything else (`SIGPROF` while
  profiling; `SIGURG`, which the garbage collector and the scheduler send
  to preempt a running goroutine) dereferences what it holds, a
  secret-dependent address, and crashes the process. `abiPreserved`
  constrains only the final state, so this rule is the printer's: it
  prints no instruction that names `x28` (`Instr.namesG`), and the emitter
  refuses code that has one. Go's assembler itself refuses the operand
  name `R28` (it is `g`).
* **`R29`** is unchanged on return, which every function proves separately
  (`FpSafe`), as on AAPCS64 (`TCB/AArch64/Target.lean`). Between entry and
  return it is the caller's too, since the printer refuses the push of a frame
  that saves it (`pushPair`).
* **The return address.** The stub calls the function with `BL`, which
  puts the return address in `R30`, and the function returns with `RET`
  to it, as on AAPCS64: so `x30` is unchanged on return, which
  `abiPreserved` requires.
* **PSTATE.DIT is the runtime's.** Go turns data independent timing on
  and off itself, for a goroutine that asks for it
  (`crypto/subtle.WithDataIndependentTiming`) or for every goroutine
  (`GODEBUG=dataindependenttiming=1`), and keeps what it set per goroutine
  and per thread (`runtime`'s `g.ditWanted` and `m.ditEnabled`), which a
  function that changed it would make wrong. So the function returns with
  the PSTATE.DIT it was called with, which `abiPreserved` requires, and no
  function that sets it (`vg_dit_enter`, `vg_dit_clear`: `Api.mode`) is
  emitted (`Rust.ModeOwner.runtime`, `TCB/AArch64/Go/Emit.lean`). The
  calling convention (`AArch64.abi`) makes it public, as on AAPCS64:
  whatever Go chooses depends on nothing secret. So the contracts' leakage
  model, whose timing Arm guarantees only while it is on
  (`TCB/AArch64/Isa.lean`), holds when Go turned it on.

The vector registers are all scratch, so `abiPreserved` says nothing about
them, and the flags are scratch ("NZCV" is not mentioned among the
registers with a fixed meaning).

No red zone: as on AAPCS64, no contract grants a region below `sp`. A Go
signal handler runs on the signal stack (`sigaltstack`), not below `sp`.
How much stack the code may use below `sp` is the stub's and the linker's
business (`TCB/AArch64/Go/Emit.lean`).
-/

@[expose] public section

namespace VG.AArch64Go

open VG.AArch64

/-- The general-purpose registers a Go ABI0 function must preserve (see the
module docs): `g`, and the link register the function returns to. The frame
pointer is `FpSafe`'s. -/
def preserved : List Reg := [.x28, .x30]

/-- Calling-convention obligations on return: `x28`, `x30`, `sp` and
PSTATE.DIT. -/
def abiPreserved (s s' : State) : Prop :=
  (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.sp = s.sp ∧ s'.dit = s.dit

/-- Reducible, as `AArch64.target` is, but not inlined (see there). The ISA
model, the calling convention of the code (`AArch64.abi`: the stub puts the
arguments where it says) and `noResidue` are the AAPCS64 target's. -/
@[reducible] def target : Target where
  name := "aarch64_go"
  isa := AArch64.isa
  abiPreserved := abiPreserved
  abi := AArch64.abi
  noResidue := some AArch64.NoResidue
  -- As `AArch64.target`'s: Go's profiler and tracer follow `x29` too.
  framesCalls := .exported

end VG.AArch64Go
