# AArch64 frames for the Go target

Status: design investigation for pyca/verified-garbage#7218 (AArch64 pair
frames), written before it merges. Nothing here changes code.

## Summary

* **#7218's instructions are the right TCB addition. Merge it, but correct
  its description.** Go's arm64 assembler tracks `STP`/`LDP` with writeback
  on `RSP` only since upstream commit `b4a73154` (CL 865961, 2026-11-19,
  "runtime/cgo: fix arm64 and amd64 call trampoline unwinding"). That commit
  is in the development tree that becomes go1.28 and in the
  `reaperhulk/go` fork, but not in go1.27.x (checked on 1.27.5 and
  `release-branch.go1.27`). With go1.27, a pair frame is mistracked
  silently: a CPU profile truncates or misattributes every sample, and a
  panic through it is fatal ("unknown caller pc"). The Go target needs a
  go1.28 toolchain, and the PR should say so.
* **Replacing `push` with `pushPair` is a small part of the work.** Go
  needs every PC of VG code to satisfy a *return-address invariant*: with
  no frame open, `x30` holds the return address; with a frame open,
  `[sp]` holds it. Only 95 of the 950 AArch64 functions that call others
  satisfy it today. 609 make a call with no frame open, keeping LR in a
  vector lane, a GPR or caller-provided scratch. The others keep it at an
  offset other than 0.
* **x28 is the larger problem.** On linux/arm64 without cgo (Go's default
  for `crypto/internal/fips140`), the signal handler takes `g` straight
  from x28. A SIGPROF, or the SIGURG that the GC and sysmon send to
  preempt a running goroutine, while VG code holds anything else in x28
  crashes the process. This was reproduced with both Go 1.27.5 and the
  fork. 711 of the 1,319 AArch64 functions write x28 or call one that does,
  including every P-384/P-521 entry point that Go uses today. **The Go
  target must never write x28.** Today's code cannot run under Go on
  linux/arm64 at all, frames aside.
* Recommendation: the code stays shared, and Go gets its **own target
  definition**, `TCB/AArch64/Go/…`, as amd64's `x86_64_go` is. That target
  states the x28 rule, and the Go emitter enforces the frame discipline
  with checks the Rust target does not run. The code Go needs gets changed
  to pass those checks: 58 functions today, of which 19 write x28 and 27
  call others.

## 1. Go's arm64 unwinder

Citations are to two trees:

* **T**: the fork the Go target is built with, `reaperhulk/go@49becd3f`
  (branch `claude/festive-volta-wlot8x`, go1.28 development, upstream
  `master` as of December 2026).
* **R**: the go1.27.5 release.

Line numbers are T's unless marked R.

### Where the return address comes from

`resolveInternal` derives the frame's top from the PC-to-SP-delta table:
`frame.fp = frame.sp + funcspdelta(f, frame.pc)` (traceback.go:346; R:327).
arm64 has `usesLR` (traceback.go:27), so nothing is added for a pushed
return PC. The link register is then (traceback.go:388–399; R:369–380):

```go
if innermost && frame.sp < frame.fp || frame.lr == 0 {
    lrPtr = frame.sp
    frame.lr = *(*uintptr)(unsafe.Pointer(lrPtr))
}
```

* **Innermost frame, nonzero delta** (a signal landed in the function with
  a frame open): the return address is read from `*(SP)`, the bottom of
  the current frame. It is never read from the slot where the function
  actually saved LR.
* **Innermost frame, zero delta**: `frame.lr` keeps the value `initAt` was
  given, which for SIGPROF is the signal context's LR
  (`u.initAt(pc, sp, lr, gp, unwindSilentErrors|unwindTrap|unwindJumpStack)`,
  proc.go:5914; R:5870). So **x30 must hold the return address**.
* **Every frame above the innermost**: `next()` sets `frame.lr = 0`
  (traceback.go:531), so LR is always read from `*(SP)`, whatever the
  delta, and the caller's SP is `SP + delta`. In a VG function that has
  called another, LR must be at `[sp]` with the delta exact at the return
  address.

So **yes: at every PC with a nonzero tracked delta, LR must be at
`*(SP)`.** At every PC with a zero delta, x30 must be LR. The only frame
that matters within a function is the innermost one, so nested frames each
need their own copy. Go's ABI states the same layout: "R30 is saved at
0(RSP) and R29 is saved at -8(RSP), after RSP is updated"
(cmd/compile/abi-internal.md:590).

When the read value is not a PC, `next()` gives up quietly in a profile
(`unwindSilentErrors`). In a strict unwind, such as a panic or a GC scan,
it throws `unknown caller pc` (traceback.go:491; R:475). The GC never scans
a goroutine stopped inside VG code: assembly is never async-preempted
(preempt.go:502, `FuncFlagAsm`), and VG never calls Go. A fault in VG code
(`sigpanic`) does unwind strictly, and today's frames then crash with
`fatal error: unknown caller pc` (experiment below).

### How SP adjustments are recorded; SPWRITE

The `pcsp` table is the running sum of each `Prog.Spadj`
(cmd/internal/obj/pcln.go `pctospadj`). In hand-written arm64 assembly,
`preprocess` sets `Spadj` for exactly these instructions:

* `ADD`/`SUB $c, RSP` (obj7.go:903–909; R:855–861);
* `STP` with `C_XPRE`/`C_XPOST` on `RSP` and `LDP` likewise (obj7.go:912–920,
  added by b4a73154; **absent in R**).

Every other instruction whose destination operand is the register `RSP`
(`MOVD R20, RSP`, `ADD R1, RSP, RSP`) gets the `SPWRITE` flag
(obj7.go:941–946; R:877–889). The unwinder stops at an SPWRITE frame in a
profile. If the frame is not innermost in a strict unwind, it throws
`unexpected SPWRITE` (traceback.go:366–386).

Writeback forms whose destination is a *memory* operand on RSP,
`MOVD.W R30, -16(RSP)` / `MOVD.P 16(RSP), R30` (the model's `push`/`pop`),
are **neither tracked nor flagged**, in R and in T. The table is then
silently wrong. In R, the same holds for `STP.W`/`LDP.P`.

`SUB $n, RSP` with `n ≥ 4096` is expanded through REGTMP (R27):
`MOVD $n, R27; SUB R27, RSP, RSP`, observed in `go tool objdump`. VG's
`alloc` is limited to `n < 4096` (`push`, `TCB/AArch64/Isa.lean`), and the
Go printer compares encodings, as `ci/check_go_asm.py` does for amd64, so
this cannot arise silently.

### The window between moving SP and storing LR

If the move comes first (`sub sp, sp, #n`, then `str x30, [sp]`), a signal
in between sees delta `n` and reads stale `*(SP)`. In a profile, the sample
is truncated, or attributed to whatever return address the stale word
holds. In a panic it would throw, but `sub` and `str` cannot fault: NOSPLIT
accounting guarantees the stack. In R, a corrupt chain can also reach the
unconditional `throw("traceback stuck")` (R:482–486). In T, since aae041fcf
(2026-08-06), that throw happens only in strict unwinds (traceback.go:498–518).

Go avoids the window in its own prologues:

* **Small frames** (≤ 0xf0 bytes, obj7.go:631–636, 701–720): one
  `MOVD.W R30, -aoffset(RSP)`, with `Spadj` set by `obj7.go` itself
  (obj7.go:719), so a hand-written `MOVD.W` is not tracked the same way.
* **Large frames** (obj7.go:640–697): `SUB $autosize, RSP, R20`, then
  `STP (R29, R30), -8(R20)`, which stores **below** SP before SP moves,
  then `MOVD R20, RSP` with `q1.Spadj = c.autosize` set by the compiler
  (obj7.go:681), bracketed as an unsafe point (obj7.go:671). This is atomic
  for the unwinder because SP moves in one instruction, after the store.
  It is sound because Go's signal handlers run on the signal stack
  (sigaltstack) and nothing writes below SP. On iOS, which has no
  `SA_ONSTACK`, Go re-stores after the move (obj7.go:685) and accepts the
  window.
* **Epilogues** load LR first and move SP last. A large epilogue moves SP
  in one instruction through REGTMP so that it is never half-done
  (obj7.go:795–831, issue 73259).

The same three instructions written by hand are SPWRITE, because
`MOVD R20, RSP` carries no `Spadj` (shape F below). A window-free sequence
that hand-written assembly *can* express is "store below SP, then `SUB`":
`stur x30, [sp, #-n]` for `n ≤ 256`, or `str x30, [sp, xT]` with `xT = -n`
(DDI 0487 C6.2 "STR (register)", base SP), then `sub sp, sp, #n`. It is
sound only where nothing asynchronous writes below SP, so for Go on every
OS but iOS. It is not sound for AAPCS64 in general, where a signal handler
installed without `SA_ONSTACK` runs below SP.

### Leaf functions

A frameless leaf needs nothing if it **never writes x30**: the unwinder
uses the signal context's LR (shapes H and I below). Go's own leaves are
`NOFRAME` and never touch R30. A leaf that opens a frame must still put LR
at its bottom. `obj7.go` does this for Go code: "Frame is non-empty. Make
sure to save link register, even if it is a leaf function, so that
traceback works" (obj7.go:637). A leaf that uses x30 as scratch with no
frame open loses the rest of the stack (shape I). 33 VG leaves do.

### R29 and frame-pointer unwinding

`fpTracebackPCs` (tracestack.go:267) walks `[fp+8]`/`[fp]`. It starts only
from `getfp()` in Go code: the execution tracer (tracestack.go:87) and the
block and mutex profiles (mprof.go:655). VG code calls no Go, signal
handlers do not walk frame pointers (SIGPROF uses the `pcsp` unwinder), and
asynchronous preemption never stops inside assembly (preempt.go:502). So
the frame-pointer walk never starts inside a VG frame. It only needs x29
unchanged, and the model has no x29 (`TCB/AArch64/Target.lean`), so it is
never written. Go's ABI requires the same ("R29 | Frame pointer | Same |
Same", abi-internal.md:548). The traceback's `varp` adjustment for the
frame pointer (traceback.go:426) concerns stack maps, which assembly frames
do not have.

External frame-pointer profilers (`perf --call-graph=fp`) see a VG leaf's
PC and then the Go stub's frame record. They miss the VG frames in between
but do not lose the Go stack. Nothing needs to change for that.

### The linker's NOSPLIT check

The linker adds up the `pcsp` heights of NOSPLIT functions along every call
chain. Each NOSPLIT function is also a root, and must fit
`StackNosplit − callSize − 8` = **792 bytes** on arm64 without `-race`
(cmd/link/internal/ld/stackcheck.go:64–67, 231–252;
internal/abi/stack.go:14). A splittable function contributes only
`morestack`'s edge.

Today the amd64 Go target's VG functions move SP with untracked `LEAQ`, so
the stub's `ADJSP $A` around its `CALL` stands in for their stack.
**Tracked frames make the linker check the real heights**, and it refuses
any chain over 792 bytes. This was reproduced: `main.big: nosplit stack
over 792 byte limit … grows 4400 bytes` for a 4400-byte frame, while a
784-byte one links. When #7217 (`subRsp`/`addRsp`) is adopted on amd64, the
stub's `ADJSP` would count those bytes twice, and should go.

The P-384/P-521 entry points need at most 640 bytes, below. Functions over
the limit have an escape hatch: a function that is `NOFRAME` but not
`NOSPLIT` gets no inserted prologue (obj7.go:604–609: a non-leaf with
autosize 0 is marked `LEAF`, and a `NOFRAME` leaf gets no prologue or split check). The linker then treats it as
splittable and does not walk it. The stub would then have to guarantee the
stack itself, as amd64's does. This was confirmed with Go 1.27.5: it links,
`objdump` shows no prologue, and it runs. It hides the real usage from the
linker, so use it only when needed.

## 2. Go's arm64 register ABI

The rules are in abi-internal.md, "arm64 architecture" (lines 514–635):

| Register | Go | VG's AArch64 model today | Go target needs |
| --- | --- | --- | --- |
| R16, R17 | scratch; linker trampolines (`adrp x16; …; br x16`, cmd/link/internal/arm64/asm.go:1422–1445) | IP0/IP1; a `bl` may clobber them (Isa.lean:98) | nothing new |
| R18 | reserved, never used | absent from the model | nothing |
| R19–R25 | scratch | callee-saved | nothing (saving is harmless) |
| R26 | closure context at entry, scratch otherwise | callee-saved | nothing for ABI0 assembly |
| R27 | REGTMP, scratch, used by the assembler when expanding | callee-saved | each printed instruction must encode to exactly the model's word (the Go printer's encoding check) |
| **R28** | **`g`: Same / Same / Same** | **callee-saved, freely used** | **never written** |
| R29 | frame pointer, Same | absent from the model | nothing |
| R30 | LR; scratch in a non-leaf body | callee-saved, often used as scratch | the return-address invariant (§1) |

### x28 and signals

The signal path on linux/arm64 runs as follows:

1. `runtime·sigtramp` (sys_linux_arm64.s:458) saves R19–R28. It calls
   `runtime·load_g` **only if `runtime·iscgo`** (sys_linux_arm64.s:468–470).
   `load_g` itself also returns early unless `iscgo`, except on darwin,
   openbsd and windows (tls_arm64.s:11–36).
2. `sigtrampgo` (signal_unix.go:441) calls `sigFetchG`, which on arm64
   returns `getg()`, R28 itself, unless the PC is in the VDSO
   (signal_unix.go:408–427).
3. It then calls `setg(gp)` and reads `gp.m`.

So, on linux, freebsd and netbsd **without cgo**, a signal taken while x28
is not `g` dereferences whatever x28 holds. With cgo, and always on
darwin, openbsd and windows, `g` comes from TLS and x28 is harmless.

The signals that arrive while VG code runs include:

* SIGPROF, while profiling;
* SIGURG, which `preemptM` sends when the GC suspends a running goroutine
  (`suspendG`, preempt.go:106) or sysmon finds one running for over 10 ms
  (`forcePreemptNS`, proc.go:6737). The check that refuses to preempt
  assembly (`isAsyncSafePoint`) runs *after* `g` has been read.

Experiment (GOOS=linux GOARCH=arm64 CGO_ENABLED=0, qemu-aarch64 8.2): an
assembly function that keeps `0x5ec4e75ec4e7` in R28 while it spins
segfaults the process in all three modes (no profiler, CPU profiling, a
goroutine looping on `runtime.GC()`), with both Go 1.27.5 and T. It
survives with a 100-iteration spin, or with `GODEBUG=asyncpreemptoff=1`
and no profiler. Two further consequences:

* the handler dereferences an attacker-irrelevant but **secret-dependent
  pointer**, a side channel;
* a fatal signal's crash report prints the registers, so a **secret in
  x28 ends up in the crash log**.

Go's assembler also refuses the operand name `R28` (`illegal or missing
addressing mode for symbol R28`). It must be written `g`.

The fixes considered:

* **The Go target never writes x28.** This is the only one that works in
  stock Go without cgo. It costs one allocatable register in the code Go
  uses (27 GPRs instead of 28).
* Rejected: requiring cgo. `crypto/internal/fips140` must build with
  `CGO_ENABLED=0`.
* Rejected: patching the runtime to keep `g` in TLS on linux/arm64. That
  costs every goroutine switch, and upstream would not take it.
* Rejected: blocking signals with `rt_sigprocmask` in the stub. That is two
  syscalls per call, it moves every sample to the stub, a synchronous
  fault would kill the process with no Go traceback, and the runtime does
  not expect assembly to change the thread's mask.

This rule belongs in the trusted Go target, not in a check, because it is
about safety. `abiPreserved` constrains only the final state, so the rule
must instead be per instruction: no instruction of the code writes x28.
That is decidable and cheap, a `Code.all` over the instructions'
destinations, evaluated like the other per-instruction checks
(`NoSp`-style). It is stated in the Go target's `TCB/AArch64/Go/Target.lean`
with its own destination function, since TCB cannot import `Impl/Scrub`.

## 3. Survey of VG's AArch64 frames

The source is `crates/verified-garbage-asm-aarch64/assembly/**/*.s` at
`1ce7dd23`, with every function counted once. The scripts are throwaway,
and their method is described under each number.

| | count |
| --- | --- |
| distinct functions | 1,319 |
| leaves (no `bl`) | 369: 332 frameless, 36 with `alloc` frames only (24 with one, 12 with two), 1 with a `push` |
| leaves that use x30 as scratch with no frame open | 33 |
| non-leaf functions | 950 |
| `alloc` / `free` instructions | 1,123 each; 539 over 496 bytes; largest 4,080; none ≥ 4,096 |
| `push` / `pop` (`str x, [sp, #-16]!`) | 216 each: x30 156, x21/x22 19 each, x25/x26/x28 6 each, x19/x20/x23/x24 1 each |
| frames opened per function | 0: 673; 1: 121; 2: 408; 3: 92; 4: 15; 5: 7; 9: 1; 11: 2 |
| most frames open at a call | 0: 719 functions; 1: 478; 2: 113; 3: 2; 4: 6; 8: 1 |
| largest stack of one function | 4,400 (`vg_rsa_pkcs1_sign_precomputed`); 4,080 (`vg_sm4_gcm_seal`, `…_open`, and their `_ghash_aes`); 4,064 (the SM4-GCM stream functions) |
| stack with callees over 496 / 792 / 1,592 bytes | 315 / 229 / 149 functions |
| write x28 directly / transitively | 358 / 711 |
| use x18 or x29 | 0 |

The shapes found:

* **`push x30` then `alloc` on top** (the shape #7218's plan describes):
  156 functions `push x30`. In 35 of them, a call is made with an `alloc`
  frame above the `push`, so LR is not at the bottom.
* **Nested frames**: 122 functions have two or more frames open at some
  call, up to 8.
* **Frames over 496 bytes**: 539 of 1,123 `alloc`s.
* **Leaves with `alloc` only**: 36. Their bottom slot holds data
  (for example `str x16, [sp, #0]` in `withStackScratch` buffers, which
  start at `sp`).
* **Calls inside `alloc` frames with LR elsewhere**: common.

Where LR lives at each call of the 950 non-leaf functions (an abstract
interpretation of SP offsets, `add xR, sp, #k` aliases and stores of x30):

| LR at each call | functions |
| --- | --- |
| always at the bottom of the innermost frame (Go-compatible) | 95 |
| some call with **no frame open** (LR in a vector lane, `mov v29.d[0], x30`; in a GPR, `add x9, x30, #0` around `bl vg_clear_regs`; or in caller-provided scratch, `stp x25, x30, [x4, #48]`) | 609 (350 only such calls) |
| some call with LR in the frame but not at offset 0 (`str x30, [sp, #48]`), or under a nested frame | 246 + 2 mixed |

The P-384/P-521 closure is everything reachable from `vg_ecdsa_p{384,521}_{sign,sign_k,verify}`,
`vg_ecdh_p{384,521}`, `vg_ec_p{384,521}_public_key` and
`vg_ec_p{384,521}_decompress_public_key`. It has 58 functions:

* 31 leaves: 24 clean, 7 that use x30 with no frame open;
* 27 non-leaf: 23 with calls only at delta 0, 2 with calls at delta 0 and
  LR off the bottom, 2 with LR off the bottom; none compliant today;
* 19 that write x28;
* the largest stack with callees is 640 bytes (`vg_ecdsa_p{384,521}_sign`),
  so it fits the linker's 792-byte NOSPLIT budget with a stub frame of up
  to about 150 bytes.

## 4. Experiments

The setup is a throwaway module under the scratch directory:
GOOS=linux GOARCH=arm64 CGO_ENABLED=0, run under `qemu-aarch64-static`
8.2.2. Each shape is a `NOSPLIT|NOFRAME` assembly function, called from a
`//go:noinline` Go function, that calls a frameless leaf.

* *Panic*: the leaf loads from address 0, and a deferred `recover` calls
  `runtime.Callers`.
* *Profile*: the leaf, or the shape itself, spins under `runtime/pprof` at
  500 Hz. A sample is complete if its stack reaches `main.outerMarker` and
  `runtime.main`.

| shape | Go 1.27.5 panic | Go 1.27.5 profile | T panic | T profile |
| --- | --- | --- | --- | --- |
| A: `str x30, [sp, #-16]!` + `sub sp, #48` (today's `push`+`alloc`) | fatal: unknown caller pc | 0/70 | fatal | 0/30 (misattributed) |
| B: `stp x30, x19, [sp, #-64]!` (#7218, LR at bottom) | fatal: unknown caller pc | 0/35 | **complete** | **32/32** |
| C: `sub sp, #64` + `str x30, [sp]` | complete | 60/60 | complete | 39/39 |
| D: `stp x30, x19, [sp, #-16]!` + `sub sp, #48` (LR under an alloc) | fatal | 0/73 | fatal | 0/23 (misattributed) |
| E: `sub sp, #64` + `str x30, [sp, #48]` (today's LR-at-offset) | fatal | 0/31 | — | 0/41 (misattributed) |
| F: Go's large-frame sequence by hand (`MOVD R20, RSP`) | fatal: unexpected SPWRITE | 0/34 | — | 0/32 |
| G: `bl` at delta 0, LR in x9, spinning at the return address | — | **process crashed: traceback stuck** | — | 0/34, no crash (aae041fcf) |
| H: `sub sp, #64` + `str x30, [sp]`, spinning in the function | — | 42/42 | — | 34/34 |
| I: frameless leaf with x30 as scratch | — | 0/31 | — | 0/33 |
| J: `stp x30, x19, [sp, #-64]!`, spinning in the function | — | 0/49 | — | **31/31** |
| L: `stp x30, x19, [sp, #-16]!` + `sub sp, #512` + `str x30, [sp]` | — | — | complete | **32/32** |
| N: leaf: `stp x30, x19, [sp, #-16]!`, then x30 as scratch | — | — | — | 30/30 |

"Misattributed" means the stack is wrong rather than cut short, for example
`leaf < shapeD < main.main < main.outerMarker`. A dash means the case was
not run.

The results confirm §1: pair frames work only with T; LR must be at the
bottom of the innermost frame; a nested frame needs its own copy (L
against D); and calls at delta 0 or x30 as scratch at delta 0 break the
stack, or the process on go1.27.

## 5. Options and recommendation

### The discipline Go needs (target "AArch64 Go")

1. **x28 is never written.** This is a safety rule (§2), in the trusted
   target definition.
2. **SP moves only by `alloc`/`free` and `pushPair`/`popPair`.** The
   emitter refuses `push`/`pop`, which Go never tracks.
3. **The return-address invariant.** At every instruction, either no frame
   is open and x30 is the return address, or a frame is open and `[sp]` is
   the return address. One exception is allowed: the instruction right
   after an `alloc`, which must be the store of the return address to
   `[sp]` (or an `stp` of it with another register). In particular:
   * no `bl` with no frame open;
   * no write to x30 with no frame open;
   * the slot `[sp, #0]` of the innermost frame is never overwritten while
     that frame is innermost;
   * an inner frame opened while x30 no longer holds the return address
     loads it first from the outer slot (`ldr xT, [sp]`), then opens the
     frame with `pushPair xT, …` or with `alloc` + `str xT, [sp]`.
4. **Stack within the linker's NOSPLIT budget**, 792 bytes including the
   stub. Otherwise, the stub reserves the stack and the VG functions are
   `NOFRAME` without `NOSPLIT` (§1). The emitter knows each function's
   stack (`Rust.checkStack`) and can refuse with a clear message rather
   than leave it to the linker.

### The options asked about

* **(a) One `pushPair x30, xN, #total` frame per function (≤ 496 bytes).**
  This is the best shape where it fits. It is atomic, the instruction Go
  uses for itself, saves an instruction where a second register is saved,
  and leaves no window. Forbidding nesting is stronger than needed: rule 3
  allows nesting if each inner frame gets its own copy (shape L). For
  P-384/P-521 every frame fits, at 640 bytes in total. Over the whole crate,
  539 `alloc`s exceed 496 bytes, so (a) alone cannot be the rule.
* **(b) Go's three-instruction large-frame sequence.** In hand-written
  assembly `MOVD R20, RSP` is SPWRITE (shape F), so it cannot be used as
  Go writes it. The window-free sequence that assembly *can* express is
  "store LR below SP, then `sub`" (§1). As one modelled instruction emitting
  two or three machine words, it would be atomic for the unwinder. But its
  semantics write below SP before SP moves, which is sound only under
  sigaltstack (Go, not iOS, not AAPCS64 in general). It would be a Go-only
  TCB instruction with a 1:n printer, which is not worth it.
  * Alternative without a window: a chain of `pushPair xRA, xRA, ≤496`
    frames, each storing the return address at its own bottom. It is zero
    window for any size and costs one store per 496 bytes (9 for the
    4,400-byte frame). STP with `t1 = t2` is allowed; only LDP's is
    CONSTRAINED UNPREDICTABLE.
* **(c) Keep `alloc` and store LR at `[sp]` of the innermost frame.** This
  works (shapes C, H, L). It loses one instruction's worth of samples (the
  store after the `sub`), which are truncated or misattributed. Go accepts
  the same window for large frames on iOS. This is the rule for frames over
  496 bytes. The epilogue has no window if it loads LR before `free`.
* **(d) Better options.**
  * A frame opened with `pushPair xRA, …` whose first register holds the
    return address makes nested frames window-free too.
  * `bl vg_clear_regs` with no frame open, the scrub tail of 609 functions,
    moves inside the last frame or gets a 16-byte `pushPair` frame. This
    is the largest mechanical change.
  * Some ideas don't work:
    * Letting Go's prologue build the frame (`TEXT …, $n`) writes R29 and
      puts the frame outside the verified code.
    * Running VG on its own stack truncates exactly as SPWRITE does.
    * Making VG look frameless (all frames untracked) fails as soon as x30
      is scratch.

### Where the discipline belongs

* **TCB, Go target only:**
  * the x28 rule;
  * the definition of `x86_64_go`'s counterpart, `TCB/AArch64/Go/Target.lean`:
    the same ISA model, `abiPreserved` without x19–x27 (scratch in Go),
    x28 unchanged at every step;
  * the Go printer (`g` for x28, encoding comparison) and the stub.
* **Emitter checks for the Go target, not theorems:**
  * rules 2–4;
  * an abstract interpretation over the structured code (SP offset,
    which slot holds the return address, whether x30 still does).

  A violation costs profile quality, not memory safety or secrecy: GC
  never unwinds through VG, and panics need a fault the contracts exclude.
  An unproven, trusted checker is proportionate, as `Rust.checkStack` is.
  `ci/check_go_asm.py` can re-check rule 3 on the generated `.s`, as it
  re-checks the encodings.
* **Not in the ISA model.** #7218's `pushPair`/`popPair` and the existing
  `alloc`/`free` are all the TCB needs. No combined "frame with LR"
  instruction is required.

### Shared code or a separate Go target

The amd64 precedent is the right model: **same code, separate target
definition.** The Go target's emitter runs extra checks, and the
implementations Go registers must pass them. Writing separate Go
implementations would double the proofs of everything Go uses for no
benefit.

The changes this implies for shared code, cheapest first:

1. **Frame helpers** (`.frame` around calls, `withStackScratch`, the scrub
   tail): reserve `[sp, #0]` for the return address and store it on
   opening. Buffers move to `sp + 16`. The cost to Rust code is one store
   and 16 bytes of stack per frame. Proofs: the helpers' lemmas once, then
   each user whose offsets shift.
2. **Calls with no frame open** (LR in `v29`/`v30`/`v31` lanes, a GPR or
   caller scratch): wrap them in `pushPair x30, xK, 16` … `popPair x30, xK, 16`.
   The cost is a store and a load instead of two `fmov`s, which is roughly
   neutral on current cores. It must be measured on the hot field-arithmetic
   paths (`bl vg_p384_plain_mul` appears 238 times) with the `benchmarking`
   skill before it lands.
3. **x28**: re-allocate registers in the 19 functions of the P-384/P-521
   closure, and later in whatever else Go needs. Rust loses x28 in those
   functions too, unless they get Go-only variants. Prefer the shared
   change unless a benchmark shows a regression.

Convert only what Go registers, function by function. The Go emitter's
checks say exactly which functions are still missing. The Rust target needs
none of this, so there is no reason to convert the other ~1,200 functions,
or to remove `push`/`pop` from the model, until something else wants it.
Step 3 of #7218's plan (delete `push`/`pop`) is optional, not a
prerequisite.

## 6. Verdict on #7218

**Merge as is (the TCB change is right), with its description corrected.**

* **Correct "Go's arm64 assembler records … STP/LDP with writeback on
  RSP".** It is true only since b4a73154 (CL 865961, go1.28 development,
  2026-11-19), which the fork has. With go1.27.x, pair frames are silently
  mistracked (shapes B and J: 0% complete, a fatal panic unwind). The Go
  target must require go1.28, and its TCB docs should cite that commit, as
  `x86_64_go` cites its tree.
* The semantics fit the discipline:
  * LR is at the bottom, written atomically with the SP move;
  * the 496-byte limit follows from LDP's `imm7` range;
  * `t1 ≠ t2` is required only for `popPair`;
  * mixing with `alloc`/`free` is allowed, which rule 3 needs.

  No change is needed.
* **Replace the "Plan" section.** "Every frame that uses push/pop uses
  pushPair/popPair instead" does not make profiles work: 855 of 950
  non-leaf functions keep LR somewhere Go cannot find it. The conversion
  is "the return-address invariant of §5, checked by the Go emitter", and
  it **must be preceded by the x28 rule**, without which the code crashes
  under Go on linux/arm64.

## Main risks

1. **x28 = `g`.** All of today's P-384/P-521 AArch64 code writes x28. Under
   Go on linux/arm64 without cgo, any SIGPROF, or the SIGURG the GC and
   sysmon send, crashes the process, dereferencing a secret-dependent value
   and printing it in the crash report. darwin/arm64 hides the problem
   because `load_g` uses TLS there, so testing on Apple hardware will not
   catch it. Test on linux/arm64 with `CGO_ENABLED=0`, profiling, and a
   concurrent `runtime.GC()` loop.
2. **Toolchain dependence.** Pair frames need go1.28. On go1.27 they are
   worse than SPWRITE: wrong stacks instead of truncated ones, and fatal
   panics. Calls at delta 0 can crash a go1.27 process while profiling.
3. **NOSPLIT budget.** With tracked frames, the linker refuses any VG chain
   over 792 bytes (229 functions today). P-384/P-521 fit at 640 bytes.
   Larger primitives need the stub-reserves path.
4. **Proof churn.** Rules 3 and 1 touch every function Go uses: 58 now,
   27 of them non-leaf, 19 using x28. Rule 3 also changes shared helpers
   that most AArch64 proofs depend on.
