module

public import VerifiedGarbage.TCB.Code
public import VerifiedGarbage.TCB.AArch64.Simd

/-!
# AArch64 machine model

**Trusted.** A model of the subset of AArch64 (A64) used by our
implementations. Each instruction's semantics here must agree with the Arm
Architecture Reference Manual for A-profile (DDI 0487), chapter C6 ("A64
Base Instruction Descriptions") and, for the AdvSIMD and cryptographic
instructions, chapter C7 ("A64 Advanced SIMD and Floating-point Instruction
Descriptions"); when adding an instruction, cite the section whose
pseudocode it transcribes.

Modelling choices:
* Registers are `x0`–`x17` and `x19`–`x30`. `x18` is not modelled, so no
  code can use it: it is the platform register (AAPCS64 §6.1.1, "r18 …
  The Platform Register, if needed; otherwise a temporary register", and
  "software developers creating platform-independent code are advised to
  avoid using r18 if at all possible"). Apple's platforms reserve it ("The
  platform reserves register x18. Don't use this register.", *Writing ARM64
  code for Apple platforms*) and Windows points it at the thread's TEB
  (*Overview of ARM64 ABI conventions*), so it may change under a function
  that writes it, and restoring it before returning is not enough.
* `x29`, the frame pointer, is a register like the others to the model, and
  what code may do with it is a property that each function's proof states
  (`FpSafe`, `isa.fp`): only a frame that saved it and `x30`
  as a frame record (`pushPair .x29 .x30`) sets it, to that record, with its
  first instruction (`addSp .x29 0`, `mov x29, sp`), and the frame's pop
  loads it back; or, in Go's code, the frame Go's assembler writes ("Go's
  frames" at `push`). The push gives the code no access to the record it stored
  (`pairRegion`). AAPCS64 section 6.4.6 delegates
  frame-chain requirements to the platform; Apple requires `x29` to always
  address a valid frame record, even when a leaf function omits its own
  record (*Writing ARM64 code for Apple platforms*, "Respect the purpose of
  specific CPU registers"). Saving and restoring an arbitrary temporary in
  `x29` would not satisfy that requirement.
  https://developer.apple.com/documentation/xcode/writing-arm64-code-for-apple-platforms
* The stack pointer is separate. Only frame delimiters (`push`/`pop`,
  `pushPair`/`popPair`, `alloc`/`free` and `allocDyn`/`freeDyn`) write it. `addSp` computes a stack-relative pointer, and
  `ldrSp` loads a 64-bit word from `[sp, #off]` (including arguments passed
  on the stack), and `strSp` stores one there (into a frame); `ldrSp32` and
  `strSp32` are their 32-bit forms. Register number 31, SP or the zero register, is otherwise
  never an operand.
  Each operand is a 32-bit (`w`) or a 64-bit (`x`) register; a 32-bit
  result is zero-extended into the 64-bit register (DDI 0487, the pseudocode
  accessor `X[n, width] = value` sets `_R[n] = ZeroExtend(value, 64)`).
* The condition flags PSTATE.N, Z, C and V: ADDS/ADCS/SUBS/SBCS, ANDS, CMP, TST and
  CCMP write them; ADCS/SBCS/ADC/SBC and CSEL with the condition HS read C,
  and CCMP, CSEL, CSINC, CSINV, CSNEG and CSET with a condition code (`CondCode`) read all four.
  Control flow uses `cbz`/`cbnz`, `tbz`/`tbnz`, and `b.cond` with the conditions of
  `Cond`, which read all four. A call makes NZCV
  unknown, since it is undefined at a public interface (AAPCS64 §6.1.1).
* Immediates that the instruction cannot encode make the instruction fault,
  so verified code only ever contains encodable instructions.
* Memory accesses (of 1, 2, 4 and 8 bytes, and of 8 and 16 by vector registers) must
  lie within the state's permitted regions: loads within `rd ++ wr`, stores
  within `wr`; otherwise the instruction faults. Memory is little-endian.
* Instructions whose timing depends on their operands (e.g. `udiv`) must never
  be added: the constant-time leakage model assumes they do not exist. The
  multiplies (`madd`, `mul`, `umaddl`, `umull`) and the shifts (`lsl`, `lsr`: UBFM) are among the
  data-processing instructions that Arm specifies to take a time independent
  of their data when PSTATE.DIT is 1 (DDI 0487, "About PSTATE.DIT", FEAT_DIT,
  which lists MADD and UBFM, as it does the other modelled data-processing
  instructions that read a register: ADD, SUB, AND, BIC, EOR, ORR, EXTR, REV and
  MOVK, ADDS, ADCS, SUBS, SBCS, ADC, SBC, CSEL, CSNEG, CCMP, TST, UMULH, CLZ and
  RBIT; the
  description of UMADDL, of which UMULL is an alias, says "This instruction is a
  data-independent-time instruction as described in About PSTATE.DIT": DDI
  0602, A64 ISA XML 2025-12, `umaddl.xml`), and so does that of SMULH (A64 ISA XML
  2026-03, `smulh.xml`). The A64 ISA XML 2026-09 says the same
  of SUBS (immediate) and SUBS (shifted register) (`subsImm`, `cmp`, `cmpImm`),
  ANDS (immediate) (`tstImm`), ORR (shifted register) and ORR (immediate)
  (`mov`, `movZr`, `movBitmask`), LDRH (immediate), STRH (immediate), LDURH and LDUR
  (SIMD&FP) (`ldurq`), and of ADD, ADDS, SUB and SUBS (immediate) and (shifted
  register), AND, ANDS and ORR (immediate), AND, ORR, EOR and BIC (shifted
  register), CCMP (register), SBFM, UBFM and BFM (`asr`, `ubfx`, `bfxil`), LSLV
  and LSRV (`shiftv`, whose time does not depend on the count either), LDRB,
  LDRH, LDR, STRB, STRH and STR (register), LDURB, LDUR, STURB, STURH and STUR,
  LDRB, LDRH and LDR (immediate), STUR, LDR, LDP and STP (SIMD&FP), and TBL.
  It says the same of CSINC (`csinc`), and, for their other forms, of CSEL, ADD, SUB
  and SUBS (shifted register), LDRB, STRB, STRH and STR (immediate), and LDR
  (immediate) and LDR and STR (register), SIMD&FP.
  So does that of CSINV (`csinv`; A64 ISA XML 2026-03).
  FMOV (general) has no such note, so `fmovDX`, `fmovXD`, `fmovSW` and `fmovWS` may only take
  public data: the model's leakage of them is their operand, not only
  addresses (`addrs`), and code that gives them secret data is not
  `ConstantTime`, which every function proves. Arm guarantees the others' timing only
  while PSTATE.DIT is 1, which verified code does not ensure itself (see
  PSTATE.DIT below), for these as for the others.
* PSTATE.DIT, `State.dit`: `mrsDit` (`mrs xt, DIT`) reads it and `msrDitImm`
  (`msr DIT, #imm`) writes it, both requiring FEAT_DIT; no other instruction
  reads or writes it, and the semantics and the leakage (the addresses
  accessed and the branch conditions) of every other instruction are the same
  whatever its value. When it is 0, "The architecture makes no statement about
  the timing properties of any instructions"; when it is 1, "The architecture
  requires that the execution time of a data-independent-time sequence of
  code must be independent of all data-independent-time values" (DDI 0601
  2026-03, "DIT, Data Independent Timing", which lists the
  data-independent-time instructions). So the leakage model's assumption that
  the other instructions' timing depends on nothing but what they leak is what
  Arm specifies for code run with PSTATE.DIT 1, and the model does not check
  that it is. `Target.abiPreserved` says nothing about it. The calling
  convention makes it public (`TCB/AArch64/Target.lean`).
* Barriers, `barrier` (DSB SY, ISB and SB): the model has no memory ordering,
  pipeline or speculation, which is all they act on, so each leaves the state
  as it is and leaks nothing (DDI 0602 2026-03: "DSB", whose operation for
  `CRm = '1111'` is `DataSynchronizationBarrier(scope, types, nXS)`; "ISB",
  `InstructionSynchronizationBarrier()`; "SB", `SpeculationBarrier()`). They
  have no operands: their time depends only on the instructions before them,
  whose leakage the model already accounts for. Code uses
  them after setting PSTATE.DIT, as Apple's documentation asks ("To ensure
  that subsequent instruction timing reflects the updated DIT processor
  state, add a speculation barrier after turning on DIT", Writing ARM64 code
  for Apple platforms, "Enable DIT for constant-time cryptographic
  operations"), with DSB SY and ISB in place of SB where FEAT_SB is missing,
  as Apple's corecrypto does (`cc/src/cc_timing_safe.c`).
* Calls are `bl`, or indirect through a register, `blr` (`icall`, the
  instruction of an indirect call, `Code.icall`), and returns `ret` (DDI
  0487, C6.2 "BL", "BLR", "RET"). The return addresses are the next of the
  state's `unknowns`, which nothing constrains (see `TCB/Code.lean`). A
  linker veneer between a `bl` and its target may change `x16` and `x17`
  (IP0, IP1: AAPCS64 §6.1.1, "Use of IP0 and IP1 by the linker"), so a call
  leaves unknown values in them too (and the model's indirect call, which
  takes no veneer, does as well: a superset of what it changes). The
  function of each name is at the address of its symbol, `State.syms name`,
  as a static is (`ISA.fnAddr`). No function the emitter writes begins with
  a `bti c` landing pad, so code calling them indirectly must not run with
  branch target enforcement (FEAT_BTI, guarded pages): the emitted objects
  carry no `GNU_PROPERTY_AARCH64_FEATURE_1_BTI` note, without which the
  linker and loader leave it off.
* A `static` the code reads (`Artifact.consts`) is at the address
  `State.syms name`, where `name` is its name, which `adrSym` (`adrp` and
  `add`, resolved by the linker) puts in a register. No instruction changes
  `syms`: a static's address is fixed for the run of the program.
* A table of constants an instruction carries (`ldrqTbl` and `ldrTbl`, its
  name and its words) is the `static` of that name the emitter writes from it
  (`TCB/Rust.lean`), as x86-64's `aluTbl` and `vmovdquTbl` are
  (`TCB/X86_64/Isa.lean`): for the whole run of the program it is mapped
  readable at `State.syms name` and holds exactly those words, 8 bytes each,
  little-endian, and does not wrap around the address space; and no memory
  any code writes overlaps it: no region a contract lets a function write,
  nor the stack. This is what a Rust `static` without interior mutability
  is: an immutable object, which the linker places in read-only memory,
  apart from every other object and from the stack, and which no `&mut`
  (safe Rust cannot make one to it) nor any other pointer the program may
  write through can reach. So the model reads the words from the
  instruction rather than from `State.mem`, whose writes never reach it,
  and no contract states any of this. Unlike x86-64's forms, whose operand
  the printer writes with the symbol, the printed `ldr` reads wherever its
  base register points, so the model faults unless that register holds
  `State.syms name`: an instruction that executes reads the static.
* The stack pointer is always 16-byte aligned (AAPCS64 §6.4.5.1, "SP mod 16
  = 0"), and a frame moves it by a multiple of 16 bytes, so the model does not check the
  stack alignment that the push and pop of a frame require.
* The SIMD and floating-point registers are `v0`–`v31`, 128 bits each
  (DDI 0487 B1.2.1). The low 64 bits of `v8`–`v15` are callee-saved
  (AAPCS64 §6.1.2); `Target.abiPreserved` requires their preservation.
  Their upper 64 bits, like all bits of the other vectors, are caller-saved. A write of a
  scalar (`S`) register sets the other bits of its vector register to zero
  (the pseudocode accessor `V[n, width] = value` sets `_Z[n] =
  ZeroExtend(value, MAX_VL)`), and the modelled vector forms all write 128
  bits, so no upper bits beyond 128 (SVE's `Z` registers) are observable to
  the model; with SVE, those are also zeroed.
* The one SVE instruction, SVE2's XAR (`xarS`), is unpredicated and acts on
  each 32-bit element of the `CurrentVL()` bits of `Z[dn]` and `Z[m]`
  independently, whatever the vector length (DDI 0602, "SVE Instructions",
  "XAR"; the A64 ISA XML, `xar_z_zzi`):
  https://developer.arm.com/documentation/ddi0602/2025-09/SVE-Instructions/XAR--Bitwise-exclusive-OR-and-rotate-right-by-immediate-
  So the low 128 bits of its result, `V[dn]`, depend only on the low 128
  bits of its sources, `V[dn]` and `V[m]`. The model computes those 128
  bits and does not model the rest of `Z[dn]`. That is exact for everything
  the model observes: no modelled instruction reads a `Z` register beyond
  its low 128 bits, and those upper bits are caller-saved (AAPCS64 §6.1.3,
  "Scalable vector registers": unless a subroutine takes or returns
  scalable vectors or predicates, "only the low 64 bits of z8-z15 are
  Callee-saved"). The generated functions have AAPCS64's non-streaming
  PSTATE.SM interface (PSTATE.SM is 0 on entry and on return), so the
  instruction runs in non-streaming mode. The model has no SVE predicate
  registers, first fault register, loads or stores.
* No modelled AdvSIMD instruction is a floating-point one, and the one
  saturating instruction, SQDMULH, faults in the model where it would
  saturate (and set FPSR.QC), so verified code never saturates: no modelled
  instruction reads FPCR or writes FPSR, and neither is modelled. The loads and
  stores need no
  alignment: they access Normal memory, and alignment is checked only if
  `SCTLR_ELx.A` is 1 (DDI 0487 B2.5.2, "Alignment of data accesses"), which
  Linux, macOS and Windows leave 0 for user code.
* The AdvSIMD data-processing instructions modelled here (MOV = ORR, MOVI,
  DUP, INS, UMOV, AND, ORR, EOR, BIC, ORN, NOT, BSL, BIT, BIF, CMEQ, CMHI,
  CMHS, CMTST, ADD, ADDP, SUB, ADDV, UADDLV, CNT, USHL, SHL, USHR, SSHR, SRI, SLI, EXT, REV32, REV64,
  ZIP1, ZIP2, TRN1, TRN2, UZP1, UZP2, TBL, TBX, UMULL, UMLAL, PMULL, MUL, MLA, MLS, SQDMULH, UMIN), and the cryptographic ones
  (AESE, AESD, AESMC, AESIMC, SHA1C, SHA1P, SHA1M, SHA1H, SHA1SU0, SHA1SU1,
  SHA256H, SHA256H2, SHA256SU0, SHA256SU1, SHA512H, SHA512H2, SHA512SU0,
  SHA512SU1, EOR3, BCAX, RAX1, XAR, SM4E, SM4EKEY, SM3SS1, SM3TT1A, SM3TT1B,
  SM3TT2A, SM3TT2B, SM3PARTW1, SM3PARTW2), and SVE2's XAR, are all among those whose
  timing Arm specifies to be independent of their data when PSTATE.DIT is 1
  (DDI 0487, "About PSTATE.DIT"; the description of SVE2's XAR says "This
  instruction is a data-independent-time instruction as described in About
  PSTATE.DIT", and so do those of SM4E, SM4EKEY and the seven SM3
  instructions in the A64 ISA XML 2025-12, and that of PMULL and PMULL2, for
  every element size, in the A64 ISA XML 2026-03). CMHI, CMHS, ADDV and UADDLV are in the list of
  data-independent-time instructions of DDI 0487 M.b C5.2.4, "DIT, Data
  Independent Timing" (also DDI 0601 2026-09): "Advanced SIMD three same: ADD,
  ADDP, AND, …, CMEQ, CMGE, CMGT, CMHI, CMHS, …" and "Advanced SIMD across
  lanes: ADDV, SADDLV, SMAXV, SMINV, UADDLV, UMAXV, and UMINV.", and their
  descriptions in the A64 ISA XML 2026-09 say "This instruction is a
  data-independent-time instruction as described in About PSTATE.DIT". As
  above, Arm guarantees this while PSTATE.DIT is 1. The descriptions of SMULL,
  SMULL2 (vector) and SMLAL, SMLAL2 (vector) say the same (A64 ISA XML 2026-03,
  `smull_advsimd_vec.xml`, `smlal_advsimd_vec.xml`), and so do those of CNT, ADDP
  (vector), USHL (whose time does not depend on the shifts either), CMTST, LD1 and ST1
  (multiple structures) and LD1R (A64 ISA XML 2026-09), and those of SMULL,
  SMULL2 (by element), SMLAL, SMLAL2 (by element) and SSRA (A64 ISA XML 2026-03,
  `smull_advsimd_elt.xml`, `smlal_advsimd_elt.xml`, `ssra_advsimd.xml`).
-/

@[expose] public section

namespace VG.AArch64

inductive Reg
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15
  | x16 | x17 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 | x28 | x29 | x30
  deriving DecidableEq, Repr, Inhabited

/-- The 32 SIMD and floating-point registers (DDI 0487 B1.2.1). -/
inductive VReg
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7
  | v8 | v9 | v10 | v11 | v12 | v13 | v14 | v15
  | v16 | v17 | v18 | v19 | v20 | v21 | v22 | v23 | v24 | v25 | v26 | v27 | v28 | v29 | v30 | v31
  deriving DecidableEq, Repr, Inhabited

/-- The next register, `(n + 1) MOD 32`: the table registers of a TBL or
TBX of more than one register follow `n` in this order (DDI 0487 C7.2,
"TBL": `n = (n + 1) MOD 32`). -/
def VReg.succ : VReg → VReg
  | .v0 => .v1 | .v1 => .v2 | .v2 => .v3 | .v3 => .v4 | .v4 => .v5 | .v5 => .v6
  | .v6 => .v7 | .v7 => .v8 | .v8 => .v9 | .v9 => .v10 | .v10 => .v11 | .v11 => .v12
  | .v12 => .v13 | .v13 => .v14 | .v14 => .v15 | .v15 => .v16 | .v16 => .v17
  | .v17 => .v18 | .v18 => .v19 | .v19 => .v20 | .v20 => .v21 | .v21 => .v22
  | .v22 => .v23 | .v23 => .v24 | .v24 => .v25 | .v25 => .v26 | .v26 => .v27
  | .v27 => .v28 | .v28 => .v29 | .v29 => .v30 | .v30 => .v31 | .v31 => .v0

/-- The number `n` of `v<n>`. -/
def VReg.index : VReg → Nat
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4 | .v5 => 5 | .v6 => 6 | .v7 => 7
  | .v8 => 8 | .v9 => 9 | .v10 => 10 | .v11 => 11 | .v12 => 12 | .v13 => 13 | .v14 => 14
  | .v15 => 15
  | .v16 => 16 | .v17 => 17 | .v18 => 18 | .v19 => 19 | .v20 => 20 | .v21 => 21 | .v22 => 22
  | .v23 => 23 | .v24 => 24 | .v25 => 25 | .v26 => 26 | .v27 => 27 | .v28 => 28 | .v29 => 29
  | .v30 => 30 | .v31 => 31

/-- Operand size: 32-bit (`w` registers) or 64-bit (`x` registers). -/
inductive Size | w | x
  deriving DecidableEq, Repr

abbrev Size.bits : Size → Nat
  | .w => 32
  | .x => 64

structure State where
  gpr : Reg → BitVec 64
  sp : BitVec 64
  /-- PSTATE.C: unsigned carry, or no borrow after subtraction. -/
  c : Bool := false
  /-- PSTATE.N: the result's top bit. -/
  nf : Bool := false
  /-- PSTATE.Z: the result is zero. -/
  zf : Bool := false
  /-- PSTATE.V: signed overflow. -/
  vf : Bool := false
  /-- PSTATE.DIT, data independent timing (FEAT_DIT): only `mrsDit` reads it
  and only `msrDitImm` writes it. -/
  dit : Bool := false
  /-- The SIMD and floating-point registers (`V[n]`, 128 bits). -/
  v : VReg → BitVec 128 := fun _ => 0
  mem : Mem
  /-- Regions the code may read (in addition to `wr`). -/
  rd : List Region
  /-- Regions the code may read and write. -/
  wr : List Region
  /-- Values the model does not know, used in order: the return address each
  call stores, on the ARM targets what a linker veneer may leave in the
  intra-procedure-call scratch registers (see `TCB/Code.lean`), and what a
  released frame's bytes hold (`lose`). -/
  unknowns : Nat → BitVec 64 := fun _ => 0
  /-- The address of each `static` the code can name (`adrSym`), by name. -/
  syms : String → BitVec 64 := fun _ => 0

inductive LogicOp | and | orr | eor
  deriving DecidableEq, Repr

/-- The shifts LSL and LSR: of the second operand of a data-processing
instruction (shifted register), by an immediate, and of LSLV and LSRV, by a
register. (`logicRor` and `bicRor` have ROR.) -/
inductive RegShift | lsl | lsr
  deriving DecidableEq, Repr

/-- The size of the access of a load or store of a general-purpose register:
a byte, a halfword, a word or a doubleword. -/
inductive MemSize | b | h | w | x
  deriving DecidableEq, Repr

/-- `log2` of the bytes accessed, the field `size` of these instructions. -/
def MemSize.log : MemSize → Nat
  | .b => 0 | .h => 1 | .w => 2 | .x => 3

abbrev MemSize.bytes : MemSize → Nat
  | .b => 1 | .h => 2 | .w => 4 | .x => 8

/-- The arrangement of a vector of 32-bit (`.4s`), 64-bit (`.2d`), 8-bit
(`.16b`) or 16-bit (`.8h`) lanes. -/
inductive VArr | s4 | d2 | b16 | h8
  deriving DecidableEq, Repr

/-- The size of a lane of an arrangement. -/
abbrev VArr.esize : VArr → Nat
  | .s4 => 32
  | .d2 => 64
  | .b16 => 8
  | .h8 => 16

/-- Bitwise operations on whole vectors (`.16b`). -/
inductive VLogicOp | and | orr | eor | bic | orn
  deriving DecidableEq, Repr

/-- Shifts of each lane by an immediate. -/
inductive VShiftOp | shl | ushr | sri | sli | sshr | usra | ssra
  deriving DecidableEq, Repr

/-- Permutations of the lanes of two vectors. -/
inductive VPermOp | zip1 | zip2 | trn1 | trn2 | uzp1 | uzp2
  deriving DecidableEq, Repr

/-- Reversals of the elements within each container: `rev32 .16b` (bytes in
each word), `rev32 .8h` (halfwords in each word), `rev64 .16b` (bytes in each
doubleword), `rev64 .4s` (words in each doubleword). -/
inductive VRevOp | rev32b | rev32h | rev64b | rev64s
  deriving DecidableEq, Repr

/-- The products of 16-bit lanes (`.8h`): MUL, MLA, MLS, SQDMULH and SQRDMULH. -/
inductive VMulHOp | mul | mla | mls | sqdmulh | sqrdmulh
  deriving DecidableEq, Repr

/-- The unsigned comparisons of lanes CMHI (higher) and CMHS (higher or
same). -/
inductive VCmpOp | hi | hs
  deriving DecidableEq, Repr

/-- The bitwise selects BSL, BIT and BIF. -/
inductive VSelOp | bsl | bit | bif
  deriving DecidableEq, Repr

/-- The functions of SHA1C (`SHAchoose`), SHA1P (`SHAparity`) and SHA1M
(`SHAmajority`). -/
inductive Sha1Op | c | p | m
  deriving DecidableEq, Repr

/-- SM3TT1A, SM3TT1B, SM3TT2A and SM3TT2B. -/
inductive Sm3TtOp | tt1a | tt1b | tt2a | tt2b
  deriving DecidableEq, Repr

/-- AdvSIMD and cryptographic instructions that write only a vector
register (and access no memory). -/
inductive VOp
  /-- `mov vd.16b, vn.16b` (alias of ORR (vector, register) with both sources `n`) -/
  | mov (d n : VReg)
  /-- `movi vd.2d, #0` -/
  | movi0 (d : VReg)
  /-- `movi vd.16b, #imm` (MOVI, 8-bit), `imm < 256`: every byte is `imm` -/
  | moviB (d : VReg) (imm : Nat)
  /-- `dup vd.4s, wn` / `dup vd.2d, xn` / `dup vd.16b, wn` / `dup vd.8h, wn` (DUP (general)) -/
  | dup (a : VArr) (d : VReg) (n : Reg)
  /-- `mov vd.s[i], wn` / `mov vd.d[i], xn` / `mov vd.b[i], wn` / `mov vd.h[i], wn` (alias of
  INS (general)) -/
  | ins (a : VArr) (d : VReg) (i : Nat) (n : Reg)
  /-- `dup sd, vn.s[i]` (DUP (element), scalar) -/
  | dupS (d n : VReg) (i : Nat)
  /-- `dup vd.<a>, vn.<t>[i]` (DUP (element), vector) -/
  | dupE (a : VArr) (d n : VReg) (i : Nat)
  /-- `mov vd.<t>[i], vn.<t>[j]` (alias of INS (element)) -/
  | insE (a : VArr) (d : VReg) (i : Nat) (n : VReg) (j : Nat)
  /-- `cmeq vd.<a>, vn.<a>, vm.<a>` (CMEQ (register)) -/
  | cmeq (a : VArr) (d n m : VReg)
  /-- `cmhi`/`cmhs vd.<a>, vn.<a>, vm.<a>` (CMHI (register), CMHS (register), DDI 0487
  C7.2.34, C7.2.35) -/
  | cmp (op : VCmpOp) (a : VArr) (d n m : VReg)
  /-- `bsl`/`bit`/`bif vd.16b, vn.16b, vm.16b` -/
  | bsel (op : VSelOp) (d n m : VReg)
  /-- `and`/`orr`/`eor`/`bic`/`orn vd.16b, vn.16b, vm.16b` -/
  | logic (op : VLogicOp) (d n m : VReg)
  /-- `not vd.16b, vn.16b` -/
  | not (d n : VReg)
  /-- `add vd.<a>, vn.<a>, vm.<a>` (ADD (vector)) -/
  | add (a : VArr) (d n m : VReg)
  /-- `sub vd.<a>, vn.<a>, vm.<a>` (SUB (vector)) -/
  | sub (a : VArr) (d n m : VReg)
  /-- `addv bd, vn.16b` / `addv hd, vn.8h` / `addv sd, vn.4s` (ADDV): the sum of
  the lanes, a scalar of the lane size (`.2d` faults: no such form) -/
  | addv (a : VArr) (d n : VReg)
  /-- `uaddlv hd, vn.16b` / `uaddlv sd, vn.8h` / `uaddlv dd, vn.4s` (UADDLV): the
  unsigned sum of the lanes, a scalar of twice the lane size (`.2d` faults: no
  such form) -/
  | uaddlv (a : VArr) (d n : VReg)
  /-- `addv bd, vn.8b` (ADDV, 64-bit): the sum of the low 8 bytes, a byte -/
  | addv8 (d n : VReg)
  /-- `uaddlv hd, vn.8b` (UADDLV, 64-bit): the unsigned sum of the low 8 bytes, a
  halfword -/
  | uaddlv8 (d n : VReg)
  /-- `cnt vd.8b, vn.8b` (CNT, 64-bit): the number of one bits of each of the low 8
  bytes; the upper half of `vd` is zeroed -/
  | cnt8 (d n : VReg)
  /-- `addp vd.16b, vn.16b, vm.16b` (ADDP (vector)): the sums of the pairs of adjacent
  bytes, those of `vn` in the lower half -/
  | addpB (d n m : VReg)
  /-- `cmtst vd.16b, vn.16b, vm.16b` (CMTST): all ones in the bytes where `vn` AND `vm`
  is not zero -/
  | cmtstB (d n m : VReg)
  /-- `ushl vd.<a>, vn.<a>, vm.<a>` (USHL): each lane of `vn` shifted by the signed low
  byte of the lane of `vm`, to the left if it is not negative, else to the right -/
  | ushl (a : VArr) (d n m : VReg)
  /-- `shl`/`ushr`/`sri`/`sli`/`sshr`/`usra`/`ssra vd.<a>, vn.<a>, #sh` -/
  | shift (op : VShiftOp) (a : VArr) (d n : VReg) (sh : Nat)
  /-- `ext vd.16b, vn.16b, vm.16b, #imm` -/
  | ext (d n m : VReg) (imm : Nat)
  /-- `rev32`/`rev64 vd.<T>, vn.<T>` -/
  | rev (op : VRevOp) (d n : VReg)
  /-- `zip1`/`zip2`/`trn1`/`trn2`/`uzp1`/`uzp2 vd.<a>, vn.<a>, vm.<a>` -/
  | perm (op : VPermOp) (a : VArr) (d n m : VReg)
  /-- `tbl vd.16b, {vn.16b}, vm.16b` (a table of one register) -/
  | tbl (d n m : VReg)
  /-- `tbl vd.8b, {vn.16b}, vm.8b` (a table of one register, 64-bit): the
  upper half of `vd` is zeroed -/
  | tbl8 (d n m : VReg)
  /-- `tbl vd.16b, {vn.16b, …}, vm.16b` (`tbx` if `x`), a table of `len`
  registers: `vn` and the `len - 1` that follow it (`VReg.succ`) -/
  | tblN (x : Bool) (len : Nat) (d n m : VReg)
  /-- `umull vd.2d, vn.2s, vm.2s`, or `umull2 vd.2d, vn.4s, vm.4s` if `hi` -/
  | umull (hi : Bool) (d n m : VReg)
  /-- `umlal vd.2d, vn.2s, vm.2s`, or `umlal2 vd.2d, vn.4s, vm.4s` if `hi` -/
  | umlal (hi : Bool) (d n m : VReg)
  /-- `umull vd.4s, vn.4h, vm.4h`, or `umull2 vd.4s, vn.8h, vm.8h` if `hi` (UMULL (vector),
  `size = 01`) -/
  | umullH (hi : Bool) (d n m : VReg)
  /-- `umlal vd.4s, vn.4h, vm.4h`, or `umlal2 vd.4s, vn.8h, vm.8h` if `hi` (UMLAL (vector),
  `size = 01`) -/
  | umlalH (hi : Bool) (d n m : VReg)
  /-- `smull vd.2d, vn.2s, vm.2s`, or `smull2 vd.2d, vn.4s, vm.4s` if `hi` -/
  | smull (hi : Bool) (d n m : VReg)
  /-- `smlal vd.2d, vn.2s, vm.2s`, or `smlal2 vd.2d, vn.4s, vm.4s` if `hi` -/
  | smlal (hi : Bool) (d n m : VReg)
  /-- `smlal vd.4s, vn.4h, vm.4h`, or `smlal2 vd.4s, vn.8h, vm.8h` if `hi` (SMLAL (vector),
  `size = 01`) -/
  | smlalH (hi : Bool) (d n m : VReg)
  /-- `smull vd.2d, vn.2s, vm.s[i]` (SMULL (by element), 32-bit lanes): the second operand
  of both lanes is lane `i` of `vm` -/
  | smullE (d n m : VReg) (i : Nat)
  /-- `smlal vd.2d, vn.2s, vm.s[i]` (SMLAL (by element), 32-bit lanes), as for `smullE` -/
  | smlalE (d n m : VReg) (i : Nat)
  /-- `uaddw vd.8h, vn.8h, vm.8b`, or `uaddw2 vd.8h, vn.8h, vm.16b` if `hi` (UADDW, `size = 00`) -/
  | uaddw (hi : Bool) (d n m : VReg)
  /-- `mul vd.4s, vn.4s, vm.4s` (MUL (vector)) -/
  | mul (d n m : VReg)
  /-- `mla vd.4s, vn.4s, vm.4s` (MLA (vector)) -/
  | mla (d n m : VReg)
  /-- `mls vd.4s, vn.4s, vm.4s` (MLS (vector)) -/
  | mls (d n m : VReg)
  /-- `sqdmulh vd.4s, vn.4s, vm.4s` (SQDMULH (vector)) -/
  | sqdmulh (d n m : VReg)
  /-- `umin vd.4s, vn.4s, vm.4s` -/
  | umin (d n m : VReg)
  /-- `umin vd.16b, vn.16b, vm.16b` -/
  | uminB (d n m : VReg)
  /-- `umax vd.16b, vn.16b, vm.16b` -/
  | umaxB (d n m : VReg)
  /-- `mul`/`mla`/`mls`/`sqdmulh`/`sqrdmulh vd.8h, vn.8h, vm.8h` (MUL, MLA, MLS,
  SQDMULH and SQRDMULH (vector), 16-bit lanes) -/
  | mulH (op : VMulHOp) (d n m : VReg)
  /-- `mul`/`mla`/`mls`/`sqdmulh`/`sqrdmulh vd.8h, vn.8h, vm.h[i]` (MUL, MLA, MLS,
  SQDMULH and SQRDMULH (by element), 16-bit lanes): the second operand of every
  lane is lane `i` of `vm`, which must be one of `v0`–`v15` -/
  | mulHE (op : VMulHOp) (d n m : VReg) (i : Nat)
  /-- `pmull vd.1q, vn.1d, vm.1d`, or `pmull2 vd.1q, vn.2d, vm.2d` if `hi` -/
  | pmull (hi : Bool) (d n m : VReg)
  /-- `pmull vd.8h, vn.8b, vm.8b`, or `pmull2 vd.8h, vn.16b, vm.16b` if `hi`
  (PMULL, PMULL2 with 8-bit source elements, `size = 00`) -/
  | pmull8 (hi : Bool) (d n m : VReg)
  /-- `aese vd.16b, vn.16b` -/
  | aese (d n : VReg)
  /-- `aesd vd.16b, vn.16b` -/
  | aesd (d n : VReg)
  /-- `aesmc vd.16b, vn.16b` -/
  | aesmc (d n : VReg)
  /-- `aesimc vd.16b, vn.16b` -/
  | aesimc (d n : VReg)
  /-- `sha1c`/`sha1p`/`sha1m qd, sn, vm.4s` -/
  | sha1 (op : Sha1Op) (d n m : VReg)
  /-- `sha1h sd, sn` -/
  | sha1h (d n : VReg)
  /-- `sha1su0 vd.4s, vn.4s, vm.4s` -/
  | sha1su0 (d n m : VReg)
  /-- `sha1su1 vd.4s, vn.4s` -/
  | sha1su1 (d n : VReg)
  /-- `sha256h qd, qn, vm.4s` -/
  | sha256h (d n m : VReg)
  /-- `sha256h2 qd, qn, vm.4s` -/
  | sha256h2 (d n m : VReg)
  /-- `sha256su0 vd.4s, vn.4s` -/
  | sha256su0 (d n : VReg)
  /-- `sha256su1 vd.4s, vn.4s, vm.4s` -/
  | sha256su1 (d n m : VReg)
  /-- `sha512h qd, qn, vm.2d` -/
  | sha512h (d n m : VReg)
  /-- `sha512h2 qd, qn, vm.2d` -/
  | sha512h2 (d n m : VReg)
  /-- `sha512su0 vd.2d, vn.2d` -/
  | sha512su0 (d n : VReg)
  /-- `sha512su1 vd.2d, vn.2d, vm.2d` -/
  | sha512su1 (d n m : VReg)
  /-- `sm4e vd.4s, vn.4s` -/
  | sm4e (d n : VReg)
  /-- `sm4ekey vd.4s, vn.4s, vm.4s` -/
  | sm4ekey (d n m : VReg)
  /-- `sm3ss1 vd.4s, vn.4s, vm.4s, va.4s` -/
  | sm3ss1 (d n m a : VReg)
  /-- `sm3tt1a`/`sm3tt1b`/`sm3tt2a`/`sm3tt2b vd.4s, vn.4s, vm.s[i]` -/
  | sm3tt (op : Sm3TtOp) (d n m : VReg) (i : Nat)
  /-- `sm3partw1 vd.4s, vn.4s, vm.4s` -/
  | sm3partw1 (d n m : VReg)
  /-- `sm3partw2 vd.4s, vn.4s, vm.4s` -/
  | sm3partw2 (d n m : VReg)
  /-- `eor3 vd.16b, vn.16b, vm.16b, va.16b` -/
  | eor3 (d n m a : VReg)
  /-- `bcax vd.16b, vn.16b, vm.16b, va.16b` -/
  | bcax (d n m a : VReg)
  /-- `rax1 vd.2d, vn.2d, vm.2d` -/
  | rax1 (d n m : VReg)
  /-- `xar vd.2d, vn.2d, vm.2d, #imm` -/
  | xar (d n m : VReg) (imm : Nat)
  /-- `xar zd.s, zd.s, zm.s, #rot` (SVE2 XAR, 32-bit elements; the low 128
  bits of `Z[d]`, see the modelling choices above) -/
  | xarS (d m : VReg) (rot : Nat)
  deriving DecidableEq, Repr

/-- The condition codes of conditional instructions (DDI 0487 C1.2.4, Table
C1-1; `al` and `nv` are not modelled). -/
inductive CondCode | eq | ne | hs | lo | mi | pl | vs | vc | hi | ls | ge | lt | gt | le
  deriving DecidableEq, Repr

/-- DDI 0487 J1.3 shared pseudocode `ConditionHolds(cond)`: `cond<3:1>`
selects the test (EQ: Z; HS: C; MI: N; VS: V; HI: C and not Z; GE: N = V; GT:
N = V and not Z), and `cond<0>` (and not `'1111'`) inverts it. -/
def CondCode.holds (s : State) : CondCode → Bool
  | .eq => s.zf
  | .ne => !s.zf
  | .hs => s.c
  | .lo => !s.c
  | .mi => s.nf
  | .pl => !s.nf
  | .vs => s.vf
  | .vc => !s.vf
  | .hi => s.c && !s.zf
  | .ls => !(s.c && !s.zf)
  | .ge => s.nf == s.vf
  | .lt => s.nf != s.vf
  | .gt => s.nf == s.vf && !s.zf
  | .le => !(s.nf == s.vf && !s.zf)

/-- The barriers (DDI 0602, "DSB", "ISB", "SB"). -/
inductive Barrier
  /-- `dsb sy`: DSB with `CRm = '1111'`, the full system, all accesses. -/
  | dsbSy
  /-- `isb` (ISB SY, `CRm = '1111'`). -/
  | isb
  /-- `sb`, FEAT_SB. -/
  | sb
  deriving DecidableEq, Repr

inductive Instr
  /-- `add d, n, m` (ADD (shifted register), no shift) -/
  | add (sz : Size) (d n m : Reg)
  /-- `sub d, n, m` (SUB (shifted register), no shift) -/
  | sub (sz : Size) (d n m : Reg)
  /-- ADDS (shifted register), no shift; writes the carry flag. -/
  | adds (sz : Size) (d n m : Reg)
  /-- ADCS: add both operands and PSTATE.C, writing the carry flag. -/
  | adcs (sz : Size) (d n m : Reg)
  /-- SUBS (shifted register), no shift; C is the no-borrow flag. -/
  | subs (sz : Size) (d n m : Reg)
  /-- SBCS: subtract the second operand and NOT(PSTATE.C). -/
  | sbcs (sz : Size) (d n m : Reg)
  /-- ADC: add both operands and PSTATE.C; the flags are not set. -/
  | adc (sz : Size) (d n m : Reg)
  /-- SBC: subtract the second operand and NOT(PSTATE.C); the flags are not
  set. -/
  | sbc (sz : Size) (d n m : Reg)
  /-- `csel d, n, m, hs` (CSEL with the condition HS, "carry set"): `n` if
  PSTATE.C is set, else `m`; the flags are not set. (`lo` is `hs` with the
  sources swapped.) -/
  | csel (sz : Size) (d n m : Reg)
  /-- `tst n, m` (TST (shifted register), no shift: ANDS with the zero
  register as destination): N and Z of `n AND m`, C and V cleared. -/
  | tst (sz : Size) (n m : Reg)
  /-- `tst xn, #imm` (TST (immediate), 64-bit: ANDS (immediate) with the zero
  register as destination): N and Z of `n` AND the bitmask immediate that the
  fields encode (as for `andImm`), C and V cleared. -/
  | tstImm (n : Reg) (bitN immr imms : Nat)
  /-- `cmp xn, xm` (CMP (shifted register), 64-bit, no shift: SUBS with the
  zero register as destination): the flags of `n - m`. -/
  | cmp (n m : Reg)
  /-- `cmp xn, #imm` (CMP (immediate), 64-bit, `imm < 4096`, no shift: SUBS
  (immediate) with the zero register as destination): the flags of `n - imm`. -/
  | cmpImm (n : Reg) (imm : Nat)
  /-- `cmn xn, #imm` (CMN (immediate), 64-bit, `imm < 4096`, no shift: ADDS
  (immediate) with the zero register as destination): the flags of `n + imm`. -/
  | cmnImm (n : Reg) (imm : Nat)
  /-- `subs xd, xn, #imm` (SUBS (immediate), 64-bit, `imm < 4096`, no shift);
  C is the no-borrow flag. -/
  | subsImm (d n : Reg) (imm : Nat)
  /-- `ccmp n, #imm, #nzcv, cond` (CCMP (immediate), `imm < 32`, `nzcv < 16`):
  the flags of `n - imm` if `cond` holds, else `nzcv`. -/
  | ccmp (sz : Size) (n : Reg) (imm nzcv : Nat) (cond : CondCode)
  /-- `ccmp n, m, #nzcv, cond` (CCMP (register), `nzcv < 16`): the flags of
  `n - m` if `cond` holds, else `nzcv`. -/
  | ccmpR (sz : Size) (n m : Reg) (nzcv : Nat) (cond : CondCode)
  /-- `cmp wn, wm` (CMP (shifted register), 32-bit, no shift): as `cmp`, on
  the low 32 bits. -/
  | cmp32 (n m : Reg)
  /-- `cmp wn, #imm` (CMP (immediate), 32-bit, `imm < 4096`, no shift): as
  `cmpImm`, on the low 32 bits. -/
  | cmpImm32 (n : Reg) (imm : Nat)
  /-- `subs wd, wn, #imm` (SUBS (immediate), 32-bit, `imm < 4096`, no shift):
  as `subsImm`, on the low 32 bits. -/
  | subsImm32 (d n : Reg) (imm : Nat)
  /-- `cmp n, #imm, lsl #12` (CMP (immediate), `imm < 4096`): the flags of
  `n - imm * 4096`. -/
  | cmpImm12 (sz : Size) (n : Reg) (imm : Nat)
  /-- `subs d, n, #imm, lsl #12` (SUBS (immediate), `imm < 4096`):
  `n - imm * 4096`; C is the no-borrow flag. -/
  | subsImm12 (sz : Size) (d n : Reg) (imm : Nat)
  /-- `add d, n, #imm, lsl #12` (ADD (immediate), `imm < 4096`):
  `n + imm * 4096`. -/
  | addImm12 (sz : Size) (d n : Reg) (imm : Nat)
  /-- `sub d, n, #imm, lsl #12` (SUB (immediate), `imm < 4096`):
  `n - imm * 4096`. -/
  | subImm12 (sz : Size) (d n : Reg) (imm : Nat)
  /-- `add d, n, m, lsl #sh` / `lsr #sh` (ADD (shifted register)), `sh < size`. -/
  | addShift (st : RegShift) (sz : Size) (d n m : Reg) (sh : Nat)
  /-- `sub d, n, m, lsl #sh` / `lsr #sh` (SUB (shifted register)), `sh < size`. -/
  | subShift (st : RegShift) (sz : Size) (d n m : Reg) (sh : Nat)
  /-- `neg xd, xm` (NEG (shifted register), 64-bit, no shift, the alias of SUB
  (shifted register) with the zero register as the first source): `-m`; the
  flags are not set. -/
  | neg (d m : Reg)
  /-- `neg wd, wm` (NEG (shifted register), 32-bit, as for `neg`): the low 32
  bits of `-m`, zero-extended. -/
  | neg32 (d m : Reg)
  /-- `adds d, n, m, lsl #sh` / `lsr #sh` (ADDS (shifted register)), `sh < size`. -/
  | addsShift (st : RegShift) (sz : Size) (d n m : Reg) (sh : Nat)
  /-- `cmp n, m, lsl #sh` / `lsr #sh` (CMP (shifted register): SUBS with the
  zero register as destination), `sh < size`. -/
  | cmpShift (st : RegShift) (sz : Size) (n m : Reg) (sh : Nat)
  /-- `subs d, n, m, lsl #sh` / `lsr #sh` (SUBS (shifted register)), `sh < size`;
  C is the no-borrow flag. -/
  | subsShift (st : RegShift) (sz : Size) (d n m : Reg) (sh : Nat)
  /-- `add xd, xn, xzr` (ADD (shifted register), 64-bit, no shift, with the zero
  register as the second source): `n`; the flags are not set. -/
  | addZr (d n : Reg)
  /-- `sub xd, xn, xzr` (SUB (shifted register), as for `addZr`): `n`. -/
  | subZr (d n : Reg)
  /-- `csel d, n, m, cond` (CSEL): `n` if `cond` holds, else `m`; the flags
  are not set. -/
  | cselc (sz : Size) (d n m : Reg) (cond : CondCode)
  /-- `csel xd, xn, xzr, cond` (CSEL, 64-bit, with the zero register as the
  second source): `n` if `cond` holds, else 0; the flags are not set. -/
  | cselz (d n : Reg) (cond : CondCode)
  /-- `csel xd, xzr, xm, cond` (CSEL, 64-bit, with the zero register as the
  first source): 0 if `cond` holds, else `m`; the flags are not set. -/
  | cselZr (d m : Reg) (cond : CondCode)
  /-- `csinc d, n, m, cond` (CSINC): `n` if `cond` holds, else `m + 1`; the
  flags are not set. -/
  | csinc (sz : Size) (d n m : Reg) (cond : CondCode)
  /-- `csneg d, n, m, cond` (CSNEG): `n` if `cond` holds, else `-m`; the flags
  are not set. -/
  | csneg (sz : Size) (d n m : Reg) (cond : CondCode)
  /-- `csinv d, n, m, cond` (CSINV): `n` if `cond` holds, else `~m`; the flags
  are not set. -/
  | csinv (sz : Size) (d n m : Reg) (cond : CondCode)
  /-- `cset xd, cond` (CSET, 64-bit, the alias of CSINC with the zero register
  as both sources and the inverse of `cond`): 1 if `cond` holds, else 0; the
  flags are not set. -/
  | cset (d : Reg) (cond : CondCode)
  /-- `adrp d, name` then `add d, d, :lo12:name` (ADRP, ADD (immediate), no
  shift): the address of the `static` `name`, `State.syms name`. -/
  | adrSym (d : Reg) (name : String)
  /-- `add d, n, #imm` (ADD (immediate), `imm < 4096`, no shift) -/
  | addImm (sz : Size) (d n : Reg) (imm : Nat)
  /-- `sub d, n, #imm` (SUB (immediate), `imm < 4096`, no shift) -/
  | subImm (sz : Size) (d n : Reg) (imm : Nat)
  /-- `and`/`orr`/`eor d, n, m` (shifted register, no shift) -/
  | logic (op : LogicOp) (sz : Size) (d n m : Reg)
  /-- `and`/`orr`/`eor d, n, m, ror #sh`, `sh < size` (shifted register). -/
  | logicRor (op : LogicOp) (sz : Size) (d n m : Reg) (sh : Nat)
  /-- `bic d, n, m, ror #sh`, `sh < size` (shifted register). -/
  | bicRor (sz : Size) (d n m : Reg) (sh : Nat)
  /-- `and`/`orr`/`eor d, n, m, lsl #sh` / `lsr #sh`, `sh < size` (shifted
  register). -/
  | logicShift (op : LogicOp) (st : RegShift) (sz : Size) (d n m : Reg) (sh : Nat)
  /-- `bic d, n, m` (BIC (shifted register), no shift). -/
  | bic (sz : Size) (d n m : Reg)
  /-- `and xd, xn, #imm` (AND (immediate), 64-bit): `n` AND the bitmask
  immediate that the fields `N`, `immr`, `imms` encode (`decodeBitMask`), which
  must be a valid one (`decodeBitMaskValid`) -/
  | andImm (d n : Reg) (bitN immr imms : Nat)
  /-- `and wd, wn, #imm` (AND (immediate), 32-bit): as `andImm`, on the low 32
  bits; the field `N` is 0. -/
  | andImm32 (d n : Reg) (immr imms : Nat)
  /-- `ands xd, xn, #imm` (ANDS (immediate), 64-bit): as `andImm`, setting N
  and Z from the result and clearing C and V. -/
  | andsImm (d n : Reg) (bitN immr imms : Nat)
  /-- `orr xd, xn, #imm` (ORR (immediate), 64-bit): `n` OR the bitmask
  immediate that the fields encode (as for `andImm`). -/
  | orrImm (d n : Reg) (bitN immr imms : Nat)
  /-- `orr wd, wn, #imm` (ORR (immediate), 32-bit): as `orrImm`, on the low 32
  bits; the field `N` is 0. -/
  | orrImm32 (d n : Reg) (immr imms : Nat)
  /-- `eor xd, xn, #imm` (EOR (immediate), 64-bit), `imm` the bitmask
  immediate that the fields encode (as for `andImm`). -/
  | eorImm (d n : Reg) (bitN immr imms : Nat)
  /-- `eor wd, wn, #imm` (EOR (immediate), 32-bit): as `eorImm`, on the low 32
  bits; the field `N` is 0. -/
  | eorImm32 (d n : Reg) (immr imms : Nat)
  /-- `mov xd, xn` (MOV (register), 64-bit, the alias of ORR (shifted
  register) with the zero register as the first source and no shift) -/
  | mov (d n : Reg)
  /-- `mov wd, wn` (MOV (register), 32-bit, as for `mov`): the low 32 bits of
  `n`, zero-extended. -/
  | mov32 (d n : Reg)
  /-- `mov xd, xzr` (MOV (register), 64-bit, as for `mov`, with `Rm = 31`, the
  zero register): `d` is zeroed -/
  | movZr (d : Reg)
  /-- `mov xd, #imm` (MOV (bitmask immediate), 64-bit, the alias of ORR
  (immediate) with the zero register as the source): the bitmask immediate
  that the fields encode (as for `andImm`). Printed as the `orr` it is:
  assemblers encode `mov xd, #imm` as MOVZ or MOVN when they can. -/
  | movBitmask (d : Reg) (bitN immr imms : Nat)
  /-- `ror d, n, #sh` (alias of EXTR d, n, n, #sh), `sh < size` -/
  | ror (sz : Size) (d n : Reg) (sh : Nat)
  /-- `extr d, n, m, #lsb` (EXTR), `lsb < size`: bits `lsb + size - 1 : lsb`
  of the concatenation `n:m` -/
  | extr (sz : Size) (d n m : Reg) (lsb : Nat)
  /-- `lsr d, n, #sh` (alias of UBFM), `sh < size` -/
  | lsr (sz : Size) (d n : Reg) (sh : Nat)
  /-- `lsl d, n, #sh` (LSL (immediate), alias of UBFM), `sh < size` -/
  | lsl (sz : Size) (d n : Reg) (sh : Nat)
  /-- `asr d, n, #sh` (ASR (immediate), alias of SBFM), `sh < size` -/
  | asr (sz : Size) (d n : Reg) (sh : Nat)
  /-- `lsl`/`lsr d, n, m` (LSL (register) and LSR (register), aliases of LSLV
  and LSRV): `n` shifted by `m` modulo the size -/
  | shiftv (st : RegShift) (sz : Size) (d n m : Reg)
  /-- `ubfx xd, xn, #lsb, #width` (UBFX, 64-bit, alias of UBFM), `1 ≤ width`,
  `lsb + width ≤ 64`: `width` bits of `n` from bit `lsb`, zero-extended -/
  | ubfx (d n : Reg) (lsb width : Nat)
  /-- `bfxil xd, xn, #lsb, #width` (BFXIL, 64-bit, alias of BFM), `lsb` and
  `width` as for `ubfx`: the same bits of `n`, into the low `width` bits of `d`,
  whose other bits are unchanged -/
  | bfxil (d n : Reg) (lsb width : Nat)
  /-- `madd d, n, m, a` (MADD): `a + n * m`, modulo `2 ^ size` -/
  | madd (sz : Size) (d n m a : Reg)
  /-- `mul d, n, m` (MUL, the alias of MADD with the zero register as the
  addend): `n * m`, modulo `2 ^ size` -/
  | mul (sz : Size) (d n m : Reg)
  /-- UMULH: bits 127:64 of the unsigned 64-by-64-bit product. -/
  | umulh (d n m : Reg)
  /-- SMULH: bits 127:64 of the signed 64-by-64-bit product. -/
  | smulh (d n m : Reg)
  /-- `blr xn` (BLR): the indirect call of the function at the address in
  `n` (see `icall`). It only occurs as the instruction of an indirect call
  (`Code.icall`): as a straight-line instruction it faults. -/
  | blr (n : Reg)
  /-- `umaddl xd, wn, wm, xa` (UMADDL): `a + n<31:0> * m<31:0>`, the
  product of the low 32 bits of `n` and `m`, zero-extended, modulo `2 ^ 64` -/
  | umaddl (d n m a : Reg)
  /-- `umull xd, wn, wm` (UMULL, the alias of UMADDL with the zero register as
  the addend): `n<31:0> * m<31:0>`, zero-extended -/
  | umull (d n m : Reg)
  /-- `clz d, n` (CLZ): the number of zero bits of `n` above its highest one
  bit, `size` if `n` is zero -/
  | clz (sz : Size) (d n : Reg)
  /-- `rbit d, n` (RBIT): the bits of `n` in reverse order -/
  | rbit (sz : Size) (d n : Reg)
  /-- `rev wd, wn` (REV, 32-bit): reverse the bytes of the low 32 bits -/
  | rev32 (d n : Reg)
  /-- `rev xd, xn` (REV, 64-bit): reverse the bytes of all 64 bits -/
  | rev (d n : Reg)
  /-- `movz d, #imm, lsl #(16 * hw)` -/
  | movz (sz : Size) (d : Reg) (imm : BitVec 16) (hw : Nat)
  /-- `movn d, #imm, lsl #(16 * hw)` -/
  | movn (sz : Size) (d : Reg) (imm : BitVec 16) (hw : Nat)
  /-- `movk d, #imm, lsl #(16 * hw)` -/
  | movk (sz : Size) (d : Reg) (imm : BitVec 16) (hw : Nat)
  /-- `ldr t, [n, #off]` (LDR (immediate), unsigned offset: a multiple of the
  access size, less than 4096 times it) -/
  | ldr (sz : Size) (t n : Reg) (off : Nat)
  /-- `str t, [n, #off]` (STR (immediate), unsigned offset, as for `ldr`) -/
  | str (sz : Size) (t n : Reg) (off : Nat)
  /-- `ldrb wt, [n, #off]` (LDRB (immediate), unsigned offset, `off < 4096`):
  the byte, zero-extended into the 64-bit register -/
  | ldrb (t n : Reg) (off : Nat)
  /-- `strb wt, [n, #off]` (STRB (immediate), unsigned offset, `off < 4096`):
  the low byte of `t` -/
  | strb (t n : Reg) (off : Nat)
  /-- `ldrh wt, [n, #off]` (LDRH (immediate), unsigned offset: a multiple of 2,
  less than 8192): the halfword, zero-extended into the 64-bit register -/
  | ldrh (t n : Reg) (off : Nat)
  /-- `strh wt, [n, #off]` (STRH (immediate), unsigned offset, as for `ldrh`):
  the low halfword of `t` -/
  | strh (t n : Reg) (off : Nat)
  /-- `ldurh wt, [n, #off]` (LDURH, unscaled offset: the signed 9-bit field
  `imm9`, from -256 to 255): the halfword, zero-extended into the 64-bit
  register -/
  | ldurh (t n : Reg) (imm9 : BitVec 9)
  /-- `ldurb wt`, `ldurh wt`, `ldur wt` or `ldur xt, [n, #off]` (LDURB, LDURH,
  LDUR, unscaled offset, as for `ldurh`), zero-extended into the 64-bit
  register. (Of a halfword it is `ldurh`.) -/
  | ldur (ms : MemSize) (t n : Reg) (imm9 : BitVec 9)
  /-- `sturb wt`, `sturh wt`, `stur wt` or `stur xt, [n, #off]` (STURB, STURH,
  STUR, unscaled offset, as for `ldurh`): the low bytes of `t` -/
  | stur (ms : MemSize) (t n : Reg) (imm9 : BitVec 9)
  /-- `ldrb wt`, `ldrh wt`, `ldr wt` or `ldr xt, [xn, xm]`, or `[xn, xm, lsl
  #log2(bytes)]` if `scaled` (LDRB, LDRH, LDR (register), with a 64-bit
  offset register, `LSL`): zero-extended into the 64-bit register -/
  | ldrR (ms : MemSize) (t n m : Reg) (scaled : Bool)
  /-- `ldrsh xt, [xn, #off]` (LDRSH (immediate), 64-bit, unsigned offset: a
  multiple of 2, less than 8192): the halfword, sign-extended to 64 bits -/
  | ldrsh (t n : Reg) (off : Nat)
  /-- `ldrsh xt, [xn, xm, lsl #1]` (LDRSH (register), 64-bit, with a 64-bit
  offset register, `LSL`): the halfword, sign-extended to 64 bits -/
  | ldrshR (t n m : Reg)
  /-- `strb wt`, `strh wt`, `str wt` or `str xt` at the address of `ldrR`
  (STRB, STRH, STR (register)): the low bytes of `t` -/
  | strR (ms : MemSize) (t n m : Reg) (scaled : Bool)
  /-- `ldrb wt`, `ldrh wt`, `ldr wt` or `ldr xt, [n], #off` (LDRB, LDRH, LDR
  (immediate), post-index, with a non-negative offset, `off < 256`): the load
  at `n`, zero-extended into the 64-bit register, then `n := n + off`. `t` and
  `n` must differ. -/
  | ldrPost (ms : MemSize) (t n : Reg) (off : Nat)
  /-- `strb wt`, `strh wt`, `str wt` or `str xt, [n], #off` (STRB, STRH, STR
  (immediate), post-index, `off` as for `ldrPost`): the low bytes of `t` at `n`,
  then `n := n + off`. `t` and `n` must differ. -/
  | strPost (ms : MemSize) (t n : Reg) (off : Nat)
  /-- `ldp xt1, xt2, [n, #off]` (LDP, 64-bit, signed offset, with a
  non-negative offset: a multiple of 8, at most 504): the 64-bit words at
  `n + off` and `n + off + 8` into `t1` and `t2`, which must differ -/
  | ldp (t1 t2 n : Reg) (off : Nat)
  /-- `ldp wt1, wt2, [n, #off]` (LDP, 32-bit, signed offset, with a
  non-negative offset: a multiple of 4, at most 252): the 32-bit words at
  `n + off` and `n + off + 4`, each zero-extended into the 64-bit register,
  into `t1` and `t2`, which must differ -/
  | ldp32 (t1 t2 n : Reg) (off : Nat)
  /-- `ldp xt1, xt2, [n], #off` (LDP, 64-bit, post-index, `off` as for `ldp`):
  the 64-bit words at `n` and `n + 8` into `t1` and `t2`, then `n := n + off`.
  The three registers must differ. -/
  | ldpPost (t1 t2 n : Reg) (off : Nat)
  /-- `stp xt1, xt2, [n, #off]` (STP, 64-bit, signed offset, as for `ldp`):
  `t1` at `n + off` and `t2` at `n + off + 8` -/
  | stp (t1 t2 n : Reg) (off : Nat)
  /-- `stp wt1, wt2, [n, #off]` (STP, 32-bit, signed offset, as for `ldp32`):
  the low 32 bits of `t1` at `n + off` and of `t2` at `n + off + 4` -/
  | stp32 (t1 t2 n : Reg) (off : Nat)
  /-- `str xzr, [n, #off]` (STR (immediate), 64-bit, unsigned offset, as for
  `str`, with `Rt = 31`, the zero register): eight zero bytes at `n + off` -/
  | strz (n : Reg) (off : Nat)
  /-- `stp xzr, xzr, [n, #off]` (STP, 64-bit, signed offset, as for `stp`,
  with `Rt = Rt2 = 31`, the zero register): sixteen zero bytes at `n + off` -/
  | stpz (n : Reg) (off : Nat)
  /-- `str xr, [sp, #-16]!` (STR (immediate), 64-bit, pre-index): the push
  of a frame of 16 bytes (see `push`) -/
  | push (r : Reg)
  /-- `ldr xr, [sp], #16` (LDR (immediate), 64-bit, post-index): the pop of a
  frame of 16 bytes (see `pop`) -/
  | pop (r : Reg)
  /-- `ldr xt, [sp, #off]` (LDR (immediate), 64-bit, unsigned offset, base
  register SP: a multiple of 8, less than 32768) -/
  | ldrSp (t : Reg) (off : Nat)
  /-- `ldr wt, [sp, #off]` (LDR (immediate), 32-bit, unsigned offset, base
  register SP: a multiple of 4, less than 16384): the word, zero-extended into
  the 64-bit register -/
  | ldrSp32 (t : Reg) (off : Nat)
  /-- `ldrb wt, [sp, #off]` (LDRB (immediate), unsigned offset, base register
  SP: less than 4096): the byte, zero-extended into the 64-bit register -/
  | ldrbSp (t : Reg) (off : Nat)
  /-- `ldp xt1, xt2, [sp, #off]` (LDP, 64-bit, signed offset, base register
  SP, `off` as for `ldp`): the 64-bit words at `sp + off` and `sp + off + 8`
  into `t1` and `t2`, which must differ -/
  | ldpSp (t1 t2 : Reg) (off : Nat)
  /-- `str xt, [sp, #off]` (STR (immediate), 64-bit, unsigned offset, base
  register SP: a multiple of 8, less than 32768) -/
  | strSp (t : Reg) (off : Nat)
  /-- `str wt, [sp, #off]` (STR (immediate), 32-bit, unsigned offset, base
  register SP: a multiple of 4, less than 16384): the low 32 bits of `t` -/
  | strSp32 (t : Reg) (off : Nat)
  /-- `strb wt, [sp, #off]` (STRB (immediate), unsigned offset, base register
  SP: less than 4096): the low byte of `t` -/
  | strbSp (t : Reg) (off : Nat)
  /-- `add xd, sp, #imm`, 64-bit ADD (immediate), without shifting. -/
  | addSp (d : Reg) (imm : Nat)
  /-- `sub xd, sp, #imm`, 64-bit SUB (immediate), without shifting. -/
  | subSp (d : Reg) (imm : Nat)
  /-- `stp xt1, xt2, [sp, #-bytes]!` (STP, 64-bit, pre-index): the push of a
  frame of `bytes` bytes, a multiple of 16 from 16 to 496, that holds `t1`
  and then `t2` at its bottom (see `push`) -/
  | pushPair (t1 t2 : Reg) (bytes : Nat)
  /-- `ldp xt1, xt2, [sp], #bytes` (LDP, 64-bit, post-index): the pop of a
  frame of `bytes` bytes (as for `pushPair`), which loads `t1` and `t2`,
  which must differ, from its bottom (see `pop`) -/
  | popPair (t1 t2 : Reg) (bytes : Nat)
  /-- `str x30, [sp, #-bytes]!` (STR (immediate), 64-bit, pre-index): the push
  of a frame as Go lays it out, of `bytes` bytes, a multiple of 16 from 16 to
  240, that holds the return address at its bottom ("Go's frames" at `push`) -/
  | strLrPre (bytes : Nat)
  /-- `ldr x30, [sp], #bytes` (LDR (immediate), 64-bit, post-index): the pop
  of that frame (see `pop`) -/
  | ldrLrPost (bytes : Nat)
  /-- `stur x29, [sp, #-8]` (STUR, 64-bit): the caller's frame pointer in the
  word below the stack pointer, where Go keeps it. It opens a frame of no
  bytes, in which that word holds (only `push`; "Go's frames" there) -/
  | sturFp
  /-- `ldur x29, [sp, #-8]` (LDUR, 64-bit): the caller's frame pointer back
  from there, closing that frame (only `pop`) -/
  | ldurFp
  /-- `sub sp, sp, #bytes`, opening an aligned frame (only `push`). -/
  | alloc (bytes : Nat)
  /-- `add sp, sp, #bytes`, closing that frame (only `pop`). -/
  | free (bytes : Nat)
  /-- The push of a frame of the bytes in `r` and the 16 bytes below them
  that hold its back chain, a loop (only `push`): `tmp` is set to the
  frame's bottom, `sp − r − 16`, plus a page; while `sp` is above it, `sub
  sp, sp, #4096` and a probe; then `sp` is set to the frame's bottom, and
  `tmp`, the back chain, to the stack pointer before it, which `str tmp,
  [sp]` stores. `r` holds a multiple of 16, more than 0 and at most `max`,
  is left as it was, and differs from `tmp`. -/
  | allocDyn (r tmp : Reg) (max : Nat)
  /-- `ldr tmp, [sp]` then `mov sp, tmp`, closing that frame (only `pop`). -/
  | freeDyn (tmp : Reg)
  /-- An AdvSIMD or cryptographic instruction that writes only a vector register. -/
  | vop (op : VOp)
  /-- `ldr qt, [n, #off]` (LDR (immediate, SIMD&FP), 128-bit, unsigned offset:
  a multiple of 16, less than 65536) -/
  | ldrq (t : VReg) (n : Reg) (off : Nat)
  /-- `str qt, [n, #off]` (STR (immediate, SIMD&FP), 128-bit, unsigned offset,
  as for `ldrq`) -/
  | strq (t : VReg) (n : Reg) (off : Nat)
  /-- `ldur qt, [n, #off]` (LDUR (SIMD&FP), 128-bit, unscaled offset, as for
  `ldurh`) -/
  | ldurq (t : VReg) (n : Reg) (imm9 : BitVec 9)
  /-- `stur qt, [n, #off]` (STUR (SIMD&FP), 128-bit, unscaled offset, as for
  `ldurh`) -/
  | sturq (t : VReg) (n : Reg) (imm9 : BitVec 9)
  /-- `ldr dt, [n, #off]` (LDR (immediate, SIMD&FP), 64-bit, unsigned offset: a
  multiple of 8, less than 32768): the upper half of `t` is zeroed -/
  | ldrd (t : VReg) (n : Reg) (off : Nat)
  /-- `ldr dt, [n], #off` (LDR (immediate, SIMD&FP), 64-bit, post-index, with a
  non-negative offset, `off < 256`): the load of `ldrd` at `n`, then `n := n + off` -/
  | ldrdPost (t : VReg) (n : Reg) (off : Nat)
  /-- `ldr dt, [xn, xm]`, or `[xn, xm, lsl #3]` if `scaled` (LDR (register,
  SIMD&FP), 64-bit, with a 64-bit offset register, `LSL`): the upper half of `t`
  is zeroed -/
  | ldrdR (t : VReg) (n m : Reg) (scaled : Bool)
  /-- `str dt` at the address of `ldrdR` (STR (register, SIMD&FP), 64-bit): the
  low half of `t` -/
  | strdR (t : VReg) (n m : Reg) (scaled : Bool)
  /-- `str dt, [xn, xzr]` (STR (register, SIMD&FP), as for `strdR`, not scaled, with
  the zero register as the offset): the low half of `t` at `n` -/
  | strdZr (t : VReg) (n : Reg)
  /-- `ldp qt1, qt2, [n, #off]` (LDP (SIMD&FP), 128-bit, signed offset, with
  a non-negative offset: a multiple of 16, at most 1008): the 16 bytes at
  `n + off` and at `n + off + 16` into `t1` and `t2`, which must differ -/
  | ldpq (t1 t2 : VReg) (n : Reg) (off : Nat)
  /-- `stp qt1, qt2, [n, #off]` (STP (SIMD&FP), 128-bit, signed offset, as
  for `ldpq`): `t1` at `n + off` and `t2` at `n + off + 16` -/
  | stpq (t1 t2 : VReg) (n : Reg) (off : Nat)
  /-- `ldp qt1, qt2, [n], #off` (LDP (SIMD&FP), 128-bit, post-index, `off` as
  for `ldpq`): the load of `ldpq` at `n`, then `n := n + off` -/
  | ldpqPost (t1 t2 : VReg) (n : Reg) (off : Nat)
  /-- `stp qt1, qt2, [n], #off` (STP (SIMD&FP), 128-bit, post-index, `off` as
  for `ldpq`): the store of `stpq` at `n`, then `n := n + off` -/
  | stpqPost (t1 t2 : VReg) (n : Reg) (off : Nat)
  /-- `ld1 {vt.16b}, [n], #16` (LD1 (multiple structures), one register,
  post-index): the 16 bytes at `n`, then `n := n + 16` -/
  | ld1Post (t : VReg) (n : Reg)
  /-- `ld1 {vt.16b}, [n]` (LD1 (multiple structures), one register, no offset):
  the 16 bytes at `n` -/
  | ld1 (t : VReg) (n : Reg)
  /-- `ld1 {vt.16b}, [n], xm` (as `ld1Post`, post-index by a register): the 16
  bytes at `n`, then `n := n + m` -/
  | ld1PostR (t : VReg) (n m : Reg)
  /-- `ld1 {vt.16b, …}, [n]` (LD1 (multiple structures), four registers, no
  offset): the 64 bytes at `n` into `t` and the three registers that follow it
  (`VReg.succ`) -/
  | ld1x4 (t : VReg) (n : Reg)
  /-- `ld1 {vt.16b, …}, [n], #64` (as `ld1x4`, post-index): its load, then
  `n := n + 64` -/
  | ld1x4Post (t : VReg) (n : Reg)
  /-- `ld1r {vt.8h}, [n], #2` (LD1R, post-index): the halfword at `n` in every
  lane, then `n := n + 2` -/
  | ld1rPost (t : VReg) (n : Reg)
  /-- `st1 {vt.16b}, [n]` (ST1 (multiple structures), one register, no offset):
  `t` at `n` -/
  | st1 (t : VReg) (n : Reg)
  /-- `st1 {vt.16b}, [n], #16` (as `st1`, post-index): `t` at `n`, then
  `n := n + 16` -/
  | st1Post (t : VReg) (n : Reg)
  /-- `st1 {vt.16b}, [n], xm` (as `st1`, post-index by a register): `t` at `n`,
  then `n := n + m` -/
  | st1PostR (t : VReg) (n m : Reg)
  /-- `st1 {vt.16b, …}, [n]` (ST1 (multiple structures), four registers, no
  offset): the registers of `ld1x4` in the 64 bytes at `n` -/
  | st1x4 (t : VReg) (n : Reg)
  /-- `st1 {vt.16b, …}, [n], #64` (as `st1x4`, post-index): its store, then
  `n := n + 64` -/
  | st1x4Post (t : VReg) (n : Reg)
  /-- `ldr qt, [n, #off]` (as `ldrq`), whose base register holds the address
  of the `static` `name`, whose words are `words`: the emitter writes that
  static from this instruction (`TCB/Rust.lean`), as for x86-64's
  `vmovdquTbl`. -/
  | ldrqTbl (t : VReg) (n : Reg) (off : Nat) (name : String) (words : List (BitVec 64))
  /-- `ldr xt, [n, #off]` / `ldr wt, [n, #off]` (as `ldr`: LDR (immediate),
  unsigned offset), whose base register holds the address of the `static`
  `name`, whose words are `words`: the emitter writes that static from this
  instruction (`TCB/Rust.lean`), as for `ldrqTbl`. -/
  | ldrTbl (sz : Size) (t n : Reg) (off : Nat) (name : String) (words : List (BitVec 64))
  /-- `umov wd, vn.s[i]` / `umov xd, vn.d[i]` (UMOV) -/
  | umov (sz : Size) (d : Reg) (n : VReg) (i : Nat)
  /-- `umov wd, vn.h[i]` (UMOV): the lane, zero-extended -/
  | umovH (d : Reg) (n : VReg) (i : Nat)
  /-- `umov wd, vn.b[i]` (UMOV): the lane, zero-extended -/
  | umovB (d : Reg) (n : VReg) (i : Nat)
  /-- `fmov dd, xn` (FMOV (general), 64-bit to double-precision): the low 64
  bits of `d` become `n`, its high 64 bits zero. It leaks `n` (`addrs`), so
  code that gives it secret data is not `ConstantTime`. -/
  | fmovDX (d : VReg) (n : Reg)
  /-- `fmov xd, dn` (FMOV (general), double-precision to 64-bit): `d` becomes
  the low 64 bits of `n`, which it leaks, as `fmovDX` does its operand. -/
  | fmovXD (d : Reg) (n : VReg)
  /-- `fmov sd, wn` (FMOV (general), 32-bit to single-precision): the low 32
  bits of `d` become those of `n`, its other bits zero. It leaks them, as `fmovDX`
  does its operand. -/
  | fmovSW (d : VReg) (n : Reg)
  /-- `fmov wd, sn` (FMOV (general), single-precision to 32-bit): `d` becomes
  the low 32 bits of `n`, zero-extended, which it leaks, as `fmovDX` does its
  operand. -/
  | fmovWS (d : Reg) (n : VReg)
  /-- `mrs xt, DIT` (MRS of the system register DIT): PSTATE.DIT, in bit 24
  of `t`, the other bits zero (see `exec`). -/
  | mrsDit (t : Reg)
  /-- `msr DIT, #imm` (MSR (immediate), the PSTATE field DIT, with `imm` 0 or
  1): PSTATE.DIT becomes `on` (see `exec`). -/
  | msrDitImm (on : Bool)
  /-- A barrier (DSB SY, ISB or SB): no effect on the model's state (see
  `exec`). -/
  | barrier (b : Barrier)
  /-- Padding to the next multiple of `2 ^ k` bytes with NOPs (NOP, `HINT
  #0`), printed as `.p2align k` for `k` 4, 5 or 6 only: it has no effect,
  accesses no memory and requires no feature (DDI 0487 C6.2, "NOP"; see
  `Print.lean`). -/
  | align (k : Nat)
  deriving DecidableEq, Repr

/-- Branch conditions. -/
inductive Cond
  /-- `cbz r, …`: the register (of the given size) is zero -/
  | zero (sz : Size) (r : Reg)
  /-- `cbnz r, …`: the register (of the given size) is not zero -/
  | nonzero (sz : Size) (r : Reg)
  /-- `tbz xr, #b, …`: bit `b` of the register is 0, `b < 64` -/
  | bitClear (r : Reg) (b : Nat)
  /-- `tbnz xr, #b, …`: bit `b` of the register is 1, `b < 64` -/
  | bitSet (r : Reg) (b : Nat)
  /-- `b.eq`: Z = 1 -/
  | eq
  /-- `b.ne`: Z = 0 -/
  | ne
  /-- `b.hs`: C = 1 (unsigned higher or same) -/
  | hs
  /-- `b.lo`: C = 0 (unsigned lower) -/
  | lo
  /-- `b.mi`: N = 1 (negative) -/
  | mi
  /-- `b.pl`: N = 0 (positive or zero) -/
  | pl
  /-- `b.hi`: C = 1 and Z = 0 (unsigned higher) -/
  | hi
  /-- `b.ls`: C = 0 or Z = 1 (unsigned lower or same) -/
  | ls
  /-- `b.ge`: N = V (signed greater or equal) -/
  | ge
  /-- `b.lt`: N ≠ V (signed less) -/
  | lt
  /-- `b.gt`: Z = 0 and N = V (signed greater) -/
  | gt
  /-- `b.le`: Z = 1 or N ≠ V (signed less or equal) -/
  | le
  deriving DecidableEq, Repr

namespace State

/-- Read a register at the operand size (`W[n]` or `X[n]`). -/
def read (s : State) (sz : Size) (r : Reg) : BitVec sz.bits := (s.gpr r).setWidth sz.bits

/-- Write a register at the operand size, zero-extending a 32-bit value. -/
def write (s : State) (sz : Size) (r : Reg) (v : BitVec sz.bits) : State :=
  { s with gpr := fun r' => if r' = r then v.setWidth 64 else s.gpr r' }

/-- DDI 0487 J1.1 shared pseudocode `AddWithCarry(x, y, carry_in)`: the
result is the low `size` bits of `UInt(x) + UInt(y) + UInt(carry_in)`; N is
its top bit, Z that it is zero, C that the unsigned sum does not fit (`UInt(result)
!= unsigned_sum`) and V that the signed sum does not (`SInt(result) !=
SInt(x) + SInt(y) + UInt(carry_in)`). -/
def flagsAdd (s : State) {w : Nat} (a b : BitVec w) (carry : Bool) : State :=
  { s with
    nf := (a + b + BitVec.ofNat w carry.toNat).msb
    zf := decide (a + b + BitVec.ofNat w carry.toNat = 0)
    c := decide (2 ^ w ≤ a.toNat + b.toNat + carry.toNat)
    vf := decide ((a + b + BitVec.ofNat w carry.toNat).toInt ≠ a.toInt + b.toInt + carry.toNat) }

/-- DDI 0487 C6.2, ADDS/ADCS/SUBS/SBCS: `(result, nzcv) = AddWithCarry(...)`,
`X[d] = result`, `PSTATE.<N,Z,C,V> = nzcv` (`flagsAdd`). SUBS uses `(a,
NOT(b), 1)` and SBCS uses `(a, NOT(b), PSTATE.C)`. All four are baseline A64
instructions. https://developer.arm.com/documentation/ddi0487/latest -/
def addWithCarry (s : State) (sz : Size) (d : Reg)
    (a b : BitVec sz.bits) (carry : Bool) : State :=
  { s.write sz d (a + b + BitVec.ofNat sz.bits carry.toNat) with
    c := decide (2 ^ sz.bits ≤ a.toNat + b.toNat + carry.toNat)
    nf := (a + b + BitVec.ofNat sz.bits carry.toNat).msb
    zf := decide (a + b + BitVec.ofNat sz.bits carry.toNat = 0)
    vf := decide ((a + b + BitVec.ofNat sz.bits carry.toNat).toInt ≠ a.toInt + b.toInt + carry.toNat) }

/-- Write a vector register (`V[n] = value`, 128 bits). -/
def setV (s : State) (r : VReg) (x : BitVec 128) : State :=
  { s with v := fun r' => if r' = r then x else s.v r' }

/-- Load `n` bytes, faulting if not permitted. -/
def load (s : State) (a : Addr) (n : Nat) : Option (BitVec (8 * n)) :=
  if InRegions (s.rd ++ s.wr) a n then some (s.mem.read a n) else none

/-- Store `n` bytes, faulting if not permitted. -/
def store (s : State) (a : Addr) (n : Nat) (v : BitVec (8 * n)) : Option State :=
  if InRegions s.wr a n then some { s with mem := s.mem.write a n v } else none

end State

abbrev Size.bytes : Size → Nat
  | .w => 4
  | .x => 8

/-- The address of `[n, #off]` for an access of `bytes` bytes, if `off` is
encodable (DDI 0487 C6.2, "LDR (immediate)"/"STR (immediate)" and "LDRB
(immediate)"/"STRB (immediate)", "LDRH (immediate)"/"STRH (immediate)", unsigned
offset: `offset = LSL(imm12, scale)`, where `bytes = 2 ^ scale`, `scale = 0` for the
byte forms and 1 for the halfword ones). -/
def addr (s : State) (bytes : Nat) (n : Reg) (off : Nat) : Option Addr :=
  if off % bytes = 0 ∧ off < 4096 * bytes then some (s.gpr n + BitVec.ofNat 64 off)
  else none

/-- DDI 0487 J1.1, `ShiftReg(reg, shiftype, amount, N)`, for `SRType_LSL`
(`LSL(result, amount)`) and `SRType_LSR` (`LSR(result, amount)`). -/
def RegShift.eval {w : Nat} : RegShift → BitVec w → Nat → BitVec w
  | .lsl, a, k => a <<< k
  | .lsr, a, k => a >>> k

/-- The address `[xn, xm]`, or `[xn, xm, lsl #log2(bytes)]` if `scaled` (DDI
0487 C6.2, "LDR (register)"): `address = X(n) + offset`, with `offset =
ExtendReg(m, extend_type, shift)`, `extend_type = ExtendType_UXTX` (`option =
'011'`, `LSL`: all 64 bits of `X(m)`), shifted left by `shift = if S == '1'
then scale else 0`. -/
def addrR (s : State) (ms : MemSize) (n m : Reg) (scaled : Bool) : Addr :=
  s.gpr n + s.gpr m <<< (if scaled then ms.log else 0)

/-- `REV` (32-bit): `result<7:0> = X<31:24>` etc. (DDI 0487 C6.2, "REV"). -/
def rev32 (a : BitVec 32) : BitVec 32 :=
  a.extractLsb' 0 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8

/-- `REV` (64-bit): `Reverse(X[n, 64], 8)`, i.e. `result<7:0> = X<63:56>`,
`result<15:8> = X<55:48>`, …, `result<63:56> = X<7:0>` (DDI 0487 C6.2,
"REV"). -/
def rev64 (a : BitVec 64) : BitVec 64 :=
  a.extractLsb' 0 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8 ++
    a.extractLsb' 32 8 ++ a.extractLsb' 40 8 ++ a.extractLsb' 48 8 ++ a.extractLsb' 56 8

/-! ### AdvSIMD and cryptographic instructions

The semantics of `VOp`, transcribing DDI 0487 C7.2 (lanes as in
`TCB/AArch64/Simd.lean`: lane `e` of size `esize` is bits
`(e+1)*esize-1 : e*esize`). -/

/-- `x` with lane `i` of size `w` (bits `(i+1)*w-1 : i*w`) replaced by `v`. -/
def setLane (x : BitVec 128) (w i : Nat) (v : BitVec w) : BitVec 128 :=
  (x &&& ~~~((BitVec.allOnes w).setWidth 128 <<< (w * i))) ||| (v.setWidth 128 <<< (w * i))

/-- The vector whose lane `e` of the arrangement `a` is `f esize (lane e of x)
(lane e of y)`, for a function `f` on lanes of any size. -/
def VArr.map2 (a : VArr) (f : (w : Nat) → BitVec w → BitVec w → BitVec w)
    (x y : BitVec 128) : BitVec 128 :=
  match a with
  | .s4 => ofVWords (f 32 (vword x 0) (vword y 0)) (f 32 (vword x 1) (vword y 1))
      (f 32 (vword x 2) (vword y 2)) (f 32 (vword x 3) (vword y 3))
  | .d2 => ofVDwords (f 64 (vdword x 0) (vdword y 0)) (f 64 (vdword x 1) (vdword y 1))
  | .b16 => ofVBytes fun e => f 8 (vbyte x e) (vbyte y e)
  | .h8 => ofVHalves fun e => f 16 (vhalf x e) (vhalf y e)

/-- The lanes of `x` in the arrangement `a`, lowest first. -/
def VArr.lanes (a : VArr) (x : BitVec 128) : List (BitVec 128) :=
  match a with
  | .s4 => [(vword x 0).setWidth 128, (vword x 1).setWidth 128, (vword x 2).setWidth 128,
      (vword x 3).setWidth 128]
  | .d2 => [(vdword x 0).setWidth 128, (vdword x 1).setWidth 128]
  | .b16 => (List.range 16).map fun e => (vbyte x e).setWidth 128
  | .h8 => (List.range 8).map fun e => (vhalf x e).setWidth 128

/-- The vector of the arrangement `a` whose lanes are `ls`, lowest first. -/
def VArr.ofLanes (a : VArr) (ls : List (BitVec 128)) : BitVec 128 :=
  let l (e : Nat) : BitVec 128 := ls.getD e 0
  match a with
  | .s4 => ofVWords ((l 0).setWidth 32) ((l 1).setWidth 32) ((l 2).setWidth 32) ((l 3).setWidth 32)
  | .d2 => ofVDwords ((l 0).setWidth 64) ((l 1).setWidth 64)
  | .b16 => ofVBytes fun e => (l e).setWidth 8
  | .h8 => ofVHalves fun e => (l e).setWidth 16

/-- The test of CMHI (`element1 > element2`) and CMHS (`element1 >=
element2`) on lanes `x` of `V[n]` and `y` of `V[m]`, as unsigned integers. -/
def VCmpOp.test {w : Nat} (op : VCmpOp) (x y : BitVec w) : Bool :=
  match op with
  | .hi => decide (x.toNat > y.toNat)
  | .hs => decide (x.toNat ≥ y.toNat)

/-- The sum of the lanes of `x` in the arrangement `a`, each as an unsigned
integer. -/
def VArr.laneSum (a : VArr) (x : BitVec 128) : Nat :=
  ((a.lanes x).map BitVec.toNat).sum

/-- The sum of the low 8 bytes of `x`, each as an unsigned integer. -/
def byteSum8 (x : BitVec 128) : Nat :=
  ((List.range 8).map fun e => (vbyte x e).toNat).sum

/-- One lane of USHL (DDI 0602, A64 ISA XML 2026-09, `ushl_advsimd.xml`), with
`element = UInt(x)` and `shift = ShiftSat(SInt(y[7:0]), esize)`: `if shift >= 0
then element = element << shift; else shift = -shift; element = RShr(element,
shift, rounding)` with `rounding = FALSE`, and `element[esize-1:0]` is the
result. `ShiftSat` only bounds a shift of more than `esize` bits, whose result
is 0 whatever it is. -/
def ushlLane {w : Nat} (x y : BitVec w) : BitVec w :=
  let shift := (y.setWidth 8).toInt
  if 0 ≤ shift then x <<< shift.toNat else x >>> (-shift).toNat

/-- DDI 0487 C7.2, "ZIP1", "ZIP2", "TRN1", "TRN2", "UZP1", "UZP2", with
`operand1 = V[n]` (lanes `n`) and `operand2 = V[m]` (lanes `m`), and `pairs`
the number of lane pairs (`elements / 2`):
* ZIP1/ZIP2: `base = part * pairs; for p = 0 to pairs-1: Elem[result, 2*p+0]
  = Elem[operand1, base+p]; Elem[result, 2*p+1] = Elem[operand2, base+p]`
  (`part` 0 or 1);
* TRN1/TRN2: `for p = 0 to pairs-1: Elem[result, 2*p+0] = Elem[operand1,
  2*p+part]; Elem[result, 2*p+1] = Elem[operand2, 2*p+part]`;
* UZP1/UZP2: `zipped = operand2:operand1; for e = 0 to elements-1:
  Elem[result, e] = Elem[zipped, 2*e+part]`. -/
def VPermOp.eval (op : VPermOp) (a : VArr) (x y : BitVec 128) : BitVec 128 :=
  let n := a.lanes x
  let m := a.lanes y
  let pairs := n.length / 2
  let g (l : List (BitVec 128)) (i : Nat) : BitVec 128 := l.getD i 0
  a.ofLanes <| match op with
  | .zip1 => (List.range pairs).flatMap fun p => [g n p, g m p]
  | .zip2 => (List.range pairs).flatMap fun p => [g n (pairs + p), g m (pairs + p)]
  | .trn1 => (List.range pairs).flatMap fun p => [g n (2 * p), g m (2 * p)]
  | .trn2 => (List.range pairs).flatMap fun p => [g n (2 * p + 1), g m (2 * p + 1)]
  | .uzp1 => (List.range n.length).map fun e => g (n ++ m) (2 * e)
  | .uzp2 => (List.range n.length).map fun e => g (n ++ m) (2 * e + 1)

/-- The vector whose word `e` is `f` of word `e` of `x`, `y` and `z`. -/
def mapWords3 (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (x y z : BitVec 128) :
    BitVec 128 :=
  ofVWords (f (vword x 0) (vword y 0) (vword z 0)) (f (vword x 1) (vword y 1) (vword z 1))
    (f (vword x 2) (vword y 2) (vword z 2)) (f (vword x 3) (vword y 3) (vword z 3))

/-- One lane of SQDMULH (`.4s`), DDI 0487 C7.2, "SQDMULH (vector)":
`element1 = SInt(Elem[operand1, e]); element2 = SInt(Elem[operand2, e]);
product = 2 * element1 * element2; product = RShr(product, esize, FALSE)`
(`product >> 32`, rounding towards minus infinity); `(Elem[result, e], sat)
= SignedSatQ(product, esize)`, which saturates, and sets FPSR.QC, exactly
when both elements are `-2 ^ 31`. `none` there: the model faults rather
than saturate. -/
def sqdmulhLane (a b : BitVec 32) : Option (BitVec 32) :=
  if a = 0x80000000#32 ∧ b = 0x80000000#32 then none
  else some (BitVec.ofInt 32 ((2 * a.toInt * b.toInt) >>> 32))

/-- One lane of SQDMULH (`rnd` false) or SQRDMULH (`rnd` true) on 16-bit
lanes, DDI 0487 C7.2, "SQDMULH (vector)" and "SQRDMULH (vector)":
`round_const = if rounding then 1 << (esize - 1) else 0; element1 =
SInt(Elem[operand1, e]); element2 = SInt(Elem[operand2, e]); product = (2 *
element1 * element2) + round_const; (Elem[result, e], sat) =
SignedSatQ(product >> esize, esize)` (`>>` rounding towards minus infinity),
which saturates, and sets FPSR.QC, exactly when both elements are `-2 ^ 15`.
`none` there: the model faults rather than saturate. -/
def sqdmulhHLane (rnd : Bool) (a b : BitVec 16) : Option (BitVec 16) :=
  if a = 0x8000#16 ∧ b = 0x8000#16 then none
  else some (BitVec.ofInt 16 ((2 * a.toInt * b.toInt + if rnd then 2 ^ 15 else 0) >>> 16))

/-- One lane of the products of 16-bit lanes, DDI 0487 C7.2, with `operand1 =
V[n]`, `operand2 = V[m]` and, for MLA and MLS, `operand3 = V[d]` (lane `a`):
* MUL (vector): `Elem[result, e] = (element1 * element2)<esize-1:0>`;
* MLA (vector): `Elem[result, e] = Elem[operand3, e] + product`, `product =
  (UInt(element1) * UInt(element2))<esize-1:0>`;
* MLS (vector): `Elem[result, e] = Elem[operand3, e] - product`;
* SQDMULH, SQRDMULH (vector): `sqdmulhHLane`.
The (by element) forms (DDI 0487 C7.2, "MUL (by element)", "MLA (by
element)", "MLS (by element)", "SQDMULH (by element)", "SQRDMULH (by
element)") compute the same lanes with `element2 = Elem[operand2, index,
esize]` in every lane: for 16-bit elements `index = UInt(H:L:M)` (0 to 7) and
`Rm` has four bits (`m = UInt('0':Rm)`), so `Vm` is one of V0–V15. -/
def VMulHOp.lane : VMulHOp → BitVec 16 → BitVec 16 → BitVec 16 → Option (BitVec 16)
  | .mul, _, x, y => some (x * y)
  | .mla, a, x, y => some (a + x * y)
  | .mls, a, x, y => some (a - x * y)
  | .sqdmulh, _, x, y => sqdmulhHLane false x y
  | .sqrdmulh, _, x, y => sqdmulhHLane true x y

/-- DDI 0487 C7.2, "REV32" and "REV64" (`Reverse` of the elements within
each container): byte `i` of the result is byte `rev i` of the operand. -/
def VRevOp.eval (op : VRevOp) (x : BitVec 128) : BitVec 128 :=
  ofVBytes fun i => vbyte x <| match op with
    | .rev32b => 4 * (i / 4) + (3 - i % 4)
    | .rev32h => 4 * (i / 4) + (i % 4 + 2) % 4
    | .rev64b => 8 * (i / 8) + (7 - i % 8)
    | .rev64s => 8 * (i / 8) + (i % 8 + 4) % 8

/-- Whether the shift `sh` is encodable for `op` on lanes of `esize` bits:
`0 ≤ sh < esize` for SHL and SLI, `1 ≤ sh ≤ esize` for USHR, SSHR, SRI,
USRA and SSRA. -/
def VShiftOp.ok (op : VShiftOp) (esize sh : Nat) : Bool :=
  match op with
  | .shl | .sli => sh < esize
  | .ushr | .sri | .sshr | .usra | .ssra => 1 ≤ sh && sh ≤ esize

/-- DDI 0487 C7.2, the shifts by an immediate of one lane `a` of the
destination and `b` of the source (`operand = V[n]`, `operand2 = V[d]`):
* SHL: `Elem[result, e] = LSL(Elem[operand, e], shift)`;
* USHR: `Elem[result, e] = LSR(Elem[operand, e], shift)` (the unsigned,
  unrounded form of `ShiftRight`);
* SSHR: `Elem[result, e] = ASR(Elem[operand, e], shift)` (the signed,
  unrounded form of `ShiftRight`: `(SInt(element) >> shift)<esize-1:0>`,
  so a shift by `esize` leaves copies of the sign bit);
* SRI: `mask = LSR(Ones(esize), shift); shifted = LSR(Elem[operand, e],
  shift); Elem[result, e] = (Elem[operand2, e] AND NOT(mask)) OR shifted`;
* SLI: `mask = LSL(Ones(esize), shift); shifted = LSL(Elem[operand, e],
  shift); Elem[result, e] = (Elem[operand2, e] AND NOT(mask)) OR shifted`;
* USRA ("USRA: Unsigned Shift Right and Accumulate (immediate)",
  `unsigned = TRUE`, `round = FALSE`, `accumulate = TRUE`): `element =
  (Int(Elem[operand, e], unsigned) + round_const) >> shift;
  Elem[result, e] = Elem[operand2, e] + element<esize-1:0>`, where
  `round_const = 0`: the logical shift right of the source lane, added to
  the destination's lane modulo `2^esize`;
* SSRA ("SSRA: Signed Shift Right and Accumulate (immediate)"): the same with
  `unsigned = FALSE`, so that `Int` is `SInt`: the arithmetic shift right of the
  source lane, added to the destination's lane modulo `2^esize`. -/
def VShiftOp.eval (op : VShiftOp) (sh w : Nat) (a b : BitVec w) : BitVec w :=
  match op with
  | .shl => b <<< sh
  | .ushr => b >>> sh
  | .sshr => b.sshiftRight sh
  | .sri => (a &&& ~~~(BitVec.allOnes w >>> sh)) ||| (b >>> sh)
  | .sli => (a &&& ~~~(BitVec.allOnes w <<< sh)) ||| (b <<< sh)
  | .usra => a + (b >>> sh)
  | .ssra => a + b.sshiftRight sh

/-- DDI 0487 C7.2, "BSL", "BIT" and "BIF": `V[d] = operand1 EOR ((operand1
EOR operand4) AND operand3)`, with `operand4 = V[n]` and
* BSL: `operand1 = V[m]`, `operand3 = V[d]` (`V[d]` selects `V[n]` where
  it is 1 and `V[m]` where it is 0);
* BIT: `operand1 = V[d]`, `operand3 = V[m]` (`V[n]` inserted where `V[m]` is 1);
* BIF: `operand1 = V[d]`, `operand3 = NOT(V[m])` (`V[n]` inserted where
  `V[m]` is 0). -/
def VSelOp.eval (op : VSelOp) (d n m : BitVec 128) : BitVec 128 :=
  let (op1, op3) := match op with
    | .bsl => (m, d)
    | .bit => (d, m)
    | .bif => (d, ~~~m)
  op1 ^^^ ((op1 ^^^ n) &&& op3)

/-- Byte `idx` of the table of `len` registers from `n` (DDI 0487 C7.2,
"TBL": `table<i*128+127:i*128> = V[n]; n = (n + 1) MOD 32` for `i` from 0
to `len - 1`), for `idx < 16 * len`. -/
def tableByte (v : VReg → BitVec 128) (n : VReg) (idx : Nat) : BitVec 8 :=
  vbyte (v (Nat.repeat VReg.succ (idx / 16) n)) (idx % 16)

/-- The function of SHA1C, SHA1P or SHA1M. -/
def Sha1Op.f : Sha1Op → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32
  | .c => shaChoose
  | .p => shaParity
  | .m => shaMajority

/-- The new value of the destination, given the state. DDI 0487 C7.2:
* "MOV (vector)" = "ORR (vector, register)" with both sources `n`: `V[n]`;
  "MOVI" (64-bit variant, `imm = 0`): zeros;
* "DUP (general)": `element = X[n, esize]`, in every lane; "INS (general)":
  `element = X[n, esize]; result = V[d]; Elem[result, index, esize] =
  element`; "DUP (element)", scalar: `element = Elem[V[n], index, esize];
  V[d] = element` (the other bits of `V[d]` zero); "DUP (element)", vector:
  `element = Elem[V[n], index, esize]`, in every lane; "INS (element)":
  `element = Elem[V[n], src_index, esize]; result = V[d]; Elem[result,
  dst_index, esize] = element`;
* "CMEQ (register)": `test_passed = (element1 == element2); Elem[result,
  e, esize] = if test_passed then Ones(esize) else Zeros(esize)`;
* "CMHI (register)" (DDI 0487 M.b C7.2.34) and "CMHS (register)" (C7.2.35),
  as in the A64 ISA XML 2026-09: `element1 = UInt(operand1[e*:esize]);
  element2 = UInt(operand2[e*:esize]); result[e*:esize] = if element1 >
  element2 then Ones{esize} else Zeros{esize}` (`>=` for CMHS), with
  `operand1 = V{}(n)`, `operand2 = V{}(m)`, `V{datasize}(d) = result`;
* "BSL", "BIT", "BIF": `VSelOp.eval`;
* "AND", "ORR", "EOR", "BIC" (`operand1 AND NOT(operand2)`), "ORN"
  (`operand1 OR NOT(operand2)`) and "NOT" (vector, `.16b`);
* "ADD (vector)", "SUB (vector)": lane-wise, modulo `2 ^ esize`;
* "ADDV" (C7.2.6): `V{esize}(d) = IntReduce{esize, datasize}(ReduceOp_ADD,
  operand)`, the sum of the lanes modulo `2 ^ esize` (`IntReduce` adds the
  halves recursively, in `bits(esize)`); "UADDLV" (C7.2.408): `sum = UInt` of
  each lane, added as integers, then `V{2*esize}(d) = sum[2*esize-1:0]`. Each
  writes a scalar register, so the other bits of `V[d]` are zero (`V[n, width]
  = value` zero-extends). `size == '11'` is `Decode_UNDEF`, so `.2d` faults. Their
  64-bit forms (`Q = 0`, `size = 00`, `addv8`, `uaddlv8`): the same of the 8 lanes
  of `operand = V{64}(n)`, the low half of `V[n]` (`byteSum8`);
* as in the A64 ISA XML 2026-09: "CNT" (`cnt_advsimd.xml`; `Q = 0`, `cnt8`):
  `result[e*:8] = BitCount(operand[e*:8])` for `e = 0 to 7`, `V{64}(d) = result`,
  which zeroes the upper half; "ADDP (vector)" (`addp_advsimd_vec.xml`, `size =
  00`): `concat = operand2::operand1; result[e*:8] = concat[(2*e)*:8] +
  concat[((2*e)+1)*:8]`, with `operand1 = V{}(n)`, `operand2 = V{}(m)`; "CMTST"
  (`cmtst_advsimd.xml`, `size = 00`): `result[e*:8] = if !IsZero(element1 AND
  element2) then Ones{8} else Zeros{8}`; "USHL": `ushlLane`;
* the shifts (`VShiftOp.eval`), the permutations (`VPermOp.eval`) and the
  reversals (`VRevOp.eval`);
* "EXT": `concat = operand2:operand1; result = concat<position+127:position>`
  with `operand1 = V[n]`, `operand2 = V[m]`, `position = imm * 8`;
* "TBL" (one register): `index = UInt(Elem[indices, i, 8]); if index < 16
  then Elem[result, i, 8] = Elem[table, index, 8] else 0`, with `table =
  V[n]`, `indices = V[m]`; its 64-bit form (`Q = 0`, `elements = 8`, `tbl8`)
  has 8 indices and a 64-bit result, so the upper half of `V[d]` is zero;
* "TBL" and "TBX", `regs = len` from 1 to 4 (`len = UInt(len) + 1`): `table`
  the `len` registers from `n` (`tableByte`); `result = if is_tbl then
  Zeros() else V[d]`; `index = UInt(Elem[indices, i, 8]); if index < 16 *
  regs then Elem[result, i, 8] = Elem[table, index, 8]`;
* "UMULL", "UMULL2", "UMLAL", "UMLAL2": `part` 0, or 1 for the `2` forms,
  selects the lower or upper half of the sources: `element1 =
  Elem[operand1, e, 32]; element2 = Elem[operand2, e, 32]; product =
  element1 * element2` (unsigned, 64 bits), then `Elem[result, e, 64] =
  product` (UMULL) or `Elem[operand3, e, 64] + product` (UMLAL, `operand3 =
  V[d]`);
  with `size = 01` (`esize = 16`, `umullH`, `umlalH`), `part` 1 selects the
  upper 64 bits (`Vpart[n, part]`): `element1 = Elem[operand1, e, 16];
  element2 = Elem[operand2, e, 16]; product = element1 * element2` (unsigned,
  32 bits) for each of the 4 elements, then `Elem[result, e, 32] = product`
  (UMULL) or `Elem[operand3, e, 32] + product` (UMLAL, modulo `2 ^ 32`);
* "SMULL, SMULL2 (vector)", "SMLAL, SMLAL2 (vector)", with `size = 10`: the
  same with `U = 0`, so that each element is `SInt(Elem[operand, e, 32])` and
  the product is signed, 64 bits (`product = (element1 *
  element2)<2*esize-1:0>`), added modulo `2 ^ 64` (SMLAL); with `size = 01`
  (`esize = 16`, `smlalH`), `SInt` of 16-bit elements, their 32-bit products
  added modulo `2 ^ 32`;
* "SMULL, SMULL2 (by element)", "SMLAL, SMLAL2 (by element)", with `size = 10`
  and `Q = 0` (`smullE`, `smlalE`): as the vector forms, but for `element2 =
  SInt(Elem[operand2, index, 32])` in both lanes, with `operand2 = V[m]` (128
  bits), `index = UInt(H:L)` (0 to 3) and `m = UInt(M:Rm)`, any register;
* "MUL (vector)", "MLA (vector)", "MLS (vector)" (`.4s`): `product =
  (UInt(element1) * UInt(element2))<esize-1:0>`, and `Elem[result, e] =
  product`, `Elem[operand3, e] + product` or `Elem[operand3, e] - product`
  (`operand3 = V[d]`), modulo `2 ^ 32`;
* "SQDMULH (vector)" (`.4s`): `sqdmulhLane` in each lane, faulting if any
  would saturate;
* "UMIN" (`.4s`, and `.16b`: `uminB`): `Elem[result, e] = Min(UInt(element1),
  UInt(element2))`; "UMAX" (`.16b`, `umaxB`): the same with `Max` (DDI 0602, A64
  ISA XML 2026-09);
* "UADDW", "UADDW2" (`size = 00`, `esize = 8`): `operand1 = V[n]`, `operand2 =
  Vpart[m, part]` (`part` 1 for UADDW2, the upper 64 bits); `Elem[result, e, 16] =
  UInt(Elem[operand1, e, 16]) + UInt(Elem[operand2, e, 8])`, modulo `2 ^ 16`, for
  each of the 8 elements (DDI 0602, A64 ISA XML 2026-09);
* "MOVI", 8-bit (`op = 0`, `cmode = 1110`): `AdvSIMDExpandImm` replicates
  `a:b:c:d:e:f:g:h` to every byte (DDI 0602, A64 ISA XML 2026-09);
* "PMULL", "PMULL2" (`.1q`): `Elem[result, 0, 128] =
  PolynomialMult(Elem[operand1, part, 64], Elem[operand2, part, 64])`;
* "PMULL", "PMULL2" (`.8h`, `size = 00`: `esize = 8 << UInt(size)`,
  `datasize = 64`, `part = UInt(Q)`, `elements = 8`): `operand1 = Vpart[n,
  part, 64]; operand2 = Vpart[m, part, 64]; for e = 0 to 7: Elem[result, e,
  16] = PolynomialMult(Elem[operand1, e, 8], Elem[operand2, e, 8])`
  (`polyMul8`), `V[d, 128] = result`: byte `e` of the lower (`pmull`) or
  upper (`pmull2`) half of each source;
* "AESE": `AESSubBytes(AESShiftRows(operand1 EOR operand2))`; "AESD":
  `AESInvSubBytes(AESInvShiftRows(operand1 EOR operand2))`, with `operand1
  = V[d]`, `operand2 = V[n]`; "AESMC": `AESMixColumns(V[n])`; "AESIMC":
  `AESInvMixColumns(V[n])`;
* "SHA1C", "SHA1P", "SHA1M": `sha1Hash`; "SHA1H": `V[d] = ROL(V[n]<31:0>,
  30)` (the other bits zero); "SHA1SU0", "SHA1SU1": `sha1Su0`, `sha1Su1`;
* "SHA256H": `SHA256hash(V[d], V[n], V[m], TRUE)`; "SHA256H2":
  `SHA256hash(V[n], V[d], V[m], FALSE)`; "SHA256SU0", "SHA256SU1":
  `sha256Su0`, `sha256Su1`;
* "SHA512H", "SHA512H2", "SHA512SU0", "SHA512SU1": `sha512H`, `sha512H2`,
  `sha512Su0`, `sha512Su1`;
* "SM4E", "SM4EKEY" (A64 ISA XML 2025-12): `sm4E`, `sm4EKey`, four rounds of
  SM4's encryption of `V[d]` under the round keys `V[n]`, and of its key
  expansion from `V[n]` with the constants `V[m]`;
* "SM3SS1", "SM3TT1A", "SM3TT1B", "SM3TT2A", "SM3TT2B", "SM3PARTW1",
  "SM3PARTW2" (A64 ISA XML 2025-12): `sm3Ss1`, `sm3Tt1`, `sm3Tt2`,
  `sm3PartW1`, `sm3PartW2`, with `WjPrime`/`Wj = Vm[i*:32]` the word `i =
  UInt(imm2)` of `V[m]`;
* "EOR3": `Vn EOR Vm EOR Va`; "BCAX": `Vn EOR (Vm AND NOT(Va))`; "RAX1":
  `Elem[Vd, e, 64] = Elem[Vn, e, 64] EOR ROL(Elem[Vm, e, 64], 1)`; "XAR":
  `Elem[Vd, e, 64] = ROR(Elem[Vn, e, 64] EOR Elem[Vm, e, 64], imm6)`;
* SVE2's "XAR" (DDI 0602, "SVE Instructions"; 32-bit elements, `tszh:tszl =
  01:xx`): `rot = 2 *
  esize - UInt(tsize:imm3)`, from 1 to `esize`; `element1 = operand1[e*:esize];
  element2 = operand2[e*:esize]; result[e*:esize] = ROR(element1 XOR element2,
  rot)`, with `operand1 = Z[dn]`, `operand2 = Z[m]`, `Z[dn] = result`, on the
  four elements of the low 128 bits.

Immediates that are not encodable (an out-of-range shift, lane index or
EXT position) make the instruction fault. -/
def VOp.eval (s : State) : VOp → Option (VReg × BitVec 128)
  | .mov d n => some (d, s.v n)
  | .movi0 d => some (d, 0)
  | .moviB d imm => if imm < 256 then some (d, ofVBytes fun _ => BitVec.ofNat 8 imm) else none
  | .dup .s4 d n => let w := (s.gpr n).setWidth 32; some (d, ofVWords w w w w)
  | .dup .d2 d n => some (d, ofVDwords (s.gpr n) (s.gpr n))
  | .ins .s4 d i n => if i < 4 then some (d, setLane (s.v d) 32 i ((s.gpr n).setWidth 32)) else none
  | .ins .d2 d i n => if i < 2 then some (d, setLane (s.v d) 64 i (s.gpr n)) else none
  | .dup .b16 d n => let b := (s.gpr n).setWidth 8; some (d, ofVBytes fun _ => b)
  | .ins .b16 d i n => if i < 16 then some (d, setLane (s.v d) 8 i ((s.gpr n).setWidth 8)) else none
  | .dup .h8 d n => let h := (s.gpr n).setWidth 16; some (d, ofVHalves fun _ => h)
  | .ins .h8 d i n => if i < 8 then some (d, setLane (s.v d) 16 i ((s.gpr n).setWidth 16)) else none
  | .dupS d n i => if i < 4 then some (d, (vword (s.v n) i).setWidth 128) else none
  | .dupE a d n i =>
    if i < 128 / a.esize then
      some (d, a.map2 (fun w _ _ => (s.v n).extractLsb' (w * i) w) 0 0)
    else none
  | .insE a d i n j =>
    if i < 128 / a.esize ∧ j < 128 / a.esize then
      some (d, setLane (s.v d) a.esize i ((s.v n).extractLsb' (a.esize * j) a.esize))
    else none
  | .cmeq a d n m =>
    some (d, a.map2 (fun w x y => if x = y then BitVec.allOnes w else 0) (s.v n) (s.v m))
  | .cmp op a d n m =>
    some (d, a.map2 (fun w x y =>
      if op.test x y then BitVec.allOnes w else 0) (s.v n) (s.v m))
  | .bsel op d n m => some (d, op.eval (s.v d) (s.v n) (s.v m))
  | .logic op d n m =>
    let a := s.v n
    let b := s.v m
    some (d, match op with
      | .and => a &&& b | .orr => a ||| b | .eor => a ^^^ b | .bic => a &&& ~~~b
      | .orn => a ||| ~~~b)
  | .not d n => some (d, ~~~(s.v n))
  | .add a d n m => some (d, a.map2 (fun _ x y => x + y) (s.v n) (s.v m))
  | .sub a d n m => some (d, a.map2 (fun _ x y => x - y) (s.v n) (s.v m))
  | .addv a d n =>
    if a ≠ .d2 then some (d, BitVec.ofNat 128 (a.laneSum (s.v n) % 2 ^ a.esize)) else none
  | .uaddlv a d n =>
    if a ≠ .d2 then some (d, BitVec.ofNat 128 (a.laneSum (s.v n) % 2 ^ (2 * a.esize))) else none
  | .addv8 d n => some (d, BitVec.ofNat 128 (byteSum8 (s.v n) % 2 ^ 8))
  | .uaddlv8 d n => some (d, BitVec.ofNat 128 (byteSum8 (s.v n) % 2 ^ 16))
  | .cnt8 d n => some (d, ofVBytes fun i => if i < 8 then (vbyte (s.v n) i).cpop else 0)
  | .addpB d n m => some (d, ofVBytes fun i =>
      let x := if i < 8 then s.v n else s.v m
      vbyte x (2 * (i % 8)) + vbyte x (2 * (i % 8) + 1))
  | .cmtstB d n m =>
    some (d, VArr.b16.map2 (fun w x y => if x &&& y = 0 then 0 else BitVec.allOnes w) (s.v n) (s.v m))
  | .ushl a d n m => some (d, a.map2 (fun _ x y => ushlLane x y) (s.v n) (s.v m))
  | .shift op a d n sh =>
    if op.ok a.esize sh then some (d, a.map2 (fun w x y => op.eval sh w x y) (s.v d) (s.v n))
    else none
  | .ext d n m imm =>
    if imm < 16 then some (d, ((s.v m ++ s.v n) >>> (imm * 8)).extractLsb' 0 128) else none
  | .rev op d n => some (d, op.eval (s.v n))
  | .perm op a d n m => some (d, op.eval a (s.v n) (s.v m))
  | .tbl d n m => some (d, ofVBytes fun i =>
      let idx := (vbyte (s.v m) i).toNat
      if idx < 16 then vbyte (s.v n) idx else 0)
  | .tbl8 d n m => some (d, ofVBytes fun i =>
      let idx := (vbyte (s.v m) i).toNat
      if i < 8 ∧ idx < 16 then vbyte (s.v n) idx else 0)
  | .tblN x len d n m =>
    if 1 ≤ len ∧ len ≤ 4 then some (d, ofVBytes fun i =>
      let idx := (vbyte (s.v m) i).toNat
      if idx < 16 * len then tableByte s.v n idx else if x then vbyte (s.v d) i else 0)
    else none
  | .umull hi d n m =>
    let p := if hi then 2 else 0
    let prod (e : Nat) : BitVec 64 :=
      (vword (s.v n) (p + e)).setWidth 64 * (vword (s.v m) (p + e)).setWidth 64
    some (d, ofVDwords (prod 0) (prod 1))
  | .umlal hi d n m =>
    let p := if hi then 2 else 0
    let prod (e : Nat) : BitVec 64 :=
      (vword (s.v n) (p + e)).setWidth 64 * (vword (s.v m) (p + e)).setWidth 64
    some (d, ofVDwords (vdword (s.v d) 0 + prod 0) (vdword (s.v d) 1 + prod 1))
  | .umullH hi d n m =>
    let p := if hi then 4 else 0
    let prod (e : Nat) : BitVec 32 :=
      (vhalf (s.v n) (p + e)).setWidth 32 * (vhalf (s.v m) (p + e)).setWidth 32
    some (d, ofVWords (prod 0) (prod 1) (prod 2) (prod 3))
  | .umlalH hi d n m =>
    let p := if hi then 4 else 0
    let prod (e : Nat) : BitVec 32 :=
      (vhalf (s.v n) (p + e)).setWidth 32 * (vhalf (s.v m) (p + e)).setWidth 32
    some (d, ofVWords (vword (s.v d) 0 + prod 0) (vword (s.v d) 1 + prod 1)
      (vword (s.v d) 2 + prod 2) (vword (s.v d) 3 + prod 3))
  | .smull hi d n m =>
    let p := if hi then 2 else 0
    let prod (e : Nat) : BitVec 64 :=
      (vword (s.v n) (p + e)).signExtend 64 * (vword (s.v m) (p + e)).signExtend 64
    some (d, ofVDwords (prod 0) (prod 1))
  | .smlal hi d n m =>
    let p := if hi then 2 else 0
    let prod (e : Nat) : BitVec 64 :=
      (vword (s.v n) (p + e)).signExtend 64 * (vword (s.v m) (p + e)).signExtend 64
    some (d, ofVDwords (vdword (s.v d) 0 + prod 0) (vdword (s.v d) 1 + prod 1))
  | .smlalH hi d n m =>
    let p := if hi then 4 else 0
    let prod (e : Nat) : BitVec 32 :=
      (vhalf (s.v n) (p + e)).signExtend 32 * (vhalf (s.v m) (p + e)).signExtend 32
    some (d, ofVWords (vword (s.v d) 0 + prod 0) (vword (s.v d) 1 + prod 1)
      (vword (s.v d) 2 + prod 2) (vword (s.v d) 3 + prod 3))
  | .smullE d n m i =>
    let prod (e : Nat) : BitVec 64 :=
      (vword (s.v n) e).signExtend 64 * (vword (s.v m) i).signExtend 64
    if i < 4 then some (d, ofVDwords (prod 0) (prod 1)) else none
  | .smlalE d n m i =>
    let prod (e : Nat) : BitVec 64 :=
      (vword (s.v n) e).signExtend 64 * (vword (s.v m) i).signExtend 64
    if i < 4 then some (d, ofVDwords (vdword (s.v d) 0 + prod 0) (vdword (s.v d) 1 + prod 1))
    else none
  | .uaddw hi d n m =>
    let p := if hi then 8 else 0
    some (d, ofVHalves fun e => vhalf (s.v n) e + (vbyte (s.v m) (p + e)).setWidth 16)
  | .mul d n m => some (d, VArr.s4.map2 (fun _ x y => x * y) (s.v n) (s.v m))
  | .mla d n m => some (d, mapWords3 (fun a x y => a + x * y) (s.v d) (s.v n) (s.v m))
  | .mls d n m => some (d, mapWords3 (fun a x y => a - x * y) (s.v d) (s.v n) (s.v m))
  | .sqdmulh d n m =>
    let r (e : Nat) := sqdmulhLane (vword (s.v n) e) (vword (s.v m) e)
    match r 0, r 1, r 2, r 3 with
    | some w0, some w1, some w2, some w3 => some (d, ofVWords w0 w1 w2 w3)
    | _, _, _, _ => none
  | .umin d n m =>
    some (d, VArr.s4.map2 (fun _ x y => if x.toNat ≤ y.toNat then x else y) (s.v n) (s.v m))
  | .uminB d n m =>
    some (d, VArr.b16.map2 (fun _ x y => if x.toNat ≤ y.toNat then x else y) (s.v n) (s.v m))
  | .umaxB d n m =>
    some (d, VArr.b16.map2 (fun _ x y => if x.toNat ≤ y.toNat then y else x) (s.v n) (s.v m))
  | .mulH op d n m =>
    let r (e : Nat) := op.lane (vhalf (s.v d) e) (vhalf (s.v n) e) (vhalf (s.v m) e)
    if (List.range 8).all fun e => (r e).isSome then some (d, ofVHalves fun e => (r e).getD 0)
    else none
  | .mulHE op d n m i =>
    let r (e : Nat) := op.lane (vhalf (s.v d) e) (vhalf (s.v n) e) (vhalf (s.v m) i)
    if i < 8 ∧ m.index < 16 ∧ (List.range 8).all fun e => (r e).isSome then
      some (d, ofVHalves fun e => (r e).getD 0)
    else none
  | .pmull hi d n m =>
    let p := if hi then 1 else 0
    some (d, polyMul (vdword (s.v n) p) (vdword (s.v m) p))
  | .pmull8 hi d n m =>
    let p := if hi then 8 else 0
    some (d, ofVHalves fun e => polyMul8 (vbyte (s.v n) (p + e)) (vbyte (s.v m) (p + e)))
  | .aese d n => some (d, aesMapBytes aesSbox (aesShiftRows (s.v d ^^^ s.v n)))
  | .aesd d n => some (d, aesMapBytes aesInvSbox (aesInvShiftRows (s.v d ^^^ s.v n)))
  | .aesmc d n => some (d, aesMixColumns (s.v n))
  | .aesimc d n => some (d, aesInvMixColumns (s.v n))
  | .sha1 op d n m => some (d, sha1Hash op.f (s.v d) (vword (s.v n) 0) (s.v m))
  | .sha1h d n => some (d, ((vword (s.v n) 0).rotateLeft 30).setWidth 128)
  | .sha1su0 d n m => some (d, sha1Su0 (s.v d) (s.v n) (s.v m))
  | .sha1su1 d n => some (d, sha1Su1 (s.v d) (s.v n))
  | .sha256h d n m => some (d, sha256Hash (s.v d) (s.v n) (s.v m) true)
  | .sha256h2 d n m => some (d, sha256Hash (s.v n) (s.v d) (s.v m) false)
  | .sha256su0 d n => some (d, sha256Su0 (s.v d) (s.v n))
  | .sha256su1 d n m => some (d, sha256Su1 (s.v d) (s.v n) (s.v m))
  | .sha512h d n m => some (d, sha512H (s.v d) (s.v n) (s.v m))
  | .sha512h2 d n m => some (d, sha512H2 (s.v d) (s.v n) (s.v m))
  | .sha512su0 d n => some (d, sha512Su0 (s.v d) (s.v n))
  | .sha512su1 d n m => some (d, sha512Su1 (s.v d) (s.v n) (s.v m))
  | .sm4e d n => some (d, sm4E (s.v d) (s.v n))
  | .sm4ekey d n m => some (d, sm4EKey (s.v n) (s.v m))
  | .sm3ss1 d n m a => some (d, sm3Ss1 (s.v n) (s.v m) (s.v a))
  | .sm3tt op d n m i =>
    if i < 4 then
      some (d, match op with
        | .tt1a => sm3Tt1 false (s.v d) (s.v n) (vword (s.v m) i)
        | .tt1b => sm3Tt1 true (s.v d) (s.v n) (vword (s.v m) i)
        | .tt2a => sm3Tt2 false (s.v d) (s.v n) (vword (s.v m) i)
        | .tt2b => sm3Tt2 true (s.v d) (s.v n) (vword (s.v m) i))
    else none
  | .sm3partw1 d n m => some (d, sm3PartW1 (s.v d) (s.v n) (s.v m))
  | .sm3partw2 d n m => some (d, sm3PartW2 (s.v d) (s.v n) (s.v m))
  | .eor3 d n m a => some (d, s.v n ^^^ s.v m ^^^ s.v a)
  | .bcax d n m a => some (d, s.v n ^^^ (s.v m &&& ~~~(s.v a)))
  | .rax1 d n m => some (d, VArr.d2.map2 (fun _ x y => x ^^^ y.rotateLeft 1) (s.v n) (s.v m))
  | .xar d n m imm =>
    if imm < 64 then some (d, VArr.d2.map2 (fun _ x y => (x ^^^ y).rotateRight imm) (s.v n) (s.v m))
    else none
  | .xarS d m rot =>
    if 1 ≤ rot ∧ rot ≤ 32 then
      some (d, VArr.s4.map2 (fun _ x y => (x ^^^ y).rotateRight rot) (s.v d) (s.v m))
    else none

/-! ### Bitmask immediates

DDI 0487 J1.1 (shared pseudocode), `DecodeBitMasks(immN, imms, immr,
immediate, M)`, with `immediate = TRUE` (as "AND (immediate)" calls it) and
`M = 64`, of which only `wmask` is used:

```
len = HighestSetBit(immN:NOT(imms));
if len < 1 then UNDEFINED;
assert M >= (1 << len);
levels = ZeroExtend(Ones(len), 6);
if immediate && (imms AND levels) == levels then UNDEFINED;
S = UInt(imms AND levels);
R = UInt(immr AND levels);
esize = 1 << len;
welem = ZeroExtend(Ones(S + 1), esize);
wmask = Replicate(ROR(welem, R), M DIV esize);
```

`immN:NOT(imms)` is the 7-bit number `immN * 64 + (63 - imms)`;
`HighestSetBit` of it is `Nat.log2`, and `len < 1` is that number below 2.
`ROR(welem, R)` rotates within `esize` bits (`R < esize`, since `R ≤
levels`). Fields out of range (`immN` not a bit, `immr` or `imms` not six
bits) are not an encoding. -/

/-- Whether `N`, `immr`, `imms` encode a 64-bit bitmask immediate. -/
def decodeBitMaskValid (bitN immr imms : Nat) : Bool :=
  let v := bitN * 64 + (63 - imms)
  let levels := 2 ^ Nat.log2 v - 1
  bitN < 2 && immr < 64 && imms < 64 && 2 ≤ v && imms &&& levels != levels

/-- `DecodeBitMasks`' `wmask` for `M = 64` (meaningful when `decodeBitMaskValid`). -/
def decodeBitMask (bitN immr imms : Nat) : BitVec 64 :=
  let len := Nat.log2 (bitN * 64 + (63 - imms))
  let levels := 2 ^ len - 1
  let esize := 2 ^ len
  let welem := 2 ^ ((imms &&& levels) + 1) - 1
  let r := immr &&& levels
  let elem := (welem >>> r ||| welem <<< (esize - r)) % 2 ^ esize
  BitVec.ofNat 64 ((List.range (64 / esize)).foldl (fun acc k => acc ||| elem <<< (k * esize)) 0)

/-- Semantics, transcribing DDI 0487 C6.2:
* "ADD (shifted register)", "ADD (immediate)", "SUB (immediate)": the
  result of `AddWithCarry` (the flags are not set by these forms);
* "SUB (shifted register)": `AddWithCarry(operand1, NOT(operand2), '1')`,
  i.e. `n - m` modulo `2 ^ size` (the flags are not set by this form);
* "ADC": `(result, -) = AddWithCarry(operand1, operand2, PSTATE.C)`, and
  "SBC" the same with `operand2 = NOT(operand2)`: the result of
  `addWithCarry` (the low `size` bits of the sum), but the flags are not set
  (`setflags` is false for these forms); baseline A64. See Arm DDI 0487 C6.2
  and DDI 0596:
  https://developer.arm.com/documentation/ddi0596/2020-12/Base-Instructions/ADC--Add-with-Carry-
  https://developer.arm.com/documentation/ddi0596/2020-12/Base-Instructions/SBC--Subtract-with-Carry-;
* "CSEL": `if ConditionHolds(cond) then result = X[n, datasize] else
  result = X[m, datasize]; X[d, datasize] = result`, where for HS
  (`cond = '0010'`) `ConditionHolds` is `PSTATE.C == '1'` (DDI 0487 C6.2 and
  J1.3, `ConditionHolds`); the flags are not set. See
  https://developer.arm.com/documentation/ddi0596/2020-12/Base-Instructions/CSEL--Conditional-Select-;
  with another condition code (`cselc`), the same with `CondCode.holds`; with
  `m == 31` (`cselz`), `X(m)` is zero, and with `n == 31` (`cselZr`), `X(n)` is
  (DDI 0602, A64 ISA XML 2026-09);
* "CSINC" (`csinc`): `if ConditionHolds(condition) then result = X(n) else result
  = X(m) + 1`, the flags not set (DDI 0602, A64 ISA XML 2026-09);
* "CSNEG": `if ConditionHolds(cond) then result = X[n] else result =
  NOT(X[m]) + 1` (that is, `-X[m]`), the flags not set. See
  https://developer.arm.com/documentation/ddi0596/2020-12/Base-Instructions/CSNEG--Conditional-Select-Negation-;
* "CSINV" (`csinv`): `if ConditionHolds(cond) then result = X[n] else result =
  NOT(X[m])`, the flags not set (DDI 0487 C6.2). See
  https://developer.arm.com/documentation/ddi0596/2020-12/Base-Instructions/CSINV--Conditional-Select-Invert-;
* "CSET", 64-bit, the alias of "CSINC" with `Rn = Rm = '11111'` and the
  inverse of its condition in `cond`: `if ConditionHolds(cond) then result =
  X(n) else result = X(m) + 1`, so 0 or 1; the flags are not set (DDI 0602, A64
  ISA XML 2026-09);
* "CMN (immediate)", 64-bit, `sh = 0`, the alias of "ADDS (immediate)" with `Rd =
  '11111'`: `(result, nzcv) = AddWithCarry(X(n), ZeroExtend(imm), '0')`, the
  result not written (DDI 0602, A64 ISA XML 2026-09);
* "TST (shifted register)", the alias of "ANDS (shifted register)" with
  `Rd = '11111'` (the result is not written), no shift: `result = operand1
  AND operand2; PSTATE.<N,Z,C,V> = result<datasize-1>:IsZeroBit(result):'00'`. See
  https://developer.arm.com/documentation/ddi0596/2020-12/Base-Instructions/TST--shifted-register---Test--shifted-register---an-alias-of-ANDS--shifted-register--;
* "TST (immediate)", 64-bit, the alias of "ANDS (immediate)" (`sf = 1`, `opc =
  '11'`) with `Rd = '11111'` (the result is not written: `X[31]` is the zero
  register): `(imm, -) = DecodeBitMasks(N, imms, immr, TRUE)`; `result =
  operand1 AND operand2` with `operand1 = X(n)` and `operand2 = imm`;
  `PSTATE.[N,Z,C,V] = result[datasize-1]::IsZeroBit(result)::'00'` (DDI 0602,
  A64 ISA XML 2026-09); fields for which `DecodeBitMasks` is UNDEFINED fault,
  as for `andImm`;
* "SUBS (immediate)", 64-bit, `sh = 0`: `imm = Zeros(12)::imm12`; `operand1 =
  X(n)`; `operand2 = NOT ZeroExtend(imm)`; `(result, nzcv) =
  AddWithCarry(operand1, operand2, '1')`; `X(d) = result`; `PSTATE.[N,Z,C,V] =
  nzcv` (`n == 31` would be SP, which the model has no register for);
  "CMP (immediate)" is its alias and "CMP (shifted register)" that of "SUBS
  (shifted register)" (no shift: `operand2 = NOT X(m)`), each with `Rd =
  '11111'`: the result is not written, and the flags are `flagsAdd`'s (DDI
  0602, A64 ISA XML 2026-09). All are baseline A64 instructions;
* "ADD", "SUB" and "SUBS (immediate)" with `sh = 1` (`addImm12`, `subImm12`,
  `subsImm12`, and `cmpImm12`, the alias of the last with `Rd = '11111'`):
  `imm = imm12::Zeros(12)`, and otherwise as with `sh = 0`; and the 32-bit
  forms of "SUBS (immediate)" and "SUBS (shifted register)" (`subsImm32`,
  `cmpImm32`, `cmp32`): the same with `datasize = 32`;
* "ADD", "SUB", "ADDS" and "SUBS (shifted register)" with a shift (`addShift`,
  `subShift`, `addsShift`, `subsShift`, and `cmpShift`, the alias of the last with `Rd = '11111'`):
  `operand2 = ShiftReg(m, shift_type, shift_amount)` (`RegShift.eval`), and its
  complement for "SUB" and "SUBS"; for
  the 32-bit forms `imm6<5> = 1` is undefined, hence `sh < datasize`; "ADD" and "SUB
  (shifted register)", 64-bit, no shift, with `m == 31` (`addZr`, `subZr`): `X(m)`
  is zero (DDI 0602, A64 ISA XML 2026-09);
* "NEG (shifted register)", 64-bit, no shift (`neg`), the alias of "SUB (shifted
  register)" with `Rn = '11111'`: `operand1 = X(31)`, zero, `operand2 = NOT X(m)`,
  `(result, -) = AddWithCarry(operand1, operand2, '1')`, so `X(d) = -X(m)`, the
  flags not set (DDI 0602, A64 ISA XML 2026-09);
* "CCMP (register)": as "CCMP (immediate)", below, with `operand2 = X(m)`;
* "CCMP (immediate)": `if ConditionHolds(cond) then operand2 = NOT(imm5);
  (-, flags) = AddWithCarry(operand1, operand2, '1')` (the flags of
  `operand1 - imm5`), `else flags = nzcv`; `PSTATE.<N,Z,C,V> = flags`, with
  `imm5 < 32` and `nzcv` four bits (`nzcv<3>` is N). See
  https://developer.arm.com/documentation/ddi0596/2020-12/Base-Instructions/CCMP--immediate---Conditional-Compare--immediate--;
  All four are baseline A64 instructions.
* "ADRP" then "ADD (immediate)" into the same register (`adrSym`): ADRP's
  `base = PC[]; base<11:0> = Zeros(12); X[d, 64] = base + imm`, with `imm`
  the page offset the linker writes for the static's address `S`
  (`Page(S) - Page(P)`, `Page(x) = x` with bits 11:0 cleared: ELF for the
  Arm 64-bit Architecture, `R_AARCH64_ADR_PREL_PG_HI21`; Mach-O's
  `ARM64_RELOC_PAGE21`), so `X[d] = Page(S)`; then ADD's `X[d, 64] = X[d] +
  imm12`, with `imm12 = S<11:0>` (`R_AARCH64_ADD_ABS_LO12_NC`;
  `ARM64_RELOC_PAGEOFF12`): `X[d] = S`, the flags not set. A static beyond
  ADRP's range (±4 GB) does not link. See Arm DDI 0487 C6.2 and
  https://developer.arm.com/documentation/ddi0602/2025-09/Base-Instructions/ADRP--Form-PC-relative-address-to-4KB-page-
  https://github.com/ARM-software/abi-aa/blob/main/aaelf64/aaelf64.rst;
* "AND/ORR/EOR (shifted register)" and "BIC (shifted register)": the
  ROR forms use `operand2 = ShiftReg(m, SRType_ROR, shift_amount, datasize)`;
  BIC complements this rotated operand before AND. `imm6<5> = 1` is
  undefined for the 32-bit form, hence `sh < datasize`. These baseline
  instructions do not set flags. See Arm DDI 0487 C6.2 and DDI 0596:
  https://developer.arm.com/documentation/ddi0596/2020-12/Base-Instructions/EOR--shifted-register---Bitwise-Exclusive-OR--shifted-register--
  https://developer.arm.com/documentation/ddi0596/2020-12/Base-Instructions/BIC--shifted-register---Bitwise-Bit-Clear--shifted-register--;
* "AND (immediate)", 64-bit (`sf = 1`, `opc = '00'`): `(imm, -) =
  DecodeBitMasks(N, imms, immr, TRUE, 64); operand1 = X[n, 64]; result =
  operand1 AND imm; X[d, 64] = result` (`decodeBitMask`, above); an encoding for
  which `DecodeBitMasks` is UNDEFINED faults. `d` is never SP (the model has
  no register 31). The flags are not set (that is ANDS). A baseline A64
  instruction. See Arm DDI 0487 C6.2 and
  https://developer.arm.com/documentation/ddi0602/2025-09/Base-Instructions/AND--immediate---Bitwise-AND--immediate--
  https://developer.arm.com/documentation/ddi0602/2025-09/Shared-Pseudocode/aarch64-functions-bitmasks?lang=en#impl-aarch64.DecodeBitMasks.5;
* "AND (immediate)", 32-bit (`andImm32`): as the 64-bit form with `datasize =
  32`; `sf == '0' && N != '0'` is undefined, so `N` is 0, and `DecodeBitMasks`
  replicates the element (of at most 32 bits) to 32 bits, the low half of
  `decodeBitMask`; "ANDS (immediate)", 64-bit (`andsImm`): the result of "AND
  (immediate)", with the flags of `tstImm`; "ORR (immediate)", 64-bit
  (`orrImm`): `result = operand1 OR operand2`, with `operand2 = imm`; "EOR
  (immediate)", 64-bit (`eorImm`): the same with `XOR`; their 32-bit forms
  (`orrImm32`, `eorImm32`): with `datasize = 32`, as for `andImm32` (DDI 0602,
  A64 ISA XML 2026-09);
* "AND/ORR/EOR (shifted register)" with LSL and LSR (`logicShift`): as the ROR
  forms, with `RegShift.eval`; "BIC (shifted register)" with no shift (`bic`);
* "MOV (register)", 64-bit, the alias of "ORR (shifted register)" with `Rn =
  '11111'`, `shift = '00'`, `imm6 = '000000'`: `result = operand1 OR operand2`
  with `operand1 = X(31)`, zero, and `operand2 = X(m)`, so `X(d) = X(m)`, and
  zero for `m == 31` (`movZr`), the zero register; `mov32` is its 32-bit form; and
  "MOV (bitmask immediate)", 64-bit, the alias of "ORR (immediate)" with `Rn =
  '11111'`: `(imm, -) = DecodeBitMasks(N, imms, immr, TRUE)`, `result =
  operand1 OR operand2` with `operand1 = X(31)`, zero, and `operand2 = imm`,
  and `if d == 31 then SP() = result else X(d) = result`, where `d` is never SP
  here (the model has no register 31). Fields that are not an encoding fault,
  as for `andImm`. Neither sets the flags (DDI 0602, A64 ISA XML 2026-09);
* "ROR (immediate)" = "EXTR" with both sources `n`: `(n:n)<sh+size-1:sh>`,
  a rotation right by `sh`;
* "EXTR": `result = concat<lsb+datasize-1:lsb>` for `concat = X[n]:X[m]`,
  with `lsb = UInt(imms)`; `imms<5> = 1` is reserved for the 32-bit form,
  hence `lsb < datasize`. The flags are not set. See Arm DDI 0487 C6.2 and
  https://developer.arm.com/documentation/ddi0596/2020-12/Base-Instructions/EXTR--Extract-register-;
* "LSR (immediate)" = "UBFM": a logical shift right by `sh`;
* "LSL (immediate)" = "UBFM" with `immr = -sh MOD size`, `imms = size - 1 -
  sh`: a logical shift left by `sh` (the bits shifted out are lost, zeros
  shifted in);
* "ASR (immediate)" = "SBFM" with `immr = sh`, `imms = size - 1`: an
  arithmetic shift right by `sh`;
* "LSLV" and "LSRV": `operand2 = X(m)`; `X(d) = ShiftReg(n, shift_type,
  UInt(operand2) MOD datasize)`;
* "UBFX" = "UBFM" and "BFXIL" = "BFM", with `immr = lsb`, `imms = lsb + width -
  1`, so `imms >= immr`: DecodeBitMasks gives `wmask` a replicated mask that,
  rotated by `immr`, and `tmask` the low `width` bits, so that the low `width`
  bits of the result are bits `lsb + width - 1 : lsb` of `X(n)`, and the
  others zero (UBFM) or those of `X(d)` (BFM: `X(d) = (dst AND NOT tmask) OR
  (bot AND tmask)`);
* "MADD": `result = UInt(operand3) + (UInt(operand1) * UInt(operand2));
  X[d, destsize] = result<destsize-1:0>`, with `operand1 = X[n]`, `operand2
  = X[m]`, `operand3 = X[a]` at the operand size; "MUL" = "MADD" with `a` the
  zero register, so `operand3 = 0` (the flags are not set by either);
* "REV" (32- and 64-bit); "MOVZ": `imm` at bit `16 * hw` of zeros; "MOVN": its complement; "MOVK":
  `imm` into bits `16 * hw + 15 : 16 * hw` of the destination, the others
  unchanged (`hw < 2` for 32-bit, `hw < 4` for 64-bit);
* "LDR (immediate)": the loaded value is zero-extended; "STR (immediate)":
  the low `size` bits are stored;
* "LDR (immediate)" with `n == 31` (`ldrSp`): `address = SP[]`, then as
  above, `address + offset` with `offset = LSL(imm12, 3)`; `data = Mem[address,
  8]`; `X[t, 64] = data`; 32-bit (`ldrSp32`): `offset = LSL(imm12, 2)`, `data =
  Mem[address, 4]`, `X[t, 32] = data`, zero-extended (DDI 0602, A64 ISA XML
  2026-09);
* "STR (immediate)" with `n == 31` (`strSp`): the same address; `data =
  X[t, 64]`; `Mem[address, 8] = data`; 32-bit (`strSp32`): the address of
  `ldrSp32`; `data = X[t, 32]`; `Mem[address, 4] = data`;
* "LDRB (immediate)": `data = Mem[address, 1]; X[t, 32] = ZeroExtend(data,
  32)` (hence zero-extended to 64 bits); "STRB (immediate)": `data = X[t,
  8]; Mem[address, 1] = data`, the low byte of `t`, and with `n == 31`
  (`ldrbSp`, `strbSp`) `address = SP[] + offset`, with `offset = ZeroExtend(imm12)`;
* "LDRH (immediate)" and "STRH (immediate)", unsigned offset (`wback = FALSE`,
  `postindex = FALSE`): `offset = LSL(ZeroExtend(imm12), 1)`; `address = X(n) +
  offset`; LDRH: `data = Mem{16}(address)`, `X{32}(t) = ZeroExtend{32}(data)`
  (hence zero-extended to 64 bits); STRH: `data = X{16}(t)`,
  `Mem{16}(address) = data`, the low halfword of `t`; "LDURH": as LDRH, but
  `offset = SignExtend(imm9)`, any byte offset from -256 to 255 (DDI 0602, A64
  ISA XML 2026-09). All are baseline A64 instructions;
* "LDURB", "LDURH", "LDUR" (`ldur`) and "STURB", "STURH", "STUR" (`stur`): as
  the unsigned-offset forms, but `offset = SignExtend(imm9)`; "LDRB", "LDRH",
  "LDR (register)" (`ldrR`) and "STRB", "STRH", "STR (register)" (`strR`): the
  same at the address `addrR`;
* "LDRSH (immediate)", unsigned offset, and "LDRSH (register)", 64-bit (`opc =
  '10'`, `regsize = 64`): the addresses of `ldrh` and of `ldrR` for a halfword,
  scaled (`S = '1'`, `option = '011'`); `data = Mem{16}(address)`; `X{64}(t) =
  SignExtend{64}(data)` (DDI 0602, A64 ISA XML 2026-09);
* "LDRB", "LDRH" and "LDR (immediate)", post-index (`wback = TRUE`, `postindex
  = TRUE`, `ldrPost`): `address = X(n)`; `data = Mem(address)`; `X(t) =
  ZeroExtend(data)`; `X(n) = address + offset`, with `offset =
  SignExtend(imm9)`, only the non-negative ones. With `n == t` it is
  CONSTRAINED UNPREDICTABLE (`Unpredictable_WBOVERLAPLD`), so it faults. "STRB",
  "STRH" and "STR (immediate)", post-index (`strPost`): `Mem(address) = X(t)`, then
  the same write of `X(n)`; with `n == t` it is CONSTRAINED UNPREDICTABLE
  (`Unpredictable_WBOVERLAPST`: the value stored may be UNKNOWN), so it faults (DDI
  0602, A64 ISA XML 2026-09);
* "LDP" and "STP", 64-bit (`opc = '10'`, `scale = 3`), signed offset
  (`wback = FALSE`, `postindex = FALSE`): `offset = LSL(SignExtend(imm7,
  64), scale)`, only the non-negative ones (`imm7 < 64`, so `off = 8 *
  imm7 ≤ 504`); `address = X[n, 64] + offset`; `dbytes = 8`. STP:
  `Mem[address, dbytes] = X[t, 64]; Mem[address + dbytes, dbytes] = X[t2,
  64]`. LDP: `data1 = Mem[address, dbytes]; data2 = Mem[address + dbytes,
  dbytes]; X[t, 64] = data1; X[t2, 64] = data2`. An LDP with `t == t2` is
  CONSTRAINED UNPREDICTABLE (`Unpredictable_LDPOVERLAP`: UNKNOWN values,
  UNDEFINED or a NOP), so it faults. Without writeback, `t` or `t2` may be
  `n`: the address is computed before either is written. Both are baseline
  A64 instructions. See Arm DDI 0487 C6.2 "LDP", "STP" and
  https://developer.arm.com/documentation/ddi0602/2025-09/Base-Instructions/LDP--Load-pair-of-registers-
  https://developer.arm.com/documentation/ddi0602/2025-09/Base-Instructions/STP--Store-pair-of-registers-;
* "LDP" and "STP", 32-bit (`opc = '00'`, `scale = 2`), signed offset (`ldp32`,
  `stp32`): the same with `datasize = 32`, so `off = 4 * imm7 ≤ 252` and
  `dbytes = 4`; LDP: `X[t, 32] = data1; X[t2, 32] = data2`, each zero-extended;
  STP stores `X[t, 32]` and `X[t2, 32]`, the low words (DDI 0602, A64 ISA XML
  2026-09);
* "LDP", 64-bit, with `n == 31` (`ldpSp`): the same with `address = SP[] +
  offset`; "LDP", 64-bit, post-index (`wback = TRUE`, `postindex = TRUE`,
  `ldpPost`): `address = X(n)`, the same loads, then `X(n) = address + offset`,
  only the non-negative ones. With `t == n` or `t2 == n` it is CONSTRAINED
  UNPREDICTABLE (`Unpredictable_WBOVERLAPLD`), so it faults, as with `t == t2`
  (DDI 0602, A64 ISA XML 2026-09);
* "STR (immediate)", 64-bit, and "STP", 64-bit, with `t == 31` (and `t2 ==
  31`), `strz` and `stpz`: as above, with `data = X[t, 64]`, which is zero:
  the shared pseudocode's getter `X[n, width]` returns `_R[n]` for `n != 31`
  and `Zeros(width)` for `n == 31` (DDI 0487 J1.3, `X[]`). Only the base,
  `Rn`, names the stack pointer when it is 31 (`if n == 31 then address =
  SP[]`); the data registers `Rt` and `Rt2` are read with `X[]`. So `strz`
  stores 8 zero bytes at `X[n, 64] + offset`, and `stpz` 8 zero bytes at
  `address` and 8 at `address + 8`;
* an AdvSIMD or cryptographic instruction: `VOp.eval`;
* "LDR (immediate, SIMD&FP)", "STR (immediate, SIMD&FP)" (128-bit, unsigned
  offset: `offset = LSL(imm12, 4)`): `V[t] = Mem[address, 16]` and
  `Mem[address, 16] = V[t]`; "LDUR (SIMD&FP)", 128-bit (`size = '00'`, `opc =
  '11'`): the same load, with `offset = SignExtend(imm9)` (DDI 0602, A64 ISA
  XML 2026-09); "STUR (SIMD&FP)", 128-bit (`sturq`): the same store; "LDR
  (immediate, SIMD&FP)", 64-bit, unsigned offset (`ldrd`: `offset = LSL(imm12,
  3)`): `V{64}(t) = Mem{64}(address)`, the other bits of `V[t]` zero;
* "UMOV": `X[d, datasize] = ZeroExtend(Elem[V[n], index, esize], datasize)`,
  with `esize = datasize` (32 or 64), or `esize` 16 or 8 and `datasize = 32`
  (`umovH`, `umovB`: DDI 0602, A64 ISA XML 2026-09). -/
def exec : Instr → State → Option State
  | .add sz d n m, s => some (s.write sz d (s.read sz n + s.read sz m))
  | .sub sz d n m, s => some (s.write sz d (s.read sz n - s.read sz m))
  | .adds sz d n m, s => some (s.addWithCarry sz d (s.read sz n) (s.read sz m) false)
  | .adcs sz d n m, s => some (s.addWithCarry sz d (s.read sz n) (s.read sz m) s.c)
  | .subs sz d n m, s => some (s.addWithCarry sz d (s.read sz n) (~~~s.read sz m) true)
  | .sbcs sz d n m, s => some (s.addWithCarry sz d (s.read sz n) (~~~s.read sz m) s.c)
  | .adc sz d n m, s =>
    some (s.write sz d (s.read sz n + s.read sz m + BitVec.ofNat sz.bits s.c.toNat))
  | .sbc sz d n m, s =>
    some (s.write sz d (s.read sz n + ~~~s.read sz m + BitVec.ofNat sz.bits s.c.toNat))
  | .csel sz d n m, s => some (s.write sz d (if s.c then s.read sz n else s.read sz m))
  | .tst sz n m, s =>
    some { s with
      nf := (s.read sz n &&& s.read sz m).msb
      zf := decide ((s.read sz n &&& s.read sz m) = 0)
      c := false
      vf := false }
  | .tstImm n bitN immr imms, s =>
    if decodeBitMaskValid bitN immr imms then
      some { s with
        nf := (s.read .x n &&& decodeBitMask bitN immr imms).msb
        zf := decide ((s.read .x n &&& decodeBitMask bitN immr imms) = 0)
        c := false
        vf := false }
    else none
  | .cmp n m, s => some (s.flagsAdd (s.read .x n) (~~~s.read .x m) true)
  | .cmpImm n imm, s =>
    if imm < 4096 then some (s.flagsAdd (s.read .x n) (~~~(BitVec.ofNat 64 imm)) true) else none
  | .cmnImm n imm, s =>
    if imm < 4096 then some (s.flagsAdd (s.read .x n) (BitVec.ofNat 64 imm) false) else none
  | .subsImm d n imm, s =>
    if imm < 4096 then some (s.addWithCarry .x d (s.read .x n) (~~~(BitVec.ofNat 64 imm)) true)
    else none
  | .ccmp sz n imm nzcv cond, s =>
    if imm < 32 ∧ nzcv < 16 then
      some (if cond.holds s then s.flagsAdd (s.read sz n) (~~~(BitVec.ofNat sz.bits imm)) true
        else { s with
          nf := nzcv.testBit 3
          zf := nzcv.testBit 2
          c := nzcv.testBit 1
          vf := nzcv.testBit 0 })
    else none
  | .ccmpR sz n m nzcv cond, s =>
    if nzcv < 16 then
      some (if cond.holds s then s.flagsAdd (s.read sz n) (~~~s.read sz m) true
        else { s with
          nf := nzcv.testBit 3
          zf := nzcv.testBit 2
          c := nzcv.testBit 1
          vf := nzcv.testBit 0 })
    else none
  | .cmp32 n m, s => some (s.flagsAdd (s.read .w n) (~~~s.read .w m) true)
  | .cmpImm32 n imm, s =>
    if imm < 4096 then some (s.flagsAdd (s.read .w n) (~~~(BitVec.ofNat 32 imm)) true) else none
  | .subsImm32 d n imm, s =>
    if imm < 4096 then some (s.addWithCarry .w d (s.read .w n) (~~~(BitVec.ofNat 32 imm)) true)
    else none
  | .cmpImm12 sz n imm, s =>
    if imm < 4096 then
      some (s.flagsAdd (s.read sz n) (~~~(BitVec.ofNat sz.bits (imm * 4096))) true)
    else none
  | .subsImm12 sz d n imm, s =>
    if imm < 4096 then
      some (s.addWithCarry sz d (s.read sz n) (~~~(BitVec.ofNat sz.bits (imm * 4096))) true)
    else none
  | .addImm12 sz d n imm, s =>
    if imm < 4096 then some (s.write sz d (s.read sz n + BitVec.ofNat _ (imm * 4096))) else none
  | .subImm12 sz d n imm, s =>
    if imm < 4096 then some (s.write sz d (s.read sz n - BitVec.ofNat _ (imm * 4096))) else none
  | .addShift st sz d n m sh, s =>
    if sh < sz.bits then some (s.write sz d (s.read sz n + st.eval (s.read sz m) sh)) else none
  | .subShift st sz d n m sh, s =>
    if sh < sz.bits then some (s.write sz d (s.read sz n - st.eval (s.read sz m) sh)) else none
  | .neg d m, s => some (s.write .x d (-s.read .x m))
  | .neg32 d m, s => some (s.write .w d (-s.read .w m))
  | .addsShift st sz d n m sh, s =>
    if sh < sz.bits then some (s.addWithCarry sz d (s.read sz n) (st.eval (s.read sz m) sh) false)
    else none
  | .cmpShift st sz n m sh, s =>
    if sh < sz.bits then some (s.flagsAdd (s.read sz n) (~~~(st.eval (s.read sz m) sh)) true) else none
  | .subsShift st sz d n m sh, s =>
    if sh < sz.bits then some (s.addWithCarry sz d (s.read sz n) (~~~(st.eval (s.read sz m) sh)) true)
    else none
  | .addZr d n, s => some (s.write .x d (s.read .x n + 0))
  | .subZr d n, s => some (s.write .x d (s.read .x n - 0))
  | .cselc sz d n m cond, s => some (s.write sz d (if cond.holds s then s.read sz n else s.read sz m))
  | .cselz d n cond, s => some (s.write .x d (if cond.holds s then s.read .x n else 0))
  | .cselZr d m cond, s => some (s.write .x d (if cond.holds s then 0 else s.read .x m))
  | .csinc sz d n m cond, s => some (s.write sz d (if cond.holds s then s.read sz n else s.read sz m + 1))
  | .csneg sz d n m cond, s => some (s.write sz d (if cond.holds s then s.read sz n else -s.read sz m))
  | .csinv sz d n m cond, s => some (s.write sz d (if cond.holds s then s.read sz n else ~~~s.read sz m))
  | .cset d cond, s => some (s.write .x d (if cond.holds s then 1 else 0))
  | .adrSym d name, s => some (s.write .x d (s.syms name))
  | .addImm sz d n imm, s =>
    if imm < 4096 then some (s.write sz d (s.read sz n + BitVec.ofNat _ imm)) else none
  | .subImm sz d n imm, s =>
    if imm < 4096 then some (s.write sz d (s.read sz n - BitVec.ofNat _ imm)) else none
  | .logic op sz d n m, s =>
    let a := s.read sz n
    let b := s.read sz m
    some (s.write sz d (match op with | .and => a &&& b | .orr => a ||| b | .eor => a ^^^ b))
  | .logicRor op sz d n m sh, s =>
    if sh < sz.bits then
      let a := s.read sz n
      let b := (s.read sz m).rotateRight sh
      some (s.write sz d (match op with | .and => a &&& b | .orr => a ||| b | .eor => a ^^^ b))
    else none
  | .bicRor sz d n m sh, s =>
    if sh < sz.bits then
      some (s.write sz d (s.read sz n &&& ~~~((s.read sz m).rotateRight sh)))
    else none
  | .logicShift op st sz d n m sh, s =>
    if sh < sz.bits then
      let a := s.read sz n
      let b := st.eval (s.read sz m) sh
      some (s.write sz d (match op with | .and => a &&& b | .orr => a ||| b | .eor => a ^^^ b))
    else none
  | .bic sz d n m, s => some (s.write sz d (s.read sz n &&& ~~~s.read sz m))
  | .andImm d n bitN immr imms, s =>
    if decodeBitMaskValid bitN immr imms then
      some (s.write .x d (s.read .x n &&& decodeBitMask bitN immr imms))
    else none
  | .andImm32 d n immr imms, s =>
    if decodeBitMaskValid 0 immr imms then
      some (s.write .w d (s.read .w n &&& (decodeBitMask 0 immr imms).setWidth 32))
    else none
  | .andsImm d n bitN immr imms, s =>
    if decodeBitMaskValid bitN immr imms then
      some { s.write .x d (s.read .x n &&& decodeBitMask bitN immr imms) with
        nf := (s.read .x n &&& decodeBitMask bitN immr imms).msb
        zf := decide ((s.read .x n &&& decodeBitMask bitN immr imms) = 0)
        c := false
        vf := false }
    else none
  | .orrImm d n bitN immr imms, s =>
    if decodeBitMaskValid bitN immr imms then
      some (s.write .x d (s.read .x n ||| decodeBitMask bitN immr imms))
    else none
  | .orrImm32 d n immr imms, s =>
    if decodeBitMaskValid 0 immr imms then
      some (s.write .w d (s.read .w n ||| (decodeBitMask 0 immr imms).setWidth 32))
    else none
  | .eorImm d n bitN immr imms, s =>
    if decodeBitMaskValid bitN immr imms then
      some (s.write .x d (s.read .x n ^^^ decodeBitMask bitN immr imms))
    else none
  | .eorImm32 d n immr imms, s =>
    if decodeBitMaskValid 0 immr imms then
      some (s.write .w d (s.read .w n ^^^ (decodeBitMask 0 immr imms).setWidth 32))
    else none
  | .mov d n, s => some (s.write .x d (s.read .x n))
  | .mov32 d n, s => some (s.write .w d (s.read .w n))
  | .movZr d, s => some (s.write .x d 0)
  | .movBitmask d bitN immr imms, s =>
    if decodeBitMaskValid bitN immr imms then some (s.write .x d (decodeBitMask bitN immr imms))
    else none
  | .ror sz d n sh, s =>
    if sh < sz.bits then some (s.write sz d ((s.read sz n).rotateRight sh)) else none
  | .extr sz d n m lsb, s =>
    if lsb < sz.bits then
      some (s.write sz d ((s.read sz n ++ s.read sz m).extractLsb' lsb sz.bits))
    else none
  | .lsr sz d n sh, s =>
    if sh < sz.bits then some (s.write sz d (s.read sz n >>> sh)) else none
  | .lsl sz d n sh, s =>
    if sh < sz.bits then some (s.write sz d (s.read sz n <<< sh)) else none
  | .asr sz d n sh, s =>
    if sh < sz.bits then some (s.write sz d ((s.read sz n).sshiftRight sh)) else none
  | .shiftv st sz d n m, s =>
    some (s.write sz d (st.eval (s.read sz n) ((s.read sz m).toNat % sz.bits)))
  | .ubfx d n lsb width, s =>
    if 1 ≤ width ∧ lsb + width ≤ 64 then
      some (s.write .x d (((s.read .x n).extractLsb' lsb width).setWidth 64))
    else none
  | .bfxil d n lsb width, s =>
    if 1 ≤ width ∧ lsb + width ≤ 64 then
      some (s.write .x d ((s.read .x d >>> width) <<< width |||
        ((s.read .x n).extractLsb' lsb width).setWidth 64))
    else none
  | .madd sz d n m a, s => some (s.write sz d (s.read sz a + s.read sz n * s.read sz m))
  | .mul sz d n m, s => some (s.write sz d (s.read sz n * s.read sz m))
  -- DDI 0487 C6.2, UMULH: UInt(X[n]) * UInt(X[m]), bits 127:64.
  | .umulh d n m, s =>
    some (s.write .x d (BitVec.ofNat 64 ((s.gpr n).toNat * (s.gpr m).toNat / 2 ^ 64)))
  -- DDI 0487 C6.2, SMULH: SInt(X[n]) * SInt(X[m]), bits 127:64 (`Int` division by a
  -- positive number rounds down).
  | .smulh d n m, s =>
    some (s.write .x d (BitVec.ofInt 64 ((s.gpr n).toInt * (s.gpr m).toInt / 2 ^ 64)))
  -- DDI 0602 (A64 ISA XML 2025-12), UMADDL: operand1 = X(n)<31:0>,
  -- operand2 = X(m)<31:0>, operand3 = X(a); result = UInt(operand3) +
  -- UInt(operand1) * UInt(operand2); X(d) = result<63:0>. UMULL is UMADDL
  -- with Ra = XZR (operand3 = 0).
  | .umaddl d n m a, s =>
    some (s.write .x d (s.gpr a + (s.read .w n).setWidth 64 * (s.read .w m).setWidth 64))
  | .umull d n m, s =>
    some (s.write .x d ((s.read .w n).setWidth 64 * (s.read .w m).setWidth 64))
  -- DDI 0487 C6.2, CLZ: result = CountLeadingZeroBits(X[n, datasize]);
  -- X[d, datasize] = result<datasize-1:0>. CountLeadingZeroBits(x) is
  -- N - (HighestSetBit(x) + 1) (J1, shared pseudocode), `BitVec.clz`.
  | .clz sz d n, s => some (s.write sz d (s.read sz n).clz)
  -- DDI 0487 C6.2, RBIT: for i = 0 to datasize-1,
  -- result<datasize-1-i> = operand<i>; `BitVec.reverse`.
  | .rbit sz d n, s => some (s.write sz d (s.read sz n).reverse)
  | .rev32 d n, s => some (s.write .w d (rev32 (s.read .w n)))
  | .rev d n, s => some (s.write .x d (rev64 (s.read .x n)))
  | .movz sz d imm hw, s =>
    if 16 * hw < sz.bits then some (s.write sz d (imm.setWidth sz.bits <<< (16 * hw))) else none
  -- DDI 0487 C6.2, MOVN: result = Zeros(datasize); result<pos+15:pos> =
  -- imm16 (pos = 16 * hw); result = NOT(result); X[d] = result.
  | .movn sz d imm hw, s =>
    if 16 * hw < sz.bits then some (s.write sz d (~~~(imm.setWidth sz.bits <<< (16 * hw)))) else none
  | .movk sz d imm hw, s =>
    if 16 * hw < sz.bits then
      let mask : BitVec sz.bits := (0xFFFF : BitVec sz.bits) <<< (16 * hw)
      some (s.write sz d ((s.read sz d &&& ~~~mask) ||| (imm.setWidth sz.bits <<< (16 * hw))))
    else none
  | .ldr sz t n off, s =>
    (addr s sz.bytes n off).bind fun a =>
      (s.load a sz.bytes).map fun v => s.write sz t (v.setWidth sz.bits)
  | .str sz t n off, s =>
    (addr s sz.bytes n off).bind fun a => s.store a sz.bytes ((s.read sz t).setWidth (8 * sz.bytes))
  | .strz n off, s => (addr s 8 n off).bind fun a => s.store a 8 0
  | .ldrb t n off, s =>
    (addr s 1 n off).bind fun a => (s.load a 1).map fun v => s.write .w t (v.setWidth 32)
  | .strb t n off, s =>
    (addr s 1 n off).bind fun a => s.store a 1 ((s.read .w t).setWidth 8)
  | .ldrh t n off, s =>
    (addr s 2 n off).bind fun a => (s.load a 2).map fun v => s.write .w t (v.setWidth 32)
  | .strh t n off, s =>
    (addr s 2 n off).bind fun a => s.store a 2 ((s.read .w t).setWidth 16)
  | .ldurh t n imm9, s =>
    (s.load (s.gpr n + imm9.signExtend 64) 2).map fun v => s.write .w t (v.setWidth 32)
  | .ldur ms t n imm9, s =>
    (s.load (s.gpr n + imm9.signExtend 64) ms.bytes).map fun v => s.write .x t (v.setWidth 64)
  | .stur ms t n imm9, s =>
    s.store (s.gpr n + imm9.signExtend 64) ms.bytes ((s.read .x t).setWidth (8 * ms.bytes))
  | .ldrR ms t n m scaled, s =>
    (s.load (addrR s ms n m scaled) ms.bytes).map fun v => s.write .x t (v.setWidth 64)
  | .strR ms t n m scaled, s =>
    s.store (addrR s ms n m scaled) ms.bytes ((s.read .x t).setWidth (8 * ms.bytes))
  | .ldrsh t n off, s =>
    (addr s 2 n off).bind fun a => (s.load a 2).map fun v => s.write .x t (v.signExtend 64)
  | .ldrshR t n m, s =>
    (s.load (addrR s .h n m true) 2).map fun v => s.write .x t (v.signExtend 64)
  | .ldrPost ms t n off, s =>
    if t ≠ n ∧ off < 256 then
      (s.load (s.gpr n) ms.bytes).map fun v =>
        (s.write .x t (v.setWidth 64)).write .x n (s.gpr n + BitVec.ofNat 64 off)
    else none
  | .strPost ms t n off, s =>
    if t ≠ n ∧ off < 256 then
      (s.store (s.gpr n) ms.bytes ((s.read .x t).setWidth (8 * ms.bytes))).map fun s' =>
        s'.write .x n (s.gpr n + BitVec.ofNat 64 off)
    else none
  | .ldp t1 t2 n off, s =>
    if t1 ≠ t2 ∧ off % 8 = 0 ∧ off ≤ 504 then
      let a := s.gpr n + BitVec.ofNat 64 off
      (s.load a 8).bind fun v₁ => (s.load (a + 8) 8).map fun v₂ =>
        (s.write .x t1 (v₁.setWidth 64)).write .x t2 (v₂.setWidth 64)
    else none
  | .ldp32 t1 t2 n off, s =>
    if t1 ≠ t2 ∧ off % 4 = 0 ∧ off ≤ 252 then
      let a := s.gpr n + BitVec.ofNat 64 off
      (s.load a 4).bind fun v₁ => (s.load (a + 4) 4).map fun v₂ =>
        (s.write .x t1 (v₁.setWidth 64)).write .x t2 (v₂.setWidth 64)
    else none
  | .ldpPost t1 t2 n off, s =>
    if t1 ≠ t2 ∧ t1 ≠ n ∧ t2 ≠ n ∧ off % 8 = 0 ∧ off ≤ 504 then
      let a := s.gpr n
      (s.load a 8).bind fun v₁ => (s.load (a + 8) 8).map fun v₂ =>
        ((s.write .x t1 (v₁.setWidth 64)).write .x t2 (v₂.setWidth 64)).write .x n
          (a + BitVec.ofNat 64 off)
    else none
  | .stp t1 t2 n off, s =>
    if off % 8 = 0 ∧ off ≤ 504 then
      let a := s.gpr n + BitVec.ofNat 64 off
      (s.store a 8 ((s.read .x t1).setWidth 64)).bind fun s' =>
        s'.store (a + 8) 8 ((s.read .x t2).setWidth 64)
    else none
  | .stp32 t1 t2 n off, s =>
    if off % 4 = 0 ∧ off ≤ 252 then
      let a := s.gpr n + BitVec.ofNat 64 off
      (s.store a 4 ((s.read .x t1).setWidth 32)).bind fun s' =>
        s'.store (a + 4) 4 ((s.read .x t2).setWidth 32)
    else none
  | .stpz n off, s =>
    if off % 8 = 0 ∧ off ≤ 504 then
      let a := s.gpr n + BitVec.ofNat 64 off
      (s.store a 8 0).bind fun s' => s'.store (a + 8) 8 0
    else none
  | .ldrSp t off, s =>
    if off % 8 = 0 ∧ off < 32768 then
      (s.load (s.sp + BitVec.ofNat 64 off) 8).map fun v => s.write .x t (v.setWidth 64)
    else none
  | .ldrSp32 t off, s =>
    if off % 4 = 0 ∧ off < 16384 then
      (s.load (s.sp + BitVec.ofNat 64 off) 4).map fun v => s.write .x t (v.setWidth 64)
    else none
  | .ldrbSp t off, s =>
    if off < 4096 then
      (s.load (s.sp + BitVec.ofNat 64 off) 1).map fun v => s.write .x t (v.setWidth 64)
    else none
  | .ldpSp t1 t2 off, s =>
    if t1 ≠ t2 ∧ off % 8 = 0 ∧ off ≤ 504 then
      let a := s.sp + BitVec.ofNat 64 off
      (s.load a 8).bind fun v₁ => (s.load (a + 8) 8).map fun v₂ =>
        (s.write .x t1 (v₁.setWidth 64)).write .x t2 (v₂.setWidth 64)
    else none
  | .strSp t off, s =>
    if off % 8 = 0 ∧ off < 32768 then
      s.store (s.sp + BitVec.ofNat 64 off) 8 ((s.read .x t).setWidth 64)
    else none
  | .strSp32 t off, s =>
    if off % 4 = 0 ∧ off < 16384 then
      s.store (s.sp + BitVec.ofNat 64 off) 4 ((s.read .x t).setWidth 32)
    else none
  | .strbSp t off, s =>
    if off < 4096 then s.store (s.sp + BitVec.ofNat 64 off) 1 ((s.read .x t).setWidth 8) else none
  | .addSp d imm, s =>
    if imm < 4096 then some (s.write .x d (s.sp + BitVec.ofNat 64 imm)) else none
  | .subSp d imm, s =>
    if imm < 4096 then some (s.write .x d (s.sp - BitVec.ofNat 64 imm)) else none
  | .vop op, s => (op.eval s).map fun (d, x) => s.setV d x
  | .ldrq t n off, s => (addr s 16 n off).bind fun a => (s.load a 16).map fun x => s.setV t x
  | .ldurq t n imm9, s => (s.load (s.gpr n + imm9.signExtend 64) 16).map fun x => s.setV t x
  | .strq t n off, s => (addr s 16 n off).bind fun a => s.store a 16 (s.v t)
  | .sturq t n imm9, s => s.store (s.gpr n + imm9.signExtend 64) 16 (s.v t)
  | .ldrd t n off, s =>
    (addr s 8 n off).bind fun a => (s.load a 8).map fun x => s.setV t (x.setWidth 128)
  -- DDI 0602 2026-09, "LDR (immediate, SIMD&FP)" (`ldr_imm_fpsimd.xml`), 64-bit
  -- (`size = '11'`, `opc = '01'`), post-index: `address = X(n)`, `V{64}(t) =
  -- Mem{64}(address)`, then `X(n) = address + SignExtend(imm9)`, only the
  -- non-negative ones. "LDR (register, SIMD&FP)" and "STR (register, SIMD&FP)"
  -- (`ldr_reg_fpsimd.xml`, `str_reg_fpsimd.xml`), 64-bit, `option = '011'` (`LSL`):
  -- the same load, and `Mem{64}(address) = V{64}(t)`, at the address `addrR`, where
  -- `X(m)` is zero for `m == 31` (`strdZr`).
  | .ldrdPost t n off, s =>
    if off < 256 then
      (s.load (s.gpr n) 8).map fun x =>
        (s.setV t (x.setWidth 128)).write .x n (s.gpr n + BitVec.ofNat 64 off)
    else none
  | .ldrdR t n m scaled, s => (s.load (addrR s .x n m scaled) 8).map fun x => s.setV t (x.setWidth 128)
  | .strdR t n m scaled, s => s.store (addrR s .x n m scaled) 8 ((s.v t).setWidth 64)
  | .strdZr t n, s => s.store (s.gpr n) 8 ((s.v t).setWidth 64)
  -- DDI 0487 C7.2, "LDP (SIMD&FP)", signed offset, `opc = '10'` (scale 4,
  -- datasize 128): `address = X[n] + SignExtend(imm7) << 4`, then
  -- `data1 = Mem[address, 16]`, `data2 = Mem[address + 16, 16]`,
  -- `V[t] = data1`, `V[t2] = data2`. `t = t2` is CONSTRAINED UNPREDICTABLE
  -- (`Unpredictable_LDPOVERLAP`), so it faults.
  | .ldpq t1 t2 n off, s =>
    if t1 ≠ t2 ∧ off % 16 = 0 ∧ off ≤ 1008 then
      let a := s.gpr n + BitVec.ofNat 64 off
      (s.load a 16).bind fun x₁ => (s.load (a + 16) 16).map fun x₂ => (s.setV t1 x₁).setV t2 x₂
    else none
  -- DDI 0487 C7.2, "STP (SIMD&FP)", signed offset, as for `ldpq`:
  -- `Mem[address, 16] = V[t]`, `Mem[address + 16, 16] = V[t2]`.
  | .stpq t1 t2 n off, s =>
    if off % 16 = 0 ∧ off ≤ 1008 then
      let a := s.gpr n + BitVec.ofNat 64 off
      (s.store a 16 (s.v t1)).bind fun s' => s'.store (a + 16) 16 (s.v t2)
    else none
  -- The same two, post-index (`wback = TRUE`, `postindex = TRUE`): `address =
  -- X(n)`, and after the accesses `X(n) = address + offset`, with `offset =
  -- LSL(SignExtend(imm7), 4)`, only the non-negative ones.
  | .ldpqPost t1 t2 n off, s =>
    if t1 ≠ t2 ∧ off % 16 = 0 ∧ off ≤ 1008 then
      let a := s.gpr n
      (s.load a 16).bind fun x₁ => (s.load (a + 16) 16).map fun x₂ =>
        ((s.setV t1 x₁).setV t2 x₂).write .x n (a + BitVec.ofNat 64 off)
    else none
  | .stpqPost t1 t2 n off, s =>
    if off % 16 = 0 ∧ off ≤ 1008 then
      let a := s.gpr n
      (s.store a 16 (s.v t1)).bind fun s' => (s'.store (a + 16) 16 (s.v t2)).map fun s'' =>
        s''.write .x n (a + BitVec.ofNat 64 off)
    else none
  -- DDI 0602 2026-09, "LD1 (multiple structures)", one register (`opcode =
  -- '0111'`), `.16b` (`Q = 1`, `size = '00'`), post-index by an immediate (`Rm =
  -- '11111'`): `address = X(n)`; each byte `e` of `V[t]` is `Mem[address + e, 1]`;
  -- then `X(n) = address + 16`.
  | .ld1Post t n, s =>
    (s.load (s.gpr n) 16).map fun x => (s.setV t x).write .x n (s.gpr n + 16)
  -- The same with no offset (`wback = FALSE`), and post-index by a register (`m !=
  -- 31`): `address = X(n) + X(m)` is written to `X(n)`, `X(m)` read before that. With
  -- four registers (`opcode = '0010'`, `rpt = 4`), register `r` is `V[(t + r) MOD 32]`
  -- and its bytes are the 16 at `address + 16 * r`; then `X(n) = address + 64`.
  | .ld1 t n, s => (s.load (s.gpr n) 16).map fun x => s.setV t x
  | .ld1PostR t n m, s =>
    (s.load (s.gpr n) 16).map fun x => (s.setV t x).write .x n (s.gpr n + s.gpr m)
  | .ld1x4 t n, s =>
    let a := s.gpr n
    (s.load a 16).bind fun x₀ => (s.load (a + 16) 16).bind fun x₁ =>
      (s.load (a + 32) 16).bind fun x₂ => (s.load (a + 48) 16).map fun x₃ =>
        (((s.setV t x₀).setV t.succ x₁).setV t.succ.succ x₂).setV t.succ.succ.succ x₃
  | .ld1x4Post t n, s =>
    let a := s.gpr n
    (s.load a 16).bind fun x₀ => (s.load (a + 16) 16).bind fun x₁ =>
      (s.load (a + 32) 16).bind fun x₂ => (s.load (a + 48) 16).map fun x₃ =>
        ((((s.setV t x₀).setV t.succ x₁).setV t.succ.succ x₂).setV t.succ.succ.succ x₃).write .x n (a + 64)
  -- DDI 0602 2026-09, "LD1R" (`ld1r_advsimd.xml`), `.8h` (`Q = 1`, `size = '01'`),
  -- post-index by an immediate (`Rm = '11111'`): `element = Mem{16}(address)`,
  -- `V{128}(t) = Replicate{128}(element)`, then `X(n) = address + 2`.
  | .ld1rPost t n, s =>
    (s.load (s.gpr n) 2).map fun x => (s.setV t (ofVHalves fun _ => x)).write .x n (s.gpr n + 2)
  -- DDI 0602 2026-09, "ST1 (multiple structures)" (`st1_advsimd_mult.xml`): as LD1,
  -- with `Mem{8}(address + e) = V[t][e*:8]`.
  | .st1 t n, s => s.store (s.gpr n) 16 (s.v t)
  | .st1Post t n, s =>
    (s.store (s.gpr n) 16 (s.v t)).map fun s' => s'.write .x n (s.gpr n + 16)
  | .st1PostR t n m, s =>
    (s.store (s.gpr n) 16 (s.v t)).map fun s' => s'.write .x n (s.gpr n + s.gpr m)
  | .st1x4 t n, s =>
    let a := s.gpr n
    (s.store a 16 (s.v t)).bind fun s₁ => (s₁.store (a + 16) 16 (s.v t.succ)).bind fun s₂ =>
      (s₂.store (a + 32) 16 (s.v t.succ.succ)).bind fun s₃ =>
        s₃.store (a + 48) 16 (s.v t.succ.succ.succ)
  | .st1x4Post t n, s =>
    let a := s.gpr n
    (s.store a 16 (s.v t)).bind fun s₁ => (s₁.store (a + 16) 16 (s.v t.succ)).bind fun s₂ =>
      (s₂.store (a + 32) 16 (s.v t.succ.succ)).bind fun s₃ =>
        (s₃.store (a + 48) 16 (s.v t.succ.succ.succ)).map fun s₄ => s₄.write .x n (a + 64)
  -- `ldrqTbl`: as `ldrq t n off`, its source the 16 bytes at `n + off`,
  -- little-endian: when `n` holds the static's address and `off` is an
  -- offset `ldrq` encodes (a multiple of 16, less than 65536: the scaled
  -- 12-bit immediate of LDR (immediate, SIMD&FP), DDI 0487 C7.2) with two
  -- words of the table from there, words `off / 8` and `off / 8 + 1` of the
  -- static `name` (bits 63:0 the first); otherwise it faults. The static is
  -- the immutable object of these words the emitter writes (see the module
  -- docs), so the bytes there are always these.
  | .ldrqTbl t n off name ws, s =>
    if s.gpr n = s.syms name ∧ off % 16 = 0 ∧ off < 65536 ∧ off / 8 + 2 ≤ ws.length then
      some (s.setV t (ws.getD (off / 8 + 1) 0 ++ ws.getD (off / 8) 0))
    else none
  -- `ldrTbl`: as `ldr sz t n off`, its source the 8 (`.x`) or 4 (`.w`) bytes
  -- at `n + off`, little-endian: when `n` holds the static's address and
  -- `off` is an offset `ldr` encodes (a multiple of the access size, less
  -- than 4096 times it: the scaled 12-bit immediate of LDR (immediate),
  -- unsigned offset, DDI 0487 C6.2, as `addr` has it) in a word of the
  -- table, the bytes `off % 8` and on of word `off / 8` of the static
  -- `name`: all of it (`.x`), or its low (`off % 8 = 0`) or high
  -- (`off % 8 = 4`) half, zero-extended into the 64-bit register, as LDR's
  -- 32-bit form does (`X[t, regsize] = ZeroExtend(data, regsize)`, which
  -- `write` is). Otherwise it faults. The static is the immutable object of
  -- these words the emitter writes (see the module docs), so the bytes
  -- there are always these.
  | .ldrTbl sz t n off name ws, s =>
    if s.gpr n = s.syms name ∧ off % sz.bytes = 0 ∧ off < 4096 * sz.bytes ∧ off / 8 < ws.length then
      some (s.write sz t ((ws.getD (off / 8) 0).extractLsb' (8 * (off % 8)) sz.bits))
    else none
  | .umov sz d n i, s =>
    if i * sz.bits < 128 then some (s.write sz d ((s.v n).extractLsb' (sz.bits * i) sz.bits))
    else none
  | .umovH d n i, s =>
    if i < 8 then some (s.write .w d ((vhalf (s.v n) i).setWidth 32)) else none
  | .umovB d n i, s =>
    if i < 16 then some (s.write .w d ((vbyte (s.v n) i).setWidth 32)) else none
  -- DDI 0602 2026-09, "FMOV (general)" (`fmov_float_gen.xml`), for `sf = 1`,
  -- `ftype = '01'` and `rmode = '00'`, so `intsize = fltsize = 64` and `part = 0`:
  -- `intval = X{intsize}(n); Vpart{fltsize}(d, part) = intval[fltsize-1:0]`,
  -- where writing part 0 zeroes the rest of the register, and
  -- `fltval = Vpart{fltsize}(n, part); X{intsize}(d) = ZeroExtend{intsize}(fltval)`.
  | .fmovDX d n, s => some (s.setV d ((s.gpr n).setWidth 128))
  | .fmovXD d n, s => some (s.write .x d ((s.v n).extractLsb' 0 64))
  -- The same for `sf = 0` and `ftype = '00'`, so `intsize = fltsize = 32`.
  | .fmovSW d n, s => some (s.setV d ((s.read .w n).setWidth 128))
  | .fmovWS d n, s => some (s.write .w d ((s.v n).extractLsb' 0 32))
  -- DDI 0487 C6.2, "NOP": no effect but on the PC, which the model does not
  -- have.
  | .align _, s => some s
  -- The system register DIT (DDI 0601 2026-03, "DIT, Data Independent
  -- Timing"): bit 24 is PSTATE.DIT, bits 63:25 and 23:0 are RES0. Its
  -- reader is the same at every exception level, EL0 included: `MRS <Xt>,
  -- DIT` is `X{64}(t) = Zeros{39} :: PSTATE.DIT :: Zeros{24}`.
  | .mrsDit t, s => some (s.write .x t (if s.dit then 0x1000000#64 else 0#64))
  -- DDI 0602 2026-03, "MSR (immediate)" (A64 ISA XML, `msr_imm.xml`): for
  -- `op1 = '011'`, `min_EL = EL0`, so EL0 may execute it; `operand = CRm`,
  -- and for `op1::op2 = '011 010'`, `field = PSTATEField_DIT`, whose
  -- execution is `PSTATE.DIT = operand[0]`. `imm` (`CRm`) is 0 or 1 here.
  | .msrDitImm on, s => some { s with dit := on }
  -- DDI 0602 2026-03, "DSB" (`DataSynchronizationBarrier`), "ISB"
  -- (`InstructionSynchronizationBarrier`), "SB" (`SpeculationBarrier`): they
  -- order and complete memory accesses, synchronize context and limit
  -- speculation, none of which the model has, and write no register,
  -- memory or PSTATE field.
  | .barrier _, s => some s
  -- Frame delimiters execute only through `push` and `pop`, and the
  -- instruction of an indirect call only through `icall`.
  | .push _, _ | .pop _, _ | .pushPair .., _ | .popPair .., _ | .alloc _, _ | .free _, _
  | .strLrPre _, _ | .ldrLrPost _, _ | .sturFp, _ | .ldurFp, _
  | .allocDyn .., _ | .freeDyn _, _ | .blr _, _ => none

def addrs : Instr → State → List Addr
  | .ldr _ _ n off, s => [s.gpr n + BitVec.ofNat 64 off]
  | .str _ _ n off, s => [s.gpr n + BitVec.ofNat 64 off]
  | .strz n off, s => [s.gpr n + BitVec.ofNat 64 off]
  | .ldrb _ n off, s => [s.gpr n + BitVec.ofNat 64 off]
  | .strb _ n off, s => [s.gpr n + BitVec.ofNat 64 off]
  | .ldrh _ n off, s | .strh _ n off, s | .ldrsh _ n off, s => [s.gpr n + BitVec.ofNat 64 off]
  | .ldurh _ n imm9, s | .ldurq _ n imm9, s | .ldur _ _ n imm9, s | .stur _ _ n imm9, s
  | .sturq _ n imm9, s => [s.gpr n + imm9.signExtend 64]
  | .ldrR ms _ n m scaled, s | .strR ms _ n m scaled, s => [addrR s ms n m scaled]
  | .ldrshR _ n m, s => [addrR s .h n m true]
  | .ldrPost _ _ n _, s | .strPost _ _ n _, s | .ld1Post _ n, s => [s.gpr n]
  | .ldrdPost _ n _, s | .ld1 _ n, s | .ld1PostR _ n _, s | .ld1rPost _ n, s | .strdZr _ n, s
  | .st1 _ n, s | .st1Post _ n, s | .st1PostR _ n _, s => [s.gpr n]
  | .ldrdR _ n m scaled, s | .strdR _ n m scaled, s => [addrR s .x n m scaled]
  | .ld1x4 _ n, s | .ld1x4Post _ n, s | .st1x4 _ n, s | .st1x4Post _ n, s =>
    [s.gpr n, s.gpr n + 16, s.gpr n + 32, s.gpr n + 48]
  | .ldrd _ n off, s => [s.gpr n + BitVec.ofNat 64 off]
  | .ldpqPost _ _ n _, s | .stpqPost _ _ n _, s => [s.gpr n, s.gpr n + 16]
  | .ldpPost _ _ n _, s => [s.gpr n, s.gpr n + 8]
  | .ldp _ _ n off, s | .stp _ _ n off, s | .stpz n off, s =>
    [s.gpr n + BitVec.ofNat 64 off, s.gpr n + BitVec.ofNat 64 off + 8]
  | .ldp32 _ _ n off, s | .stp32 _ _ n off, s =>
    [s.gpr n + BitVec.ofNat 64 off, s.gpr n + BitVec.ofNat 64 off + 4]
  | .ldrq _ n off, s => [s.gpr n + BitVec.ofNat 64 off]
  | .strq _ n off, s => [s.gpr n + BitVec.ofNat 64 off]
  | .ldpq _ _ n off, s | .stpq _ _ n off, s =>
    [s.gpr n + BitVec.ofNat 64 off, s.gpr n + BitVec.ofNat 64 off + 16]
  -- The offset in the table: the static's address does not depend on the
  -- data (see the module docs).
  | .ldrqTbl _ _ off .., _ => [BitVec.ofNat 64 off]
  | .ldrTbl _ _ _ off .., _ => [BitVec.ofNat 64 off]
  | .ldrSp _ off, s | .ldrSp32 _ off, s | .ldrbSp _ off, s | .strSp _ off, s | .strSp32 _ off, s | .strbSp _ off, s =>
    [s.sp + BitVec.ofNat 64 off]
  | .ldpSp _ _ off, s => [s.sp + BitVec.ofNat 64 off, s.sp + BitVec.ofNat 64 off + 8]
  | .push _, s => [s.sp - 16]
  | .pop _, s => [s.sp]
  | .pushPair _ _ bytes, s => [s.sp - BitVec.ofNat 64 bytes, s.sp - BitVec.ofNat 64 bytes + 8]
  | .popPair .., s => [s.sp, s.sp + 8]
  | .strLrPre bytes, s => [s.sp - BitVec.ofNat 64 bytes]
  | .ldrLrPost _, s => [s.sp]
  | .sturFp, s | .ldurFp, s => [s.sp - 8]
  -- The address of the back chain it stores (see `push`), from which its
  -- probes' addresses follow.
  | .allocDyn r _ _, s => [s.sp - (s.gpr r + 16)]
  -- The back chain it loads.
  | .freeDyn _, s => [s.sp]
  -- Their operand, not an address (see the module docs).
  | .fmovDX _ n, s => [s.gpr n]
  | .fmovXD _ n, s => [(s.v n).extractLsb' 0 64]
  | .fmovSW _ n, s => [(s.read .w n).setWidth 64]
  | .fmovWS _ n, s => [((s.v n).extractLsb' 0 32).setWidth 64]
  | _, _ => []

/-- DDI 0487 C6.2, "CBZ"/"CBNZ": the branch is taken iff the operand is (not) zero.
"TBZ": `if operand[bit_pos] == '0' then BranchTo{64}(PC64() + offset, …)`, and
"TBNZ" with `!=`, with `operand = X{datasize}(t)`, `datasize = 32 << UInt(b5)` and
`bit_pos = UInt(b5::b40)`, six bits (DDI 0602, A64 ISA XML 2026-09): the branch is
taken iff bit `bit_pos` of the register is 0 (1), and another bit faults here.
"B.cond": `if ConditionHolds(condition) then BranchTo{64}(PC64() + offset, …)`,
with `condition = cond` (DDI 0602, A64 ISA XML 2026-09): it is taken iff
`CondCode.holds`. Only the conditions of `Cond` are modelled. -/
def eval : Cond → State → Option Bool
  | .zero sz r, s => some (s.read sz r == 0)
  | .nonzero sz r, s => some (s.read sz r != 0)
  | .bitClear r b, s => if b < 64 then some (!(s.read .x r).getLsbD b) else none
  | .bitSet r b, s => if b < 64 then some ((s.read .x r).getLsbD b) else none
  | .eq, s => some (CondCode.holds s .eq)
  | .ne, s => some (CondCode.holds s .ne)
  | .hs, s => some (CondCode.holds s .hs)
  | .lo, s => some (CondCode.holds s .lo)
  | .mi, s => some (CondCode.holds s .mi)
  | .pl, s => some (CondCode.holds s .pl)
  | .hi, s => some (CondCode.holds s .hi)
  | .ls, s => some (CondCode.holds s .ls)
  | .ge, s => some (CondCode.holds s .ge)
  | .lt, s => some (CondCode.holds s .lt)
  | .gt, s => some (CondCode.holds s .gt)
  | .le, s => some (CondCode.holds s .le)

/-- DDI 0487, C6.2 "BL": `X[30, 64] = PC64 + 4` (the address of the next
instruction), then the branch, possibly through a linker veneer, which may
change `x16` and `x17` (AAPCS64 §6.1.1). The return address and the values
left in `x16` and `x17` are the next three of the state's unknowns. The
fourth supplies independent N, Z, C and V bits: AAPCS64 §6.1.1 makes NZCV undefined
at public interfaces, and AAELF64 §5.7.7 (Call and Jump relocations) permits
veneers to corrupt it.
https://github.com/ARM-software/abi-aa/blob/main/aaelf64/aaelf64.rst -/
def call (s : State) : Option State :=
  some { s with
    gpr := fun r =>
      if r = .x30 then s.unknowns 0 else if r = .x16 then s.unknowns 1
      else if r = .x17 then s.unknowns 2 else s.gpr r
    c := (s.unknowns 3).getLsbD 0
    nf := (s.unknowns 3).getLsbD 1
    zf := (s.unknowns 3).getLsbD 2
    vf := (s.unknowns 3).getLsbD 3
    unknowns := fun n => s.unknowns (n + 4) }

/-- DDI 0487, C6.2 "RET" (with the default register `x30`): `target =
X[30, 64]; BranchTo(target)`. It returns after the call instruction if `x30`
is the return address the call left (`s₁`); otherwise the model faults. -/
def ret (s₁ s₂ : State) : Option State :=
  if s₂.gpr .x30 = s₁.gpr .x30 then some s₂ else none

/-- The most bytes `alloc` and `allocDyn` move `sp` by before they probe the
stack: a page, since every push and call accesses the stack at the stack
pointer it leaves (`emitter.frameAccesses`, "Probes" in `Print.lean`). -/
def probeStep : Nat := 4096

/-- The bytes of the frame of `pushPair t1 t2 bytes`, whose bottom is `sp`, that
the code in it may read and write: all of them, but not the frame record of a
frame that saves the frame pointer (`t1` is `x29`), its lowest 16. So the record
is as the push stored it for as long as the frame is open, and a profiler that
follows the frame pointer finds it at every instruction. -/
def pairRegion (t1 : Reg) (sp : Addr) (bytes : Nat) : Region :=
  if t1 = .x29 then ⟨sp + 16, bytes - 16⟩ else ⟨sp, bytes⟩

/-- The push of a frame, DDI 0487 C6.2 "STR (immediate)", 64-bit, pre-index
(`str xr, [sp, #-16]!`): `address = SP[] + offset` with `offset = -16`;
`Mem[address, 8] = X[t]`; `SP[] = address`. The 16 bytes (the register,
then 8 bytes it does not write) become a writable region, at the head of
`wr`. Faults if the frame would wrap around the address space
(`sp < 16`).

The model grants 16 bytes but writes only the first 8, so `[sp, #8]` then
holds what memory held there before the push. That memory was below the
stack pointer, where on hardware a signal handler may change it at any
time, while the model keeps it until a store. This is harmless: those bytes
are either in the stack below the caller's stack pointer, of which the
contract says nothing (`Abi.reserved`, which no buffer overlaps), or those
of a frame the function released, which are `lose`'s; so a proof holds
whatever they contain and learns nothing from reading them; it could only
rely on two reads agreeing. `ldrSp` and `strSp` can read
and write the frame directly, and `addSp` can form a pointer to it. None
grants permission below the currently allocated stack: `strSp` stores
through `State.store`, which faults outside the writable regions, so it
reaches only a frame's bytes (or a writable buffer that happens to lie at
or above the stack pointer).

DDI 0602, ADD/SUB (immediate), `sf=1`, `sh=0`, `Rn=Rd=31`:
`operand1 = SP[64]`, and the non-flag-setting result is written to `SP[64]`.
`addSp` and `subSp` use `Rn=31`, `Rd != 31` and write the result to `X[d,64]`.
These are baseline A64 instructions, requiring no optional feature.
https://developer.arm.com/documentation/ddi0602/2025-09/Base-Instructions/ADD--immediate---Add--immediate--
https://developer.arm.com/documentation/ddi0602/2025-09/Base-Instructions/SUB--immediate---Subtract--immediate--

`alloc`/`free` are accepted only as frame delimiters, never by `exec`.
Allocation grants one contiguous region without initializing it, exactly
as the unwritten half of the existing `push` frame. The size is positive,
16-byte-aligned and at most `frameMax`; allocation cannot underflow. A frame
of more than a page is printed as a `sub` of each of its steps (`frameSteps`,
"Probes" in `Print.lean`), and its `free` as an `add` of its whole pages,
shifted (`imm12 << 12`), then of the rest, which leave the same `sp`. Release
requires the matching region and unchanged SP and permissions.

`pushPair t1 t2 bytes` (`stp xt1, xt2, [sp, #-bytes]!`): DDI 0487 C6.2
"STP", 64-bit, pre-index: `address = SP[] + offset` with `offset = -bytes`
(`imm7` scaled by 8, so `-512 ≤ offset ≤ 504`); `Mem[address, 8] = X[t]`;
`Mem[address + 8, 8] = X[t2]`; `SP[] = address`. The frame is the `bytes`
bytes from the new stack pointer, the two registers at its bottom and above
them bytes it does not write, as `alloc`'s; the code in it may access them all,
but not a frame record (`pairRegion`); `bytes` is a multiple of 16
(the stack pointer stays aligned) from 16 to 496, the largest that
`popPair`'s post-index offset (at most 504) can release. Faults if the
frame would wrap around the address space. This is the shape of a frame
whose return address (`x30`) is its lowest word, as Go's arm64 unwinder
reads it, and Go's assembler records how it moves the stack pointer
(as it does for `alloc`/`free`, but not for `push`/`pop`).

`allocDyn r tmp max` pushes a frame of `v + 16` bytes, where `v` is the
value of `r` and `S` that of `sp`, in a loop: "ADD (immediate)" (`mov tmp,
sp`, `X[tmp] = SP[]`), "SUB (shifted register)" (`tmp := S − v`) and "ADD
(immediate)" (`tmp := S − v + 4080`, the frame's bottom `S − v − 16` plus a
page), then "SUB (immediate)" of `sp` by 4096 (`imm12 = 1`, `sh = 1`) and a
probe while "CMP (extended register)" (SUBS of `xzr`, `cmp sp, tmp`, UXTX)
and "B.cond" with `HI` find `sp` above `tmp`, unsigned, so that the loop
runs `(v + 15) / 4096` times (`loopSteps probeStep (v + 16)`); then "SUB
(immediate)" (`sub sp, tmp, #4096`, the frame's bottom), "ADD (extended
register)" (`add tmp, sp, r`, UXTX), "ADD (immediate)" (`add tmp, tmp,
#16`: `S`) and "STR (immediate)" of `tmp` at `[sp]`. It leaves `sp` `v + 16`
bytes lower, `tmp` the `sp` before it, the back chain, which it stores at
the new `sp`, `r` as it was, and NZCV those of the last `cmp`
(`AddWithCarry(sp, NOT(tmp), 1)`, `flagsAdd`), when `sp` is what is left of
the frame when the loop ends (`loopRest`) above its bottom and `tmp` a page
above it. The `v` bytes 16 above the new `sp` become a writable
region, at the head of `wr`, which it does not write; the 16 bytes below
them, the back chain's, are in no region, so the code in the frame neither
reads nor writes them. Faults unless `0 < v ≤ max` and `v` is a multiple of
16 (the stack pointer stays aligned), if `r` is `tmp`, or if the frame or
the page above its bottom would wrap around the address space.

**Go's frames.** `strLrPre bytes`, then `sturFp`, then `subSp .x29 8`, are the
instructions Go's assembler writes at the start of a function whose `TEXT`
declares a frame of up to 224 bytes (`MOVD.W R30, -bytes(RSP)`, `MOVD R29,
-8(RSP)`, `SUB $8, RSP, R29`: `cmd/internal/obj/arm64/obj7.go`, `preprocess`),
and `ldurFp`, then `ldrLrPost bytes`, those it writes before its return. The
return address is the frame's lowest word, and the caller's frame pointer the
word *below* the stack pointer: "R30 is saved at 0(RSP) and R29 is saved at
-8(RSP), after RSP is updated" (`cmd/compile/abi-internal.md`, "arm64
architecture", "Stack layout"). That is the highest word of the frame of
whatever function this one calls, which Go's assembler leaves there for it
(`preprocess`: "Allocate extra 8 bytes on the frame top to save FP"). So:

* `strLrPre bytes` (DDI 0487 C6.2 "STR (immediate)", 64-bit, pre-index:
  `address = SP[] + offset` with `offset = -bytes`; `Mem[address, 8] =
  X[30]`; `SP[] = address`) gives the code in the frame its bytes but the
  lowest 8, the return address, and the highest 8, the caller's saved frame
  pointer. It may read and write neither.
* `sturFp` (C6.2 "STUR", 64-bit: `address = SP[] - 8`; `Mem[address, 8] =
  X[29]`) moves no stack pointer and gives the code nothing: the region it
  adds is empty.

The word below the stack pointer keeps its value only on Go's stacks, so only
Go's printer prints these instructions, and the AAPCS64 one refuses them
(`printer.unencodable`): AAPCS64 lets anything write there (`lose`). On a
goroutine's stack nothing does, as every Go function relies on: a signal
handler runs on a stack of its own (`SA_ONSTACK`), but on iOS, whose red zone
has that word (`lose`), and the runtime pushes a call below the stack pointer of
a goroutine it stopped only at a safe point (`runtime/preempt.go`,
`isAsyncSafePoint`), which no instruction of assembly is.
Within the model, the frames that only move the stack pointer (`alloc`, `push`,
`pushPair`) give the code all of theirs, that word included, and lose it when
they are released: code that opens one under `sturFp`'s, in the function or in
one it calls, cannot be proven to load its caller's frame pointer back. -/
def push : Instr → State → Option State
  | .strLrPre bytes, s =>
    if 16 ≤ bytes ∧ bytes ≤ 240 ∧ bytes % 16 = 0 ∧ bytes ≤ s.sp.toNat then
      let sp := s.sp - BitVec.ofNat 64 bytes
      some { s with sp := sp, mem := s.mem.write sp 8 (s.gpr .x30), wr := ⟨sp + 8, bytes - 16⟩ :: s.wr }
    else none
  | .sturFp, s =>
    if 8 ≤ s.sp.toNat then
      some { s with mem := s.mem.write (s.sp - 8) 8 (s.gpr .x29), wr := ⟨s.sp, 0⟩ :: s.wr }
    else none
  | .allocDyn r tmp max, s =>
    let v := (s.gpr r).toNat
    if 0 < v ∧ v ≤ max ∧ v % 16 = 0 ∧ v + 16 ≤ s.sp.toNat ∧
        s.sp.toNat - (v + 16) + probeStep < 2 ^ 64 ∧ r ≠ tmp then
      let sp := s.sp - BitVec.ofNat 64 (v + 16)
      let t := (s.write .x tmp s.sp).flagsAdd (sp + BitVec.ofNat 64 (loopRest probeStep (v + 16)))
        (~~~(sp + BitVec.ofNat 64 probeStep)) true
      some { t with sp := sp, mem := s.mem.write sp 8 s.sp, wr := ⟨sp + 16, v⟩ :: s.wr }
    else none
  | .alloc bytes, s =>
    if 0 < bytes ∧ bytes ≤ frameMax ∧ bytes % 16 = 0 ∧ bytes ≤ s.sp.toNat then
      let sp := s.sp - BitVec.ofNat 64 bytes
      some { s with sp := sp, wr := ⟨sp, bytes⟩ :: s.wr }
    else none
  | .push r, s =>
    if 16 ≤ s.sp.toNat then
      let sp := s.sp - 16
      some { s with sp := sp, mem := s.mem.write sp 8 (s.gpr r), wr := ⟨sp, 16⟩ :: s.wr }
    else none
  | .pushPair t1 t2 bytes, s =>
    if 16 ≤ bytes ∧ bytes ≤ 496 ∧ bytes % 16 = 0 ∧ bytes ≤ s.sp.toNat then
      let sp := s.sp - BitVec.ofNat 64 bytes
      let mem := (s.mem.write sp 8 (s.gpr t1)).write (sp + 8) 8 (s.gpr t2)
      some { s with sp := sp, mem := mem, wr := pairRegion t1 sp bytes :: s.wr }
    else none
  | _, _ => none

/-- The memory once the `n` bytes at `a`, a released frame, are below the
stack pointer. AAPCS64 (release 2026Q3), 6.4.5 "The Stack": "The inactive
region of T's stack is the area of memory denoted by the half-open interval
[T.limit, T.SP)", and 6.4.5.1 "Universal stack constraints": "No thread is
permitted to access (for reading or for writing) the inactive region of S."
Anything that runs on the stack between two instructions (a signal handler)
may have written them, and the code can assume nothing of them. Apple's
platforms keep more: "The ARM64 red zone consists of the 128 bytes
immediately below the stack pointer. Apple platforms don't modify these
bytes during exceptions" ("Writing ARM64 code for Apple platforms",
"Respect the stack's red zone"); a byte that keeps its value is one of the
outcomes here, so the model holds on those targets too, and it lets no
proof use the red zone (the code may access only its regions, none of which
is below the stack pointer). Each byte either keeps its value or takes one
the model does not know, as the unknowns say: for the doubleword `j` of the
frame, the bytes of `u (2 * j)` say which of its bytes are replaced (those
not zero), and the bytes of `u (2 * j + 1)` are what replaces them. A byte
may keep its value, so what a function leaves in a frame it releases may be
left there (`NoResidue`, whose two runs share their unknowns, still tells
apart a frame that holds a secret). -/
def lose (m : Mem) (a : Addr) (n : Nat) (u : Nat → BitVec 64) : Mem :=
  fun x =>
    let d := (x - a).toNat
    if d < n then
      if (u (2 * (d / 8))).extractLsb' (8 * (d % 8)) 8 = 0 then m x
      else (u (2 * (d / 8) + 1)).extractLsb' (8 * (d % 8)) 8
    else m x

/-- The pop of a frame, DDI 0487 C6.2 "LDR (immediate)", 64-bit, post-index
(`ldr xr, [sp], #16`): `address = SP[]`; `data = Mem[address, 8]`; `SP[] =
address + 16`; `X[t] = data`. Faults unless the stack pointer and the
writable regions are those the push left (`s₁`), whose head is the frame;
it removes the frame. `free bytes` is `add sp, sp, #bytes` alone, likewise
for the frame of `alloc bytes`. `popPair t1 t2 bytes` (`ldp xt1, xt2,
[sp], #bytes`), DDI 0487 C6.2 "LDP", 64-bit, post-index: `address = SP[]`;
`data1 = Mem[address, 8]`; `data2 = Mem[address + 8, 8]`; `X[t] = data1`;
`X[t2] = data2`; `SP[] = address + offset`, under the conditions on `bytes`
of `pushPair` and on the frame of `pop`; `t1 = t2` is CONSTRAINED
UNPREDICTABLE ("LDP", "if t == t2 … CONSTRAINED UNPREDICTABLE"), so it
faults. `freeDyn tmp`, for the frame of `allocDyn`, is "LDR (immediate)"
of `tmp` at `[sp]`, the back chain, then "ADD (immediate)" (`mov sp, tmp`,
`SP[] = X[tmp]`): it faults unless the stack pointer and the writable
regions are those the push left, the frame being the region at their head,
of `v` bytes 16 above `sp`, and the back chain holds the stack pointer `v +
16` above `sp`, which it leaves in `tmp` too. The released frame's bytes are then below
the stack pointer, and are `lose`'s: the next of the state's `unknowns`,
two for each doubleword of the frame, say what each holds.

`ldurFp`, for the frame of `sturFp`, is "LDUR" of `x29` at `[sp, #-8]`, and
`ldrLrPost bytes`, for that of `strLrPre bytes`, "LDR (immediate)", 64-bit,
post-index, of `x30` ("Go's frames" at `push`), under the same conditions on the
stack pointer and the regions. `ldurFp` loses the word it loads, and `ldrLrPost`
its frame's bytes but the highest 8 (and skips their two unknowns): that word is
the one the caller's `sturFp` stored, and keeps its value. -/
def pop : Instr → State → State → Option State
  | .ldrLrPost bytes, s₁, s₂ =>
    if 16 ≤ bytes ∧ bytes ≤ 240 ∧ bytes % 16 = 0 ∧
        s₂.sp = s₁.sp ∧ s₂.wr = s₁.wr ∧ s₁.wr.head? = some ⟨s₁.sp + 8, bytes - 16⟩ then
      some { s₂.write .x .x30 (s₂.mem.read s₂.sp 8) with
        sp := s₂.sp + BitVec.ofNat 64 bytes, wr := s₂.wr.tail,
        mem := lose s₂.mem s₂.sp (bytes - 8) s₂.unknowns,
        unknowns := fun n => s₂.unknowns (n + bytes / 4) }
    else none
  | .ldurFp, s₁, s₂ =>
    if s₂.sp = s₁.sp ∧ s₂.wr = s₁.wr ∧ s₁.wr.head? = some ⟨s₁.sp, 0⟩ then
      some { s₂.write .x .x29 (s₂.mem.read (s₂.sp - 8) 8) with
        wr := s₂.wr.tail, mem := lose s₂.mem (s₂.sp - 8) 8 s₂.unknowns,
        unknowns := fun n => s₂.unknowns (n + 2) }
    else none
  | .freeDyn tmp, s₁, s₂ =>
    match s₁.wr.head? with
    | some ⟨b, v⟩ =>
      let sp := s₂.sp + BitVec.ofNat 64 (v + 16)
      if b = s₁.sp + 16 ∧ s₂.sp = s₁.sp ∧ s₂.wr = s₁.wr ∧ s₂.mem.read s₂.sp 8 = sp then
        some { s₂.write .x tmp sp with
          sp := sp, wr := s₂.wr.tail, mem := lose s₂.mem s₂.sp (v + 16) s₂.unknowns,
          unknowns := fun n => s₂.unknowns (n + (v + 16) / 4) }
      else none
    | none => none
  | .free bytes, s₁, s₂ =>
    if 0 < bytes ∧ bytes ≤ frameMax ∧ bytes % 16 = 0 ∧
        s₂.sp = s₁.sp ∧ s₂.wr = s₁.wr ∧ s₁.wr.head? = some ⟨s₁.sp, bytes⟩ then
      some { s₂ with
        sp := s₂.sp + BitVec.ofNat 64 bytes, wr := s₂.wr.tail,
        mem := lose s₂.mem s₂.sp bytes s₂.unknowns,
        unknowns := fun n => s₂.unknowns (n + bytes / 4) }
    else none
  | .pop r, s₁, s₂ =>
    if s₂.sp = s₁.sp ∧ s₂.wr = s₁.wr ∧ s₁.wr.head? = some ⟨s₁.sp, 16⟩ then
      some { s₂.write .x r (s₂.mem.read s₂.sp 8) with
        sp := s₂.sp + 16, wr := s₂.wr.tail, mem := lose s₂.mem s₂.sp 16 s₂.unknowns,
        unknowns := fun n => s₂.unknowns (n + 4) }
    else none
  | .popPair t1 t2 bytes, s₁, s₂ =>
    if t1 ≠ t2 ∧ 16 ≤ bytes ∧ bytes ≤ 496 ∧ bytes % 16 = 0 ∧
        s₂.sp = s₁.sp ∧ s₂.wr = s₁.wr ∧ s₁.wr.head? = some (pairRegion t1 s₁.sp bytes) then
      let s₃ := (s₂.write .x t1 (s₂.mem.read s₂.sp 8)).write .x t2 (s₂.mem.read (s₂.sp + 8) 8)
      some { s₃ with
        sp := s₂.sp + BitVec.ofNat 64 bytes, wr := s₂.wr.tail,
        mem := lose s₂.mem s₂.sp bytes s₂.unknowns,
        unknowns := fun n => s₂.unknowns (n + bytes / 4) }
    else none
  | _, _, _ => none

/-- The CPU features an instruction needs beyond the AArch64 baseline
(ARMv8.0-A with AdvSIMD, which every Rust AArch64 target but
`aarch64-unknown-none-softfloat` assumes, and the target's `rustCfg`
requires), named as
Rust's target features. DDI 0487 A2 ("Armv8-A architecture extensions") and
the "Is FEAT_…" condition in each instruction's decode (C7.2): FEAT_AES for
AESE, AESD, AESMC, AESIMC and FEAT_PMULL for PMULL/PMULL2 with 64-bit
sources, which Rust's `aes` feature covers together (PMULL/PMULL2 with 8-bit
sources, `pmull8`, need AdvSIMD alone, the baseline: A64 ISA XML 2026-03,
"PMULL, PMULL2", decodes `if size == '01' || size == '10' then
EndOfDecode(Decode_UNDEF); end; if size == '11' &&
!IsFeatureImplemented(FEAT_PMULL) then EndOfDecode(Decode_UNDEF); end;`, and
says "The PMULL and PMULL2 variants that operate on 64-bit source elements
are defined only when FEAT_PMULL is implemented"); FEAT_SHA1 for SHA1C,
SHA1P, SHA1M, SHA1H, SHA1SU0, SHA1SU1 and FEAT_SHA256 for SHA256H,
SHA256H2, SHA256SU0, SHA256SU1 (Rust's `sha2`); FEAT_SHA512 for SHA512H,
SHA512H2, SHA512SU0, SHA512SU1 and FEAT_SHA3 for EOR3, BCAX, RAX1, XAR
(Rust's `sha3`); FEAT_SM4 for SM4E and SM4EKEY (A64 ISA XML 2025-12, "SM4E",
"SM4EKEY": `if !IsFeatureImplemented(FEAT_SM4) then
EndOfDecode(Decode_UNDEF); end;`), Rust's `sm4`, which stands for FEAT_SM4
and FEAT_SM3 together, so that it is also what SM3SS1, SM3TT1A, SM3TT1B,
SM3TT2A, SM3TT2B, SM3PARTW1 and SM3PARTW2 need (`if
!IsFeatureImplemented(FEAT_SM3) then EndOfDecode(Decode_UNDEF); end;`); FEAT_SVE2 for SVE2's XAR (DDI 0602, "XAR": `if
!IsFeatureImplemented(FEAT_SVE2) && !IsFeatureImplemented(FEAT_SME) then
UNDEFINED`; Rust's `sve2`, which implies `sve`, since FEAT_SVE2 requires
FEAT_SVE); FEAT_DIT for MRS of the system register DIT (DDI 0601 2026-03,
"DIT, Data Independent Timing": "This register is present only when FEAT_DIT
is implemented and FEAT_AA64 is implemented. Otherwise, direct accesses to
DIT are UNDEFINED", and its accessor begins `if
!(IsFeatureImplemented(FEAT_DIT) && IsFeatureImplemented(FEAT_AA64)) then
Undefined();`) and for MSR (immediate) of PSTATE.DIT (DDI 0602 2026-03,
"MSR (immediate)": `when '011 010' => if !IsFeatureImplemented(FEAT_DIT) then
EndOfDecode(Decode_UNDEF);`), Rust's `dit`; FEAT_SB for SB (DDI 0602
2026-03, "SB": `if !IsFeatureImplemented(FEAT_SB) then
EndOfDecode(Decode_UNDEF); end;`), Rust's `sb`. DSB and ISB are in the
baseline. -/
def Instr.requires : Instr → List String
  | .vop (.aese ..) | .vop (.aesd ..) | .vop (.aesmc ..) | .vop (.aesimc ..)
  | .vop (.pmull ..) => ["aes"]
  | .vop (.sha1 ..) | .vop (.sha1h ..) | .vop (.sha1su0 ..) | .vop (.sha1su1 ..)
  | .vop (.sha256h ..) | .vop (.sha256h2 ..) | .vop (.sha256su0 ..) | .vop (.sha256su1 ..) =>
    ["sha2"]
  | .vop (.sha512h ..) | .vop (.sha512h2 ..) | .vop (.sha512su0 ..) | .vop (.sha512su1 ..)
  | .vop (.eor3 ..) | .vop (.bcax ..) | .vop (.rax1 ..) | .vop (.xar ..) => ["sha3"]
  | .vop (.sm4e ..) | .vop (.sm4ekey ..)
  | .vop (.sm3ss1 ..) | .vop (.sm3tt ..) | .vop (.sm3partw1 ..) | .vop (.sm3partw2 ..) => ["sm4"]
  | .vop (.xarS ..) => ["sve2"]
  | .mrsDit _ | .msrDitImm _ => ["dit"]
  | .barrier .sb => ["sb"]
  | _ => []

/-- The address an indirect call instruction calls: DDI 0487, C6.2 "BLR":
"Branch with Link to Register calls a subroutine at an address in a
register, setting register X30 to PC+4": `target = X[n, 64]; X[30, 64] =
PC64 + 4; BranchTo(target, BranchType_INDCALL)`. Setting `x30` and the
rest of the call are the direct call's (`call`), the return `ret`. The
flags are not affected. -/
def icall : Instr → State → Option Addr
  | .blr n, s => some (s.gpr n)
  | _, _ => none

abbrev isa : ISA where
  State := State
  Instr := Instr
  Cond := Cond
  exec := exec
  addrs := addrs
  eval := eval
  call := call
  callAddrs _ := []
  ret := ret
  retAddrs _ := []
  -- No modelled instruction writes the stack pointer, other than the push
  -- and pop of a frame (`ldrSp` and `strSp` only read it).
  writesSp _ := false
  fp s := s.gpr .x29
  -- "MOV (to/from SP)", `mov x29, sp`, an alias of "ADD (immediate)" with an
  -- immediate of 0; and `sub x29, sp, #8`, for the frame pointer `sturFp` saved.
  setsFp i := i matches .addSp .x29 0 | .subSp .x29 8
  -- AAPCS64 6.4.6, "The Frame Pointer", on a frame record: "The lowest
  -- addressed double-word shall point to the previous frame record and the
  -- highest addressed double-word shall contain the value passed in LR on
  -- entry to the current function."
  -- In Go's frames the two are the same way round, 8 bytes below the stack
  -- pointer (`sturFp`, and `strLrPre` before it).
  savesFp i := i matches .pushPair .x29 .x30 _ | .popPair .x29 .x30 _ | .sturFp | .ldurFp
  push := push
  pop := pop
  requires := Instr.requires
  icall := icall
  -- A function's symbol, as a static's (`adrSym`).
  fnAddr s name := s.syms name
  ptrEq := withPtrEq
  ptrEqDec := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl)

end VG.AArch64
