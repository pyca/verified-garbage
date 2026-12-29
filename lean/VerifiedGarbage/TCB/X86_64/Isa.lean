module

public import VerifiedGarbage.TCB.Code
public import VerifiedGarbage.TCB.X86_64.Gpr
public import VerifiedGarbage.TCB.X86_64.Evex

/-!
# x86-64 machine model

**Trusted.** A model of the subset of x86-64 used by our implementations.
Each instruction's semantics here must agree with the Intel SDM; when adding
an instruction, cite the SDM pseudocode it transcribes.

The model is split by instruction family: `State.lean` holds the registers,
the state and memory operands; `Gpr.lean`, `Sse.lean`, `Avx.lean` and
`Avx512.lean` the semantics of the general-purpose, SSE, AVX and AVX-512
instructions; and this file the
instructions themselves, the CPU features they require, and `exec`, which
dispatches to those semantics.

Modelling choices:
* Most instructions are modelled at 64-bit and 32-bit operand sizes only. SDM
  Vol. 1 §3.4.1.1: "32-bit operands generate a 32-bit result, zero-extended
  to a 64-bit result in the destination general-purpose register." At 8 and
  16 bits there are `movzx`, stores, comparisons (`cmp8`, `cmpMem`), and three
  instructions that write only a register's low byte or word and keep the
  rest (`movLow8`, `movLow16`, `shl8`; `setRegLow`), as `setcc` and
  `addLoad16` do; and `test8`. `AH` and `BH` are modelled only as the source
  of `movzx` (`movzxAh`, `movzxBh`), and `CH` and `DH` are not.
* Only CF, ZF, SF and OF are modelled. Each is an `Option Bool`; `none` means
  "undefined" (as the SDM specifies for some instructions). Evaluating a
  branch on an undefined flag faults, so verified code never depends on one,
  and returning with one counts as secret residue (`Residue.lean`).
  PF and AF are not modelled, and no modelled instruction reads them.
* Memory accesses must lie within the state's permitted regions: loads within
  `rd ++ wr`, stores within `wr`; otherwise the instruction faults.
* Instructions whose timing depends on their operands (e.g. `div`) must never
  be added: the constant-time leakage model assumes they do not exist. `mul`
  is one of the instructions whose timing Intel documents as independent of
  their data operands ("Data Operand Independent Timing Instruction Set
  Architecture (ISA) Guidance", which lists `MUL`), and so are BMI2's `mulx`
  and ADX's `adcx` and `adox` (it lists `MULX`, `ADCX` and `ADOX`), `shl`
  (`SHL`), the shifts by CL `shl`, `shr` and `sar` (`SHL`, `SHR` and `SAR`,
  each with opcode `0xd3`), BMI2's `shlx` and `shrx` (`SHLX` and `SHRX`; it
  does not list `SARX`, which the model leaves out), `cmovcc` (`CMOVcc`),
  `imul` (`IMUL`, whose opcodes it lists include `0xaf`, the two-operand
  form, and `0x69` and `0x6b`, the three-operand forms with a 32-bit and an
  8-bit immediate), `shld` (`SHLD`, opcode `0xa4`, by an immediate), `btr`
  (`BTR`, opcode `0xba`, by an immediate), `lea` (`LEA`, opcode `0x8d`),
  `inc` and `dec` (`INC` and `DEC`, each with opcode `0xff`), the store of an
  immediate (`MOV`, opcode `0xc7`) and of a byte (`0xc6`), the loads of a
  register's low byte and word (`MOV`, `0x8a` and `0x8b`), `movzx` between
  registers (`MOVZX`, `0xfb6` and `0xfb7`), `cmp` whose first operand is in memory or is a byte register
  (`CMP`, `0x38` and `0x39`), `neg` (`NEG`, `0xf7`), `bt` by an immediate
  (`BT`, `0xfba`) and `bts` by a register (`BTS`, `0xfab`), `rol` and `sar`
  by an immediate (`ROL` and `SAR`, `0xc1` and `0xd1`), `shl` of a byte
  (`SHL`, `0xc0` and `0xd0`), the store `movdqa` (`MOVDQA`, `0xf7f`),
  `movsx` of a word (`MOVSX`, `0xfbf`), `cmp` of a register's low word or of
  memory with an immediate (`CMP`, `0x81` and `0x83`), `add`, `sub` and `or` of
  a register to memory (`ADD` `0x1`, `SUB` `0x29`, `OR` `0x9`), `or` of an
  immediate to memory (`OR`, `0x81` and `0x83`), `inc` and `dec` of memory
  (`0xff`), `rol` by CL (`ROL`, `0xd3`), `setcc` (`SETcc`), `movups` (`MOVUPS`,
  `0x10` and `0x11`), `vmovd` (`VMOVD`, `0x6e`), `vpbroadcastb`
  (`VPBROADCASTB`, `0x78`), `pminub`, `pmaxub`, `pcmpeqb` and `psadbw` and their
  VEX forms (`PMINUB`, `PMAXUB`, `PCMPEQB`, `PSADBW`), `packuswb`, `psubusb`
  and `pmaddubsw` and their VEX forms (`PACKUSWB`, `PSUBUSB`, `PMADDUBSW`),
  `test` of a byte register and an immediate (`TEST`, `0xa8` and `0xf6`),
  `not` (`NOT`, `0xf7`), `add` of a word of memory to a register (`ADD`,
  `0x3`), the moves out of a vector register `vmovd` and `vmovq` (`VMOVD`,
  `0x7e`; `VMOVQ`, `0x7e` and `0xd6`) and `pmovmskb` (`PMOVMSKB`, `0xd7`),
  and with a memory operand `vinserti128` (`VINSERTI128`), `vextracti128`
  (`VEXTRACTI128`), `vpbroadcastd` (`VPBROADCASTD`, `0x58`) and `vpmovzxbw`
  (`VPMOVZXBW`),
  `paddb`, `vpaddb` and `vpblendvb` (`PADDB`, `VPADDB`, `VPBLENDVB`), SSE2's `pcmpeqd` and its VEX forms `vpcmpeqd` (`PCMPEQD`,
  `VPCMPEQD`), and `vmovshdup` (`VMOVSHDUP`). `cmovcc` is not a branch: whether the condition holds
  changes the destination, not which instructions run or for how long, so
  the model's leakage of it is only its memory source's address (`addrs`),
  which it reads whether or not the condition holds.
  `popcnt` and `bzhi` (of either size), `bsf`, `bsr`, `tzcnt`, `bextr`, `pdep`,
  `vpcompressw`, and the instructions of `epub` and `epubLoad` may only take public data: Intel's
  guidance lists none of `POPCNT`, `BSF`, `BSR`, `TZCNT`, `BZHI`, `BEXTR`, `PDEP`, `VPCOMPRESSW`,
  `VPERMB`, `VPERMI2B`, `VPMAXSD`, `VPMULTISHIFTQB`, `VPOPCNTB`, `VPEXPANDB` and
  `VPCOMPRESSB`, so the model's leakage of them is all their operands, not only addresses (`addrs`), and code that gives
  them secret data is not `ConstantTime`, which every function proves.
* Assumed, not proven: the model's instructions take a time independent of
  their data operands on every processor that runs this code. Intel's
  guidance, the only vendor statement the model cites, is narrower. It
  covers Intel Core and Atom processors only, not those of other vendors
  (AMD, VIA, Zhaoxin), which document no such list. On Intel Core
  processors from Ice Lake and Intel Atom processors from Gracemont on,
  which enumerate DOITM, it holds only while the DOITM bit
  (IA32_UARCH_MISC_CTL[0], MSR 1B01H) is set; the bit resets to 0 and only
  privileged software can set it, so user code (and so this library)
  cannot, and runs with it clear unless the operating system sets it
  ("Data Operand Independent Timing ISA Guidance", "DOITM";
  https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/best-practices/data-operand-independent-timing-isa-guidance.html).
  And Intel's list of the instructions it covers ("Data Operand Independent
  Timing Instructions", updated 2/23/2026;
  https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/resources/data-operand-independent-timing-instructions.html)
  does not list `VSHA512RNDS2`, `VSHA512MSG1` or `VSHA512MSG2` (`Avx.lean`),
  which take secret data in `vg_sha512_compress_shani`: that they, like
  the `SHA1*` and `SHA256*` instructions it does list, take a time
  independent of their data is an assumption no vendor statement covers.
* Calls (`call`) and returns (`ret`) are near (SDM Vol. 2, "CALL", "RET"),
  direct, or indirect through a register (`callr`, `icall`, the instruction
  of an indirect call, `Code.icall`). The return addresses are the next of
  the state's `unknowns`, which nothing constrains (see `TCB/Code.lean`).
  The function of each name is at the address of its symbol,
  `State.syms name`, as a static is (`ISA.fnAddr`).
* A `static` the code reads (`Artifact.consts`) is at the address
  `State.syms name`, where `name` is its name, which `leaSym` (`lea` of a
  RIP-relative operand, resolved by the linker) puts in a register. No
  instruction changes `syms`: a static's address is fixed for the run of
  the program.
* A table of constants an instruction carries (`aluTbl`, `movdquTbl`,
  `vmovdquTbl`, `vmovdqu32Tbl` and `ememTbl`, its name and its words) is the `static` of
  that name the emitter writes from it
  (`TCB/Rust.lean`), so that for the whole run of the program it is mapped
  readable at `State.syms name` and holds exactly those words, 8 bytes each,
  little-endian, and does not wrap around the address space; and no memory
  any code writes overlaps it: no region a contract lets a function write,
  nor the stack. This is what a Rust `static` without interior mutability
  is: an immutable object, which the linker places in read-only memory,
  apart from every other object and from the stack, and which no `&mut`
  (safe Rust cannot make one to it) nor any other pointer the program may
  write through can reach. So the model reads the words from the
  instruction rather than from `State.mem`, whose writes never reach it,
  and no contract states any of this. Its address, fixed when the program
  is loaded, does not depend on the data the code works on: an access to it
  is observed (`addrs`) as its offset in the table.
* `push` and `pop` (of 64-bit registers other than `rsp`) only occur as the
  push and pop of a frame (see `push`), as a sequence of them. A caller
  passes arguments on the stack by pushing them, the last first, just
  before the call: on the callee's entry the first is then at `[rsp + 8]`,
  above the return address.
* A frame may instead allocate a buffer of `bytes` bytes on the stack
  (`subRsp`, `sub rsp, bytes`), released by its pop (`addRsp`, `add rsp,
  bytes`); for 128 bytes, whose `sub` would take a 32-bit immediate, `add
  rsp, -128` and `sub rsp, -128`, as Go's assembler encodes its `ADJSP`,
  which records how they move the stack pointer. Neither writes memory.
  They write the flags, which the model leaves undefined (`none`),
  whichever of the two forms it is. `bytes` is positive, a multiple of 8
  and at most `frameMax`, as for the frames of the other models; a frame of
  more than a page is a `sub` for each of its steps, each followed by a
  probe of the stack, so that the allocation does not move `rsp` past a
  guard page below the stack ("Probes" in `Print.lean`).
* A frame's size may instead be in a register, at most a bound (`allocDyn`):
  its push is a loop that moves `rsp` a page at a time and probes the stack
  at each, then stores the stack pointer before it, the back chain, at the
  frame's bottom; its pop (`freeDyn`, `pop rsp`) loads `rsp` from there.
* The SSE registers `xmm0`–`xmm15` are modelled as 128 bits each (SDM Vol. 1
  §10.2.2), and separately the upper halves (bits 255:128) of the AVX
  registers `ymm0`–`ymm15` that alias them (SDM Vol. 1 §14.1.1) and bits
  511:256 of the AVX-512 registers `zmm0`–`zmm15` that alias those (SDM
  Vol. 1 §15.5). The legacy SSE instructions leave bits 511:128 unmodified;
  the VEX-encoded ones zero every bit above their vector length (SDM Vol. 1
  §14.1.3: "VEX.128 encoded … the upper bits (MAXVL-1:128) of the
  destination are zeroed", and each VEX.256 form's pseudocode ends with
  `DEST[MAXVL-1:256] := 0`), and so do the EVEX-encoded ones, of 256 or 512
  bits, unmasked (each EVEX form's pseudocode ends with `DEST[MAXVL-1:VL] :=
  0`). Registers `zmm16`–`zmm31`, which only EVEX-encoded instructions name,
  are held in `ymmH` (bits 255:0) and `zmmHiH` (bits 511:256). EVEX.256 and
  EVEX.128 writes zero their upper bits; VZEROUPPER only changes registers
  0–15 (Intel SDM Vol. 2, "VZEROUPPER").
* The opmask registers `k0`–`k7` (SDM Vol. 1, Chapter 15) are modelled,
  64 bits each (`State.kreg`). They are caller-saved (System V AMD64 psABI
  §3.2.1, Figure 3.4: `%k0`–`%k7`, "No" under "callee-saved"). `kmovwK`,
  `kmovwR`, `kxorw`, `kop`, `kmovqR`, `kmovqLoad` and `kmovqStore` move to,
  from and between them, `kortestq` tests them, and `vpblendmq`,
  `kBroadcastLoad`, `kAddSub`, `kAddSubBcst`, `ekop`, `evMaskLoad8` and
  `evMaskStore8`, `epub` and `epubLoad` are masked by one of `k1`–`k7` (`k0` in
  `EVEX.aaa` means
  no write mask, SDM Vol. 2 §2.7.1, and the model gives such an encoding
  no semantics). The byte compares (`KOp.cmp`, `kcmpLoad`) may name `k0`,
  as no write mask: they then compare every byte. Some masked instructions are sequences that the model
  treats as one instruction, as `push` is the sequence of a frame's pushes:
  the masked 512-bit moves `kLoad` and `kStore` (of quadwords) and `kLoad8`
  and `kStore8` (of bytes), each with the `kmovw k1, r32` (`kmovq k1, r64`
  for the bytes) before it that sets its mask; `vpcmpltuw`, a VPCMPUW into
  `k1` with the `kmovd r32, k1` after it that moves its result to a
  general-purpose register; `vpcompressw`, with the `kmovd k1, r32` before
  it; and `evCmpUq` and `evMaskAddQ`, which end with `kxorw k1, k1, k1`.
  Each leaves in `k1` what its sequence leaves there. Intel's guidance on
  data operand independent timing ("Data Operand Independent Timing
  Instruction Set Architecture (ISA) Guidance", the list of DOIT
  instructions and its note on masked instructions) gives the register
  forms of the opmask and masked instructions timing that does not depend
  on the mask, but says that a masked instruction with a memory operand
  may take different time depending on the mask register's value: those
  leak the mask (`addrs`). A masked move accesses exactly the quadwords (or
  bytes) its mask enables: the others are neither read nor written, and may
  be outside the permitted regions, as their faults are suppressed (SDM Vol. 2,
  "MOVDQU,VMOVDQU8/16/32/64", whose EVEX forms have the exceptions of Type
  E4.nb, Vol. 2A §2.8, Table 2-49, which suppress the memory faults of the
  elements whose mask bit is 0). Where an
  access is and which quadwords (or bytes) it enables can affect its timing
  (a masked-off element on an unmapped page may take a microcode assist), so
  it leaks both: its address and the mask, bits 7:0 (bits 63:0 for the
  bytes) of the register it moves to `k1` (`addrs`).
  No SSE, AVX or AVX-512 instruction has a memory operand except the
  unaligned `movdqu`/`vmovdqu`/`vmovdqu32` loads and stores, `movups`, the
  destinations of `vmovdStore` (`m32`), `vmovqStore` (`m64`) and
  `vextracti128Store` (`m128`), the sources of `vinserti128Load` and
  `vpmovzxbwLoad` (`m128`) and of `vpbroadcastdLoad` (`m32`),
  `vbroadcasti128`/`vbroadcasti32x4`, the quadword sources of `vmovqLoad` and
  `vpbroadcastqLoad` (`m64`), the `vmovdqu64` loads and stores
  (`evLoad`, `evStore`), the quadword source of `evBroadcastLoad` (`m64`),
  the 256-bit source of `e5InsertLoad` and destination of `e5ExtractStore`
  (`m256`), the 512-bit `vmovdqu64` loads and stores (`e5Load`, `e5Store`),
  the 256-bit source of `e5Broadcast` (`m256`), the quadword source of the
  embedded-broadcast forms `zbcst` (`m64bcst`), the doubleword source of
  `vpbroadcastdZ` (`m32`) and of the embedded-broadcast forms `zbcstd`
  (`m32bcst`), the source of `vmovshdupLoad` (`m512`), the second source of
  `vbinLoad` (`xmm3/m128` or `ymm3/m256`), the 256-bit second
  source of `vpmadd52Load` and `evMadd52Load` (`m256`), the masked
  moves `kLoad`, `kStore`, `kLoad8` and `kStore8` (`m512`), and the quadword
  source of `kBroadcastLoad` (`m64`), the embedded-broadcast second source
  of `kAddSubBcst` (`m64bcst`), `kmovqLoad` and `kmovqStore` (`m64`), the
  second source of `kcmpLoad` (`m512`), the sources of `emem`
  (`EMemOp.bytes`), the masked moves `evMaskLoad8` and `evMaskStore8` (`m512`
  or `m128`), and the stores `e5Store32` (`m512`) and `evStore128` (`m128`), which (like
  every VEX or EVEX memory operand but those of the aligned moves) need no alignment, and
  the aligned moves, the store `movdqaStore` and the load `EMemOp.vmovdqa64`,
  which fault unless their address is a multiple of 16 (of 64).
* MXCSR (SDM Vol. 1 §10.2.3) is modelled as a 32-bit value that only
  `ldmxcsr` and `stmxcsr` access: no other modelled instruction reads or
  writes it (integer instructions raise no SIMD floating-point exceptions).
  Its control bits (15:6) are callee-saved (see `Target.lean`). `lfence`
  has no architectural effect, so the model treats it as a no-op. As in
  the SDM, bits 31:16 are reserved: `ldmxcsr` of a value with any of them
  set faults. AMD processors with misaligned SSE mode define bit 17 as the
  control bit MM, "Misaligned Exception Mask" (AMD64 Architecture
  Programmer's Manual Vol. 1, "MXCSR Register"), which the model does not
  know, so code that saves and restores MXCSR clears bits 31:16 of the
  value it restores (`and r32, 65535`): a caller's MM = 1 would be cleared
  on return. Nothing is known to set it.
* MXCSR-configuration-dependent timing (MCDT): on some Intel processors,
  the multiplies of the model but `mul` and `mulx` (`pmuludq`, `vpmuludq`,
  `pmullw`, `vpmullw`, `pmulhw`, `vpmulhw`, `pmaddwd`, `vpmaddwd`,
  `pmulhrsw`, `vpmulhrsw`, `pmuldq`, `vpmuldq`, `pmulld`, `vpmulld`,
  `pmaddubsw`, `vpmaddubsw`, `vpmadd52luq` and `vpmadd52huq`), although on Intel's DOIT
  list, may take up to a cycle longer to retire for specific data values
  unless MXCSR holds `0x1FBF` (Intel, "MXCSR Configuration Dependent Timing", and
  its list of the instructions affected, "MCDT Data Operand Independent
  Timing Instructions"; the processors that enumerate `MCDT_NO`,
  CPUID.(EAX=7H,ECX=2):EDX[5], are not affected). The leakage model does
  not see this, so these instructions may only take secret operands while
  MXCSR holds `0x1FBF`, loaded before them and followed by `lfence`. They
  run after `vg_mcdt_enter` (`Spec/Mcdt.lean`), which the dispatcher of a
  function whose code has such an instruction runs first
  (`Printer.mcdt`, "Dispatchers" in `TCB/Rust.lean`): it sets MXCSR's
  status flags, keeping its control bits, which gives `0x1FBF` where they
  are the default (the dispatcher panics where they are not), then
  `lfence`. Nothing but a load of MXCSR clears the flags, and no other
  function loads it, so they hold until the function returns.
  `ci/check_mcdt.py` checks the generated code for both; `lfence` and the
  MXCSR instructions exist in the model for `vg_mcdt_enter`.
-/

@[expose] public section

namespace VG.X86_64

/-- Branch conditions (`jcc` suffixes), also those of `cmovcc`. -/
inductive Cond
  /-- `je`: ZF = 1 -/
  | e
  /-- `jne`: ZF = 0 -/
  | ne
  /-- `jb`: CF = 1 -/
  | b
  /-- `jae`: CF = 0 -/
  | ae
  /-- `ja`: CF = 0 and ZF = 0 -/
  | a
  /-- `jbe`: CF = 1 or ZF = 1 -/
  | be
  /-- `js`: SF = 1 -/
  | s
  /-- `jns`: SF = 0 -/
  | ns
  /-- `jl`: SF ≠ OF -/
  | l
  /-- `jge`: SF = OF -/
  | ge
  /-- `jle`: ZF = 1 or SF ≠ OF -/
  | le
  /-- `jg`: ZF = 0 and SF = OF -/
  | g
  deriving DecidableEq, Repr

/-- Whether a condition holds (SDM Vol. 2, "Jcc" and "CMOVcc", the
description of each condition: E, "equal (ZF=1)"; NE, "not equal (ZF=0)";
B, "below (CF=1)"; AE, "above or equal (CF=0)"; A, "above (CF=0 and ZF=0)"; BE,
"below or equal (CF=1 or ZF=1)"; S, "sign (SF=1)"; NS, "not sign (SF=0)"; L, "less (SF≠ OF)"; GE, "greater or equal
(SF=OF)"; LE, "less or equal (ZF=1 or SF≠ OF)"; G, "greater (ZF=0 and
SF=OF)"); `none`, and so a fault, if a flag it reads is undefined, even where
its other flags decide it. -/
def eval : Cond → State → Option Bool
  | .e, s => s.zf
  | .ne, s => s.zf.map (!·)
  | .b, s => s.cf
  | .ae, s => s.cf.map (!·)
  | .a, s => s.cf.bind fun c => s.zf.map fun z => !c && !z
  | .be, s => s.cf.bind fun c => s.zf.map fun z => c || z
  | .s, s => s.sf
  | .ns, s => s.sf.map (!·)
  | .l, s => s.sf.bind fun n => s.of.map fun o => n != o
  | .ge, s => s.sf.bind fun n => s.of.map fun o => n == o
  | .le, s => s.zf.bind fun z => s.sf.bind fun n => s.of.map fun o => z || n != o
  | .g, s => s.zf.bind fun z => s.sf.bind fun n => s.of.map fun o => !z && n == o

/-- SDM Vol. 2, "CMOVcc—Conditional Move", for 64-bit operands (`REX.W + 0F
4x /r`, `CMOVcc r64, r/m64`): `temp := SRC; IF condition TRUE THEN DEST :=
temp; FI;` (its `ELSE IF (OperandSize = 32 and IA-32e mode active) THEN
DEST[63:32] := 0` is for 32-bit operands only); "Flags Affected: None." The
source is read whether or not the condition holds, so a memory source
outside the readable regions faults either way (and its address is
accessed, `addrs`). An immediate source does not exist, and a condition on
an undefined flag faults, as a branch on it does. -/
def execCmov (cc : Cond) (dst : Reg) (src : Src) (s : State) : Option State :=
  match src with
  | .imm _ => none
  | _ => (readSrc s src).bind fun temp => (eval cc s).map fun c =>
    if c then s.setReg dst temp else s

/-- `execCmov` for 32-bit operands (`0F 4x /r`, `CMOVcc r32, r/m32`) with a
register source: `temp := SRC; IF condition TRUE THEN DEST := temp; ELSE IF
(OperandSize = 32 and IA-32e mode active) THEN DEST[63:32] := 0; FI;`, so
that bits 63:32 of the destination are zeroed whether or not the condition
holds. -/
def execCmov32 (cc : Cond) (dst src : Reg) (s : State) : Option State :=
  (eval cc s).map fun c => s.setReg32 dst ((if c then s.gpr src else s.gpr dst).setWidth 32)

/-- The size of the operands of `cmpMem`: 8, 16, 32 or 64 bits. -/
inductive OpSize | b | w | d | q
  deriving DecidableEq, Repr

inductive Instr
  /-- `mov dst, src` (64-bit) -/
  | mov (dst : Reg) (src : Src)
  /-- `mov QWORD PTR [dst], src` -/
  | store (dst : MemOp) (src : Reg)
  /-- `mov QWORD PTR [dst], imm32` (`REX.W C7 /0 id`): the immediate,
  sign-extended to 64 bits. -/
  | storeImm (dst : MemOp) (imm : BitVec 32)
  /-- Two-operand ALU instruction `op dst, src` (64-bit). -/
  | alu (op : AluOp) (dst : Reg) (src : Src)
  /-- `mov r32, src` (32-bit; `DWORD PTR` for a memory source). An immediate
  is used as is. The result is zero-extended into the 64-bit register. -/
  | mov32 (dst : Reg) (src : Src)
  /-- `mov DWORD PTR [dst], r32` -/
  | store32 (dst : MemOp) (src : Reg)
  /-- Two-operand ALU instruction `op r32, src` (32-bit; `DWORD PTR` for a
  memory source). An immediate is used as is. -/
  | alu32 (op : AluOp) (dst : Reg) (src : Src)
  /-- `op r32, count` (32-bit) with an immediate count. Only counts `1 ≤ count ≤ 31`
  are modelled; any other count faults. -/
  | shift32 (op : ShiftOp) (dst : Reg) (count : Nat)
  /-- `bswap r32` -/
  | bswap32 (dst : Reg)
  /-- `rorx r32, r32, count` (`VEX.LZ.F2.0F3A.W0 F0 /r ib`, BMI2): `src`
  rotated right, into `dst`, without affecting the flags. Only counts
  `1 ≤ count ≤ 31` are modelled; any other count faults. -/
  | rorx32 (dst src : Reg) (count : Nat)
  /-- `andn r32, r32, r32` (`VEX.LZ.0F38.W0 F2 /r`, BMI1): `dst := ¬src1 ∧ src2`. -/
  | andn32 (dst src1 src2 : Reg)
  /-- `rorx r64, r64, count` (`VEX.LZ.F2.0F3A.W1 F0 /r ib`, BMI2): `src`
  rotated right, into `dst`, without affecting the flags. Only counts
  `1 ≤ count ≤ 63` are modelled; any other count faults. -/
  | rorx (dst src : Reg) (count : Nat)
  /-- `andn r64, r64, r64` (`VEX.LZ.0F38.W1 F2 /r`, BMI1): `dst := ¬src1 ∧ src2`. -/
  | andn (dst src1 src2 : Reg)
  /-- `movzx r32, BYTE PTR [src]`: the byte, zero-extended into the 64-bit register. -/
  | movzx8 (dst : Reg) (src : MemOp)
  /-- `movzx r32, WORD PTR [src]`: the word, zero-extended into the 64-bit register. -/
  | movzx16 (dst : Reg) (src : MemOp)
  /-- `mov BYTE PTR [dst], r8`: the low byte of `src`. -/
  | store8 (dst : MemOp) (src : Reg)
  /-- `mov WORD PTR [dst], r16`: the low 16 bits of `src`. -/
  | store16 (dst : MemOp) (src : Reg)
  /-- `mov BYTE PTR [dst], imm8` (`C6 /0 ib`) -/
  | storeImm8 (dst : MemOp) (imm : BitVec 8)
  /-- `mov r8, BYTE PTR [src]` (`8A /r`): the byte, into the low byte of
  `dst`, whose other bits are unchanged. -/
  | movLow8 (dst : Reg) (src : MemOp)
  /-- `mov r16, WORD PTR [src]` (`66 8B /r`): the word, into the low 16 bits
  of `dst`, whose other bits are unchanged. -/
  | movLow16 (dst : Reg) (src : MemOp)
  /-- `movzx r32, r8` (`0F B6 /r`): the low byte of `src`, zero-extended into
  the 64-bit register. -/
  | movzx8r (dst src : Reg)
  /-- `movzx r32, r16` (`0F B7 /r`): the low 16 bits of `src`, zero-extended
  into the 64-bit register. -/
  | movzx16r (dst src : Reg)
  /-- `movzx r64, r16` (`REX.W 0F B7 /r`): what `movzx16r` does, in its
  64-bit form. -/
  | movzx16rq (dst src : Reg)
  /-- `cmp r8, r8` (`38 /r`): the flags of `a - b`, of the registers' low
  bytes. -/
  | cmp8 (a b : Reg)
  /-- `cmp [m], r` (`38 /r`, `66 39 /r`, `39 /r`, `REX.W 39 /r`): the flags of
  the 1, 2, 4 or 8 bytes at `m` minus the low bits of `r`. -/
  | cmpMem (size : OpSize) (m : MemOp) (r : Reg)
  /-- `shl r8, count` (`C0 /4 ib`, `D0 /4`) of the low byte of `dst`, whose
  other bits are unchanged. Only counts `1 ≤ count ≤ 7` are modelled; any
  other count faults. -/
  | shl8 (dst : Reg) (count : Nat)
  /-- `bswap r64` -/
  | bswap (dst : Reg)
  /-- `op r64, count` (64-bit) with an immediate count. Only counts `1 ≤ count ≤ 63`
  are modelled; any other count faults. -/
  | shift (op : ShiftOp) (dst : Reg) (count : Nat)
  /-- `op r64, cl` (64-bit; `REX.W + D3 /4`, `/5`, `/7`): `dst` shifted by
  `cl` masked to 6 bits (`execShiftCl`). -/
  | shiftCl (op : VarShiftOp) (dst : Reg)
  /-- `shlx` or `shrx r64, r64, r64` (`VEX.LZ.66.0F38.W1 F7 /r`,
  `VEX.LZ.F2.0F38.W1 F7 /r`, BMI2): `src` shifted by `cnt` masked to 6
  bits, into `dst`, without affecting the flags (`execShiftx`). -/
  | shiftx (op : ShiftxOp) (dst src cnt : Reg)
  /-- `movabs r64, imm64`: `MOV r64, imm64` (REX.W + B8+rd io), a full 64-bit
  immediate. -/
  | movImm64 (dst : Reg) (v : BitVec 64)
  /-- `lea r64, [rip + name]` (REX.W + 8D /r, with a RIP-relative memory
  operand): the address of the `static` `name`, `State.syms name`. -/
  | leaSym (dst : Reg) (name : String)
  /-- `lea r64, [src]` (`REX.W 8D /r`): the effective address of `src`, which
  is not accessed. -/
  | lea (dst : Reg) (src : MemOp)
  /-- `inc r64` (`REX.W FF /0`) with a register operand: `dst := dst + 1`, CF
  unchanged. -/
  | inc (dst : Reg)
  /-- `dec r64` (`REX.W FF /1`) with a register operand: `dst := dst - 1`, CF
  unchanged. -/
  | dec (dst : Reg)
  /-- `lea r32, [src]` (`8D /r`): the low 32 bits of the effective address of
  `src`, which is not accessed, zero-extended into the 64-bit register. -/
  | lea32 (dst : Reg) (src : MemOp)
  /-- `inc r32` (`FF /0`): as `inc`, on 32 bits. -/
  | inc32 (dst : Reg)
  /-- `dec r32` (`FF /1`): as `dec`, on 32 bits. -/
  | dec32 (dst : Reg)
  /-- `neg r64` (`REX.W F7 /3`) with a register operand: `dst := 0 - dst`. -/
  | neg (dst : Reg)
  /-- `op r64, QWORD PTR [m]` (REX.W + 03 /r, 2B /r, 23 /r, 0B /r, 33 /r,
  3B /r, 85 /r, 13 /r, 1B /r: the memory forms of `alu`), whose base register
  holds the address of the `static` `name`, whose words are `words`: the
  emitter writes that static from this instruction (`TCB/Rust.lean`). -/
  | aluTbl (op : AluOp) (dst : Reg) (m : MemOp) (name : String) (words : List (BitVec 64))
  /-- `movdqu xmm, XMMWORD PTR [src]` (`F3 0F 6F /r`) -/
  | movdquLoad (dst : XReg) (src : MemOp)
  /-- `movdqu XMMWORD PTR [dst], xmm` (`F3 0F 7F /r`) -/
  | movdquStore (dst : MemOp) (src : XReg)
  /-- `movdqa XMMWORD PTR [dst], xmm` (`66 0F 7F /r`): faults unless the
  address is a multiple of 16. -/
  | movdqaStore (dst : MemOp) (src : XReg)
  /-- `movdqu xmm, XMMWORD PTR [m]` (`F3 0F 6F /r`), whose base register
  holds the address of the `static` `name`, whose words are `words`: the
  emitter writes that static from this instruction (`TCB/Rust.lean`), as for
  `aluTbl` and `vmovdquTbl`. -/
  | movdquTbl (dst : XReg) (m : MemOp) (name : String) (words : List (BitVec 64))
  /-- `movq r64, xmm` (`66 REX.W 0F 7E /r`, SSE2): the low quadword of `src`. -/
  | movqR (dst : Reg) (src : XReg)
  /-- `pmovmskb r32, xmm` (`66 0F D7 /r`, SSE2): the most significant bit of
  each byte of `src`, into `dst`: what `vpmovmskb` of an `xmm` does. -/
  | pmovmskb (dst : Reg) (src : XReg)
  /-- An SSE instruction that writes only an SSE register. -/
  | xop (op : XOp)
  /-- An AVX instruction that writes only vector registers. -/
  | vop (op : VOp)
  /-- `vmovdqu xmm, XMMWORD PTR [src]` (`VEX.128.F3.0F.WIG 6F /r`) or
  `vmovdqu ymm, YMMWORD PTR [src]` (`VEX.256.F3.0F.WIG 6F /r`) -/
  | vmovdquLoad (len : VLen) (dst : XReg) (src : MemOp)
  /-- `vmovdqu XMMWORD PTR [dst], xmm` (`VEX.128.F3.0F.WIG 7F /r`) or
  `vmovdqu YMMWORD PTR [dst], ymm` (`VEX.256.F3.0F.WIG 7F /r`) -/
  | vmovdquStore (len : VLen) (dst : MemOp) (src : XReg)
  /-- `vmovdqu ymm, YMMWORD PTR [m]` (`VEX.256.F3.0F.WIG 6F /r`), whose base
  register holds the address of the `static` `name`, whose words are
  `words`: the emitter writes that static from this instruction
  (`TCB/Rust.lean`), as for `aluTbl`. -/
  | vmovdquTbl (dst : XReg) (m : MemOp) (name : String) (words : List (BitVec 64))
  /-- `vbroadcasti128 ymm, XMMWORD PTR [src]` (`VEX.256.66.0F38.W0 5A /r`) -/
  | vbroadcasti128 (dst : XReg) (src : MemOp)
  /-- `vmovq xmm, QWORD PTR [src]` (`VEX.128.F3.0F.WIG 7E /r`) -/
  | vmovqLoad (dst : XReg) (src : MemOp)
  /-- `vpbroadcastq ymm, QWORD PTR [src]` (`VEX.256.66.0F38.W0 59 /r`) -/
  | vpbroadcastqLoad (dst : XReg) (src : MemOp)
  /-- `op xmm1, xmm2, XMMWORD PTR [src2]` or `op ymm1, ymm2, YMMWORD PTR
  [src2]`: the form of `VOp.vbin op` whose second source is the 16 or 32
  bytes at `src2` (`xmm3/m128`, `ymm3/m256`, the same opcode as the register
  form with a memory `ModRM.rm`). -/
  | vbinLoad (op : VBinOp) (len : VLen) (dst src1 : XReg) (src2 : MemOp)
  /-- `vpmovmskb r32, xmm` (`VEX.128.66.0F.WIG D7 /r`) or `vpmovmskb r32,
  ymm` (`VEX.256.66.0F.WIG D7 /r`): the most significant bit of each byte of
  `src`, into `dst`. -/
  | vpmovmskb (len : VLen) (dst : Reg) (src : XReg)
  /-- An AVX-512 instruction with 512-bit operands that writes only vector registers. -/
  | zop (op : ZOp)
  /-- `vmovdqu32 zmm, ZMMWORD PTR [src]` (`EVEX.512.F3.0F.W0 6F /r`) -/
  | vmovdqu32Load (dst : XReg) (src : MemOp)
  /-- `vmovdqu32 zmm, ZMMWORD PTR [m]` (`EVEX.512.F3.0F.W0 6F /r`), whose base
  register holds the address of the `static` `name`, whose words are
  `words`: the emitter writes that static from this instruction
  (`TCB/Rust.lean`), as for `aluTbl`. -/
  | vmovdqu32Tbl (dst : XReg) (m : MemOp) (name : String) (words : List (BitVec 64))
  /-- `vmovdqu32 ZMMWORD PTR [dst], zmm` (`EVEX.512.F3.0F.W0 7F /r`) -/
  | vmovdqu32Store (dst : MemOp) (src : XReg)
  /-- `vmovshdup zmm, ZMMWORD PTR [src]` (`EVEX.512.F3.0F.W0 16 /r`): the odd
  doublewords at `src`, each also in the even doubleword below it. -/
  | vmovshdupLoad (dst : XReg) (src : MemOp)
  /-- `vbroadcasti32x4 zmm, XMMWORD PTR [src]` (`EVEX.512.66.0F38.W0 5A /r`) -/
  | vbroadcasti32x4 (dst : XReg) (src : MemOp)
  /-- The same EVEX.512 broadcast, with its destination in `zmm16`–`zmm31`.
  Intel SDM Vol. 2, "VBROADCAST": `EVEX.512.66.0F38.W0 5A /r`, AVX512F;
  `DEST[i+127:i] := SRC[127:0]` for all four lanes, with no write mask.
  Vol. 2 §2.7.1 describes the five-bit EVEX destination register specifier. -/
  | vbroadcasti32x4H (dst : HReg) (src : MemOp)
  /-- `op zmm1, zmm2, QWORD PTR [src2]{1to8}`, an AVX-512 instruction whose
  second source is the quadword at `src2` broadcast to every quadword
  (`m64bcst`, `EVEX.b = 1`): `vpmuludq` (`EVEX.512.66.0F.W1 F4 /r`),
  `vpandq` (`EVEX.512.66.0F.W1 DB /r`) or `vporq` (`EVEX.512.66.0F.W1 EB
  /r`). -/
  | zbcst (op : ZBcstOp) (dst src1 : XReg) (src2 : MemOp)
  /-- `vpbroadcastd zmm, DWORD PTR [src]` (`EVEX.512.66.0F38.W0 58 /r`),
  AVX512F: the doubleword at `src` in every doubleword of `dst`. -/
  | vpbroadcastdZ (dst : XReg) (src : MemOp)
  /-- `op zmm1, zmm2, DWORD PTR [src2]{1to16}`, an AVX-512 instruction whose
  second source is the doubleword at `src2` broadcast to every doubleword
  (`m32bcst`, `EVEX.b = 1`): `vpaddd` (`EVEX.512.66.0F.W0 FE /r`). -/
  | zbcstd (op : ZBcstDOp) (dst src1 : XReg) (src2 : MemOp)
  /-- `vpmadd52luq ymm1, ymm2, YMMWORD PTR [src2]` (`EVEX.256.66.0F38.W1 B4
  /r`), or with `hi` `vpmadd52huq ymm1, ymm2, YMMWORD PTR [src2]`
  (`EVEX.256.66.0F38.W1 B5 /r`), AVX512_IFMA and AVX512VL: the forms of
  `VOp.vpmadd52luq` and `VOp.vpmadd52huq` whose second source is the 32
  bytes at `src2` (`ymm3/m256`), unmasked and without embedded broadcast. -/
  | vpmadd52Load (hi : Bool) (dst src1 : XReg) (src2 : MemOp)
  /-- An `EVEX.256` instruction, of any of `ymm0`–`ymm31`, that writes only
  a vector register (`Evex.lean`). -/
  | eop (op : EOp)
  /-- `vmovdqu64 ymm1, YMMWORD PTR [src]` (`EVEX.256.F3.0F.W1 6F /r`) -/
  | evLoad (dst : VReg) (src : MemOp)
  /-- `vmovdqu64 YMMWORD PTR [dst], ymm1` (`EVEX.256.F3.0F.W1 7F /r`) -/
  | evStore (dst : MemOp) (src : VReg)
  /-- `vpmadd52luq ymm1, ymm2, YMMWORD PTR [src2]` (`EVEX.256.66.0F38.W1 B4
  /r`), or with `hi` `vpmadd52huq` (`EVEX.256.66.0F38.W1 B5 /r`): as
  `vpmadd52Load`, of any of `ymm0`–`ymm31`. -/
  | evMadd52Load (hi : Bool) (dst src1 : VReg) (src2 : MemOp)
  /-- An `EVEX.512` instruction, of any of `zmm0`–`zmm31`, that writes only
  a vector register (`Evex.lean`). -/
  | e5op (op : E5Op)
  /-- `vpbroadcastq ymm1, QWORD PTR [src]` (`EVEX.256.66.0F38.W1 59 /r`),
  AVX512F and AVX512VL, of any of `ymm0`–`ymm31`: the quadword at `src` in
  every quadword of `dst`. -/
  | evBroadcastLoad (dst : VReg) (src : MemOp)
  /-- `vinserti64x4 zmm1, zmm2, YMMWORD PTR [src2], imm8`
  (`EVEX.512.66.0F3A.W1 3A /r ib`), AVX512F: the form of
  `E5Op.vinserti64x4` whose second source is the 32 bytes at `src2`. -/
  | e5InsertLoad (dst src1 : VReg) (src2 : MemOp) (imm : BitVec 8)
  /-- `vextracti64x4 YMMWORD PTR [dst], zmm1, imm8` (`EVEX.512.66.0F3A.W1
  3B /r ib`), AVX512F: the low (`imm8[0] = 0`) or high 256 bits of `src`
  to the 32 bytes at `dst`. -/
  | e5ExtractStore (dst : MemOp) (src : VReg) (imm : BitVec 8)
  /-- `vmovdqu64 zmm1, ZMMWORD PTR [src]` (`EVEX.512.F3.0F.W1 6F /r`), of any
  of `zmm0`–`zmm31` -/
  | e5Load (dst : VReg) (src : MemOp)
  /-- `vmovdqu64 ZMMWORD PTR [dst], zmm1` (`EVEX.512.F3.0F.W1 7F /r`), of any
  of `zmm0`–`zmm31` -/
  | e5Store (dst : MemOp) (src : VReg)
  /-- `vbroadcasti64x4 zmm1, YMMWORD PTR [src]` (`EVEX.512.66.0F38.W1 5B /r`):
  the 32 bytes at `src` in both halves of `dst` -/
  | e5Broadcast (dst : VReg) (src : MemOp)
  /-- `kmovw k1, r32` (`VEX.L0.0F.W0 92 /r`), then `vmovdqu64 zmm1 {k1}{z},
  ZMMWORD PTR [src]` (`EVEX.512.F3.0F.W1 6F /r`), with zeroing-masking: the
  quadwords of the 64 bytes at `src` that bits 7:0 of `mask` enable, the
  others zero. -/
  | kLoad (mask : Reg) (dst : XReg) (src : MemOp)
  /-- `kmovw k1, r32` (`VEX.L0.0F.W0 92 /r`), then `vmovdqu64 ZMMWORD PTR
  [dst] {k1}, zmm1` (`EVEX.512.F3.0F.W1 7F /r`), with merging-masking: the
  quadwords of `src` that bits 7:0 of `mask` enable, stored to the 64 bytes
  at `dst`. -/
  | kStore (dst : MemOp) (mask : Reg) (src : XReg)
  /-- `kmovq k1, r64` (`VEX.L0.F2.0F.W1 92 /r`), then `vmovdqu8 zmm1 {k1}{z},
  ZMMWORD PTR [src]` (`EVEX.512.F2.0F.W0 6F /r`), with zeroing-masking: the
  bytes of the 64 at `src` that bits 63:0 of `mask` enable, the others
  zero. -/
  | kLoad8 (mask : Reg) (dst : XReg) (src : MemOp)
  /-- `kmovq k1, r64` (`VEX.L0.F2.0F.W1 92 /r`), then `vmovdqu8 ZMMWORD PTR
  [dst] {k1}, zmm1` (`EVEX.512.F2.0F.W0 7F /r`), with merging-masking: the
  bytes of `src` that bits 63:0 of `mask` enable, stored to the 64 bytes at
  `dst`. -/
  | kStore8 (dst : MemOp) (mask : Reg) (src : XReg)
  /-- `vpcmpuw k1, zmm1, zmm2, 1` (`EVEX.512.66.0F3A.W1 3E /r ib`, the
  predicate 1, `LT`), then `kmovd r32, k1` (`VEX.L0.F2.0F.W0 93 /r`): bit
  `j` of `dst` is whether word `j` of `zmm1` is less than word `j` of
  `zmm2`, unsigned, for `j` from 0 to 31, and its bits 63:32 are zero
  (see `cmpltuMask`). -/
  | vpcmpltuw (dst : Reg) (src1 src2 : XReg)
  /-- `kmovd k1, r32` (`VEX.L0.F2.0F.W0 92 /r`), then `vpcompressw zmm1
  {k1}{z}, zmm2` (`EVEX.512.66.0F38.W1 63 /r`), with zeroing-masking: the
  words of `src` that bits 31:0 of `mask` select, in order, at the bottom of
  `dst`, zeros above them (see `compressWord`). It leaks both operands
  (`addrs`), so code that gives it secret data is not `ConstantTime`. -/
  | vpcompressw (dst : XReg) (mask : Reg) (src : XReg)
  /-- `vpcmpuq k1, ymm1, ymm2, imm8` (`EVEX.256.66.0F3A.W1 1E /r ib`),
  then `kmovw r32, k1` and `kxorw k1, k1, k1`. The low four bits of
  the destination give the results of unsigned quadword comparisons, with
  predicate equal (0) or greater than (6). The other bits and k1 are zero. -/
  | evCmpUq (gt : Bool) (dst : Reg) (src1 src2 : VReg)
  /-- `kmovw k1, r32; vpaddq ymm1 {k1}, ymm2, ymm3; kxorw k1, k1, k1`.
  Add the quadwords selected by bits 3:0 of `mask`. Other quadwords retain
  their destination value. Bits above the vector length and k1 are zero. -/
  | evMaskAddQ (mask : Reg) (dst src1 src2 : VReg)
  /-- `kmovw k1, r32` (`VEX.L0.0F.W0 92 /r`): bits 15:0 of `src` to `dst`,
  zero-extended. -/
  | kmovwK (dst : KReg) (src : Reg)
  /-- `kmovw r32, k1` (`VEX.L0.0F.W0 93 /r`): bits 15:0 of `src` to `dst`,
  zero-extended. -/
  | kmovwR (dst : Reg) (src : KReg)
  /-- `kxorw k1, k2, k3` (`VEX.L1.0F.W0 47 /r`) -/
  | kxorw (dst src1 src2 : KReg)
  /-- `vpblendmq zmm1 {k1}, zmm2, zmm3` (`EVEX.512.66.0F38.W1 64 /r`),
  with merging-masking, of any of `zmm0`–`zmm31`: each quadword of `src2`
  that `mask` enables, else the quadword of `src1` (`maskBlendQ`). `mask` is
  one of `k1`–`k7`: with `k0` (no write mask) the model has no
  semantics for it. -/
  | vpblendmq (dst : VReg) (mask : KReg) (src1 src2 : VReg)
  /-- `vpbroadcastq zmm1 {k1}, QWORD PTR [src]` (`EVEX.512.66.0F38.W1 59
  /r`), with merging-masking, of any of `zmm0`–`zmm31`: the quadword at
  `src` in each quadword of `dst` that `mask` enables, the others
  unchanged. `mask` is one of `k1`–`k7`, as for `vpblendmq`. -/
  | kBroadcastLoad (dst : VReg) (mask : KReg) (src : MemOp)
  /-- `vpaddq ymm1 {k1}, ymm2, ymm3` (`EVEX.256.66.0F.W1 D4 /r`) or, when
  `sub`, `vpsubq ymm1 {k1}, ymm2, ymm3` (`EVEX.256.66.0F.W1 FB /r`), with
  merging-masking, of any of `ymm0`–`ymm31`: in each quadword that bits 3:0
  of `mask` enable, the sum (difference) of those of `src1` and `src2`
  modulo 2^64, else the quadword of `dst` (`maskArithQ`). `mask` is one of
  `k1`–`k7`, as for `vpblendmq`. -/
  | kAddSub (sub : Bool) (dst : VReg) (mask : KReg) (src1 src2 : VReg)
  /-- `vpaddq ymm1 {k1}, ymm2, QWORD PTR [src2]{1to4}` (`EVEX.256.66.0F.W1 D4
  /r`, `ymm3/m256/m64bcst` with `EVEX.b` set) or, when `sub`, `vpsubq`
  (`EVEX.256.66.0F.W1 FB /r`): as `kAddSub`, with the quadword at `src2` in
  each quadword of the second source. -/
  | kAddSubBcst (sub : Bool) (dst : VReg) (mask : KReg) (src1 : VReg) (src2 : MemOp)
  /-- An `EVEX` instruction on registers that writes only a vector register, for
  public data only (`Evex.lean`): it leaks all its operands (`addrs`), as
  `popcnt` does. -/
  | epub (op : EPubOp) (dst : VReg)
  /-- The same with a memory source. It leaks its address, the registers it reads
  and the bytes it loads (`addrs`). -/
  | epubLoad (op : EPubLoadOp) (dst : VReg) (src : MemOp)
  /-- `pdep r64, r64, r64` (`VEX.LZ.F2.0F38.W1 F5 /r`, BMI2) with a register
  mask: the low bits of `src`, in order, where `mask` has a 1, and 0 elsewhere.
  It leaks both sources (`addrs`), as `bzhi` does. -/
  | pdep (dst src mask : Reg)
  /-- An instruction that writes only an opmask register, from registers
  (`Evex.lean`). -/
  | kop (op : KOp)
  /-- `kmovq r64, k1` (`VEX.L0.F2.0F.W1 93 /r`) -/
  | kmovqR (dst : Reg) (src : KReg)
  /-- `kmovq k1, QWORD PTR [src]` (`VEX.L0.0F.W1 90 /r`) -/
  | kmovqLoad (dst : KReg) (src : MemOp)
  /-- `kmovq QWORD PTR [dst], k1` (`VEX.L0.0F.W1 91 /r`) -/
  | kmovqStore (dst : MemOp) (src : KReg)
  /-- `kortestq k1, k2` (`VEX.L0.0F.W1 98 /r`): ZF := whether their OR is 0,
  CF := whether it is all ones. -/
  | kortestq (src1 src2 : KReg)
  /-- `KOp.cmp` with the 64 bytes at `src2` as its second source. -/
  | kcmpLoad (op : KCmpOp) (dst mask : KReg) (src1 : VReg) (src2 : MemOp)
  /-- An `EVEX.512` instruction on registers under a write mask (`Evex.lean`),
  zeroing the elements it masks off if `zero`. `mask` is one of `k1`–`k7`, as
  for `vpblendmq`. -/
  | ekop (op : EKOp) (dst : VReg) (mask : KReg) (zero : Bool)
  /-- An `EVEX` instruction with a memory source that writes only a vector
  register (`Evex.lean`). -/
  | emem (op : EMemOp) (dst : VReg) (src : MemOp)
  /-- `emem op dst m` whose base register holds the address of the `static`
  `name`, whose words are `words`: the emitter writes that static from this
  instruction (`TCB/Rust.lean`), as for `aluTbl`. -/
  | ememTbl (op : EMemOp) (dst : VReg) (m : MemOp) (name : String) (words : List (BitVec 64))
  /-- `vmovdqu8 zmm1 {k1}{z}, ZMMWORD PTR [src]` (`EVEX.512.F2.0F.W0 6F /r`), or
  unless `wide` `vmovdqu8 xmm1 {k1}{z}, XMMWORD PTR [src]`
  (`EVEX.128.F2.0F.W0 6F /r`): the bytes at `src` that `mask` enables, the
  others zero, of any of `zmm0`–`zmm31`. As the second instruction of `kLoad8`,
  whose mask is moved to `k1` with it. `mask` is one of `k1`–`k7`. -/
  | evMaskLoad8 (wide : Bool) (dst : VReg) (mask : KReg) (src : MemOp)
  /-- `vmovdqu8 ZMMWORD PTR [dst] {k1}, zmm1` (`EVEX.512.F2.0F.W0 7F /r`): the
  bytes of `src` that `mask` enables, as the second instruction of `kStore8`. -/
  | evMaskStore8 (dst : MemOp) (mask : KReg) (src : VReg)
  /-- `vmovdqu32 ZMMWORD PTR [dst], zmm1` (`EVEX.512.F3.0F.W0 7F /r`), of any of
  `zmm0`–`zmm31` -/
  | e5Store32 (dst : MemOp) (src : VReg)
  /-- `vmovdqu64 XMMWORD PTR [dst], xmm1` (`EVEX.128.F3.0F.W1 7F /r`), of any of
  `xmm0`–`xmm31` -/
  | evStore128 (dst : MemOp) (src : VReg)
  /-- `vmovq r64, xmm1` (`EVEX.128.66.0F.W1 7E /r`), of any of
  `xmm0`–`xmm31` -/
  | evmovqR (dst : Reg) (src : VReg)
  /-- `neg r32` (`F7 /3`) -/
  | neg32 (dst : Reg)
  /-- `stmxcsr DWORD PTR [dst]` (`NP 0F AE /3`) -/
  | stmxcsr (dst : MemOp)
  /-- `ldmxcsr DWORD PTR [src]` (`NP 0F AE /2`) -/
  | ldmxcsr (src : MemOp)
  /-- `lfence` (`NP 0F AE E8`) -/
  | lfence
  /-- `mul r64` (REX.W + F7 /4): the unsigned product `RDX:RAX := RAX * r64`. -/
  | mul (src : Reg)
  /-- `imul r64, r64` (`REX.W 0F AF /r`): the low 64 bits of the product
  `dst := dst * src`, the same for signed and unsigned operands. -/
  | imul (dst src : Reg)
  /-- `imul r32, r32` (`0F AF /r`): the low 32 bits of the product, zero-extended
  into the 64-bit register. -/
  | imul32 (dst src : Reg)
  /-- `imul r64, r64, imm32` (`REX.W 69 /r id`) with a register source: the
  low 64 bits of the product `dst := src * imm`, the immediate sign-extended
  to 64 bits, the same for signed and unsigned operands. -/
  | imul3 (dst src : Reg) (imm : BitVec 32)
  /-- `imul r32, r32, imm32` (`69 /r id`) with a register source: the low 32
  bits of the product `dst := src * imm`, the same for signed and unsigned
  operands, zero-extended into the 64-bit register. -/
  | imul32Imm (dst src : Reg) (imm : BitVec 32)
  /-- `shld r64, r64, imm8` (`REX.W 0F A4 /r ib`) with a register
  destination: `dst` shifted left by `n`, the top `n` bits of `src` shifted
  in. -/
  | shld (dst src : Reg) (n : Nat)
  /-- `btr r64, imm8` (`REX.W 0F BA /6 ib`) with a register operand: CF :=
  bit `n` of `dst`, which is then cleared. -/
  | btr (dst : Reg) (n : Nat)
  /-- `bt r32, imm8` (`0F BA /4 ib`) with a register operand: CF := bit `n`
  of `src`. Only `n < 32` is modelled; any other faults. -/
  | bt32 (src : Reg) (n : Nat)
  /-- `bts r32, r32` (`0F AB /r`) with a register destination: CF := bit `src
  mod 32` of `dst`, which is then set; the result is zero-extended. -/
  | bts32 (dst src : Reg)
  /-- `popcnt r64, r64` (`F3 REX.W 0F B8 /r`) with a register source: the
  number of bits of `src` that are 1. It leaks `src` (`addrs`), so code that
  gives it secret data is not `ConstantTime`. -/
  | popcnt (dst src : Reg)
  /-- `bsf r64, r64` (`REX.W 0F BC /r`), `bsr r64, r64` (`REX.W 0F BD /r`) and
  `tzcnt r64, r64` (`F3 REX.W 0F BC /r`, BMI1) with a register source: the
  index of the lowest (`bsf`, `tzcnt`) or highest (`bsr`) bit of `src` that is
  1. If `src` is 0, `bsf` and `bsr` fault and `tzcnt` is 64. They leak `src`
  (`addrs`), as `popcnt` does. -/
  | bitScan (op : BitScan) (dst src : Reg)
  /-- `bzhi r64, r64, r64` (`VEX.LZ.0F38.W1 F5 /r`, BMI2) with a register
  source: `src` with its bits from the index in the low byte of `idx` up
  cleared. It leaks `src` and `idx` (`addrs`), as `popcnt` does its source. -/
  | bzhi (dst src idx : Reg)
  /-- `bextr r64, r64, r64` (`VEX.LZ.0F38.W1 F7 /r`, BMI1) with a register
  source: the bits of `src` from the start in the low byte of `ctl`, as many as
  the byte above it says. It leaks `src` and `ctl` (`addrs`), as `bzhi` does. -/
  | bextr (dst src ctl : Reg)
  /-- `bts r64, r64` (`REX.W 0F AB /r`) with a register destination: CF := bit
  `src mod 64` of `dst`, which is then set. -/
  | bts (dst src : Reg)
  /-- `rol r64, cl` (`REX.W D3 /0`): `dst` rotated left by `cl` masked to 6
  bits (`execRolCl`). -/
  | rolCl (dst : Reg)
  /-- `movzx r32, ah` (`0F B6 /r`): bits 15:8 of `rax`, zero-extended into the
  64-bit register. It faults if `dst` is one of `r8`–`r15`, which the
  instruction cannot name. -/
  | movzxAh (dst : Reg)
  /-- `movsx r64, WORD PTR [src]` (`REX.W 0F BF /r`): the word, sign-extended
  to 64 bits. -/
  | movsx16 (dst : Reg) (src : MemOp)
  /-- `cmp r16, imm8` (`66 83 /7 ib`): the flags of the low 16 bits of `a` minus
  the immediate, sign-extended to 16 bits. -/
  | cmpImm16 (a : Reg) (imm : BitVec 8)
  /-- `cmp QWORD PTR [m], imm` (`REX.W 81 /7 id`, `REX.W 83 /7 ib`): the flags of
  the 8 bytes at `m` minus the immediate, sign-extended to 64 bits. -/
  | cmpMemImm (m : MemOp) (imm : BitVec 32)
  /-- `op QWORD PTR [dst], src` (`REX.W 01 /r`, `29 /r`, `09 /r`), for `add`,
  `sub` and `or`. -/
  | aluStore (op : StoreOp) (dst : MemOp) (src : Reg)
  /-- `or QWORD PTR [dst], imm` (`REX.W 81 /1 id`, `REX.W 83 /1 ib`), the
  immediate sign-extended to 64 bits. -/
  | orStoreImm (dst : MemOp) (imm : BitVec 32)
  /-- `inc QWORD PTR [dst]` (`REX.W FF /0`): CF unchanged. -/
  | incMem (dst : MemOp)
  /-- `dec QWORD PTR [dst]` (`REX.W FF /1`): CF unchanged. -/
  | decMem (dst : MemOp)
  /-- `setcc r8` (`0F 9x /r`): the low byte of `dst` 1 if the condition `cc`
  holds, else 0; its other bits and the flags are unchanged. -/
  | setcc (cc : Cond) (dst : Reg)
  /-- `movups xmm, XMMWORD PTR [src]` (`NP 0F 10 /r`): what `movdquLoad` does. -/
  | movupsLoad (dst : XReg) (src : MemOp)
  /-- `movups XMMWORD PTR [dst], xmm` (`NP 0F 11 /r`): what `movdquStore` does. -/
  | movupsStore (dst : MemOp) (src : XReg)
  /-- `popcnt r32, r32` (`F3 0F B8 /r`) with a register source: the number of the
  low 32 bits of `src` that are 1. It leaks `src` (`addrs`), as `popcnt` does. -/
  | popcnt32 (dst src : Reg)
  /-- `bzhi r32, r32, r32` (`VEX.LZ.0F38.W0 F5 /r`, BMI2) with a register source:
  as `bzhi`, of the low 32 bits of `src`; the result is zero-extended. It leaks
  `src` and `idx` (`addrs`), as `bzhi` does. -/
  | bzhi32 (dst src idx : Reg)
  /-- `test r8, imm8` (`A8 ib`, `F6 /0 ib`): the flags of the low byte of `a` AND
  the immediate. -/
  | test8 (a : Reg) (imm : BitVec 8)
  /-- `not r32` (`F7 /2`): the low 32 bits of `dst` inverted, zero-extended; the
  flags are unchanged. -/
  | not32 (dst : Reg)
  /-- `add r16, WORD PTR [src]` (`66 03 /r`): the low 16 bits of `dst` plus the
  word at `src`; the other bits of `dst` are unchanged. -/
  | addLoad16 (dst : Reg) (src : MemOp)
  /-- `movzx r32, bh` (`0F B6 /r`): bits 15:8 of `rbx`, as `movzxAh` those of
  `rax`. -/
  | movzxBh (dst : Reg)
  /-- `vmovd r32, xmm` (`VEX.128.66.0F.W0 7E /r`): the low doubleword of `src`,
  zero-extended into the 64-bit register. -/
  | vmovdR (dst : Reg) (src : XReg)
  /-- `vmovd DWORD PTR [dst], xmm` (`VEX.128.66.0F.W0 7E /r`): the low
  doubleword of `src`. -/
  | vmovdStore (dst : MemOp) (src : XReg)
  /-- `vmovq r64, xmm` (`VEX.128.66.0F.W1 7E /r`): what `movqR` does. -/
  | vmovqR (dst : Reg) (src : XReg)
  /-- `vmovq QWORD PTR [dst], xmm` (`VEX.128.66.0F.WIG D6 /r`): the low quadword
  of `src`. -/
  | vmovqStore (dst : MemOp) (src : XReg)
  /-- `vinserti128 ymm1, ymm2, XMMWORD PTR [src2], imm8` (`VEX.256.66.0F3A.W0 38
  /r ib`): as `VOp.vinserti128`, with the 16 bytes at `src2`. -/
  | vinserti128Load (dst src1 : XReg) (src2 : MemOp) (sel : BitVec 8)
  /-- `vextracti128 XMMWORD PTR [dst], ymm, imm8` (`VEX.256.66.0F3A.W0 39 /r
  ib`): the half of `src` that bit 0 of `sel` says. -/
  | vextracti128Store (dst : MemOp) (src : XReg) (sel : BitVec 8)
  /-- `vpbroadcastd ymm, DWORD PTR [src]` (`VEX.256.66.0F38.W0 58 /r`): the
  doubleword at `src` in all eight doublewords. -/
  | vpbroadcastdLoad (dst : XReg) (src : MemOp)
  /-- `vpmovzxbw ymm, XMMWORD PTR [src]` (`VEX.256.66.0F38.WIG 30 /r`): each of the
  16 bytes at `src`, zero-extended to a word. -/
  | vpmovzxbwLoad (dst : XReg) (src : MemOp)
  /-- `mulx hi, lo, src` (`VEX.LZ.F2.0F38.W1 F6 /r`, BMI2): the unsigned
  product `hi:lo := RDX * src`, without affecting the flags. `src` is a
  register or memory. -/
  | mulx (hi lo : Reg) (src : Src)
  /-- `adcx r64, src` (`66 REX.w 0F 38 F6 /r`, ADX): `CF:dst := dst + src +
  CF`, the other flags unchanged. `src` is a register or memory. -/
  | adcx (dst : Reg) (src : Src)
  /-- `adox r64, src` (`F3 REX.w 0F 38 F6 /r`, ADX): `OF:dst := dst + src +
  OF`, the other flags unchanged. `src` is a register or memory. -/
  | adox (dst : Reg) (src : Src)
  /-- `cmovcc r64, src` (`REX.W + 0F 4x /r`): `dst := src` if the condition `cc`
  holds, the flags unchanged. `src` is a register or memory, read whether or
  not the condition holds. -/
  | cmov (cc : Cond) (dst : Reg) (src : Src)
  /-- `cmovcc r32, r32` (`0F 4x /r`): the low 32 bits of `src` if `cc`
  holds, else those of `dst`, zero-extended either way; the flags are
  unchanged. -/
  | cmov32 (cc : Cond) (dst src : Reg)
  /-- `call r64` (`FF /2` with a register operand): the near, absolute
  indirect call of the function at the address in `r` (see `icall`). It
  only occurs as the instruction of an indirect call (`Code.icall`): as a
  straight-line instruction it faults. -/
  | callr (r : Reg)
  /-- `call m64` (`FF /2` with a memory operand): the near, absolute
  indirect call of the function at the address in the 8 bytes at `m` (see
  `icall`). As `callr`, it only occurs as the instruction of an indirect
  call (`Code.icall`): as a straight-line instruction it faults. -/
  | callm (m : MemOp)
  /-- `push r64` (50+rd) for each `r` of `rs`, in order: the push of a frame
  (see `push`); `rs` must not be empty or contain `rsp` -/
  | push (rs : List Reg)
  /-- `pop r64` (58+rd), `k` times: the pop of a frame of `8 * k` bytes (see
  `pop`); `k > 0`, and `r` is not `rsp` -/
  | pop (r : Reg) (k : Nat)
  /-- `sub rsp, bytes` (REX.W + 83 /5 ib or REX.W + 81 /5 id; for 128 bytes
  `add rsp, -128`, REX.W + 83 /0 ib): the push of a frame of `bytes` bytes
  that it does not write, leaving the flags undefined (see `push`);
  `0 < bytes ≤ frameMax`, a multiple of 8 -/
  | subRsp (bytes : Nat)
  /-- `add rsp, bytes` (REX.W + 83 /0 ib or REX.W + 81 /0 id; for 128 bytes
  `sub rsp, -128`, REX.W + 83 /5 ib): the pop of a frame of `bytes` bytes,
  leaving the flags undefined (see `pop`) -/
  | addRsp (bytes : Nat)
  /-- The push of a frame of the bytes in `r` and the 8 bytes of its back
  chain below them, a loop (see `push`): `tmp` is set to the frame's
  bottom, `rsp − r − 8`, plus a page; while `rsp` is above it, `sub rsp,
  4096` and a probe; then `rsp` is set to the frame's bottom, and `tmp`,
  the back chain, to the stack pointer before it, which `mov [rsp], tmp`
  stores. `r` holds a multiple of 8, more than 0 and at most `max`, and is
  left as it was; `r`, `tmp` and `rsp` are distinct. It leaves the flags
  undefined. -/
  | allocDyn (r tmp : Reg) (max : Nat)
  /-- `pop rsp` (58+rd, `rd` 4): the pop of a frame of `allocDyn`, which
  loads `rsp` from its back chain (see `pop`) -/
  | freeDyn
  deriving DecidableEq, Repr

/-- The CPU features an instruction needs beyond the x86-64 baseline
(x86-64-v1, which includes SSE and SSE2: System V AMD64 psABI,
"Micro-Architecture Levels"), named as Rust's target features. SDM Vol. 2,
the "CPUID Feature Flag" column of each instruction's opcode table: SSSE3
for PSHUFB, PALIGNR and PMULHRSW (`66 0F 38 00 /r`, `66 0F 3A 0F /r ib`,
`66 0F 38 0B /r`), SSE4_1 for PBLENDW (`66 0F 3A 0E /r ib`), PMULDQ
(`66 0F 38 28 /r`), PMULLD (`66 0F 38 40 /r`) and PMINUD (`66 0F 38 3B /r`), SHA for
SHA256RNDS2, SHA256MSG1 and SHA256MSG2 (`NP 0F 38 CB /r`, `NP 0F 38 CC /r`,
`NP 0F 38 CD /r`) and for SHA1RNDS4, SHA1NEXTE, SHA1MSG1 and SHA1MSG2
(`NP 0F 3A CC /r ib`, `NP 0F 38 C8 /r`, `NP 0F 38 C9 /r`, `NP 0F 38 CA /r`); AES for AESENC, AESENCLAST, AESDEC, AESDECLAST, AESIMC
and AESKEYGENASSIST (`66 0F 38 DC /r`, `66 0F 38 DD /r`, `66 0F 38 DE /r`,
`66 0F 38 DF /r`, `66 0F 38 DB /r`, `66 0F 3A DF /r ib`); PCLMULQDQ for
PCLMULQDQ (`66 0F 3A 44 /r ib`); SSE2 for MOVQ xmm, r64 (`66 REX.W 0F 6E /r`),
PAND, PANDN, PADDQ, PMULUDQ, PSLLQ, PSRLQ, PSLLDQ, PSRLDQ and PCMPEQD
(`66 0F 76 /r`), PADDB (`66 0F FC /r`), MOVDQA (`66 0F 7F /r`), PMADDWD (`66 0F F5 /r`), PCMPGTW (`66 0F 65 /r`) and PACKSSWB
(`66 0F 63 /r`); AVX for the
VEX.128 forms of the lane-wise instructions (e.g. `VEX.128.66.0F.WIG FE /r`
VPADDD, `VEX.128.66.0F.WIG 76 /r` VPCMPEQD, `VEX.128.66.0F.WIG 63 /r`
VPACKSSWB, `VEX.128.66.0F38.WIG 28 /r` VPMULDQ, `VEX.128.66.0F38.WIG 3B /r`
VPMINUD) and of VPBLENDW
(`VEX.128.66.0F3A.WIG 0E /r ib`) and VPBLENDVB (`VEX.128.66.0F3A.W0 4C /r /is4`), for VMOVDQA, VMOVDQU (both
lengths), VMOVQ and VZEROUPPER; AVX2 for their VEX.256 forms (e.g.
`VEX.256.66.0F.WIG FE /r` VPADDD, `VEX.256.66.0F.WIG 76 /r` VPCMPEQD,
`VEX.256.66.0F.WIG 63 /r` VPACKSSWB, `VEX.256.66.0F38.WIG 28 /r` VPMULDQ,
`VEX.256.66.0F38.WIG 3B /r` VPMINUD,
`VEX.256.66.0F3A.WIG 0E /r ib` VPBLENDW, `VEX.256.66.0F3A.W0 4C /r /is4` VPBLENDVB) and for VPBLENDD, VPSLLVD/Q, VPSRLVD/Q, VPBROADCASTD/Q, VPERMQ, VPERM2I128,
VINSERTI128, VEXTRACTI128 and VBROADCASTI128 at any length; AVX for VPMOVMSKB reg, xmm1
(`VEX.128.66.0F.WIG D7 /r`) and AVX2 for VPMOVMSKB reg, ymm1
(`VEX.256.66.0F.WIG D7 /r`) and VPERMD (`VEX.256.66.0F38.W0 36 /r`). LDMXCSR and STMXCSR (SSE,
`NP 0F AE /2`, `NP 0F AE /3`) and LFENCE (SSE2, `NP 0F AE E8`) are in the
baseline, and so is CMOVcc (`REX.W + 0F 4x /r`, `0F 4x /r`), whose "CPUID Feature Flag"
CMOV (CPUID.01H:EDX.CMOV[bit 15]) is part of x86-64-v1; SHL (`C1 /4 ib`,
`REX.W + C1 /4 ib`, and by 1 `D1 /4`, `REX.W + D1 /4`) needs none. BMI2 for
RORX (`VEX.LZ.F2.0F3A.W0 F0 /r ib`, `VEX.LZ.F2.0F3A.W1 F0 /r ib`) and for
MULX (`VEX.LZ.F2.0F38.W1 F6 /r`), ADX for ADCX and ADOX (`66 REX.w 0F 38 F6
/r`, `F3 REX.w 0F 38 F6 /r`), and BMI1 for ANDN (`VEX.LZ.0F38.W0 F2 /r`,
`VEX.LZ.0F38.W1 F2 /r`). AVX512F for the EVEX.512 forms of VPADDD
(`EVEX.512.66.0F.W0 FE /r`), VPXORD (`EVEX.512.66.0F.W0 EF /r`),
VPUNPCKLDQ, VPUNPCKHDQ, VPUNPCKLQDQ and VPUNPCKHQDQ (`EVEX.512.66.0F.W0 62
/r`, `EVEX.512.66.0F.W0 6A /r`, `EVEX.512.66.0F.W1 6C /r`,
`EVEX.512.66.0F.W1 6D /r`), VPROLD (`EVEX.512.66.0F.W0 72 /1 ib`), VPSHUFD
(`EVEX.512.66.0F.W0 70 /r ib`), VSHUFI32X4 (`EVEX.512.66.0F3A.W0 43 /r
ib`), VPADDQ (`EVEX.512.66.0F.W1 D4 /r`), VPMULUDQ (`EVEX.512.66.0F.W1 F4
/r`), VPANDQ (`EVEX.512.66.0F.W1 DB /r`), VPORQ (`EVEX.512.66.0F.W1 EB
/r`), VPANDNQ (`EVEX.512.66.0F.W1 DF /r`), VPSLLQ and VPSRLQ
(`EVEX.512.66.0F.W1 73 /6 ib`, `EVEX.512.66.0F.W1 73 /2 ib`), VPBROADCASTQ
(`EVEX.512.66.0F38.W1 59 /r`), VMOVDQA64 (`EVEX.512.66.0F.W1 6F /r`),
VPTERNLOGD (`EVEX.512.66.0F3A.W0 25 /r ib`), VPRORQ (`EVEX.512.66.0F.W1 72 /0
ib`), VPERMQ (`EVEX.512.66.0F3A.W1 00 /r ib`), VPSRAQ (`EVEX.512.66.0F.W1 72 /4
ib`), VMOVDQU32 (`EVEX.512.F3.0F.W0 6F /r`, `EVEX.512.F3.0F.W0 7F /r`),
VMOVDQU64 (`EVEX.512.F3.0F.W1 6F /r`, `EVEX.512.F3.0F.W1 7F /r`),
VBROADCASTI64X4 (`EVEX.512.66.0F38.W1 5B /r`) and
VBROADCASTI32X4 (`EVEX.512.66.0F38.W0 5A /r`), and for those of VPMULUDQ,
VPANDQ and VPORQ with an `m64bcst` source (`EVEX.512.66.0F.W1 F4 /r`,
`EVEX.512.66.0F.W1 DB /r`, `EVEX.512.66.0F.W1 EB /r`). SHA512 for VSHA512RNDS2,
VSHA512MSG1 and VSHA512MSG2 (`VEX.256.F2.0F38.W0 CB /r`, `VEX.256.F2.0F38.W0
CC /r`, `VEX.256.F2.0F38.W0 CD /r`). AVX512_IFMA and AVX512VL for the
EVEX.128 and EVEX.256 forms of VPMADD52LUQ and VPMADD52HUQ
(`EVEX.256.66.0F38.W1 B4 /r`, `EVEX.256.66.0F38.W1 B5 /r`, with a register
or an `m256` second source; the SDM's
"CPUID Feature Flag" column lists both, AVX512VL for the vector lengths
below 512 bits). AVX512VL and AVX512F for the EVEX.128 and EVEX.256 forms
of VPROLD (`EVEX.128.66.0F.W0 72 /1 ib`, `EVEX.256.66.0F.W0 72 /1 ib`),
VPTERNLOGD (`EVEX.128.66.0F3A.W0 25 /r ib`, `EVEX.256.66.0F3A.W0 25 /r ib`)
and VPRORQ (`EVEX.128.66.0F.W1 72 /0 ib`, `EVEX.256.66.0F.W1 72 /0 ib`),
likewise. AVX512F and AVX512VL for the EVEX.128 and EVEX.256 forms of
`Evex.lean` (the SDM's "CPUID Feature Flag" column lists both for each:
VPADDQ `EVEX.256.66.0F.W1 D4 /r`, VPXORQ `EVEX.256.66.0F.W1 EF /r`, VPANDQ
`EVEX.256.66.0F.W1 DB /r`, VPORQ `EVEX.256.66.0F.W1 EB /r`, VPSLLQ and
VPSRLQ `EVEX.256.66.0F.W1 73 /6 ib` and `/2 ib`, VPERMQ
`EVEX.256.66.0F3A.W1 00 /r ib`, VALIGNQ `EVEX.256.66.0F3A.W1 03 /r ib`,
VPBROADCASTQ `EVEX.256.66.0F38.W1 59 /r`, VMOVDQU64 `EVEX.256.F3.0F.W1 6F
/r` and `7F /r`), but AVX512F alone for VMOVQ xmm1, r64
(`EVEX.128.66.0F.W1 6E /r`) and VMOVQ xmm1, xmm2 (`EVEX.128.F3.0F.W1 7E /r`), and AVX512_IFMA and AVX512VL for the EVEX.256
VPMADD52LUQ and VPMADD52HUQ of any register. AVX512F for KMOVW k1, r32
(`VEX.L0.0F.W0 92 /r`) and for the EVEX.512 VMOVDQU64 load and store with
a write mask (`EVEX.512.F3.0F.W1 6F /r`, `7F /r`), and so for `kLoad` and
`kStore`. AVX512BW for KMOVQ k1, r64 (`VEX.L0.F2.0F.W1 92 /r`) and for the
EVEX.512 VMOVDQU8 load and store with a write mask (`EVEX.512.F2.0F.W0 6F
/r`, `7F /r`), and so for `kLoad8` and `kStore8`, which list AVX512F too:
software must check AVX512F before any AVX-512 subset (SDM Vol. 1 §15.2,
"Detection of AVX-512 Foundation Instructions", and §15.3). AVX512F for
KMOVW r32, k1 (`VEX.L0.0F.W0 93 /r`), KXORW (`VEX.L1.0F.W0 47 /r`), the
EVEX.512 VPBLENDMQ (`EVEX.512.66.0F38.W1 64 /r`) and the EVEX.512
VPBROADCASTQ (`EVEX.512.66.0F38.W1 59 /r`), and so for `kmovwK`, `kmovwR`,
`kxorw`, `vpblendmq` and `kBroadcastLoad`. AVX512VL and AVX512F for the
EVEX.256 VPADDQ (`EVEX.256.66.0F.W1 D4 /r`) and VPSUBQ (`EVEX.256.66.0F.W1
FB /r`), and so for `kAddSub` and `kAddSubBcst`.

Vector AES/GCM additions: SDM Vol. 2, "AESENC", "AESENCLAST", "AESDEC",
"AESDECLAST", "PCLMULQDQ", "PSHUFB", "PSLLDQ" and "PSRLDQ", opcode tables'
"CPUID Feature Flag": VEX.128 VAESENC/VAESENCLAST (`VEX.128.66.0F38.WIG
DC/DD /r`) and VAESDEC/VAESDECLAST (`VEX.128.66.0F38.WIG DE/DF /r`) require
AES and AVX; VEX.256 (`VEX.256.66.0F38.WIG DC/DD/DE/DF /r`) require VAES and
AVX. VEX.128 VPCLMULQDQ (`VEX.128.66.0F3A.WIG 44 /r ib`) requires PCLMULQDQ
and AVX; VEX.256 requires VPCLMULQDQ and AVX. EVEX.512 VAESENC/VAESENCLAST
and VAESDEC/VAESDECLAST (`EVEX.512.66.0F38.WIG DC/DD/DE/DF /r`) require
VAES and AVX512F; EVEX.512
VPCLMULQDQ (`EVEX.512.66.0F3A.WIG 44 /r ib`) requires VPCLMULQDQ and
AVX512F. EVEX.512 VPSHUFB (`EVEX.512.66.0F38.WIG 00 /r`), VPSLLDQ and
VPSRLDQ (`EVEX.512.66.0F.WIG 73 /7 ib`, `/3 ib`) require AVX512BW, and
EVEX.256 VPSHUFB (`EVEX.256.66.0F38.WIG 00 /r`) AVX512VL and AVX512BW.

Word additions: SDM Vol. 2, the opcode tables' "CPUID Feature Flag": the
EVEX.512 VPERMW (`EVEX.512.66.0F38.W1 8D /r`) and VPSRLVW
(`EVEX.512.66.0F38.W1 10 /r`) require AVX512BW, and so do VPADDW, VPSUBW,
VPMULLW, VPMULHW and VPMADDWD (`EVEX.512.66.0F.WIG FD /r`, `F9 /r`, `D5 /r`,
`E5 /r`, `F5 /r`), VPADDB (`EVEX.512.66.0F.WIG FC /r`) and VPACKSSDW
(`EVEX.512.66.0F.W0 6B /r`), and VPCMPUW
(`EVEX.512.66.0F3A.W1 3E /r ib`) and KMOVD r32, k1 (`VEX.L0.F2.0F.W0 93
/r`), and so `vpcmpltuw`, which lists AVX512F too (see the masked moves
above); the EVEX.512 VEXTRACTI32X4 (`EVEX.512.66.0F3A.W0 39 /r ib`)
requires AVX512F. The EVEX.512 VPCOMPRESSW (`EVEX.512.66.0F38.W1 63 /r`)
requires AVX512_VBMI2, and KMOVD k1, r32 (`VEX.L0.F2.0F.W0 92 /r`) AVX512BW,
and so `vpcompressw` both, and AVX512F as above. POPCNT (`F3 REX.W 0F B8 /r`)
raises #UD "If CPUID.01H:ECX.POPCNT [Bit 23] = 0".
TZCNT (`F3 REX.W 0F BC /r`) requires BMI1: "On processors that do not support
TZCNT, the instruction byte encoding is executed as BSF."
BZHI (`VEX.LZ.0F38.W1 F5 /r`) requires BMI2 and BEXTR (`VEX.LZ.0F38.W1 F7 /r`)
BMI1; MOVUPS (`NP 0F 10 /r`, `NP 0F 11 /r`) SSE, and PMINUB, PMAXUB, PCMPEQB and
PSADBW (`66 0F DA /r`, `DE /r`, `74 /r`, `F6 /r`) SSE2, which are in the
baseline; VMOVD (`VEX.128.66.0F.W0 6E /r`) AVX, and VPBROADCASTB
(`VEX.128.66.0F38.W0 78 /r`, `VEX.256`) AVX2.
POPCNT of 32 bits (`F3 0F B8 /r`) and BZHI of 32 bits (`VEX.LZ.0F38.W0 F5 /r`)
require what those of 64 bits do; PMADDUBSW (`66 0F 38 04 /r`) SSSE3, and PACKUSWB
and PSUBUSB (`66 0F 67 /r`, `D8 /r`) SSE2, in the baseline; the stores and moves to a
general-purpose register of VMOVD and VMOVQ (`VEX.128.66.0F.W0 7E /r`, `W1 7E /r`,
`VEX.128.66.0F.WIG D6 /r`) AVX; and VINSERTI128, VEXTRACTI128, VPBROADCASTD and
VPMOVZXBW with a memory operand (`VEX.256.66.0F38.WIG 30 /r`) AVX2.
PSUBB (`66 0F F8 /r`) requires SSE2, in the baseline, and PMAXUD (`66 0F 38 3F
/r`) SSE4_1. The EVEX.512 forms on bytes and words of `EBinOp.bw` and
`ZShiftOp.bw` require AVX512BW (VPADDB `EVEX.512.66.0F.WIG FC /r`, VPSUBB `F8
/r`, VPSUBUSB `D8 /r`, VPMAXUB `DE /r`, VPSADBW `F6 /r`, VPMADDUBSW
`EVEX.512.66.0F38.WIG 04 /r`, VPSLLW and VPSRLW `EVEX.512.66.0F.WIG 71 /6 ib`,
`/2 ib`, …), as do VPMOVZXBW (`EVEX.512.66.0F38.WIG 30 /r`) and VPBROADCASTB
and VPBROADCASTW from a general-purpose register (`EVEX.512.66.0F38.W0 7A /r`,
`7B /r`); the other forms of `E5Op` require AVX512F, and VGF2P8AFFINEQB
(`EVEX.512.66.0F3A.W1 CE /r ib`) GFNI and AVX512F. The EVEX.128 and EVEX.256
forms require AVX512VL as well as what the EVEX.512 form does.
VPERMB, VPERMI2B and VPMULTISHIFTQB (`EVEX.512.66.0F38.W0 8D /r`, `W0 75 /r`,
`W1 83 /r`) require AVX512_VBMI, VPOPCNTB (`W0 54 /r`) AVX512_BITALG, VPEXPANDB
and VPCOMPRESSB (`W0 62 /r`, `W0 63 /r`) AVX512_VBMI2, and AVX512F;
the 256-bit and 128-bit VPERMB require AVX512VL in its place. VPMAXSD (`W0 3D
/r`) requires AVX512F, and PDEP (`VEX.LZ.F2.0F38.W1 F5 /r`)
BMI2.
KMOVQ, KNOTQ, KANDNQ, KORQ, KXORQ, KSHIFTRQ and KORTESTQ
(`VEX.L0.F2.0F.W1 92 /r`, `VEX.L0.0F.W1 44 /r`, `VEX.L1.0F.W1 42 /r`, `45 /r`,
`47 /r`, `VEX.L0.66.0F3A.W1 31 /r ib`, `VEX.L0.0F.W1 98 /r`) require AVX512BW,
as do the EVEX.512 VPMOVB2M, VPTESTMB, VPTESTNMB, VPCMPEQB, VPCMPUB, VMOVDQU8 and
VPBLENDMB; the EVEX.128 VMOVDQU8 AVX512VL and AVX512BW, and VMOVQ r64, xmm1
(`EVEX.128.66.0F.W1 7E /r`) AVX512F. A write mask or a memory operand changes
no requirement.
AVX and AVX512F requirements also ensure the vector state is enabled,
following the model's existing feature convention. -/
def Instr.requires : Instr → List String
  | .zop (.zbinH .vaesenc ..) | .zop (.zbinH .vaesenclast ..) => ["vaes", "avx512f"]
  | .xop (.bin .pshufb ..) | .xop (.palignr ..) | .xop (.bin .pmulhrsw ..)
  | .xop (.bin .pmaddubsw ..) => ["ssse3"]
  | .xop (.pblendw ..) | .xop (.bin .pmuldq ..) | .xop (.bin .pmulld ..) | .xop (.bin .pminud ..)
  | .xop (.bin .pmaxud ..) => ["sse4.1"]
  | .xop (.bin .sha256msg1 ..) | .xop (.bin .sha256msg2 ..) | .xop (.sha256rnds2 ..) => ["sha"]
  | .xop (.bin .sha1msg1 ..) | .xop (.bin .sha1msg2 ..) | .xop (.bin .sha1nexte ..)
  | .xop (.sha1rnds4 ..) => ["sha"]
  | .xop (.bin .aesenc ..) | .xop (.bin .aesenclast ..) | .xop (.bin .aesdec ..)
  | .xop (.bin .aesdeclast ..) | .xop (.bin .aesimc ..) | .xop (.aeskeygenassist ..) => ["aes"]
  | .xop (.pclmulqdq ..) => ["pclmulqdq"]
  | .vop (.vbin .vaesenc .l128 ..) | .vop (.vbin .vaesenclast .l128 ..)
  | .vbinLoad .vaesenc .l128 .. | .vbinLoad .vaesenclast .l128 ..
  | .vop (.vbin .vaesdec .l128 ..) | .vop (.vbin .vaesdeclast .l128 ..)
  | .vbinLoad .vaesdec .l128 .. | .vbinLoad .vaesdeclast .l128 .. => ["aes", "avx"]
  | .vop (.vbin .vaesenc .l256 ..) | .vop (.vbin .vaesenclast .l256 ..)
  | .vbinLoad .vaesenc .l256 .. | .vbinLoad .vaesenclast .l256 ..
  | .vop (.vbin .vaesdec .l256 ..) | .vop (.vbin .vaesdeclast .l256 ..)
  | .vbinLoad .vaesdec .l256 .. | .vbinLoad .vaesdeclast .l256 .. => ["vaes", "avx"]
  | .vop (.vpclmulqdq .l128 ..) => ["pclmulqdq", "avx"]
  | .vop (.vpclmulqdq .l256 ..) => ["vpclmulqdq", "avx"]
  | .vop (.vbin _ .l256 ..) | .vbinLoad _ .l256 .. | .vop (.vshift _ .l256 ..)
  | .vop (.vpshufd .l256 ..) | .vop (.vpalignr .l256 ..) | .vop (.vpblendw .l256 ..) => ["avx2"]
  | .vop (.vbin _ .l128 ..) | .vbinLoad _ .l128 .. | .vop (.vshift _ .l128 ..)
  | .vop (.vpshufd .l128 ..)
  | .vop (.vpalignr .l128 ..) | .vop (.vpblendw .l128 ..) | .vop (.vmovdqa ..) | .vop (.vmovq ..) | .vop (.vmovd ..) | .vop .vzeroupper | .vmovqLoad ..
  | .vmovdquLoad .. | .vmovdquStore .. | .vmovdquTbl ..
  | .vmovdR .. | .vmovdStore .. | .vmovqR .. | .vmovqStore .. => ["avx"]
  | .vop (.vpblendd ..) | .vop (.vvar ..) | .vop (.vpbroadcastb ..) | .vop (.vpbroadcastd ..) | .vop (.vpbroadcastq ..)
  | .vop (.vpblendvb .l256 ..) | .vop (.vpermq ..) | .vop (.vpermd ..) | .vop (.vperm2i128 ..) | .vop (.vinserti128 ..) | .vop (.vextracti128 ..)
  | .vbroadcasti128 .. | .vpbroadcastqLoad .. | .vpmovmskb .l256 ..
  | .vinserti128Load .. | .vextracti128Store .. | .vpbroadcastdLoad .. | .vpmovzxbwLoad .. => ["avx2"]
  | .vpmovmskb .l128 .. | .vop (.vpblendvb .l128 ..) => ["avx"]
  | .rorx32 .. | .rorx .. | .mulx .. | .shiftx .. | .bzhi .. | .bzhi32 .. | .pdep .. => ["bmi2"]
  | .adcx .. | .adox .. => ["adx"]
  | .andn32 .. | .andn .. => ["bmi1"]
  | .zop (.zbin .vaesenc ..) | .zop (.zbin .vaesenclast ..)
  | .zop (.zbin .vaesdec ..) | .zop (.zbin .vaesdeclast ..) => ["vaes", "avx512f"]
  | .zop (.vpclmulqdq ..) => ["vpclmulqdq", "avx512f"]
  | .zop (.vpmadd52 ..) => ["avx512ifma", "avx512f"]
  | .zop (.zbin .vpaddw ..) | .zop (.zbin .vpsubw ..) | .zop (.zbin .vpmullw ..) | .zop (.zbin .vpmulhw ..)
  | .zop (.zbin .vpmaddwd ..) | .zop (.zbin .vpaddb ..) | .zop (.zbin .vpackssdw ..)
  | .zop (.vshift .vpsllw ..) | .zop (.vshift .vpsrlw ..)
  | .zop (.zbin .vpshufb ..) | .zop (.vpslldq ..) | .zop (.vpsrldq ..) | .zop (.vpermw ..) | .zop (.vpsrlvw ..) =>
    ["avx512bw"]
  | .zop _ | .vmovdqu32Load .. | .vmovdqu32Store .. | .vmovdqu32Tbl .. | .vbroadcasti32x4 .. | .vbroadcasti32x4H ..
  | .zbcst .. | .vmovshdupLoad ..
  | .vpbroadcastdZ .. | .zbcstd .. =>
    ["avx512f"]
  | .kLoad .. | .kStore .. => ["avx512f"]
  | .kLoad8 .. | .kStore8 .. => ["avx512f", "avx512bw"]
  | .vpcmpltuw .. => ["avx512f", "avx512bw"]
  | .vpcompressw .. => ["avx512f", "avx512bw", "avx512vbmi2"]
  | .popcnt .. | .popcnt32 .. => ["popcnt"]
  | .bitScan .tzcnt .. | .bextr .. => ["bmi1"]
  | .evCmpUq .. | .evMaskAddQ .. => ["avx512f", "avx512vl"]
  | .kmovwK .. | .kmovwR .. | .kxorw .. | .vpblendmq .. | .kBroadcastLoad .. => ["avx512f"]
  | .kAddSub .. | .kAddSubBcst .. => ["avx512f", "avx512vl"]
  | .vop (.vsha512rnds2 ..) | .vop (.vsha512msg1 ..) | .vop (.vsha512msg2 ..) => ["sha512"]
  | .vop (.vpmadd52luq ..) | .vop (.vpmadd52huq ..) | .vpmadd52Load .. =>
    ["avx512ifma", "avx512vl"]
  | .vop (.vprold ..) | .vop (.vpternlogd ..) | .vop (.vprorq ..) => ["avx512f", "avx512vl"]
  | .eop (.vpmadd52 ..) | .evMadd52Load .. => ["avx512ifma", "avx512vl"]
  | .eop (.bin op ..) | .eop (.xbin op ..) => if op.bw then ["avx512bw", "avx512vl"] else ["avx512f", "avx512vl"]
  | .eop (.shift op ..) | .eop (.xshift op ..) =>
    if op.bw then ["avx512bw", "avx512vl"] else ["avx512f", "avx512vl"]
  | .eop (.vmovq ..) | .eop (.vmovqx ..) => ["avx512f"]
  | .eop _ | .evLoad .. | .evStore .. | .evBroadcastLoad .. => ["avx512f", "avx512vl"]
  | .e5op (.vpmadd52 ..) => ["avx512ifma", "avx512f"]
  | .e5op (.bin op ..) => if op.bw then ["avx512bw", "avx512f"] else ["avx512f"]
  | .e5op (.shift op ..) => if op.bw then ["avx512bw", "avx512f"] else ["avx512f"]
  | .e5op (.vpmovzxbw ..) | .e5op (.vpbroadcastr .b ..) | .e5op (.vpbroadcastr .w ..) => ["avx512bw", "avx512f"]
  | .e5op (.vgf2p8affineqb ..) => ["gfni", "avx512f"]
  | .e5op _ | .e5InsertLoad .. | .e5ExtractStore .. | .e5Load .. | .e5Store .. | .e5Broadcast .. => ["avx512f"]
  | .epub (.vpermb ..) _ | .epub (.vpermi2b ..) _ | .epub (.vpmultishiftqb ..) _ => ["avx512vbmi", "avx512f"]
  | .epub (.ypermb ..) _ | .epub (.xpermb ..) _ | .epubLoad (.ypermb _) .. => ["avx512vbmi", "avx512vl"]
  | .epub (.vpmaxsd ..) _ => ["avx512f"]
  | .epub (.vpopcntb _) _ => ["avx512bitalg", "avx512f"]
  | .epub (.vpexpandb ..) _ | .epub (.vpcompressb ..) _ | .epubLoad (.vpexpandb _) .. => ["avx512vbmi2", "avx512f"]
  | .kop _ | .kmovqR .. | .kmovqLoad .. | .kmovqStore .. | .kortestq .. | .kcmpLoad .. => ["avx512bw", "avx512f"]
  | .ekop (.vmovdqa32 _) .. | .ekop (.vpblendmq ..) .. => ["avx512f"]
  | .ekop (.bin op ..) .. => if op.bw then ["avx512bw", "avx512f"] else ["avx512f"]
  | .ekop (.vmovdqu8 _) .. | .ekop (.vpblendmb ..) .. | .evMaskLoad8 true .. | .evMaskStore8 .. =>
    ["avx512bw", "avx512f"]
  | .evMaskLoad8 false .. => ["avx512bw", "avx512vl"]
  | .emem (.bin op _) .. => if op.bw then ["avx512bw", "avx512f"] else ["avx512f"]
  | .emem (.xbin op _) .. => if op.bw then ["avx512bw", "avx512vl"] else ["avx512f", "avx512vl"]
  | .emem .xmovdqu64 .. | .emem (.xternlogd ..) .. | .evStore128 .. => ["avx512f", "avx512vl"]
  | .ememTbl (.bin op _) .. => if op.bw then ["avx512bw", "avx512f"] else ["avx512f"]
  | .ememTbl (.xbin op _) .. => if op.bw then ["avx512bw", "avx512vl"] else ["avx512f", "avx512vl"]
  | .ememTbl .xmovdqu64 .. | .ememTbl (.xternlogd ..) .. => ["avx512f", "avx512vl"]
  | .emem .. | .ememTbl .. | .e5Store32 .. | .evmovqR .. => ["avx512f"]
  | _ => []

/-- The mask `vpcmpltuw` moves to `dst`: bit `j`, for `j` from 0 to 31,
is whether word `j` of `zmm a` is less than word `j` of `zmm b`, as
unsigned integers (see `exec`). -/
def cmpltuMask (s : State) (a b : XReg) : BitVec 32 :=
  BitVec.ofNat 32 ((List.range 32).foldl
    (fun acc j => if (s.zword a j).toNat < (s.zword b j).toNat then acc + 2 ^ j else acc) 0)

/-- Word `i` of `vpcompressw`'s result: the `i`th of the words of `zmm r`
whose bit of `k` is 1, or 0 if there are no more (see `exec`). -/
def compressWord (s : State) (k : BitVec 64) (r : XReg) (i : Nat) : BitVec 16 :=
  (((List.range 32).filter fun j => k.getLsbD j).map (s.zword r)).getD i 0

/-- SDM Vol. 2, VPCMPUQ predicates EQ (0) and NLE (6). KMOVW transfers
the mask to a 32-bit register, and KXORW clears the temporary mask. -/
def cmpUqMask (gt : Bool) (a b : BitVec 256) : BitVec 32 :=
  BitVec.ofNat 32 ((List.range 4).foldl (fun acc j =>
    let x := a.extractLsb' (64 * j) 64
    let y := b.extractLsb' (64 * j) 64
    if (if gt then y.toNat < x.toNat else x = y) then acc + 2 ^ j else acc) 0)

/-- SDM Vol. 2, VPADDQ (EVEX.256, merging-masking). The four mask bits
select modular 64-bit sums, with the old destination in masked-off lanes. -/
def maskAddQ (mask : BitVec 64) (dst a b : BitVec 256) : BitVec 256 :=
  let lane := fun j =>
    if mask.getLsbD j then (a.extractLsb' (64 * j) 64) + (b.extractLsb' (64 * j) 64)
    else dst.extractLsb' (64 * j) 64
  lane 3 ++ lane 2 ++ lane 1 ++ lane 0

/-- SDM Vol. 2, "PADDB/PADDW/PADDD/PADDQ" (VPADDQ) and "PSUBQ" (VPSUBQ),
EVEX.256 encoded, with
merging-masking: each quadword `j` from 0 to 3 that bit `j` of `mask` enables
is `a[j] + b[j]` (`a[j] - b[j]` when `sub`) modulo 2^64; the others keep
`dst[j]`. -/
def maskArithQ (sub : Bool) (mask : BitVec 64) (dst a b : BitVec 256) : BitVec 256 :=
  let lane := fun j =>
    let x := a.extractLsb' (64 * j) 64
    let y := b.extractLsb' (64 * j) 64
    if mask.getLsbD j then (if sub then x - y else x + y) else dst.extractLsb' (64 * j) 64
  lane 3 ++ lane 2 ++ lane 1 ++ lane 0

/-- Words `o` to `o + 7` of a table, bits 63:0 word `o` (0 past its end). -/
def tblZ (ws : List (BitVec 64)) (o : Nat) : BitVec 512 :=
  (List.range 8).foldl (fun acc j => acc ||| ((ws.getD (o + j) 0).setWidth 512 <<< (64 * j))) 0

/-- Load the `n` bytes at `a`, at most 64, into the bottom of 512 bits, zeros
above them; faults if not permitted. -/
def State.loadZ (s : State) (a : Addr) (n : Nat) : Option (BitVec 512) :=
  if InRegions (s.rd ++ s.wr) a n then some ((s.mem.readW a (8 * n)).setWidth 512) else none

/-- As `loadZ`, but each of the `n` bytes need only be readable by itself, so
none need be if `n` is 0. -/
def State.loadZEach (s : State) (a : Addr) (n : Nat) : Option (BitVec 512) :=
  if ∀ i < n, InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 i) 1 then
    some ((s.mem.readW a (8 * n)).setWidth 512)
  else none

/-- What an instruction of `EPubLoadOp` loads, its `bytes`. VPEXPANDB loads
elements, each a byte (`SRC.byte[k]`), and only those its mask counts: it
"supports memory fault suppression". -/
def EPubLoadOp.load (op : EPubLoadOp) (s : State) (a : Addr) : Option (BitVec 512) :=
  match op with
  | .ypermb _ => s.loadZ a (op.bytes s)
  | .vpexpandb _ => s.loadZEach a (op.bytes s)

/-- The bits of `k` that a VMOVDQU8 of 64 bytes, or unless `wide` of 16, looks
at. -/
def State.vmask8 (s : State) (wide : Bool) (k : KReg) : BitVec 64 :=
  if wide then s.kreg k else ((s.kreg k).setWidth 16).setWidth 64

/-- What `kmovw k1, r32` writes to `k1` from `r32`: bits 15:0, zero-extended
(see `exec`). -/
def kmovw (v : BitVec 64) : BitVec 64 := (v.setWidth 16).setWidth 64

/-- Lane `i` (bits `128 i + 127 : 128 i`) of a masked quadword blend: each of
its two quadwords, `2 i` and `2 i + 1`, from `b` if its bit of `mask` is 1,
else from `a` (see `exec`). -/
def maskBlendQ (mask : BitVec 64) (a b : BitVec 128) (i : Nat) : BitVec 128 :=
  (if mask.getLsbD (2 * i + 1) then b.extractLsb' 64 64 else a.extractLsb' 64 64) ++
    (if mask.getLsbD (2 * i) then b.extractLsb' 0 64 else a.extractLsb' 0 64)

/-- Semantics of an instruction. The byte forms: SDM Vol. 2, "MOVZX":
`DEST := ZeroExtend(SRC)` (with a 32-bit destination, zero-extended to 64
bits, SDM Vol. 1 §3.4.1.1), and "MOV": `DEST := SRC`, where the source of a
byte store is the register's low byte (AL, CL, DL, BL, SPL, BPL, SIL, DIL,
R8B–R15B; SDM Vol. 1 §3.4.1.1). Neither affects the flags. -/
def exec : Instr → State → Option State
  | .mov d src, s => (readSrc s src).map fun v => s.setReg d v
  | .store m r, s => s.store64 (s.ea m) (s.gpr r)
  -- SDM Vol. 2, "MOV—Move", the form `MOV r/m64, imm32` (`REX.W + C7 /0
  -- id`) with a memory operand: "Move imm32 sign extended to 64-bits to
  -- r/m64"; `DEST := SRC`. No flags are affected.
  | .storeImm m v, s => s.store64 (s.ea m) (v.signExtend 64)
  | .alu op d src, s => execAlu op d src s
  | .mov32 d src, s => (readSrc32 s src).map fun v => s.setReg32 d v
  | .store32 m r, s => s.store32 (s.ea m) ((s.gpr r).setWidth 32)
  | .alu32 op d src, s => execAlu32 op d src s
  | .shift32 op d n, s => execShift32 op d n s
  | .bswap32 d, s => some (s.setReg32 d (bswap32 ((s.gpr d).setWidth 32)))
  | .rorx32 d r n, s => execRorx32 d r n s
  | .andn32 d a b, s => some (execAndn32 d a b s)
  | .rorx d r n, s => execRorx d r n s
  | .andn d a b, s => some (execAndn d a b s)
  | .movzx8 d m, s => (s.load8 (s.ea m)).map fun v => s.setReg d (v.setWidth 64)
  -- SDM Vol. 2, "MOVZX—Move With Zero-Extend", `MOVZX r32, r/m16` (0F B7 /r):
  -- `DEST := ZeroExtend(SRC)`, the source the 2 bytes at the address,
  -- little-endian (SDM Vol. 1 §1.3.1), and the 32-bit result zero-extended to
  -- 64 bits (SDM Vol. 1 §3.4.1.1); no alignment is required and no flags are
  -- affected.
  | .movzx16 d m, s => (s.load16 (s.ea m)).map fun v => s.setReg d (v.setWidth 64)
  | .store8 m r, s => s.store8 (s.ea m) ((s.gpr r).setWidth 8)
  -- SDM Vol. 2, "MOV—Move", `MOV r/m16, r16` (66 89 /r): `DEST := SRC`,
  -- the source the register's low 16 bits (AX, CX, …, R8W–R15W; SDM Vol. 1
  -- §3.4.1.1), the destination the 2 bytes at the address, little-endian
  -- (SDM Vol. 1 §1.3.1); no alignment is required and no flags are affected.
  | .store16 m r, s => s.store16 (s.ea m) ((s.gpr r).setWidth 16)
  -- SDM Vol. 2, "MOV—Move": `DEST := SRC`, of `MOV r/m8, imm8` (`C6 /0 ib`)
  -- with a memory operand, and of `MOV r8, r/m8` (`8A /r`) and `MOV r16,
  -- r/m16` (`66 8B /r`) with a memory source, which leave the other bits of
  -- the destination unchanged (`setRegLow`). No alignment is required and no
  -- flags are affected.
  | .storeImm8 m v, s => s.store8 (s.ea m) v
  | .movLow8 d m, s => (s.load8 (s.ea m)).map fun v => setRegLow s d v
  | .movLow16 d m, s => (s.load16 (s.ea m)).map fun v => setRegLow s d v
  -- "MOVZX" with a register source, `MOVZX r32, r/m8`, `MOVZX r32, r/m16`
  -- and `MOVZX r64, r/m16`: `DEST := ZeroExtend(SRC)`; no flags are affected.
  | .movzx8r d r, s => some (s.setReg d (((s.gpr r).setWidth 8).setWidth 64))
  | .movzx16r d r, s | .movzx16rq d r, s => some (s.setReg d (((s.gpr r).setWidth 16).setWidth 64))
  -- "CMP" (see `cmpFlags`), `CMP r/m8, r8` (`38 /r`), `CMP r/m16, r16`, `CMP
  -- r/m32, r32` and `CMP r/m64, r64` (`39 /r`): `SRC1` is the operand in
  -- `r/m`. No alignment is required.
  | .cmp8 a b, s => some (cmpFlags s ((s.gpr a).setWidth 8) ((s.gpr b).setWidth 8))
  | .cmpMem .b m r, s => (s.load8 (s.ea m)).map fun a => cmpFlags s a ((s.gpr r).setWidth 8)
  | .cmpMem .w m r, s => (s.load16 (s.ea m)).map fun a => cmpFlags s a ((s.gpr r).setWidth 16)
  | .cmpMem .d m r, s => (s.load32 (s.ea m)).map fun a => cmpFlags s a ((s.gpr r).setWidth 32)
  | .cmpMem .q m r, s => (s.load64 (s.ea m)).map fun a => cmpFlags s a (s.gpr r)
  | .shl8 d n, s => execShl8 d n s
  | .bswap d, s => some (s.setReg d (bswap64 (s.gpr d)))
  | .shift op d n, s => execShift op d n s
  | .shiftCl op d, s => some (execShiftCl op d s)
  | .shiftx op d r c, s => some (execShiftx op d r c s)
  -- SDM Vol. 2, "MOV": `DEST := SRC`; no flags are affected.
  | .movImm64 d v, s => some (s.setReg d v)
  -- `leaSym`: SDM Vol. 2, "LEA—Load Effective Address", with a 64-bit operand
  -- size and address size: `DEST := EffectiveAddress(SRC)`; "Flags Affected:
  -- None"; it accesses no memory. Its source is RIP-relative (SDM Vol. 2
  -- §2.2.1.6, "RIP-Relative Addressing": ModR/M `mod = 00`, `r/m = 101` in
  -- 64-bit mode is `RIP + disp32`, Table 2-7: "An effective address is
  -- formed by adding displacement to the 64-bit RIP of the next
  -- instruction"), its `disp32` written by the linker so that the sum is the
  -- static's address `S` (`S + A - P`, with the addend `A = -4`: System V
  -- AMD64 psABI §4.4, "Relocation Types", `R_X86_64_PC32`; Mach-O's
  -- `X86_64_RELOC_SIGNED`; COFF's `IMAGE_REL_AMD64_REL32`): `DEST := S`. A
  -- static beyond `disp32`'s range (±2 GB) does not link.
  | .leaSym d name, s => some (s.setReg d (s.syms name))
  -- SDM Vol. 2, "LEA—Load Effective Address", the form `LEA r64, m`
  -- (`REX.W + 8D /r`): for 64-bit operands and addresses, `DEST :=
  -- EffectiveAddress(SRC); (* 64-bit address *)`. It accesses no memory, so
  -- the address may be outside the permitted regions, and is not observed
  -- (`addrs`). No flags are affected.
  | .lea d m, s => some (s.setReg d (s.ea m))
  | .inc d, s => some (execInc d s)
  | .dec d, s => some (execDec d s)
  -- `LEA r32, m` (`8D /r`), of a 32-bit operand and a 64-bit address: `temp :=
  -- EffectiveAddress(SRC); (* 64-bit address *) DEST := temp[0:31];`,
  -- zero-extended to 64 bits (SDM Vol. 1 §3.4.1.1). As `lea` otherwise.
  | .lea32 d m, s => some (s.setReg32 d ((s.ea m).setWidth 32))
  | .inc32 d, s => some (execInc32 d s)
  | .dec32 d, s => some (execDec32 d s)
  | .neg d, s => some (execNeg d s)
  -- `aluTbl`: as `alu op d (.mem m)` (SDM Vol. 2, ADD, SUB, AND, OR, XOR,
  -- CMP, TEST, ADC, SBB, the `r64, r/m64` forms; `execAlu`), its source the
  -- 8 bytes at `m`, little-endian: when `m`'s base register holds the
  -- static's address and `m` is `off` bytes past it, a multiple of 8 within
  -- the table, word `off / 8` of the static `name`; otherwise it faults. The
  -- static is the immutable object of these words that the emitter writes,
  -- which no writable memory overlaps (see the module docs), so the bytes
  -- there are always these.
  | .aluTbl op d m name ws, s =>
    let off := (s.ea m - s.gpr m.base).toNat
    if s.gpr m.base = s.syms name ∧ off % 8 = 0 ∧ off / 8 < ws.length then
      execAluW op d (ws.getD (off / 8) 0) s
    else none
  -- SDM Vol. 2, "MOVDQU": `DEST[127:0] := SRC[127:0]`, with memory in
  -- little-endian byte order (SDM Vol. 1 §1.3.1); no alignment is required
  -- and no flags are affected.
  | .movdquLoad d m, s => (s.load128 (s.ea m)).map fun v => s.setXmm d v
  | .movdquStore m r, s => s.store128 (s.ea m) (s.xmm r)
  -- SDM Vol. 2, "MOVDQA,VMOVDQA32/64", `MOVDQA xmm2/m128, xmm1` (`66 0F 7F
  -- /r`) with a memory destination: `DEST[127:0] := SRC[127:0]`; "the
  -- operand must be aligned on a 16-byte boundary or a general-protection
  -- exception (#GP) will be generated". No flags are affected.
  | .movdqaStore m r, s =>
    if (s.ea m).toNat % 16 = 0 then s.store128 (s.ea m) (s.xmm r) else none
  -- `movdquTbl`: SDM Vol. 2, "MOVDQU": `DEST[127:0] := SRC[127:0]`, as
  -- `movdquLoad d m` (SSE2, F3 0F 6F /r; no alignment is required and no
  -- flags are affected), its source the 16 bytes at `m`,
  -- little-endian: when `m`'s base register holds the static's address and
  -- `m` is `off` bytes past it, a multiple of 8 with two words of the table
  -- from there, words `off / 8` and `off / 8 + 1` of the static `name` (bits
  -- 63:0 the first); otherwise it faults. As for `aluTbl`, the static is the
  -- immutable object of these words the emitter writes, so the bytes there
  -- are always these.
  | .movdquTbl d m name ws, s =>
    let off := (s.ea m - s.gpr m.base).toNat
    let w := fun j => ws.getD (off / 8 + j) 0
    if s.gpr m.base = s.syms name ∧ off % 8 = 0 ∧ off / 8 + 2 ≤ ws.length then
      some (s.setXmm d (w 1 ++ w 0))
    else none
  -- SDM Vol. 2, "MOVQ—Move Quadword", `MOVQ r/m64, xmm` (66 REX.W 0F 7E /r),
  -- "MOVQ instruction when destination operand is r/m64": `DEST[63:0] :=
  -- SRC[63:0]`; "Flags Affected: None".
  | .movqR d r, s => some (s.setReg d ((s.xmm r).extractLsb' 0 64))
  -- SDM Vol. 2, "PMOVMSKB" ((V)PMOVMSKB with a 128-bit source operand):
  -- see `byteMask`; "The upper bits of r32 or r64 are zeroed". No flags are
  -- affected.
  | .pmovmskb d r, s => some (s.setReg d (byteMask (s.ymm r) 16))
  | .xop op, s => some (op.exec s)
  | .vop op, s => some (op.exec s)
  -- SDM Vol. 2, "MOVDQU" (VEX.128 and VEX.256 versions): `DEST[127:0] :=
  -- SRC[127:0]; DEST[MAXVL-1:128] := 0`, respectively `DEST[255:0] :=
  -- SRC[255:0]`, and for a store the 16 or 32 bytes of the source; no
  -- alignment is required.
  | .vmovdquLoad .l128 d m, s => (s.load128 (s.ea m)).map fun v => s.setV .l128 d v 0
  | .vmovdquLoad .l256 d m, s =>
    (s.load256 (s.ea m)).map fun v => s.setV .l256 d (v.extractLsb' 0 128) (v.extractLsb' 128 128)
  | .vmovdquStore .l128 m r, s => s.store128 (s.ea m) (s.xmm r)
  -- `vmovdquTbl`: as `vmovdquLoad .l256 d m`, its source the 32 bytes at
  -- `m`, little-endian: when `m`'s base register holds the static's address
  -- and `m` is `off` bytes past it, a multiple of 8 with four words of the
  -- table from there, words `off / 8` to `off / 8 + 3` of the static `name`
  -- (bits 63:0 the first); otherwise it faults. As for `aluTbl`, the static
  -- is the immutable object of these words the emitter writes, so the bytes
  -- there are always these.
  | .vmovdquTbl d m name ws, s =>
    let off := (s.ea m - s.gpr m.base).toNat
    let w := fun j => ws.getD (off / 8 + j) 0
    if s.gpr m.base = s.syms name ∧ off % 8 = 0 ∧ off / 8 + 4 ≤ ws.length then
      some (s.setV .l256 d (w 1 ++ w 0) (w 3 ++ w 2))
    else none
  | .vmovdquStore .l256 m r, s => s.store256 (s.ea m) (s.ymm r)
  -- SDM Vol. 2, "VBROADCAST": `DEST[127:0] := SRC[127:0]; DEST[255:128] :=
  -- SRC[127:0]`; no alignment is required.
  | .vbroadcasti128 d m, s => (s.load128 (s.ea m)).map fun v => s.setV .l256 d v v
  -- SDM Vol. 2, "MOVQ—Move Quadword" (VMOVQ, VEX.128.F3.0F 7E, from memory):
  -- `DEST[63:0] := SRC[63:0]; DEST[127:64] := 0; DEST[MAXVL-1:128] := 0`.
  | .vmovqLoad d m, s => (s.load64 (s.ea m)).map fun q => s.setV .l128 d ((0 : BitVec 64) ++ q) 0
  -- SDM Vol. 2, "VPBROADCAST—Load Integer and Broadcast", "VPBROADCASTQ
  -- (VEX.256 Encoded Version)", from memory: `temp := SRC[63:0]`, which each of
  -- the four quadwords of the destination is, and `DEST[MAXVL-1:256] := 0`.
  | .vpbroadcastqLoad d m, s => (s.load64 (s.ea m)).map fun q => s.setV .l256 d (q ++ q) (q ++ q)
  -- SDM Vol. 2, each instruction of `VBinOp` (VEX.128 and VEX.256 encoded,
  -- `SRC2` a memory operand): as the register form (`VOp.exec`'s `vbin`),
  -- with `SRC2` the 16 or 32 bytes at the address, in little-endian byte
  -- order (bits 127:0 the lower lane); no alignment is required.
  | .vbinLoad op .l128 d a m, s => (s.load128 (s.ea m)).map fun v =>
    s.setV .l128 d (op.sse.eval (s.lane a 0) v) 0
  | .vbinLoad op .l256 d a m, s => (s.load256 (s.ea m)).map fun v =>
    s.setV .l256 d (op.sse.eval (s.lane a 0) (v.extractLsb' 0 128))
      (op.sse.eval (s.lane a 1) (v.extractLsb' 128 128))
  -- SDM Vol. 2, "PMOVMSKB" (VEX.128 and VEX.256 encoded VPMOVMSKB): see
  -- `byteMask`; "The upper bits of r32 or r64 are filled with zeros." No
  -- flags are affected.
  | .vpmovmskb len d r, s =>
    some (s.setReg d (byteMask (s.ymm r) (match len with | .l128 => 16 | .l256 => 32)))
  | .zop op, s => some (op.exec s)
  -- SDM Vol. 2, "MOVDQU,VMOVDQU8/16/32/64" (EVEX.512 encoded VMOVDQU32,
  -- without a write mask): `DEST[511:0] := SRC[511:0]`, and for a store the
  -- 64 bytes of the source; no alignment is required.
  | .vmovdqu32Load d m, s => (s.load512 (s.ea m)).map fun v =>
    s.setZ d (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 256 128)
      (v.extractLsb' 384 128)
  | .vmovdqu32Store m r, s => s.store512 (s.ea m) (s.zmm r)
  -- `vmovdqu32Tbl`: as `vmovdqu32Load d m`, its source the 64 bytes at `m`,
  -- eight words of the static `name` from word `off / 8`, as for `vmovdquTbl`.
  | .vmovdqu32Tbl d m name ws, s =>
    let off := (s.ea m - s.gpr m.base).toNat
    let w := fun j => ws.getD (off / 8 + j) 0
    if s.gpr m.base = s.syms name ∧ off % 8 = 0 ∧ off / 8 + 8 ≤ ws.length then
      some (s.setZ d (w 1 ++ w 0) (w 3 ++ w 2) (w 5 ++ w 4) (w 7 ++ w 6))
    else none
  -- SDM Vol. 2, "MOVSHDUP—Replicate Single Precision Floating-Point Values"
  -- (VMOVSHDUP, EVEX encoded, `VL = 512`, without a write mask): `DEST[31:0]
  -- := SRC[63:32]; DEST[63:32] := SRC[63:32]; DEST[95:64] := SRC[127:96];
  -- DEST[127:96] := SRC[127:96]`, and the same in each other 128-bit lane,
  -- which is `shufDwords`' order 3, 3, 1, 1; no alignment is required.
  | .vmovshdupLoad d m, s => (s.load512 (s.ea m)).map fun v =>
    let f (i : Nat) := shufDwords (v.extractLsb' (128 * i) 128) 0xF5
    s.setZ d (f 0) (f 1) (f 2) (f 3)
  -- SDM Vol. 2, "VBROADCAST" (EVEX.512 encoded VBROADCASTI32X4, without a
  -- write mask): each 128-bit lane of `DEST` is `SRC[127:0]`; no alignment
  -- is required.
  | .vbroadcasti32x4 d m, s => (s.load128 (s.ea m)).map fun v => s.setZ d v v v v
  | .vbroadcasti32x4H d m, s => (s.load128 (s.ea m)).map fun v => s.setZH d v v v v
  -- See `ZBcstOp.sse`: on each 128-bit lane, the SSE operation of the lane
  -- of `SRC1` and the loaded quadword `SRC2[63:0]` in both quadwords; no
  -- alignment is required.
  | .zbcst op d a m, s => (s.load64 (s.ea m)).map fun v =>
    let f (i : Nat) := op.sse.eval (s.zlane a i) (v ++ v)
    s.setZ d (f 0) (f 1) (f 2) (f 3)
  -- SDM Vol. 2, "VPBROADCAST" (VPBROADCASTD, EVEX encoded versions, without
  -- a write mask): `DEST[i+31:i] := SRC[31:0]` for each doubleword `j` from
  -- 0 to 15 (`i := j * 32`), so each 128-bit lane is the loaded doubleword
  -- four times; no alignment is required.
  | .vpbroadcastdZ d m, s => (s.load32 (s.ea m)).map fun v =>
    let w := v ++ v ++ v ++ v
    s.setZ d w w w w
  -- See `ZBcstDOp.sse`: on each 128-bit lane, the SSE operation of the lane
  -- of `SRC1` and the loaded doubleword `SRC2[31:0]` in all four
  -- doublewords; no alignment is required.
  | .zbcstd op d a m, s => (s.load32 (s.ea m)).map fun v =>
    let f (i : Nat) := op.sse.eval (s.zlane a i) (v ++ v ++ v ++ v)
    s.setZ d (f 0) (f 1) (f 2) (f 3)
  -- SDM Vol. 2, "VPMADD52LUQ" and "VPMADD52HUQ" (EVEX.256 encoded, without a
  -- write mask or embedded broadcast): as the register form (see `madd52`,
  -- each lane), with `SRC3` the 32 bytes at the address, in little-endian
  -- byte order (bits 127:0 the lower lane), and `DEST[MAXVL-1:256] := 0`
  -- (`setV`); no alignment is required.
  | .vpmadd52Load hi d a m, s => (s.load256 (s.ea m)).map fun v =>
    s.setV .l256 d (madd52 hi (s.lane d 0) (s.lane a 0) (v.extractLsb' 0 128))
      (madd52 hi (s.lane d 1) (s.lane a 1) (v.extractLsb' 128 128))
  | .eop op, s => some (op.exec s)
  -- SDM Vol. 2, "MOVDQA,VMOVDQA32/64" and "MOVDQU,VMOVDQU8/16/32/64"
  -- (EVEX.256 encoded VMOVDQU64, without a write mask): `DEST[255:0] :=
  -- SRC[255:0]; DEST[MAXVL-1:256] := 0`, and for a store the 32 bytes of the
  -- source, in little-endian byte order; no alignment is required.
  | .evLoad d m, s => (s.load256 (s.ea m)).map fun v => s.setVy d v
  | .evStore m r, s => s.store256 (s.ea m) (s.vy r)
  -- As `vpmadd52Load`, with `SRC3` the 32 bytes at the address.
  | .evMadd52Load hi d a m, s => (s.load256 (s.ea m)).map fun v =>
    let dv := s.vy d
    let av := s.vy a
    s.setVy d (madd52 hi (lane256 dv 1) (lane256 av 1) (lane256 v 1) ++
      madd52 hi (lane256 dv 0) (lane256 av 0) (lane256 v 0))
  | .e5op op, s => some (op.exec s)
  -- SDM Vol. 2, "VPBROADCAST—Load Integer and Broadcast", "VPBROADCASTQ
  -- (EVEX Encoded Versions)" with `(KL, VL) = (4, 256)`, no write mask and a
  -- memory source (`xmm2/m64`): `DEST[i+63:i] := SRC[63:0]` for each
  -- quadword, with `SRC` the 8 bytes at the address, in little-endian byte
  -- order, and `DEST[MAXVL-1:256] := 0` (`setVy`).
  | .evBroadcastLoad d m, s => (s.load64 (s.ea m)).map fun q => s.setVy d (q ++ q ++ q ++ q)
  -- `insert64x4`, with `SRC2` the 32 bytes at the address, in little-endian
  -- byte order (bits 127:0 the lower lane); no alignment is required.
  | .e5InsertLoad d a m n, s => (s.load256 (s.ea m)).map fun v =>
    let f := insert64x4 (s.vz a) v n
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  -- SDM Vol. 2, "VEXTRACTI128/VEXTRACTI32x4/VEXTRACTI64x2/VEXTRACTI32x8/
  -- VEXTRACTI64x4—Extract Packed Integer Values", "VEXTRACTI64x4 (EVEX.512
  -- Encoded Version) When Destination is Memory", no write mask: `CASE
  -- (imm8[0]) OF 0: TMP_DEST[255:0] := SRC1[255:0]; 1: TMP_DEST[255:0] :=
  -- SRC1[511:256]; ESAC`, and the 32 bytes of `TMP_DEST` are stored, in
  -- little-endian byte order; no alignment is required.
  | .e5ExtractStore m r n, s =>
    s.store256 (s.ea m) (if n.getLsbD 0 then s.vz r 3 ++ s.vz r 2 else s.vz r 1 ++ s.vz r 0)
  -- SDM Vol. 2, "MOVDQU,VMOVDQU8/16/32/64" (EVEX.512 encoded VMOVDQU64,
  -- without a write mask): `DEST[511:0] := SRC[511:0]`, and for a store the
  -- 64 bytes of the source, in little-endian byte order (bits 127:0 the
  -- lowest lane); no alignment is required.
  | .e5Load d m, s => (s.load512 (s.ea m)).map fun v =>
    s.setVz d (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 256 128)
      (v.extractLsb' 384 128)
  | .e5Store m r, s => s.store512 (s.ea m) (s.vz r 3 ++ s.vz r 2 ++ s.vz r 1 ++ s.vz r 0)
  -- SDM Vol. 2, "VPBROADCAST—Load Integer and Broadcast", VBROADCASTI64X4
  -- (EVEX.512 encoded version) with `(KL, VL) = (8, 512)`, without a write
  -- mask: `n := (j modulo 4) * 64; DEST[i+63:i] := SRC[n+63:n]` for each
  -- quadword `j`, so both halves are the 256 bits at `SRC`.
  | .e5Broadcast d m, s => (s.load256 (s.ea m)).map fun v =>
    s.setVz d (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 0 128) (v.extractLsb' 128 128)
  -- SDM Vol. 2, "KMOVW—Move From and to Mask Registers" (`KMOVW k1, r32`):
  -- `DEST := ZeroExtension(SRC[15:0])`, so `k1[j]` is bit `j` of `mask`;
  -- "Flags Affected: None". Then "MOVDQU,VMOVDQU8/16/32/64", VMOVDQU64
  -- (EVEX encoded versions, load-form), with `KL = 8`, `VL = 512` and
  -- zeroing-masking: `FOR j := 0 TO KL-1; i := j * 64; IF k1[j] THEN
  -- DEST[i+63:i] := SRC[i+63:i] ELSE DEST[i+63:i] := 0`, and the store-form,
  -- merging-masking: `IF k1[j] THEN DEST[i+63:i] := SRC[i+63:i] ELSE
  -- *DEST[i+63:i] remains unchanged*`. No alignment is required, and a
  -- masked-off quadword is not accessed (its faults are suppressed: see the
  -- opmask registers above). Only bits 7:0 of `k1` are used.
  | .kLoad k d m, s => (s.loadMasked512 (s.ea m) (s.gpr k)).map fun v =>
    (s.setZ d (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 256 128)
      (v.extractLsb' 384 128)).setK .k1 (kmovw (s.gpr k))
  | .kStore m k r, s =>
    (s.storeMasked512 (s.ea m) (s.gpr k) (s.zmm r)).map (·.setK .k1 (kmovw (s.gpr k)))
  -- SDM Vol. 2, "KMOVW/KMOVB/KMOVQ/KMOVD—Move From and to Mask Registers"
  -- (`KMOVQ k1, r64`): `DEST := SRC[63:0]`, so `k1[j]` is bit `j` of
  -- `mask`; "Flags Affected: None". Then "MOVDQU,VMOVDQU8/16/32/64",
  -- VMOVDQU8 (EVEX encoded versions, load-form), with `KL = 64`, `VL = 512`
  -- and zeroing-masking: `FOR j := 0 TO KL-1; i := j * 8; IF k1[j] THEN
  -- DEST[i+7:i] := SRC[i+7:i] ELSE DEST[i+7:i] := 0`, and the store-form,
  -- merging-masking: `IF k1[j] THEN DEST[i+7:i] := SRC[i+7:i] ELSE
  -- *DEST[i+7:i] remains unchanged*`. No alignment is required, and a
  -- masked-off byte is not accessed (its faults are suppressed: see the
  -- opmask registers above).
  | .kLoad8 k d m, s => (s.loadMasked512B (s.ea m) (s.gpr k)).map fun v =>
    (s.setZ d (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 256 128)
      (v.extractLsb' 384 128)).setK .k1 (s.gpr k)
  | .kStore8 m k r, s => (s.storeMasked512B (s.ea m) (s.gpr k) (s.zmm r)).map (·.setK .k1 (s.gpr k))
  -- SDM Vol. 2, "VPCMPW/VPCMPUW—Compare Packed Word Values Into Mask",
  -- VPCMPUW (EVEX encoded versions) with `(KL, VL) = (32, 512)`, a register
  -- `SRC2` and no write mask (`k2 = k0`): `CASE (COMPARISON PREDICATE) OF …
  -- 1: OP := LT; …; FOR j := 0 TO KL-1: i := j * 16; CMP := SRC1[i+15:i] OP
  -- SRC2[i+15:i]; IF CMP = TRUE THEN DEST[j] := 1 ELSE DEST[j] := 0;
  -- DEST[MAX_KL-1:KL] := 0`, the words compared as unsigned integers; the
  -- flags are not affected. Then "KMOVW/KMOVB/KMOVQ/KMOVD" (`KMOVD r32,
  -- k1`): `DEST[31:0] := ZeroExtend(SRC[31:0])`, a 32-bit destination
  -- zero-extended to 64 bits (SDM Vol. 1 §3.4.1.1); "Flags Affected: None".
  | .vpcmpltuw d a b, s =>
    some ((s.setReg32 d (cmpltuMask s a b)).setK .k1 ((cmpltuMask s a b).setWidth 64))
  -- SDM Vol. 2, "KMOVW/KMOVB/KMOVQ/KMOVD" (`KMOVD k1, r32`): `DEST :=
  -- SRC[31:0]`, so `k1[j]` is bit `j` of `mask`; "Flags Affected: None". Then
  -- "VPCOMPRESSB/VCOMPRESSW", VPCOMPRESSW (reg-reg form) with `(KL, VL) =
  -- (32, 512)` and zeroing-masking: `k := 0; FOR j := 0 TO KL-1: IF k1[j] OR
  -- *no writemask*: DEST.word[k] := SRC.word[j]; k := k + 1`, then
  -- `DEST[VL-1:k*16] := 0`; the flags are not affected.
  | .vpcompressw d k r, s =>
    let f (i : Nat) := ofWords fun n => compressWord s (s.gpr k) r (8 * i + n)
    some ((s.setZ d (f 0) (f 1) (f 2) (f 3)).setK .k1 (((s.gpr k).setWidth 32).setWidth 64))
  -- The last instruction of each, `kxorw k1, k1, k1`, zeroes `k1` (see
  -- `kxorw` below).
  | .evCmpUq gt d a b, s => some ((s.setReg32 d (cmpUqMask gt (s.vy a) (s.vy b))).setK .k1 0)
  | .evMaskAddQ k d a b, s =>
    some ((s.setVy d (maskAddQ (s.gpr k) (s.vy d) (s.vy a) (s.vy b))).setK .k1 0)
  -- SDM Vol. 2, "KMOVW/KMOVB/KMOVQ/KMOVD": `KMOVW k1, r32`: `DEST :=
  -- ZeroExtension(SRC[15:0])`; `KMOVW r32, k1`: `DEST[31:0] :=
  -- ZeroExtension(SRC[15:0])`, a 32-bit destination zero-extended to 64
  -- bits (SDM Vol. 1 §3.4.1.1). "KXORW/KXORB/KXORQ/KXORD": `KXORW`: `DEST[15:0]
  -- := SRC1[15:0] BITWISE XOR SRC2[15:0]; DEST[MAX_KL-1:16] := 0`. "Flags
  -- Affected: None", of each.
  | .kmovwK d r, s => some (s.setK d (kmovw (s.gpr r)))
  | .kmovwR d k, s => some (s.setReg32 d (((s.kreg k).setWidth 16).setWidth 32))
  | .kxorw d a b, s => some (s.setK d (kmovw (s.kreg a ^^^ s.kreg b)))
  -- SDM Vol. 2, "VPBLENDMB/VPBLENDMW/VPBLENDMD/VPBLENDMQ", VPBLENDMQ with
  -- `(KL, VL) = (8, 512)`, a register `SRC2` and merging-masking: `FOR j :=
  -- 0 TO KL-1; i := j * 64; IF k1[j] OR *no writemask* THEN DEST[i+63:i] :=
  -- SRC2[i+63:i] ELSE IF *merging-masking* THEN DEST[i+63:i] :=
  -- SRC1[i+63:i]`, then `DEST[MAXVL-1:VL] := 0`; no flags are affected.
  -- `k0` in `EVEX.aaa` means no write mask (SDM Vol. 2 §2.7.1), which the
  -- model does not have.
  | .vpblendmq _ .k0 _ _, _ => none
  | .vpblendmq d k a b, s =>
    let f (i : Nat) := maskBlendQ (s.kreg k) (s.vz a i) (s.vz b i) i
    some (s.setVz d (f 0) (f 1) (f 2) (f 3))
  -- SDM Vol. 2, "VPBROADCAST—Load Integer and Broadcast", VPBROADCASTQ (EVEX
  -- encoded versions) with `(KL, VL) = (8, 512)`, a memory source and
  -- merging-masking: `FOR j := 0 TO KL-1; i := j * 64; IF k1[j] OR *no
  -- writemask* THEN DEST[i+63:i] := SRC[63:0] ELSE IF *merging-masking*
  -- THEN *DEST[i+63:i] remains unchanged*`, then `DEST[MAXVL-1:VL] := 0`.
  -- The model reads the quadword whatever the mask (`load64`, so it faults
  -- unless it is readable), asking no less than the processor, which may
  -- suppress the fault of a load all of whose elements are masked off.
  | .kBroadcastLoad _ .k0 _, _ => none
  | .kBroadcastLoad d k m, s => (s.load64 (s.ea m)).map fun q =>
    let f (i : Nat) := maskBlendQ (s.kreg k) (s.vz d i) (q ++ q) i
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  -- SDM Vol. 2, "PADDB/PADDW/PADDD/PADDQ", VPADDQ (EVEX encoded versions)
  -- with `(KL, VL) = (4, 256)` and merging-masking: `FOR j := 0 TO KL-1; i
  -- := j * 64; IF k1[j] OR *no writemask* THEN DEST[i+63:i] := SRC1[i+63:i]
  -- + SRC2[i+63:i] ELSE IF *merging-masking* THEN *DEST[i+63:i] remains
  -- unchanged*`, then `DEST[MAXVL-1:VL] := 0` (`setVy`); "PSUBQ", VPSUBQ
  -- (EVEX encoded versions) likewise with `SRC1[i+63:i] - SRC2[i+63:i]`. With a memory
  -- operand and `EVEX.b` set (`IF (EVEX.b = 1) AND (SRC2 *is memory*) THEN
  -- DEST[i+63:i] := SRC1[i+63:i] + SRC2[63:0]`), every quadword of the second
  -- source is the loaded quadword. The model reads it whatever the mask
  -- (`load64`), as for `kBroadcastLoad`; no alignment is required. No flags
  -- are affected. `k0` means no write mask, as for `vpblendmq`.
  | .kAddSub _ _ .k0 _ _, _ => none
  | .kAddSub sub d k a b, s => some (s.setVy d (maskArithQ sub (s.kreg k) (s.vy d) (s.vy a) (s.vy b)))
  | .kAddSubBcst _ _ .k0 _ _, _ => none
  | .kAddSubBcst sub d k a m, s => (s.load64 (s.ea m)).map fun q =>
    s.setVy d (maskArithQ sub (s.kreg k) (s.vy d) (s.vy a) (q ++ q ++ q ++ q))
  -- `EPubOp.lane`, `EPubLoadOp.load` and `EPubLoadOp.lane`. `k0` means no
  -- write mask, as for `vpblendmq`.
  | .epub op d, s =>
    if op.mask = some .k0 then none else some (s.setVz d (op.lane s d 0) (op.lane s d 1) (op.lane s d 2) (op.lane s d 3))
  | .epubLoad op d m, s =>
    if op.mask = some .k0 then none
    else (op.load s (s.ea m)).map fun v => s.setVz d (op.lane s v 0) (op.lane s v 1) (op.lane s v 2) (op.lane s v 3)
  -- `pdep64`; "Flags Affected: None."
  | .pdep d r k, s => some (s.setReg d (pdep64 (s.gpr r) (s.gpr k)))
  | .kop op, s => some (s.setK op.dst (op.val s))
  -- SDM Vol. 2, "KMOVW/KMOVB/KMOVQ/KMOVD": KMOVQ: `DEST[63:0] := SRC[63:0]`,
  -- the memory operand 8 bytes, little-endian; no alignment is required and no
  -- flags are affected.
  | .kmovqR d k, s => some (s.setReg d (s.kreg k))
  | .kmovqLoad d m, s => (s.load64 (s.ea m)).map (s.setK d)
  | .kmovqStore m k, s => s.store64 (s.ea m) (s.kreg k)
  -- SDM Vol. 2, "KORTESTW/KORTESTB/KORTESTQ/KORTESTD", KORTESTQ: `TMP[63:0] :=
  -- DEST[63:0] BITWISE OR SRC[63:0]; IF(TMP[63:0]=0) THEN ZF := 1 ELSE ZF := 0;
  -- IF(TMP[63:0]=FFFFFFFF_FFFFFFFFh) THEN CF := 1 ELSE CF := 0`; "The OF, SF,
  -- AF, and PF flags are set to 0."
  | .kortestq a b, s =>
    let v := s.kreg a ||| s.kreg b
    some (s.setFlags (some (v == BitVec.allOnes 64)) (some false) (some (v == 0)) (some false))
  -- `KCmpOp.mask`, with `SRC2` the 64 bytes at the address, in little-endian
  -- byte order. The model reads all of them whatever the mask, asking no less
  -- than the processor, which suppresses the faults of the bytes masked off;
  -- no alignment is required.
  | .kcmpLoad op d k a m, s => (s.load512 (s.ea m)).map fun v =>
    s.setK d (op.mask (s.wmask k) (s.vz a) fun i => v.extractLsb' (128 * i) 128)
  -- SDM Vol. 2, "MOVDQA,VMOVDQA32/64", "MOVDQU,VMOVDQU8/16/32/64", the
  -- instructions of `EBinOp.sse` ("EVEX encoded versions") and
  -- "VPBLENDMB/VPBLENDMW" and "VPBLENDMD/VPBLENDMQ", with `VL = 512` and a
  -- write mask: `FOR j := 0 TO KL-1: IF k1[j] OR *no writemask* THEN
  -- DEST[element j] := …; ELSE IF *merging-masking* THEN *DEST[element j]
  -- remains unchanged* ELSE DEST[element j] := 0` (VPBLENDMB and VPBLENDMQ,
  -- merging: `DEST[i+7:i] := SRC1[i+7:i]`, `DEST[i+63:i] := SRC1[i+63:i]`;
  -- VPBLENDMQ's `KL` is 8, an element a quadword). No flags are affected. `k0` means no write mask, as for `vpblendmq`.
  | .ekop _ _ .k0 _, _ => none
  | .ekop op d k z, s => op.elt.map fun w =>
    let f (i : Nat) := maskLane w (s.kreg k) (op.on s i) (if z then 0 else op.off s d i) i
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .emem op d m, s =>
    if (s.ea m).toNat % op.align = 0 then
      (s.loadZ (s.ea m) op.bytes).map fun v =>
        s.setVz d (op.lane s d v 0) (op.lane s d v 1) (op.lane s d v 2) (op.lane s d v 3)
    else none
  -- `ememTbl`: as `emem op d m`, its source the `op.bytes` bytes at `m`,
  -- little-endian: when `m`'s base register holds the static's address and
  -- `m` is `off` bytes past it, a multiple of 8 with the words that hold
  -- those bytes in the table from there, words `off / 8` on of the static
  -- `name` (bits 63:0 the first, and of the last word only its low bytes if
  -- `op.bytes` is not a multiple of 8); otherwise it faults. As for
  -- `aluTbl`, the static is the immutable object of these words the emitter
  -- writes, so the bytes there are always these.
  | .ememTbl op d m name ws, s =>
    let off := (s.ea m - s.gpr m.base).toNat
    let v : BitVec 512 := ((tblZ ws (off / 8)).setWidth (8 * op.bytes)).setWidth 512
    if s.gpr m.base = s.syms name ∧ off % 8 = 0 ∧ off / 8 + (op.bytes + 7) / 8 ≤ ws.length ∧
        (s.ea m).toNat % op.align = 0 then
      some (s.setVz d (op.lane s d v 0) (op.lane s d v 1) (op.lane s d v 2) (op.lane s d v 3))
    else none
  -- "MOVDQU,VMOVDQU8/16/32/64", VMOVDQU8 as quoted at `kLoad8`; with `(KL, VL)
  -- = (16, 128)` bits 15:0 of the mask count, and `DEST[MAXVL-1:128] := 0`.
  | .evMaskLoad8 _ _ .k0 _, _ => none
  | .evMaskLoad8 wide d k m, s => (s.loadMasked512B (s.ea m) (s.vmask8 wide k)).map fun v =>
    s.setVz d (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 256 128) (v.extractLsb' 384 128)
  | .evMaskStore8 _ .k0 _, _ => none
  | .evMaskStore8 m k r, s =>
    s.storeMasked512B (s.ea m) (s.kreg k) (s.vz r 3 ++ s.vz r 2 ++ s.vz r 1 ++ s.vz r 0)
  -- "MOVDQU,VMOVDQU8/16/32/64", VMOVDQU32 with `VL = 512` and VMOVDQU64 with
  -- `VL = 128`, store-form without a write mask: the 64 (16) bytes of the
  -- source, in little-endian byte order; no alignment is required.
  | .e5Store32 m r, s => s.store512 (s.ea m) (s.vz r 3 ++ s.vz r 2 ++ s.vz r 1 ++ s.vz r 0)
  | .evStore128 m r, s => s.store128 (s.ea m) (s.vz r 0)
  -- SDM Vol. 2, "MOVD/MOVQ", "VMOVQ (VEX.128 encoded version when destination
  -- is an r/m64)" and its EVEX form: `DEST[63:0] := SRC[63:0]`; no flags are
  -- affected.
  | .evmovqR d r, s => some (s.setReg d (qword (s.vz r 0) 0))
  | .neg32 d, s => some (execNeg32 d s)
  -- SDM Vol. 2, "STMXCSR": `m32 := MXCSR`. "LDMXCSR": `MXCSR := m32`, with
  -- #GP(0) "for an attempt to set reserved bits in MXCSR", which are bits
  -- 31:16 (SDM Vol. 1 §10.2.3); on processors without DAZ, bit 6 is
  -- reserved too (§11.6.6, `MXCSR_MASK`), which the model does not know: it
  -- is loaded only with values without it, or saved from MXCSR itself.
  -- "LFENCE": it orders instructions and has no architectural effect.
  -- None of them affects the flags.
  | .stmxcsr m, s => s.store32 (s.ea m) s.mxcsr
  | .ldmxcsr m, s => (s.load32 (s.ea m)).bind fun v =>
    if v.extractLsb' 16 16 = 0 then some { s with mxcsr := v } else none
  | .lfence, s => some s
  | .mul r, s => some (execMul r s)
  | .imul d r, s => some (execImul d r s)
  | .imul32 d r, s => some (execImul32 d r s)
  | .imul3 d r v, s => some (execImul3 d r v s)
  | .imul32Imm d r v, s => some (execImul32Imm d r v s)
  | .shld d r n, s => execShld d r n s
  | .btr d n, s => execBtr d n s
  | .bt32 r n, s => execBt32 r n s
  | .bts32 d r, s => some (execBts32 d r s)
  | .popcnt d r, s => some (execPopcnt d r s)
  | .bitScan op d r, s => execBitScan op d r s
  | .bzhi d r i, s => some (execBzhi d r i s)
  | .bextr d r c, s => some (execBextr d r c s)
  | .bts d r, s => some (execBts d r s)
  | .rolCl d, s => some (execRolCl d s)
  | .movzxAh d, s => execMovzxAh d s
  -- SDM Vol. 2, "MOVSX/MOVSXD" (`MOVSX r64, r/m16`): `DEST :=
  -- SignExtend(SRC)`; "Flags Affected: None".
  | .movsx16 d m, s => (s.load16 (s.ea m)).map fun v => s.setReg d (v.signExtend 64)
  -- SDM Vol. 2, "CMP" (`CMP r/m16, imm8`; `CMP r/m64, imm32` and `imm8`):
  -- "When an immediate value is used as an operand, it is sign-extended to the
  -- length of the first operand" (`cmpFlags`).
  | .cmpImm16 a v, s => some (cmpFlags s ((s.gpr a).setWidth 16) (v.signExtend 16))
  | .cmpMemImm m v, s => (s.load64 (s.ea m)).map fun a => cmpFlags s a (v.signExtend 64)
  | .aluStore op m r, s => execAluStore op m (s.gpr r) s
  | .orStoreImm m v, s => execAluStore .or m (v.signExtend 64) s
  | .incMem m, s => execIncMem m s
  | .decMem m, s => execDecMem m s
  -- SDM Vol. 2, "SETcc—Set Byte on Condition": `IF condition THEN DEST := 1;
  -- ELSE DEST := 0; FI;`, an 8-bit destination (`setRegLow`); "Flags Affected:
  -- None". A condition on an undefined flag faults, as a branch on it does.
  | .setcc cc d, s => (eval cc s).map fun c => setRegLow s d ((BitVec.ofBool c).setWidth 8)
  -- SDM Vol. 2, "MOVUPS" (128-bit legacy SSE version, load and store):
  -- `DEST[127:0] := SRC[127:0]`, with bits MAXVL-1:128 of a register
  -- unmodified; no alignment is required, and no flags are affected.
  | .movupsLoad d m, s => (s.load128 (s.ea m)).map fun v => s.setXmm d v
  | .movupsStore m r, s => s.store128 (s.ea m) (s.xmm r)
  | .popcnt32 d r, s => some (execPopcnt32 d r s)
  | .bzhi32 d r i, s => some (execBzhi32 d r i s)
  -- SDM Vol. 2, "TEST—Logical Compare" (`TEST AL, imm8`; `TEST r/m8, imm8`):
  -- `TEMP := SRC1 AND SRC2; SF := MSB(TEMP); IF TEMP = 0 THEN ZF := 1; ELSE ZF
  -- := 0; FI; CF := 0; OF := 0`.
  | .test8 a v, s => some (arithFlags s ((s.gpr a).setWidth 8 &&& v) false false)
  -- SDM Vol. 2, "NOT—One's Complement Negation": `DEST := NOT DEST`; "Flags
  -- Affected: None".
  | .not32 d, s => some (s.setReg32 d (~~~((s.gpr d).setWidth 32)))
  | .addLoad16 d m, s => (s.load16 (s.ea m)).map fun v => execAdd16 d v s
  | .movzxBh d, s => execMovzxBh d s
  -- SDM Vol. 2, "MOVD/MOVQ", the VEX.128 forms with a destination in `r/m`:
  -- `DEST := SRC[31:0]` (`VMOVD`), `DEST := SRC[63:0]` (`VMOVQ`), a 32-bit
  -- register zero-extended to 64 bits (SDM Vol. 1 §3.4.1.1); and "MOVQ—Move
  -- Quadword", `VMOVQ xmm1/m64, xmm2` (`D6 /r`) with a memory destination:
  -- `DEST[63:0] := SRC2[63:0]`. No alignment is required and no flags are
  -- affected.
  | .vmovdR d r, s => some (s.setReg32 d (dword (s.xmm r) 0))
  | .vmovdStore m r, s => s.store32 (s.ea m) (dword (s.xmm r) 0)
  | .vmovqR d r, s => some (s.setReg d (qword (s.xmm r) 0))
  | .vmovqStore m r, s => s.store64 (s.ea m) (qword (s.xmm r) 0)
  -- SDM Vol. 2, "VINSERTI128" and "VEXTRACTI128 (memory destination form)":
  -- as the register forms (`VOp.exec`), `SRC2` or `DEST` the 16 bytes at the
  -- address, in little-endian byte order; no alignment is required.
  | .vinserti128Load d a m n, s => (s.load128 (s.ea m)).map fun v =>
    s.setV .l256 d (if n.getLsbD 0 then s.lane a 0 else v) (if n.getLsbD 0 then v else s.lane a 1)
  | .vextracti128Store m r n, s => s.store128 (s.ea m) (s.lane r (if n.getLsbD 0 then 1 else 0))
  -- SDM Vol. 2, "VPBROADCAST", "VPBROADCASTD (VEX.256 encoded version)", from
  -- memory: `temp := SRC[31:0]`, which each of the eight doublewords of the
  -- destination is, and `DEST[MAXVL-1:256] := 0`.
  | .vpbroadcastdLoad d m, s => (s.load32 (s.ea m)).map fun v =>
    let w := ofDwords v v v v
    s.setV .l256 d w w
  -- SDM Vol. 2, "PMOVZX", "VPMOVZXBW (VEX.256 Encoded Version)":
  -- `Packed_Zero_Extend_BYTE_to_WORD(DEST[127:0], SRC[63:0])`,
  -- `Packed_Zero_Extend_BYTE_to_WORD(DEST[255:128], SRC[127:64])`, whose word
  -- `i` is `ZeroExtend(SRC[8i+7:8i])`, and `DEST[MAXVL-1:256] := 0`; no
  -- alignment is required.
  | .vpmovzxbwLoad d m, s => (s.load128 (s.ea m)).map fun v =>
    s.setV .l256 d (ofWords fun i => (byte v i).setWidth 16)
      (ofWords fun i => (byte v (8 + i)).setWidth 16)
  | .mulx hi lo src, s => execMulx hi lo src s
  | .adcx d src, s => execAdcx d src s
  | .adox d src, s => execAdox d src s
  | .cmov cc d src, s => execCmov cc d src s
  | .cmov32 cc d r, s => execCmov32 cc d r s
  -- Only the push and pop of a frame (`push`, `pop`), and the instruction
  -- of an indirect call (`icall`).
  | .push _, _ | .pop .., _ | .subRsp _, _ | .addRsp _, _ | .allocDyn .., _ | .freeDyn, _
  | .callr _, _ | .callm _, _ => none

def addrs : Instr → State → List Addr
  | .mov _ src, s => srcAddrs s src
  | .store m _, s => [s.ea m]
  | .storeImm m _, s => [s.ea m]
  | .alu _ _ src, s => srcAddrs s src
  | .mov32 _ src, s => srcAddrs s src
  | .store32 m _, s => [s.ea m]
  | .alu32 _ _ src, s => srcAddrs s src
  | .shift32 .., _ => []
  | .bswap32 _, _ => []
  | .rorx32 .., _ => []
  | .andn32 .., _ => []
  | .rorx .., _ => []
  | .andn .., _ => []
  | .movzx8 _ m, s => [s.ea m]
  | .movzx16 _ m, s => [s.ea m]
  | .store8 m _, s => [s.ea m]
  | .store16 m _, s => [s.ea m]
  | .storeImm8 m _, s | .movLow8 _ m, s | .movLow16 _ m, s | .cmpMem _ m _, s => [s.ea m]
  | .movzx8r .., _ | .movzx16r .., _ | .movzx16rq .., _ | .cmp8 .., _ | .shl8 .., _ => []
  | .bswap _, _ => []
  | .shift .., _ => []
  | .shiftCl .., _ => []
  | .shiftx .., _ => []
  | .movImm64 .., _ => []
  | .leaSym .., _ => []
  | .lea .., _ | .inc _, _ | .dec _, _ => []
  | .lea32 .., _ | .inc32 _, _ | .dec32 _, _ | .neg _, _ => []
  -- The offset in the table: the static's address does not depend on the
  -- data (see the module docs).
  | .aluTbl _ _ m .., s => [s.ea m - s.gpr m.base]
  | .vmovdquTbl _ m .., s => [s.ea m - s.gpr m.base]
  | .vmovdqu32Tbl _ m .., s => [s.ea m - s.gpr m.base]
  | .ememTbl _ _ m .., s => [s.ea m - s.gpr m.base]
  | .movdquTbl _ m .., s => [s.ea m - s.gpr m.base]
  | .movdquLoad _ m, s => [s.ea m]
  | .movdquStore m _, s | .movdqaStore m _, s => [s.ea m]
  | .movqR .., _ | .pmovmskb .., _ => []
  | .xop _, _ => []
  | .vop _, _ => []
  | .vmovdquLoad _ _ m, s => [s.ea m]
  | .vmovdquStore _ m _, s => [s.ea m]
  | .vbroadcasti128 _ m, s => [s.ea m]
  | .vmovqLoad _ m, s => [s.ea m]
  | .vpbroadcastqLoad _ m, s => [s.ea m]
  | .vbinLoad _ _ _ _ m, s => [s.ea m]
  | .vpmovmskb .., _ => []
  | .zop _, _ => []
  | .vmovdqu32Load _ m, s => [s.ea m]
  | .vmovshdupLoad _ m, s => [s.ea m]
  | .vmovdqu32Store m _, s => [s.ea m]
  | .vbroadcasti32x4 _ m, s => [s.ea m]
  | .vbroadcasti32x4H _ m, s => [s.ea m]
  | .zbcst _ _ _ m, s => [s.ea m]
  | .vpbroadcastdZ _ m, s => [s.ea m]
  | .zbcstd _ _ _ m, s => [s.ea m]
  | .vpmadd52Load _ _ _ m, s => [s.ea m]
  | .eop _, _ => []
  | .evLoad _ m, s => [s.ea m]
  | .evStore m _, s => [s.ea m]
  | .evMadd52Load _ _ _ m, s => [s.ea m]
  | .e5op _, _ => []
  | .evBroadcastLoad _ m, s => [s.ea m]
  | .e5InsertLoad _ _ m _, s => [s.ea m]
  | .e5ExtractStore m _ _, s => [s.ea m]
  | .e5Load _ m, s => [s.ea m]
  | .e5Store m _, s => [s.ea m]
  | .e5Broadcast _ m, s => [s.ea m]
  -- Not only an address: the second observation is the mask (see the
  -- opmask registers above), as a number, so that every run of an
  -- instruction makes the same number of observations.
  | .kLoad k _ m, s | .kStore m k _, s => [s.ea m, (s.gpr k).setWidth 8 |>.setWidth 64]
  | .kLoad8 k _ m, s | .kStore8 m k _, s => [s.ea m, s.gpr k]
  -- All the operands, none of them an address (see `popcnt` above).
  | .vpcompressw _ k r, s => s.gpr k :: (List.range 8).map fun i => (s.zmm r).extractLsb' (64 * i) 64
  | .popcnt _ r, s | .bitScan _ _ r, s => [s.gpr r]
  | .bzhi _ r i, s => [s.gpr r, s.gpr i]
  | .bextr _ r c, s => [s.gpr r, s.gpr c]
  | .popcnt32 _ r, s => [s.gpr r]
  | .bzhi32 _ r i, s => [s.gpr r, s.gpr i]
  | .test8 .., _ | .not32 _, _ | .movzxBh _, _ | .vmovdR .., _ | .vmovqR .., _ => []
  | .bts .., _ | .rolCl _, _ | .movzxAh _, _ | .cmpImm16 .., _ | .setcc .., _ => []
  -- One address: a read and then a write of the same 8 bytes.
  | .aluStore _ m _, s | .orStoreImm m _, s | .incMem m, s | .decMem m, s => [s.ea m]
  | .movsx16 _ m, s | .cmpMemImm m _, s | .movupsLoad _ m, s | .movupsStore m _, s => [s.ea m]
  | .addLoad16 _ m, s | .vmovdStore m _, s | .vmovqStore m _, s | .vinserti128Load _ _ m _, s
  | .vextracti128Store m _ _, s | .vpbroadcastdLoad _ m, s | .vpmovzxbwLoad _ m, s => [s.ea m]
  | .vpcmpltuw .., _ | .evCmpUq .., _ | .evMaskAddQ .., _ => []
  -- Register-only opmask and masked instructions have data operand
  -- independent timing (see the opmask registers above); a masked
  -- instruction with a memory operand leaks its mask, bits 7:0 of `k1`, as
  -- `kLoad` does.
  | .kmovwK .., _ | .kmovwR .., _ | .kxorw .., _ | .vpblendmq .., _ | .kAddSub .., _ => []
  | .kBroadcastLoad _ k m, s | .kAddSubBcst _ _ k _ m, s => [s.ea m, (s.kreg k).setWidth 8 |>.setWidth 64]
  -- All the operands, as `popcnt` and `vpcompressw` above.
  | .epub op d, s => op.inputs s d
  | .epubLoad op _ m, s => s.ea m :: op.inputs s ((s.mem.readW (s.ea m) (8 * op.bytes s)).setWidth 512)
  | .pdep _ r k, s => [s.gpr r, s.gpr k]
  | .kop _, _ | .kmovqR .., _ | .kortestq .., _ | .ekop .., _ | .evmovqR .., _ | .neg32 _, _ => []
  | .kmovqLoad _ m, s | .kmovqStore m _, s | .emem _ _ m, s | .e5Store32 m _, s | .evStore128 m _, s => [s.ea m]
  -- A masked instruction with a memory operand leaks its mask.
  | .kcmpLoad _ _ k _ m, s => [s.ea m, s.wmask k]
  | .evMaskLoad8 wide _ k m, s => [s.ea m, s.vmask8 wide k]
  | .evMaskStore8 m k _, s => [s.ea m, s.kreg k]
  | .stmxcsr m, s => [s.ea m]
  | .ldmxcsr m, s => [s.ea m]
  | .lfence, _ => []
  | .mul _, _ => []
  | .imul .., _ | .imul32 .., _ | .imul3 .., _ | .imul32Imm .., _ | .shld .., _ | .btr .., _ | .bt32 .., _ | .bts32 .., _
  | .cmov32 .., _ => []
  | .mulx _ _ src, s => srcAddrs s src
  | .adcx _ src, s => srcAddrs s src
  | .adox _ src, s => srcAddrs s src
  | .cmov _ _ src, s => srcAddrs s src
  | .push rs, s => (List.range rs.length).map fun i => s.gpr .rsp - BitVec.ofNat 64 (8 * (i + 1))
  | .pop _ k, s => (List.range k).map fun i => s.gpr .rsp + BitVec.ofNat 64 (8 * i)
  | .subRsp _, _ | .addRsp _, _ => []
  -- The address of the back chain it stores (see `push`), from which its
  -- probes' addresses follow.
  | .allocDyn r _ _, s => [s.gpr .rsp - (s.gpr r + 8)]
  -- The back chain it loads.
  | .freeDyn, s => [s.gpr .rsp]
  -- The address it calls is observed as the indirect call's (`Code.icall`).
  | .callr _, _ => []
  -- The 8 bytes it reads the address from; the address it calls is observed
  -- as the indirect call's.
  | .callm m, s => [s.ea m]

/-- SDM Vol. 2, "CALL", near call: `RSP := RSP − 8; Memory[RSP] := RIP`
(`Push(RIP)`, where `RIP` is the address of the next instruction), then the
jump. No flags are affected. The return address is the next of the state's. -/
def call (s : State) : Option State :=
  let sp := s.gpr .rsp - 8
  some { s.setReg .rsp sp with
    mem := s.mem.writeW sp (s.unknowns 0)
    unknowns := fun n => s.unknowns (n + 1) }

/-- SDM Vol. 2, "RET", near return: `RIP := Pop()`, i.e. `RIP :=
Memory[RSP]; RSP := RSP + 8`. No flags are affected. It returns after the
call instruction if `RSP` and the return address at `[RSP]` are those the
call left (`s₁`); otherwise the model faults. -/
def ret (s₁ s₂ : State) : Option State :=
  if s₂.gpr .rsp = s₁.gpr .rsp ∧ s₂.mem.readW (s₂.gpr .rsp) 64 = s₁.mem.readW (s₁.gpr .rsp) 64 then
    some (s₂.setReg .rsp (s₂.gpr .rsp + 8))
  else none

/-- `push r` for each of `rs`, in order, where `r ≠ rsp`: SDM Vol. 2,
"PUSH—Push Word, Doubleword, or Quadword Onto the Stack", with a 64-bit
stack address size and operand size (the default for `PUSH r64` in 64-bit
mode): `RSP := RSP − 8; Memory[SS:RSP] := SRC; (* push quadword *)`. No
flags are affected. -/
def pushRegs (s : State) : List Reg → State
  | [] => s
  | r :: rs =>
    let sp := s.gpr .rsp - 8
    pushRegs { s.setReg .rsp sp with mem := s.mem.writeW sp (s.gpr r) } rs

/-- `pop r`, `k` times, where `r ≠ rsp`: SDM Vol. 2, "POP—Pop a Value From
the Stack", with a 64-bit stack address size and operand size (the default
for `POP r64` in 64-bit mode): `DEST := Memory[SS:RSP]; (* Copy quadword *)
RSP := RSP + 8;`. No flags are affected. -/
def popReg (s : State) (r : Reg) : Nat → State
  | 0 => s
  | k + 1 =>
    popReg ((s.setReg r (s.mem.readW (s.gpr .rsp) 64)).setReg .rsp (s.gpr .rsp + 8)) r k

/-- The most bytes `subRsp` and `allocDyn` move `rsp` by before they probe the
stack: a page, since every push and call accesses the stack at the stack
pointer it leaves (`emitter.frameAccesses`, "Probes" in `Print.lean`). -/
def probeStep : Nat := 4096

/-- The push of a frame: `push r` for each `r` of `rs` (`pushRegs`). The
`8 * rs.length` bytes it stores become a writable region, at the head of
`wr`. Faults if `rs` is empty or contains `rsp`, or if the frame would wrap
around the address space.

Or `sub rsp, bytes` (`subRsp`): SDM Vol. 2, "SUB—Subtract", `DEST := (DEST −
SRC)`, the immediate sign-extended to 64 bits; for 128 bytes `add rsp,
-128`, "ADD—Add", `DEST := DEST + SRC`, which leaves the same `rsp`
(modulo 2⁶⁴). "The OF, SF, ZF, AF, CF, and PF flags are set according to
the result", which the model leaves undefined (AF and PF are not
modelled). The `bytes` bytes below `rsp` become a writable region, at the
head of `wr`, which it does not write: they hold what memory held there, as the
bytes a call or a push stores below `rsp` before it does: bytes in the stack
below the caller's stack pointer, of which a contract says nothing
(`Abi.reserved`), or those of a frame the function released, which are
`lose`'s, so a proof cannot know them either. Faults unless `0 < bytes ≤ frameMax` and `bytes` is
a multiple of 8, or if the frame would wrap around the address space. A frame
of more than a page is printed as a `sub` for each of its steps
(`frameSteps`, "Probes" in `Print.lean`), which leave the same `rsp`.

Or `allocDyn r tmp max`, the push of a frame of `v + 8` bytes, where `v` is
the value of `r` and `S` that of `rsp`: "MOV" (`tmp := S`), "SUB" (`tmp :=
S − v`) and "ADD" (`tmp := S − v + 4088`, the frame's bottom `S − v − 8`
plus a page), then a loop of "SUB" (`rsp := rsp − 4096`) and a probe while
"CMP" (`rsp − tmp`) and "JA" find `rsp` above `tmp`, unsigned, so that it
runs `(v + 7) / 4096` times (`loopSteps probeStep (v + 8)`), then "LEA"
(`rsp := tmp − 4096`, the frame's bottom), "LEA" (`tmp := rsp + r + 8`,
`S`; SDM Vol. 2, "LEA—Load Effective Address": "computes the effective
address of the second operand … and stores it in the first operand", with
no flags affected) and "MOV" (`Memory[rsp] := tmp`). It leaves `rsp` `v + 8`
bytes lower, `tmp` the `rsp` before it, the back chain, which it stores at
the new `rsp`, and `r` as it was. The flags, set by each `sub` and `cmp`,
are left undefined, as for `subRsp`. The `v` bytes above the back chain
become a writable region, at the head of `wr`, which it does not write; the
back chain is in no region, so the code in the frame neither reads nor
writes it. Faults unless `0 < v ≤ max` and `v` is a multiple of 8, if `r`,
`tmp` and `rsp` are not distinct registers, or if the frame or the page
above its bottom would wrap around the address space. -/
def push : Instr → State → Option State
  | .allocDyn r tmp max, s =>
    let v := (s.gpr r).toNat
    if 0 < v ∧ v ≤ max ∧ v % 8 = 0 ∧ v + 8 ≤ (s.gpr .rsp).toNat ∧
        (s.gpr .rsp).toNat - (v + 8) + probeStep < 2 ^ 64 ∧
        r ≠ tmp ∧ r ≠ .rsp ∧ tmp ≠ .rsp then
      let sp := s.gpr .rsp - BitVec.ofNat 64 (v + 8)
      let t := (s.setFlags none none none none).setReg tmp (s.gpr .rsp)
      some { t.setReg .rsp sp with
        mem := s.mem.writeW sp (s.gpr .rsp), wr := ⟨sp + 8, v⟩ :: s.wr }
    else none
  | .subRsp bytes, s =>
    if 0 < bytes ∧ bytes ≤ frameMax ∧ bytes % 8 = 0 ∧ bytes ≤ (s.gpr .rsp).toNat then
      let sp := s.gpr .rsp - BitVec.ofNat 64 bytes
      some { (s.setFlags none none none none).setReg .rsp sp with wr := ⟨sp, bytes⟩ :: s.wr }
    else none
  | .push rs, s =>
    let n := 8 * rs.length
    if rs ≠ [] ∧ .rsp ∉ rs ∧ n ≤ (s.gpr .rsp).toNat then
      some { pushRegs s rs with wr := ⟨s.gpr .rsp - BitVec.ofNat 64 n, n⟩ :: s.wr }
    else none
  | _, _ => none

/-- The memory once the `n` bytes at `a`, a released frame, are below the
stack pointer. The functions are called with the System V convention
(`extern "sysv64"`, `TCB/X86_64/Target.lean`) on every target, Windows
included, and what may change the data below the stack pointer is the
system's. The System V psABI (Draft 0.99.7, §3.2.2, "The Stack Frame") keeps
only 128 bytes: "The 128-byte area beyond the location pointed to by %rsp
is considered to be reserved and shall not be modified by signal or
interrupt handlers." Windows keeps none ("x64 stack usage", Microsoft
Learn): "All memory beyond the current address of RSP is considered
volatile: The OS, or a debugger, may overwrite this memory during a user
debug session, or an interrupt handler." So on Windows any byte of a
released frame may change, and on System V any byte past the 128 below the
stack pointer: each byte of the frame either keeps its value (as the red
zone's do) or takes one the model does not know, as the unknowns say: for the quadword `j` of
the frame, the bytes of `u (2 * j)` say which of its bytes are replaced
(those not zero), and the bytes of `u (2 * j + 1)` are what replaces them.
A byte may keep its value, so what a function leaves in a frame it releases
may be left there (`NoResidue`, whose two runs share their unknowns, still
tells apart a frame that holds a secret). -/
def lose (m : Mem) (a : Addr) (n : Nat) (u : Nat → BitVec 64) : Mem :=
  fun x =>
    let d := (x - a).toNat
    if d < n then
      if (u (2 * (d / 8))).extractLsb' (8 * (d % 8)) 8 = 0 then m x
      else (u (2 * (d / 8) + 1)).extractLsb' (8 * (d % 8)) 8
    else m x

/-- The flags of the pop of a frame of `bytes` bytes (`addRsp`): SDM Vol. 2,
"ADD—Add", `DEST := DEST + SRC`, the immediate sign-extended to 64 bits, and
"The OF, SF, ZF, AF, CF, and PF flags are set according to the result"; for
128 bytes `sub rsp, -128`, "SUB—Subtract", `DEST := (DEST − SRC)`, which sets
them by its own result. AF and PF
are not modelled. (`subRsp` still leaves them undefined: a coarser model,
which only accepts less code.) Go's
assembler ends the frame a `TEXT` declares with this instruction, after
the function's code (`TCB/X86_64/Go/Emit.lean`), so it decides the flags a
function returns. -/
def addRspFlags (s : State) (bytes : Nat) : State :=
  let a := s.gpr .rsp
  let sub := bytes = 128
  let b : BitVec 64 := if sub then (BitVec.ofInt 32 (-128)).signExtend 64 else BitVec.ofNat 64 bytes
  let r := if sub then a - b else a + b
  s.setFlags (some (if sub then a.toNat < b.toNat else 2 ^ 64 ≤ a.toNat + b.toNat))
    (some (if sub then subOverflow a b r else addOverflow a b r)) (some (r == 0)) (some r.msb)

/-- The pop of a frame: `pop r`, `k` times (`popReg`), so that `r` holds the
last quadword of the frame. Faults if `k = 0` or `r` is `rsp`, and unless
`rsp` and the writable regions are those the push left (`s₁`), and the
frame, the region at their head, has `8 * k` bytes; it removes the frame.

Or `add rsp, bytes` (`addRsp`; for 128 bytes `sub rsp, -128`), with the
same conditions on `bytes` as `subRsp` and on `rsp` and the writable regions
as `pop`, the frame having `bytes` bytes; it changes no other register, and
sets the flags as that instruction does (`addRspFlags`).

Or `pop rsp` (`freeDyn`), the pop of a frame of `allocDyn`: SDM Vol. 2,
"POP", "The POP ESP instruction increments the stack pointer (ESP) before
data at the old top of stack is written into the destination", so it loads
`rsp` from the back chain at `rsp`; no flags are affected. Faults unless
`rsp` and the writable regions are those the push left, the frame being the
region at their head, of `v` bytes 8 above `rsp`, and the back chain holds
the stack pointer `v + 8` above `rsp`; it removes the frame.

The released frame's bytes are then below the stack pointer, and are
`lose`'s: the next of the state's `unknowns`, two for each quadword of the
frame, say what each holds. -/
def pop : Instr → State → State → Option State
  | .freeDyn, s₁, s₂ =>
    match s₁.wr.head? with
    | some ⟨b, v⟩ =>
      let sp := s₂.gpr .rsp + BitVec.ofNat 64 (v + 8)
      if b = s₁.gpr .rsp + 8 ∧ s₂.gpr .rsp = s₁.gpr .rsp ∧ s₂.wr = s₁.wr ∧
          s₂.mem.readW (s₂.gpr .rsp) 64 = sp then
        some { s₂.setReg .rsp sp with
          wr := s₂.wr.tail, mem := lose s₂.mem (s₂.gpr .rsp) (v + 8) s₂.unknowns,
          unknowns := fun n => s₂.unknowns (n + (v + 8) / 4) }
      else none
    | none => none
  | .addRsp bytes, s₁, s₂ =>
    if 0 < bytes ∧ bytes ≤ frameMax ∧ bytes % 8 = 0 ∧ s₂.gpr .rsp = s₁.gpr .rsp ∧ s₂.wr = s₁.wr ∧
        s₁.wr.head? = some ⟨s₁.gpr .rsp, bytes⟩ then
      some { (addRspFlags s₂ bytes).setReg .rsp (s₂.gpr .rsp + BitVec.ofNat 64 bytes) with
        wr := s₂.wr.tail, mem := lose s₂.mem (s₂.gpr .rsp) bytes s₂.unknowns,
        unknowns := fun n => s₂.unknowns (n + bytes / 4) }
    else none
  | .pop r k, s₁, s₂ =>
    if k ≠ 0 ∧ r ≠ .rsp ∧ s₂.gpr .rsp = s₁.gpr .rsp ∧ s₂.wr = s₁.wr ∧
        s₁.wr.head? = some ⟨s₁.gpr .rsp, 8 * k⟩ then
      some { popReg s₂ r k with
        wr := s₂.wr.tail, mem := lose s₂.mem (s₂.gpr .rsp) (8 * k) s₂.unknowns,
        unknowns := fun n => s₂.unknowns (n + 2 * k) }
    else none
  | _, _, _ => none

/-- The general-purpose register an instruction writes, if it writes exactly
one (the pop of a frame also moves `rsp`, as the push does): `mul` writes
two, `rax` and `rdx`, and stores, SSE instructions, `cmp8`, `cmpImm16`,
`cmpMem`, `cmpMemImm`, `test8` and `bt32` none. -/
def Instr.dst : Instr → Option Reg
  | .mov d _ | .alu _ d _ | .mov32 d _ | .alu32 _ d _ | .shift32 _ d _ | .bswap32 d
  | .rorx32 d .. | .andn32 d .. | .rorx d .. | .andn d .. | .movzx8 d _ | .movzx16 d _ | .bswap d | .shift _ d _
  | .shiftCl _ d | .shiftx _ d .. | .movImm64 d _ | .leaSym d _ | .lea d _ | .inc d | .dec d | .aluTbl _ d .. | .adcx d _ | .adox d _
  | .cmov _ d _ | .pop d _ | .vpmovmskb _ d _ | .movqR d _ | .pmovmskb d _ | .imul d _
  | .imul3 d .. | .shld d .. | .btr d _ | .popcnt d _ | .bitScan _ d _ | .vpcmpltuw d .. | .evCmpUq _ d .. | .kmovwR d _
  | .movLow8 d _ | .movLow16 d _ | .movzx8r d _ | .movzx16r d _ | .movzx16rq d _ | .shl8 d _ | .lea32 d _
  | .inc32 d | .dec32 d | .neg d | .imul32 d _ | .imul32Imm d .. | .bts32 d _ | .cmov32 _ d _
  | .bzhi d .. | .bextr d .. | .bts d _ | .rolCl d | .movzxAh d | .movsx16 d _ | .setcc _ d
  | .popcnt32 d _ | .bzhi32 d .. | .not32 d | .addLoad16 d _ | .movzxBh d | .vmovdR d _ | .vmovqR d _ | .pdep d ..
  | .kmovqR d _ | .evmovqR d _ | .neg32 d =>
    some d
  | .store .. | .storeImm .. | .store32 .. | .store8 .. | .store16 .. | .movdquLoad .. | .movdquStore .. | .movdquTbl .. | .xop _
  | .vop _ | .vmovdquLoad .. | .vmovdquStore .. | .vmovdquTbl .. | .vbroadcasti128 .. | .vbinLoad .. | .zop _
  | .vmovdqu32Load .. | .vmovdqu32Store .. | .vmovdqu32Tbl .. | .vbroadcasti32x4 .. | .vbroadcasti32x4H .. | .zbcst ..
  | .vpmadd52Load .. | .vmovshdupLoad ..
  | .vmovqLoad .. | .vpbroadcastqLoad ..
  | .vpbroadcastdZ .. | .zbcstd .. | .eop _ | .evLoad .. | .evStore .. | .evMadd52Load .. | .kLoad .. | .kStore .. | .kLoad8 .. | .kStore8 ..
  | .e5op _ | .evBroadcastLoad .. | .e5InsertLoad .. | .e5ExtractStore .. | .e5Load .. | .e5Store .. | .e5Broadcast .. | .evMaskAddQ ..
  | .vpcompressw .. | .stmxcsr _ | .ldmxcsr _ | .lfence | .mul _ | .mulx .. | .push _ | .subRsp _ | .addRsp _
  | .allocDyn .. | .freeDyn | .callr _ | .callm _ | .kmovwK .. | .kxorw .. | .vpblendmq .. | .kBroadcastLoad .. | .kAddSub .. | .kAddSubBcst ..
  | .storeImm8 .. | .movdqaStore .. | .cmp8 .. | .cmpMem .. | .bt32 ..
  | .cmpImm16 .. | .cmpMemImm .. | .aluStore .. | .orStoreImm .. | .incMem _ | .decMem _ | .movupsLoad .. | .movupsStore ..
  | .test8 .. | .vmovdStore .. | .vmovqStore .. | .vinserti128Load .. | .vextracti128Store ..
  | .vpbroadcastdLoad .. | .vpmovzxbwLoad .. | .epub .. | .epubLoad ..
  | .kop _ | .kmovqLoad .. | .kmovqStore .. | .kortestq .. | .kcmpLoad .. | .ekop .. | .emem .. | .ememTbl ..
  | .evMaskLoad8 .. | .evMaskStore8 .. | .e5Store32 .. | .evStore128 .. => none

/-- The address an indirect call instruction calls: SDM Vol. 2, "CALL—Call
Procedure", `FF /2`, "CALL r/m64": "Call near, absolute indirect, address
given in r/m64"; for a near absolute call, `tempRIP := DEST; Push(RIP);
RIP := tempRIP` (in 64-bit mode the operand is 64 bits). `Push(RIP)` and
the rest of the call are the direct call's (`call`), the return `ret`. No
flags are affected. For a memory operand, `DEST` is the 8 bytes at its
effective address, which the call reads (`load64`, so it faults unless they
are readable). -/
def icall : Instr → State → Option Addr
  | .callr r, s => some (s.gpr r)
  | .callm m, s => s.load64 (s.ea m)
  | _, _ => none

abbrev isa : ISA where
  State := State
  Instr := Instr
  Cond := Cond
  exec := exec
  addrs := addrs
  eval := eval
  call := call
  callAddrs s := [s.gpr .rsp - 8]
  ret := ret
  retAddrs s := [s.gpr .rsp]
  -- Other than as the push and pop of a frame. `mul` writes `rax` and
  -- `rdx`, never `rsp`; `mulx` writes both of its destinations.
  writesSp i := match i with
    | .mulx hi lo _ => hi == .rsp || lo == .rsp
    | _ => i.dst == some .rsp
  -- psABI §3.2.1, Figure 3.4, on `%rbp`: "callee-saved register; optionally
  -- used as frame pointer". Stack walkers that follow frame pointers (Linux
  -- `perf`, Go's execution tracer) go from each frame to its caller's through
  -- `rbp`, so a function that writes it as data hides its callers.
  fp s := s.gpr .rbp
  -- `mov rbp, rsp`, right after the push that saved the record.
  setsFp i := i matches .mov .rbp (.reg .rsp)
  -- psABI §3.2.2, Figure 3.3, "Stack Frame with Base Pointer": the return
  -- address at `8(%rbp)` and the "Previous %rbp value" at `0(%rbp)`. A
  -- function's first push, `push rbp`, stores the caller's `rbp` right below
  -- the return address its call stored; the pop of that frame, `pop rbp`,
  -- loads it back.
  savesFp i := i matches .push [.rbp] | .pop .rbp 1
  push := push
  pop := pop
  requires := Instr.requires
  icall := icall
  -- A function's symbol, as a static's (`leaSym`).
  fnAddr s name := s.syms name
  ptrEq := withPtrEq
  ptrEqDec := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl)

end VG.X86_64
