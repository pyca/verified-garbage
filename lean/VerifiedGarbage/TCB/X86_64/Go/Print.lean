module

public import VerifiedGarbage.TCB.X86_64.Print
public import VerifiedGarbage.TCB.X86_64.Go.Target

/-!
# Go (Plan 9) assembly printer for the x86-64 model

**Trusted.** Prints the x86-64 model's code for Go's assembler on
`GOARCH=amd64` (`go tool asm`; "A Quick Guide to Go's Assembler",
https://go.dev/doc/asm, and `cmd/internal/obj/x86`), as Go's instructions,
which the assembler encodes: each straight-line instruction of the model as
Go's instruction of the same operation on the same operands
(`Instr.goAsm`), so that the code reads as Go's own assembly does. Among
them is what the assembler and linker must see:

* the frames: `push` and `pop` as `PUSHQ` and `POPQ`, and `subRsp` and
  `addRsp` as `ADJSP` (`subRsp`'s probe after it: "Probes" in
  `TCB/X86_64/Print.lean`), which the assembler records in the function's
  stack-pointer table (`pcsp`), so that Go's tracebacks unwind through the
  function and the linker's `NOSPLIT` check adds up the stack of every chain
  of calls from a stub (`TCB/X86_64/Go/Target.lean`);
* the branches (`JEQ`, `JNE`, `JCS`, `JCC`, `JMP`) to Go labels, local to
  their `TEXT` (`L20`, … for the structured code's `20:`, …,
  `TCB/Print.lean`), and the call (`CALL name<>(SB)`) of a file-local
  function, which the assembler and linker lay out;
* the address of a table of constants (`leaSym`), `LEAQ name<>(SB), reg`, of
  a file-local symbol, which `-dynlink` does not route through `R15` and the
  GOT (`TCB/X86_64/Go/Target.lean`);
* a call through a register (`callr`), `CALL R11` (`callGo`), so that
  `-spectre=ret` can make it a retpoline;
* the return, `RET`.

## Go's syntax

What "A Quick Guide to Go's Assembler" and `cmd/internal/obj/x86` say of
it, which `Instr.goAsm` follows:

* the operands are in the opposite order of Intel's, the destination last
  (`MOVQ BX, AX` is `mov rax, rbx`; `VPSUBQ Y3, Y2, Y1` is
  `vpsubq ymm1, ymm2, ymm3`), an immediate (`$n`) first; but `CMPQ` and
  `CMPL`, whose operands are in Intel's order (`CMPQ AX, BX` is
  `cmp rax, rbx`, whose flags are those of `rax - rbx`);
* the size of a general-purpose instruction is a suffix of its mnemonic,
  `B`, `W`, `L` or `Q` (8, 16, 32 or 64 bits), and a register has one name
  at every size (`AX` is `rax`, `eax` and `ax`), but its low byte (`AL`,
  `SIB`, `R8B`);
* a memory operand is `disp(base)(index*scale)`, `SP` without a symbol
  being the hardware stack pointer;
* an SSE instruction has Go's own mnemonic where Go named it before Intel
  (`PADDL` for `paddd`, `MOVOU` for `movdqu`: `XBinOp.go`, `XShiftOp.go`),
  and a VEX or EVEX one Intel's, in capitals (`vpaddq` is `VPADDQ`);
* an AVX-512 instruction writes its opmask before the destination
  (`VMOVDQU64.Z 0(DI), K1, Z0` is `vmovdqu64 zmm0 {k1}{z}, [rdi]`), with
  `.Z` for zeroing-masking and `.BCST` for a broadcast memory operand
  (`{1to8}`).

Go's assembler may encode an instruction with other bytes than the model's
encoder (`Encode.lean`) does, and then does so as Intel's manual allows for
the same instruction: a shorter form (`mov eax, 31` for a `mov rax, 31`
whose value is below 2³², which zero-extends to the same value), the other
of two forms of one instruction (`vmovdqa`'s `6F` and `7F`), VEX where the
model's is EVEX between registers 0–15 (as `Print.lean`'s `EOp.asm` says
assemblers may), or a commutative instruction's sources in the order they
are written.

The printer is partial, and the emitter refuses code with an instruction it
refuses (`Printer.unencodable`): what the System V printer refuses, an
instruction Go's assembler does not have (`vsha512rnds2`, `vsha512msg1`,
`vsha512msg2`) or an operand it does not take (`K0` as an opmask, `SPB` as
`MOVB`'s source), a call through memory (`callm`), since `-spectre=ret`
refuses `CALL mem` (`cmd/internal/obj/x86/asm6.go`), and a frame whose size
is in a register (`allocDyn`, `freeDyn`), whose stack the assembler's
stack-pointer table and the linker's `NOSPLIT` check need as a constant.
-/

@[expose] public section

namespace VG.X86_64

/-- Go's name of a general-purpose register, at every size. -/
def Reg.go : Reg → String
  | .rax => "AX" | .rcx => "CX" | .rdx => "DX" | .rbx => "BX"
  | .rsp => "SP" | .rbp => "BP" | .rsi => "SI" | .rdi => "DI"
  | .r8 => "R8" | .r9 => "R9" | .r10 => "R10" | .r11 => "R11"
  | .r12 => "R12" | .r13 => "R13" | .r14 => "R14" | .r15 => "R15"

/-- Go's name of the low byte of a register (`Reg.name8`). -/
def Reg.go8 : Reg → String
  | .rax => "AL" | .rcx => "CL" | .rdx => "DL" | .rbx => "BL"
  | .rsp => "SPB" | .rbp => "BPB" | .rsi => "SIB" | .rdi => "DIB"
  | .r8 => "R8B" | .r9 => "R9B" | .r10 => "R10B" | .r11 => "R11B"
  | .r12 => "R12B" | .r13 => "R13B" | .r14 => "R14B" | .r15 => "R15B"

/-- `disp(base)(index*scale)`. -/
def MemOp.go (m : MemOp) : String :=
  (if m.disp = 0 then "" else toString m.disp) ++ s!"({m.base.go})" ++
    match m.index with
    | none => ""
    | some i => s!"({i.go}*{m.scale})"

/-- The number of an `xmm` register. -/
def XReg.num (r : XReg) : Nat := Enc.xreg r

/-- The number of an `xmm` register of `HReg` (16–31). -/
def HReg.num (r : HReg) : Nat := Enc.hreg r

def VReg.num (r : VReg) : Nat := Enc.vreg r

def KReg.go (k : KReg) : String := s!"K{Enc.kNum k}"

/-- A source operand. -/
def Src.go : Src → String
  | .reg r => r.go
  | .imm v => s!"${v.toInt}"
  | .mem m => m.go

def AluOp.go : AluOp → String
  | .add => "ADD" | .adc => "ADC" | .sub => "SUB" | .sbb => "SBB" | .and => "AND"
  | .or => "OR" | .xor => "XOR" | .cmp => "CMP" | .test => "TEST"

def ShiftOp.go : ShiftOp → String
  | .ror => "ROR" | .shr => "SHR" | .shl => "SHL"

def VarShiftOp.go : VarShiftOp → String
  | .shl => "SHL" | .shr => "SHR" | .sar => "SAR"

def ShiftxOp.go : ShiftxOp → String
  | .shlx => "SHLX" | .shrx => "SHRX"

/-- Go's suffix of a condition: `CMOVQEQ` is `cmove`, `CMOVQCS` `cmovb`. -/
def Cond.goSuffix : Cond → String
  | .e => "EQ" | .ne => "NE" | .b => "CS" | .ae => "CC"

/-- Go's mnemonics of the SSE instructions (`cmd/internal/obj/x86/anames.go`). -/
def XBinOp.go : XBinOp → String
  | .movdqa => "MOVO" | .paddd => "PADDL" | .pxor => "PXOR" | .por => "POR"
  | .punpckldq => "PUNPCKLLQ" | .punpckhdq => "PUNPCKHLQ"
  | .punpcklqdq => "PUNPCKLQDQ" | .punpckhqdq => "PUNPCKHQDQ"
  | .pshufb => "PSHUFB" | .sha256msg1 => "SHA256MSG1" | .sha256msg2 => "SHA256MSG2"
  | .sha1msg1 => "SHA1MSG1" | .sha1msg2 => "SHA1MSG2" | .sha1nexte => "SHA1NEXTE"
  | .pand => "PAND" | .pandn => "PANDN" | .paddq => "PADDQ" | .psubq => "PSUBQ"
  | .pmuludq => "PMULULQ"
  | .paddw => "PADDW" | .psubw => "PSUBW" | .psubd => "PSUBL" | .pmullw => "PMULLW"
  | .pmulhw => "PMULHW" | .packssdw => "PACKSSLW" | .punpcklwd => "PUNPCKLWL"
  | .punpckhwd => "PUNPCKHWL"
  | .aesenc => "AESENC" | .aesenclast => "AESENCLAST" | .aesdec => "AESDEC"
  | .aesdeclast => "AESDECLAST" | .aesimc => "AESIMC" | .pcmpeqd => "PCMPEQL"
  | .pmuldq => "PMULDQ" | .pminud => "PMINUD"
  | .pmaddwd => "PMADDWL" | .pmulhrsw => "PMULHRSW" | .pcmpgtw => "PCMPGTW"
  | .packsswb => "PACKSSWB"

def XShiftOp.go : XShiftOp → String
  | .pslld => "PSLLL" | .psrld => "PSRLL" | .psllq => "PSLLQ" | .psrlq => "PSRLQ"
  | .pslldq => "PSLLO" | .psrldq => "PSRLO" | .psllw => "PSLLW" | .psrlw => "PSRLW"
  | .psraw => "PSRAW" | .psrad => "PSRAL"

end VG.X86_64

namespace VG.X86_64Go

open VG.X86_64

/-- `$n`, an immediate. -/
def imm (n : Int) : String := s!"${n}"

/-- Go's names of the `xmm`, `ymm` and `zmm` registers `n`. -/
def xr (n : Nat) : String := s!"X{n}"
def yr (n : Nat) : String := s!"Y{n}"
def zr (n : Nat) : String := s!"Z{n}"

/-- A vector register at a VEX vector length. -/
def vr (r : XReg) : VLen → String
  | .l128 => xr r.num
  | .l256 => yr r.num

/-- Go's mnemonic of a VEX or EVEX instruction: Intel's, in capitals. -/
def vname (n : String) : String := n.toUpper

/-- `op src_n, …, src_1, dst` of Intel's `op dst, src_1, …, src_n`: the
operands in the opposite order. -/
def rev (op : String) (dst : String) (srcs : List String) : String :=
  op ++ " " ++ ", ".intercalate (srcs.reverse ++ [dst])

/-- The same, with an immediate, which Intel writes last and Go first. -/
def revImm (op : String) (n : Nat) (dst : String) (srcs : List String) : String :=
  op ++ " " ++ ", ".intercalate (imm n :: srcs.reverse ++ [dst])

/-- `op dst, src` of a size suffix `sz`: `CMP` with Intel's order (see the
module docs), `TEST`, whose operands commute, with the source first, as
Go's assembler takes an immediate. -/
def goAlu (op : AluOp) (sz : String) (d : String) (s : String) : String :=
  match op with
  | .cmp => s!"CMP{sz} {d}, {s}"
  | _ => s!"{op.go}{sz} {s}, {d}"

def goMadd52 (hi : Bool) : String := if hi then "VPMADD52HUQ" else "VPMADD52LUQ"

/-- `op.Z src, K1, dst`: `op dst {k1}{z}, src`, zeroing what `k1` masks. -/
def masked (op : String) (zero : Bool) (k : String) (dst : String) (srcs : List String) : String :=
  op ++ (if zero then ".Z " else " ") ++ ", ".intercalate (srcs.reverse ++ [k, dst])

end VG.X86_64Go

namespace VG.X86_64

open VG.X86_64Go

def XOp.goAsm : XOp → Option String
  | .bin op d r => rev op.go (xr d.num) [xr r.num]
  -- Go's assembler takes the count of an SSE shift as a signed byte: `$-128`
  -- for `0x80`, which it encodes as the same byte.
  | .shift op d n => s!"{op.go} {imm n.toInt}, {xr d.num}"
  | .pshufd d r o => revImm "PSHUFD" o.toNat (xr d.num) [xr r.num]
  | .palignr d r n => revImm "PALIGNR" n.toNat (xr d.num) [xr r.num]
  | .pblendw d r n => revImm "PBLENDW" n.toNat (xr d.num) [xr r.num]
  -- Its third operand, `xmm0`, implicit in its encoding, which Go writes.
  | .sha256rnds2 d r => rev "SHA256RNDS2" (xr d.num) [xr r.num, "X0"]
  | .sha1rnds4 d r n => revImm "SHA1RNDS4" n.toNat (xr d.num) [xr r.num]
  | .movq d r => rev "MOVQ" (xr d.num) [r.go]
  | .aeskeygenassist d r n => revImm "AESKEYGENASSIST" n.toNat (xr d.num) [xr r.num]
  | .pclmulqdq d r n => revImm "PCLMULQDQ" n.toNat (xr d.num) [xr r.num]

def VOp.goAsm : VOp → Option String
  | .vbin op l d a b => rev (vname op.name) (vr d l) [vr a l, vr b l]
  | .vpclmulqdq l d a b n => revImm "VPCLMULQDQ" n.toNat (vr d l) [vr a l, vr b l]
  | .vmovdqa l d r => rev "VMOVDQA" (vr d l) [vr r l]
  | .vshift op l d r n => revImm (vname ("v" ++ op.name)) n.toNat (vr d l) [vr r l]
  | .vpshufd l d r o => revImm "VPSHUFD" o.toNat (vr d l) [vr r l]
  | .vpalignr l d a b n => revImm "VPALIGNR" n.toNat (vr d l) [vr a l, vr b l]
  | .vpblendd l d a b n => revImm "VPBLENDD" n.toNat (vr d l) [vr a l, vr b l]
  | .vpblendw l d a b n => revImm "VPBLENDW" n.toNat (vr d l) [vr a l, vr b l]
  | .vvar op l d a b => rev (vname op.name) (vr d l) [vr a l, vr b l]
  | .vpbroadcastd l d r => rev "VPBROADCASTD" (vr d l) [xr r.num]
  | .vpbroadcastq l d r => rev "VPBROADCASTQ" (vr d l) [xr r.num]
  | .vpermq d r o => revImm "VPERMQ" o.toNat (yr d.num) [yr r.num]
  | .vpermd d i r => rev "VPERMD" (yr d.num) [yr i.num, yr r.num]
  | .vperm2i128 d a b n => revImm "VPERM2I128" n.toNat (yr d.num) [yr a.num, yr b.num]
  | .vinserti128 d a b n => revImm "VINSERTI128" n.toNat (yr d.num) [yr a.num, xr b.num]
  | .vextracti128 d r n => revImm "VEXTRACTI128" n.toNat (xr d.num) [yr r.num]
  | .vmovq d r => rev "VMOVQ" (xr d.num) [r.go]
  | .vzeroupper => "VZEROUPPER"
  -- Go's assembler has no SHA-512 instructions.
  | .vsha512rnds2 .. | .vsha512msg1 .. | .vsha512msg2 .. => none
  | .vpmadd52luq l d a b => rev "VPMADD52LUQ" (vr d l) [vr a l, vr b l]
  | .vpmadd52huq l d a b => rev "VPMADD52HUQ" (vr d l) [vr a l, vr b l]
  | .vprold l d r n => revImm "VPROLD" n.toNat (vr d l) [vr r l]
  | .vpternlogd l d a b n => revImm "VPTERNLOGD" n.toNat (vr d l) [vr a l, vr b l]
  | .vprorq l d r n => revImm "VPRORQ" n.toNat (vr d l) [vr r l]

def ZOp.goAsm : ZOp → String
  | .zbinH op d a b => rev (vname op.name) (zr d.num) [zr a.num, zr b.num]
  | .zbin op d a b => rev (vname op.name) (zr d.num) [zr a.num, zr b.num]
  | .vpclmulqdq d a b n => revImm "VPCLMULQDQ" n.toNat (zr d.num) [zr a.num, zr b.num]
  | .vprold d r n => revImm "VPROLD" n.toNat (zr d.num) [zr r.num]
  | .vpshufd d r o => revImm "VPSHUFD" o.toNat (zr d.num) [zr r.num]
  | .vshufi32x4 d a b n => revImm "VSHUFI32X4" n.toNat (zr d.num) [zr a.num, zr b.num]
  | .vshift op d r n => revImm (vname op.name) n.toNat (zr d.num) [zr r.num]
  | .vpslldq d r n => revImm "VPSLLDQ" n.toNat (zr d.num) [zr r.num]
  | .vpsrldq d r n => revImm "VPSRLDQ" n.toNat (zr d.num) [zr r.num]
  | .vpbroadcastq d r => rev "VPBROADCASTQ" (zr d.num) [xr r.num]
  | .vmovdqa64 d r => rev "VMOVDQA64" (zr d.num) [zr r.num]
  | .vpternlogd d a b n => revImm "VPTERNLOGD" n.toNat (zr d.num) [zr a.num, zr b.num]
  | .vprorq d r n => revImm "VPRORQ" n.toNat (zr d.num) [zr r.num]
  | .vpermq d r o => revImm "VPERMQ" o.toNat (zr d.num) [zr r.num]
  | .vpmadd52 hi d a b => rev (goMadd52 hi) (zr d.num) [zr a.num, zr b.num]
  | .vpermw d a b => rev "VPERMW" (zr d.num) [zr a.num, zr b.num]
  | .vpermt2d d a b => rev "VPERMT2D" (zr d.num) [zr a.num, zr b.num]
  | .vpsrlvw d a b => rev "VPSRLVW" (zr d.num) [zr a.num, zr b.num]
  | .vpermqv d a b => rev "VPERMQ" (zr d.num) [zr a.num, zr b.num]
  | .vprolvq d a b => rev "VPROLVQ" (zr d.num) [zr a.num, zr b.num]
  | .vextracti32x4 d r n => revImm "VEXTRACTI32X4" n.toNat (xr d.num) [zr r.num]

def EOp.goAsm : EOp → String
  | .bin op d a b => rev (vname op.name) (yr d.num) [yr a.num, yr b.num]
  | .shift op d r n => revImm (vname op.name) n.toNat (yr d.num) [yr r.num]
  | .vpermq d r o => revImm "VPERMQ" o.toNat (yr d.num) [yr r.num]
  | .valignq d a b n => revImm "VALIGNQ" n.toNat (yr d.num) [yr a.num, yr b.num]
  | .vpbroadcastq d r => rev "VPBROADCASTQ" (yr d.num) [xr r.num]
  | .vmovq d r => rev "VMOVQ" (xr d.num) [r.go]
  | .vmovqx d r => rev "VMOVQ" (xr d.num) [xr r.num]
  | .vpmadd52 hi d a b => rev (goMadd52 hi) (yr d.num) [yr a.num, yr b.num]
  | .vpternlogq d a b n => revImm "VPTERNLOGQ" n.toNat (yr d.num) [yr a.num, yr b.num]
  | .vprorq d r n => revImm "VPRORQ" n.toNat (yr d.num) [yr r.num]
  | .vpsraq d r n => revImm "VPSRAQ" n.toNat (yr d.num) [yr r.num]
  | .vmovdqa64 d r => rev "VMOVDQA64" (yr d.num) [yr r.num]

def E5Op.goAsm : E5Op → String
  | .bin op d a b => rev (vname op.name) (zr d.num) [zr a.num, zr b.num]
  | .shift op d r n => revImm (vname op.name) n.toNat (zr d.num) [zr r.num]
  | .vpermq d r o => revImm "VPERMQ" o.toNat (zr d.num) [zr r.num]
  | .vpmadd52 hi d a b => rev (goMadd52 hi) (zr d.num) [zr a.num, zr b.num]
  | .vinserti64x4 d a b n => revImm "VINSERTI64X4" n.toNat (zr d.num) [zr a.num, yr b.num]
  | .vpternlogq d a b n => revImm "VPTERNLOGQ" n.toNat (zr d.num) [zr a.num, zr b.num]
  | .vprorq d r n => revImm "VPRORQ" n.toNat (zr d.num) [zr r.num]
  | .vpsraq d r n => revImm "VPSRAQ" n.toNat (zr d.num) [zr r.num]
  | .vmovdqa64 d r => rev "VMOVDQA64" (zr d.num) [zr r.num]

/-- Each instruction of the text of `i` (`Instr.asm`) as Go's instruction,
in order (see the module docs); `none` for an instruction Go's assembler
does not have, and for a frame's and a call's, which `frameGo` and `callGo`
print. -/
def Instr.goAsm : Instr → Option (List String)
  | .mov d s => some [s!"MOVQ {s.go}, {d.go}"]
  | .store m r => some [s!"MOVQ {r.go}, {m.go}"]
  | .alu op d s => some [goAlu op "Q" d.go s.go]
  | .aluTbl op d m .. => some [goAlu op "Q" d.go m.go]
  | .mov32 d s => some [s!"MOVL {s.go}, {d.go}"]
  | .store32 m r => some [s!"MOVL {r.go}, {m.go}"]
  | .alu32 op d s => some [goAlu op "L" d.go s.go]
  | .shift32 op d n => some [s!"{op.go}L {imm n}, {d.go}"]
  | .bswap32 d => some [s!"BSWAPL {d.go}"]
  | .rorx32 d r n => some [s!"RORXL {imm n}, {r.go}, {d.go}"]
  | .andn32 d a b => some [rev "ANDNL" d.go [a.go, b.go]]
  | .rorx d r n => some [s!"RORXQ {imm n}, {r.go}, {d.go}"]
  | .andn d a b => some [rev "ANDNQ" d.go [a.go, b.go]]
  | .movzx8 d m => some [s!"MOVBLZX {m.go}, {d.go}"]
  | .movzx16 d m => some [s!"MOVWLZX {m.go}, {d.go}"]
  -- Go's assembler does not take `SPB` as `MOVB`'s source.
  | .store8 _ .rsp => none
  | .store8 m r => some [s!"MOVB {Reg.go8 r}, {m.go}"]
  | .store16 m r => some [s!"MOVW {r.go}, {m.go}"]
  | .bswap d => some [s!"BSWAPQ {d.go}"]
  | .shift op d n => some [s!"{op.go}Q {imm n}, {d.go}"]
  | .shiftCl op d => some [s!"{op.go}Q CX, {d.go}"]
  | .shiftx op d r c => some [rev (op.go ++ "Q") d.go [r.go, c.go]]
  | .movImm64 d v => some [s!"MOVQ {imm v.toInt}, {d.go}"]
  | .leaSym .. => none
  | .movdquLoad d m | .movdquTbl d m .. => some [s!"MOVOU {m.go}, {xr d.num}"]
  | .movdquStore m r => some [s!"MOVOU {xr r.num}, {m.go}"]
  | .movqR d r => some [s!"MOVQ {xr r.num}, {d.go}"]
  | .xop op => op.goAsm.map ([·])
  | .vop op => op.goAsm.map ([·])
  | .vmovdquLoad l d m => some [s!"VMOVDQU {m.go}, {vr d l}"]
  | .vmovdquTbl d m .. => some [s!"VMOVDQU {m.go}, {yr d.num}"]
  | .vmovdquStore l m r => some [s!"VMOVDQU {vr r l}, {m.go}"]
  | .vbroadcasti128 d m => some [s!"VBROADCASTI128 {m.go}, {yr d.num}"]
  | .vmovqLoad d m => some [s!"VMOVQ {m.go}, {xr d.num}"]
  | .vpbroadcastqLoad d m => some [s!"VPBROADCASTQ {m.go}, {yr d.num}"]
  | .vbinLoad op l d a m => some [rev (vname op.name) (vr d l) [vr a l, m.go]]
  | .vpmovmskb l d r => some [s!"VPMOVMSKB {vr r l}, {d.go}"]
  | .zop op => some [op.goAsm]
  | .vmovdqu32Load d m | .vmovdqu32Tbl d m .. => some [s!"VMOVDQU32 {m.go}, {zr d.num}"]
  | .vmovdqu32Store m r => some [s!"VMOVDQU32 {zr r.num}, {m.go}"]
  | .vbroadcasti32x4H d m => some [s!"VBROADCASTI32X4 {m.go}, {zr d.num}"]
  | .vbroadcasti32x4 d m => some [s!"VBROADCASTI32X4 {m.go}, {zr d.num}"]
  | .zbcst op d a m => some [rev (vname op.name ++ ".BCST") (zr d.num) [zr a.num, m.go]]
  | .vmovshdupLoad d m => some [s!"VMOVSHDUP {m.go}, {zr d.num}"]
  | .vpbroadcastdZ d m => some [s!"VPBROADCASTD {m.go}, {zr d.num}"]
  | .zbcstd op d a m => some [rev (vname op.name ++ ".BCST") (zr d.num) [zr a.num, m.go]]
  | .vpmadd52Load hi d a m => some [rev (goMadd52 hi) (yr d.num) [yr a.num, m.go]]
  | .eop op => some [op.goAsm]
  | .evLoad d m => some [s!"VMOVDQU64 {m.go}, {yr d.num}"]
  | .evStore m r => some [s!"VMOVDQU64 {yr r.num}, {m.go}"]
  | .evMadd52Load hi d a m => some [rev (goMadd52 hi) (yr d.num) [yr a.num, m.go]]
  | .e5op op => some [op.goAsm]
  | .evBroadcastLoad d m => some [s!"VPBROADCASTQ {m.go}, {yr d.num}"]
  | .e5InsertLoad d a m n => some [revImm "VINSERTI64X4" n.toNat (zr d.num) [zr a.num, m.go]]
  | .e5ExtractStore m r n => some [revImm "VEXTRACTI64X4" n.toNat m.go [zr r.num]]
  | .e5Load d m => some [s!"VMOVDQU64 {m.go}, {zr d.num}"]
  | .e5Store m r => some [s!"VMOVDQU64 {zr r.num}, {m.go}"]
  | .e5Broadcast d m => some [s!"VBROADCASTI64X4 {m.go}, {zr d.num}"]
  | .kLoad k d m => some [s!"KMOVW {k.go}, K1", masked "VMOVDQU64" true "K1" (zr d.num) [m.go]]
  | .kStore m k r => some [s!"KMOVW {k.go}, K1", masked "VMOVDQU64" false "K1" m.go [zr r.num]]
  | .kLoad8 k d m => some [s!"KMOVQ {k.go}, K1", masked "VMOVDQU8" true "K1" (zr d.num) [m.go]]
  | .kStore8 m k r => some [s!"KMOVQ {k.go}, K1", masked "VMOVDQU8" false "K1" m.go [zr r.num]]
  | .evMaskAddQ k d a b => some [s!"KMOVW {k.go}, K1",
      masked "VPADDQ" false "K1" (yr d.num) [yr a.num, yr b.num], "KXORW K1, K1, K1"]
  | .evCmpUq gt d a b => some [revImm "VPCMPUQ" (if gt then 6 else 0) "K1" [yr a.num, yr b.num],
      s!"KMOVW K1, {d.go}", "KXORW K1, K1, K1"]
  | .vpcompressw d k r => some [s!"KMOVD {k.go}, K1", masked "VPCOMPRESSW" true "K1" (zr d.num) [zr r.num]]
  | .vpcmpltuw d a b => some [revImm "VPCMPUW" 1 "K1" [zr a.num, zr b.num], s!"KMOVD K1, {d.go}"]
  | .kmovwK d r => some [s!"KMOVW {r.go}, {d.go}"]
  | .kmovwR d k => some [s!"KMOVW {k.go}, {d.go}"]
  | .kxorw d a b => some [rev "KXORW" d.go [a.go, b.go]]
  -- Go's assembler does not take `K0` as an opmask.
  | .vpblendmq _ .k0 .. | .kBroadcastLoad _ .k0 _ => none
  | .vpblendmq d k a b => some [masked "VPBLENDMQ" false k.go (zr d.num) [zr a.num, zr b.num]]
  | .kBroadcastLoad d k m => some [masked "VPBROADCASTQ" false k.go (zr d.num) [m.go]]
  | .stmxcsr m => some [s!"STMXCSR {m.go}"]
  | .ldmxcsr m => some [s!"LDMXCSR {m.go}"]
  | .lfence => some ["LFENCE"]
  | .mul r => some [s!"MULQ {r.go}"]
  | .imul d r => some [s!"IMULQ {r.go}, {d.go}"]
  | .imul3 d r v => some [s!"IMUL3Q {imm v.toInt}, {r.go}, {d.go}"]
  -- `shld dst, src, n`, which Go writes as a `SHLQ` of three operands.
  | .shld d r n => some [s!"SHLQ {imm n}, {r.go}, {d.go}"]
  | .btr d n => some [s!"BTRQ {imm n}, {d.go}"]
  | .popcnt d r => some [s!"POPCNTQ {r.go}, {d.go}"]
  | .mulx hi lo s => some [rev "MULXQ" hi.go [lo.go, s.go]]
  | .adcx d s => some [s!"ADCXQ {s.go}, {d.go}"]
  | .adox d s => some [s!"ADOXQ {s.go}, {d.go}"]
  | .cmov c d s => some [s!"CMOVQ{c.goSuffix} {s.go}, {d.go}"]
  | .push .. | .pop .. | .subRsp _ | .addRsp _ | .allocDyn .. | .freeDyn
  | .callr _ | .callm _ => none

end VG.X86_64

namespace VG.X86_64Go

open VG.X86_64


/-- The probe after `ADJSP` (`probeAsm`, "Probes" in `TCB/X86_64/Print.lean`). -/
def probeGo : String := "TESTB $0, (SP)"

/-- The Go instructions of a frame's push or pop, which the assembler must
see (see the module docs), one for each instruction of its text
(`Instr.asm`); `none` for every other instruction. -/
def frameGo : Instr → Option (List String)
  | .push rs => some (rs.map fun r => s!"PUSHQ {r.go}")
  | .pop r k => some (List.replicate k s!"POPQ {r.go}")
  | .subRsp bytes => some <| (frameSteps probeStep bytes).flatMap fun b =>
    [s!"ADJSP ${b}", probeGo]
  | .addRsp bytes => some [s!"ADJSP $-{bytes}"]
  | _ => none

/-- `CALL reg` for a call through a register (see the module docs), else `none`. -/
def callGo : Instr → Option (List String)
  | .callr r => some [s!"CALL {r.go}"]
  | _ => none

/-- The lines of an instruction: each instruction of its text as Go's
(`frameGo`, `callGo`, `Instr.goAsm`), a `Line.code` with the bytes of the
model's encoding (`Instr.encode`), which the emitter does not write. An
instruction with no encoding, or that Go's assembler does not have, is its
text, which the emitter refuses (`unencodable`), but `leaSym`, which
`symLines` prints. -/
def Instr.goCode (i : Instr) : List Line :=
  match i.encode, frameGo i <|> callGo i <|> i.goAsm with
  | some bs, some gs =>
    if gs.length == bs.length then (gs.zip bs).map fun (g, b) => .code g b else i.asm.map .text
  | _, _ => i.asm.map .text

/-- The Go label of the structured code's label `n` (`labelNum`), and of
references to it (`nf`, `nb`): `Ln`. -/
def goLabel (ref : String) : String :=
  "L" ++ ((ref.dropEndWhile fun c => c == 'f' || c == 'b' || c == ':').toString)

/-- Go's name of a conditional branch. -/
def Cond.go : Cond → String
  | .e => "JEQ" | .ne => "JNE" | .b => "JCS" | .ae => "JCC"

def printer : Printer isa where
  instr := Instr.goCode
  branch c l := [.text s!"{Cond.go c} {goLabel l}"]
  jump l := s!"JMP {goLabel l}"
  ret := [.code "RET" retBytes]
  call := "CALL"
  -- The address of a file-local symbol: `LEAQ <name><>(SB), <reg>`, which the
  -- emitter writes from the register's name and the symbol.
  symLines
    | .leaSym d name => some [.sym d.go .bare name]
    | _ => none
  tables := X86_64.printer.tables
  -- Go aligns the function with `PCALIGN` at its start, which the emitter writes.
  funcAlign := []
  mcdt := Instr.mcdt
  mcdtGuard := Instr.mcdtGuard
  unencodable i := X86_64.printer.unencodable i <|>
    match i with
    | .leaSym .. => none
    | .allocDyn .. | .freeDyn => some "its frame's size is in a register, which Go's assembler \
        cannot record in the function's stack-pointer table (pcsp), nor its linker add up in \
        the NOSPLIT check; take a frame of a fixed size"
    | .callm _ => some "it calls through memory, which Go's -spectre=ret cannot make a retpoline \
        (cmd/internal/obj/x86/asm6.go: non-retpoline-compatible); load the address into a \
        register and call that"
    | _ => (Instr.goCode i).findSome? fun
      | .text t => some s!"the Go printer cannot write `{t}`"
      | _ => none

/-- What the emitter needs of the target (`Emitter`): the System V one's, but
its printer. The Rust `cfg` and ABI string are not used: the Go emitter
(`TCB/Go.lean`) writes Go. -/
def emitter : Emitter isa := { X86_64.emitter with printer := printer }

end VG.X86_64Go
