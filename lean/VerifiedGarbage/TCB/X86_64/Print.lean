module

public import VerifiedGarbage.TCB.X86_64.Encode
public import VerifiedGarbage.TCB.Print
public import VerifiedGarbage.TCB.X86_64.Target

/-!
# Intel-syntax printer for the x86-64 model

**Trusted.** Emits Intel syntax without register prefixes, which is the
default dialect of Rust's `asm!`/`naked_asm!` on x86-64.

Each straight-line instruction and the return are printed as their machine
code (`Encode.lean`), a line of its bytes with the instruction's text
(`Line.code`): the emitter writes the bytes in the module's code and the
text in its assembly file (`Rust.template`, `Rust.assembly`), so the
assembler only copies the bytes. The branches
(`jcc`, `jmp`), the call and the address of a static (`symLines`) are
printed as text, for the assembler and linker to lay out.

## Probes

After it moves the stack pointer, `subRsp` probes the stack it takes, `test
byte ptr [rsp], 0` (`probeAsm`, `probeBytes`); a frame of more than a page is
a `sub` and a probe for each of its steps (`frameSteps probeStep`), so that the
stack is accessed as it is taken, a page at most below what was before, and frames that nest, in one function or across calls, never reach
past the guard page below the stack before an access faults in it
(`Rust.checkProbes`). The model has no such instruction, which it would not see
(SDM Vol. 2, "TEST—Logical Compare"): `TEMP := SRC1 AND SRC2` only sets the
flags, "The OF and CF flags are set to 0. The SF, ZF, and PF flags are set
according to the result", and writes no register and no memory; the model, as
after `sub rsp` (`push`), leaves the flags undefined. Its address is `rsp`'s,
which is public, and in the frame. It is a load of one byte, not a
read-modify-write: nothing waits for it, and any one store before it that
wrote the byte forwards it.

`allocDyn r tmp max`, whose frame's size is in `r`, is a loop: it moves
`rsp` down a page and probes there while it is more than a page above the
frame's bottom (`loopSteps`), then moves it to the bottom and stores the back
chain there, which accesses the stack at the stack pointer it leaves. Its
branches are text, with labels of their own (`4` and `5`, which
`Printer.lower`'s never are), as the structured code's are.
-/

@[expose] public section

namespace VG.X86_64

def Reg.name : Reg → String
  | .rax => "rax" | .rcx => "rcx" | .rdx => "rdx" | .rbx => "rbx"
  | .rsp => "rsp" | .rbp => "rbp" | .rsi => "rsi" | .rdi => "rdi"
  | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

/-- The 32-bit name of a register (its low 32 bits). -/
def Reg.name32 : Reg → String
  | .rax => "eax" | .rcx => "ecx" | .rdx => "edx" | .rbx => "ebx"
  | .rsp => "esp" | .rbp => "ebp" | .rsi => "esi" | .rdi => "edi"
  | .r8 => "r8d" | .r9 => "r9d" | .r10 => "r10d" | .r11 => "r11d"
  | .r12 => "r12d" | .r13 => "r13d" | .r14 => "r14d" | .r15 => "r15d"

/-- The 16-bit name of a register (its low 16 bits). -/
def Reg.name16 : Reg → String
  | .rax => "ax" | .rcx => "cx" | .rdx => "dx" | .rbx => "bx"
  | .rsp => "sp" | .rbp => "bp" | .rsi => "si" | .rdi => "di"
  | .r8 => "r8w" | .r9 => "r9w" | .r10 => "r10w" | .r11 => "r11w"
  | .r12 => "r12w" | .r13 => "r13w" | .r14 => "r14w" | .r15 => "r15w"

/-- The 8-bit name of a register (its low byte). -/
def Reg.name8 : Reg → String
  | .rax => "al" | .rcx => "cl" | .rdx => "dl" | .rbx => "bl"
  | .rsp => "spl" | .rbp => "bpl" | .rsi => "sil" | .rdi => "dil"
  | .r8 => "r8b" | .r9 => "r9b" | .r10 => "r10b" | .r11 => "r11b"
  | .r12 => "r12b" | .r13 => "r13b" | .r14 => "r14b" | .r15 => "r15b"

/-- `[base+index*scale+disp]` -/
def MemOp.addr (m : MemOp) : String :=
  let idx := match m.index with
    | none => ""
    | some i => s!"+{i.name}*{m.scale}"
  let d := if m.disp = 0 then "" else if m.disp > 0 then s!"+{m.disp}" else s!"{m.disp}"
  s!"[{m.base.name}{idx}{d}]"

/-! ## Instructions

Each instruction's text is given once, by `Instr.ins`: its mnemonic and its
operands, in Intel's order (`Ins`). `Ins.intel` prints it in Intel's syntax,
the text of the module's assembly file (`Instr.asm`), and the Go printer
(`TCB/X86_64/Go/Print.lean`) in Go's, so that the two syntaxes name the same
operands of the same instruction. -/

/-- The name of a general-purpose register at a size of 8, 16, 32 or 64 bits. -/
def Reg.sized (r : Reg) : Nat → String
  | 8 => r.name8
  | 16 => r.name16
  | 32 => r.name32
  | _ => r.name

/-- `BYTE`, `WORD`, … `ZMMWORD`: the size of a memory operand of `bits`. -/
def ptrName : Nat → String
  | 8 => "BYTE" | 16 => "WORD" | 32 => "DWORD" | 64 => "QWORD" | 128 => "XMMWORD"
  | 256 => "YMMWORD" | _ => "ZMMWORD"

/-- `xmm`, `ymm` or `zmm`: a vector register of 128, 256 or 512 bits. -/
def vecPrefix : Nat → String
  | 128 => "xmm" | 256 => "ymm" | _ => "zmm"

/-- An operand of an instruction's text. -/
inductive Opnd where
  /-- A general-purpose register, at a size of 8, 16, 32 or 64 bits. -/
  | gpr (r : Reg) (bits : Nat)
  /-- `cl`, the count of a shift. -/
  | cl
  /-- `ah`, bits 15:8 of `rax`. -/
  | ah
  /-- `bh`, bits 15:8 of `rbx`. -/
  | bh
  /-- The vector register `n` at 128, 256 or 512 bits (`xmm<n>`, `ymm<n>`, `zmm<n>`). -/
  | vec (n bits : Nat)
  /-- The opmask register `k<n>`. -/
  | k (n : Nat)
  | imm (v : Int)
  /-- An immediate byte, which Intel's syntax writes unsigned. -/
  | imm8 (v : BitVec 8)
  /-- A memory operand of `bits`, broadcast to `n` elements if `bcst` is
  `some n` (`{1to<n>}`). -/
  | mem (m : MemOp) (bits : Nat) (bcst : Option Nat := none)
  /-- Text only Intel's syntax has (a label, a symbol's address). -/
  | raw (t : String)

def Opnd.intel : Opnd → String
  | .gpr r b => r.sized b
  | .cl => "cl"
  | .ah => "ah"
  | .bh => "bh"
  | .vec n b => s!"{vecPrefix b}{n}"
  | .k n => s!"k{n}"
  | .imm v => toString v
  | .imm8 v => toString v.toNat
  | .mem m b none => s!"{ptrName b} PTR {m.addr}"
  | .mem m b (some n) => s!"{ptrName b} PTR {m.addr}" ++ "{1to" ++ toString n ++ "}"
  | .raw t => t

/-- An instruction of the text: its mnemonic and its operands in Intel's
order, the destination first. -/
structure Ins where
  mnem : String
  ops : List Opnd := []
  /-- The size, in bits, of a general-purpose operation, which Go's mnemonic
  ends with (`MOVQ`) and Intel's syntax says by its operands. -/
  size : Option Nat := none
  /-- The opmask register that masks the destination, the first operand, and
  whether it zeroes what it masks (`{k1}{z}`). -/
  mask : Option (Nat × Bool) := none

/-- An instruction of `ops`. -/
def Ins.op (mnem : String) (ops : List Opnd) : Ins := { mnem, ops }

/-- A general-purpose instruction of `bits` on `ops`. -/
def Ins.gp (bits : Nat) (mnem : String) (ops : List Opnd) : Ins := { mnem, ops, size := some bits }

/-- A line of text that only Intel's syntax prints. -/
def Ins.text (t : String) : Ins := { mnem := "", ops := [.raw t] }

/-- The instruction in Intel's syntax: `mnem dst {k1}{z}, src, …`. -/
def Ins.intel (i : Ins) : String :=
  let ops := i.ops.map Opnd.intel
  let ops := match i.mask, ops with
    | some (k, z), d :: s => (d ++ " {k" ++ toString k ++ "}" ++ (if z then "{z}" else "")) :: s
    | _, ops => ops
  if ops.isEmpty then i.mnem
  else if i.mnem.isEmpty then ", ".intercalate ops
  else i.mnem ++ " " ++ ", ".intercalate ops

/-- The number of an `xmm` register (`xmm0` 0, …). -/
def XReg.num (r : XReg) : Nat := Enc.xreg r

/-- The number of an `xmm` register of `HReg` (16–31). -/
def HReg.num (r : HReg) : Nat := Enc.hreg r

/-- The number of an `xmm` register of `VReg` (0–31). -/
def VReg.num (r : VReg) : Nat := Enc.vreg r

/-- `xmm<n>`, `ymm<n>`, `zmm<n>`. -/
def xo (n : Nat) : Opnd := .vec n 128
def yo (n : Nat) : Opnd := .vec n 256
def zo (n : Nat) : Opnd := .vec n 512

/-- The bits of a VEX vector length. -/
def VLen.bits : VLen → Nat
  | .l128 => 128
  | .l256 => 256

/-- A vector register at a VEX vector length. -/
def vo (l : VLen) (n : Nat) : Opnd := .vec n l.bits

def r64 (r : Reg) : Opnd := .gpr r 64
def r32 (r : Reg) : Opnd := .gpr r 32

/-- The bits of an operand size. -/
def OpSize.bits : OpSize → Nat
  | .b => 8 | .w => 16 | .d => 32 | .q => 64

/-- A source operand of `bits`. -/
def Src.opnd (bits : Nat) : Src → Opnd
  | .reg r => .gpr r bits
  | .imm v => .imm v.toInt
  | .mem m => .mem m bits

def XBinOp.name : XBinOp → String
  | .movdqa => "movdqa" | .paddd => "paddd" | .pxor => "pxor" | .por => "por"
  | .punpckldq => "punpckldq" | .punpckhdq => "punpckhdq"
  | .punpcklqdq => "punpcklqdq" | .punpckhqdq => "punpckhqdq"
  | .pshufb => "pshufb" | .sha256msg1 => "sha256msg1" | .sha256msg2 => "sha256msg2"
  | .sha1msg1 => "sha1msg1" | .sha1msg2 => "sha1msg2" | .sha1nexte => "sha1nexte"
  | .pand => "pand" | .pandn => "pandn" | .paddq => "paddq" | .psubq => "psubq"
  | .pmuludq => "pmuludq"
  | .paddw => "paddw" | .psubw => "psubw" | .psubd => "psubd" | .pmullw => "pmullw"
  | .pmulhw => "pmulhw" | .packssdw => "packssdw" | .punpcklwd => "punpcklwd"
  | .punpckhwd => "punpckhwd"
  | .aesenc => "aesenc" | .aesenclast => "aesenclast" | .aesdec => "aesdec"
  | .aesdeclast => "aesdeclast" | .aesimc => "aesimc" | .pcmpeqd => "pcmpeqd"
  | .pmuldq => "pmuldq" | .pmulld => "pmulld" | .pminud => "pminud" | .paddb => "paddb"
  | .pminub => "pminub" | .pmaxub => "pmaxub" | .pcmpeqb => "pcmpeqb" | .psadbw => "psadbw"
  | .psubb => "psubb" | .pmaxud => "pmaxud"
  | .packuswb => "packuswb" | .psubusb => "psubusb" | .pmaddubsw => "pmaddubsw"
  | .pmaddwd => "pmaddwd" | .pmulhrsw => "pmulhrsw" | .pcmpgtw => "pcmpgtw"
  | .packsswb => "packsswb"

def XShiftOp.name : XShiftOp → String
  | .pslld => "pslld" | .psrld => "psrld" | .psllq => "psllq" | .psrlq => "psrlq"
  | .pslldq => "pslldq" | .psrldq => "psrldq" | .psllw => "psllw" | .psrlw => "psrlw"
  | .psraw => "psraw" | .psrad => "psrad"

def XOp.ins : XOp → Ins
  | .bin op d r => .op op.name [xo d.num, xo r.num]
  | .shift op d n => .op op.name [xo d.num, .imm8 n]
  | .pshufd d r o => .op "pshufd" [xo d.num, xo r.num, .imm o.toNat]
  | .palignr d r n => .op "palignr" [xo d.num, xo r.num, .imm n.toNat]
  | .pblendw d r n => .op "pblendw" [xo d.num, xo r.num, .imm n.toNat]
  | .sha256rnds2 d r => .op "sha256rnds2" [xo d.num, xo r.num, xo 0]
  | .sha1rnds4 d r n => .op "sha1rnds4" [xo d.num, xo r.num, .imm n.toNat]
  | .movq d r => .op "movq" [xo d.num, r64 r]
  | .aeskeygenassist d r n => .op "aeskeygenassist" [xo d.num, xo r.num, .imm n.toNat]
  | .pclmulqdq d r n => .op "pclmulqdq" [xo d.num, xo r.num, .imm n.toNat]

def VBinOp.name : VBinOp → String
  | .vpaddd => "vpaddd" | .vpaddq => "vpaddq" | .vpxor => "vpxor" | .vpor => "vpor"
  | .vpand => "vpand" | .vpandn => "vpandn" | .vpshufb => "vpshufb" | .vpmuludq => "vpmuludq"
  | .vpunpckldq => "vpunpckldq" | .vpunpckhdq => "vpunpckhdq"
  | .vpunpcklqdq => "vpunpcklqdq" | .vpunpckhqdq => "vpunpckhqdq"
  | .vpaddw => "vpaddw" | .vpsubw => "vpsubw" | .vpsubd => "vpsubd" | .vpmullw => "vpmullw"
  | .vpmulhw => "vpmulhw" | .vpackssdw => "vpackssdw" | .vpunpcklwd => "vpunpcklwd"
  | .vpunpckhwd => "vpunpckhwd" | .vpsubq => "vpsubq"
  | .vaesenc => "vaesenc" | .vaesenclast => "vaesenclast" | .vaesdec => "vaesdec"
  | .vaesdeclast => "vaesdeclast" | .vpcmpeqd => "vpcmpeqd" | .vpmaddwd => "vpmaddwd"
  | .vpmulhrsw => "vpmulhrsw" | .vpcmpgtw => "vpcmpgtw" | .vpacksswb => "vpacksswb"
  | .vpmuldq => "vpmuldq" | .vpmulld => "vpmulld" | .vpminud => "vpminud" | .vpaddb => "vpaddb"
  | .vpminub => "vpminub" | .vpmaxub => "vpmaxub" | .vpcmpeqb => "vpcmpeqb" | .vpsadbw => "vpsadbw"
  | .vpackuswb => "vpackuswb" | .vpsubusb => "vpsubusb" | .vpmaddubsw => "vpmaddubsw"

def VVarOp.name : VVarOp → String
  | .vpsllvd => "vpsllvd" | .vpsrlvd => "vpsrlvd" | .vpsllvq => "vpsllvq" | .vpsrlvq => "vpsrlvq"

/-- `vpmadd52huq` or `vpmadd52luq`. -/
def madd52Name (hi : Bool) : String := if hi then "vpmadd52huq" else "vpmadd52luq"

def VOp.ins : VOp → Ins
  | .vbin op l d a b => .op op.name [vo l d.num, vo l a.num, vo l b.num]
  | .vpclmulqdq l d a b n => .op "vpclmulqdq" [vo l d.num, vo l a.num, vo l b.num, .imm n.toNat]
  | .vmovdqa l d r => .op "vmovdqa" [vo l d.num, vo l r.num]
  | .vshift op l d r n => .op ("v" ++ op.name) [vo l d.num, vo l r.num, .imm n.toNat]
  | .vpshufd l d r o => .op "vpshufd" [vo l d.num, vo l r.num, .imm o.toNat]
  | .vpalignr l d a b n => .op "vpalignr" [vo l d.num, vo l a.num, vo l b.num, .imm n.toNat]
  | .vpblendd l d a b n => .op "vpblendd" [vo l d.num, vo l a.num, vo l b.num, .imm n.toNat]
  | .vpblendw l d a b n => .op "vpblendw" [vo l d.num, vo l a.num, vo l b.num, .imm n.toNat]
  | .vpblendvb l d a b m => .op "vpblendvb" [vo l d.num, vo l a.num, vo l b.num, vo l m.num]
  | .vvar op l d a b => .op op.name [vo l d.num, vo l a.num, vo l b.num]
  | .vpbroadcastb l d r => .op "vpbroadcastb" [vo l d.num, xo r.num]
  | .vpbroadcastd l d r => .op "vpbroadcastd" [vo l d.num, xo r.num]
  | .vpbroadcastq l d r => .op "vpbroadcastq" [vo l d.num, xo r.num]
  | .vpermq d r o => .op "vpermq" [yo d.num, yo r.num, .imm o.toNat]
  | .vpermd d i r => .op "vpermd" [yo d.num, yo i.num, yo r.num]
  | .vperm2i128 d a b n => .op "vperm2i128" [yo d.num, yo a.num, yo b.num, .imm n.toNat]
  | .vinserti128 d a b n => .op "vinserti128" [yo d.num, yo a.num, xo b.num, .imm n.toNat]
  | .vextracti128 d r n => .op "vextracti128" [xo d.num, yo r.num, .imm n.toNat]
  | .vmovd d r => .op "vmovd" [xo d.num, r32 r]
  | .vmovq d r => .op "vmovq" [xo d.num, r64 r]
  | .vzeroupper => .op "vzeroupper" []
  | .vsha512rnds2 d a b => .op "vsha512rnds2" [yo d.num, yo a.num, xo b.num]
  | .vsha512msg1 d r => .op "vsha512msg1" [yo d.num, xo r.num]
  | .vsha512msg2 d r => .op "vsha512msg2" [yo d.num, yo r.num]
  | .vpmadd52luq l d a b => .op "vpmadd52luq" [vo l d.num, vo l a.num, vo l b.num]
  | .vpmadd52huq l d a b => .op "vpmadd52huq" [vo l d.num, vo l a.num, vo l b.num]
  | .vprold l d r n => .op "vprold" [vo l d.num, vo l r.num, .imm n.toNat]
  | .vpternlogd l d a b n => .op "vpternlogd" [vo l d.num, vo l a.num, vo l b.num, .imm n.toNat]
  | .vprorq l d r n => .op "vprorq" [vo l d.num, vo l r.num, .imm n.toNat]

def ZBinOp.name : ZBinOp → String
  | .vpaddd => "vpaddd" | .vpxord => "vpxord"
  | .vpunpckldq => "vpunpckldq" | .vpunpckhdq => "vpunpckhdq"
  | .vpunpcklqdq => "vpunpcklqdq" | .vpunpckhqdq => "vpunpckhqdq"
  | .vpaddq => "vpaddq" | .vpmuludq => "vpmuludq" | .vpandq => "vpandq" | .vporq => "vporq"
  | .vpandnq => "vpandnq"
  | .vaesenc => "vaesenc" | .vaesenclast => "vaesenclast" | .vaesdec => "vaesdec"
  | .vaesdeclast => "vaesdeclast" | .vpshufb => "vpshufb"
  | .vpsubq => "vpsubq" | .vpmuldq => "vpmuldq" | .vpmulld => "vpmulld" | .vpsubd => "vpsubd"
  | .vpminud => "vpminud"
  | .vpaddw => "vpaddw" | .vpsubw => "vpsubw" | .vpmullw => "vpmullw" | .vpmulhw => "vpmulhw"
  | .vpmaddwd => "vpmaddwd" | .vpaddb => "vpaddb" | .vpackssdw => "vpackssdw"

def ZShiftOp.name : ZShiftOp → String
  | .vpsllq => "vpsllq" | .vpsrlq => "vpsrlq" | .vpslld => "vpslld" | .vpsrld => "vpsrld" | .vpsrad => "vpsrad"
  | .vpsllw => "vpsllw" | .vpsrlw => "vpsrlw"

def ZBcstOp.name : ZBcstOp → String
  | .vpmuludq => "vpmuludq" | .vpandq => "vpandq" | .vporq => "vporq"

def ZBcstDOp.name : ZBcstDOp → String
  | .vpaddd => "vpaddd"

def ZKeyOp.name : ZKeyOp → String
  | .vpxord => "vpxord" | .vaesenc => "vaesenc" | .vaesenclast => "vaesenclast"
  | .vpaddd => "vpaddd"

def ZOp.ins : ZOp → Ins
  | .zbinH op d a b => .op op.name [zo d.num, zo a.num, zo b.num]
  | .zbin op d a b => .op op.name [zo d.num, zo a.num, zo b.num]
  | .vpclmulqdq d a b n => .op "vpclmulqdq" [zo d.num, zo a.num, zo b.num, .imm n.toNat]
  | .vprold d r n => .op "vprold" [zo d.num, zo r.num, .imm n.toNat]
  | .vpshufd d r o => .op "vpshufd" [zo d.num, zo r.num, .imm o.toNat]
  | .vshufi32x4 d a b n => .op "vshufi32x4" [zo d.num, zo a.num, zo b.num, .imm n.toNat]
  | .vshift op d r n => .op op.name [zo d.num, zo r.num, .imm n.toNat]
  | .vpslldq d r n => .op "vpslldq" [zo d.num, zo r.num, .imm n.toNat]
  | .vpsrldq d r n => .op "vpsrldq" [zo d.num, zo r.num, .imm n.toNat]
  | .vpbroadcastq d r => .op "vpbroadcastq" [zo d.num, xo r.num]
  | .vmovdqa64 d r => .op "vmovdqa64" [zo d.num, zo r.num]
  | .vpternlogd d a b n => .op "vpternlogd" [zo d.num, zo a.num, zo b.num, .imm n.toNat]
  | .vprorq d r n => .op "vprorq" [zo d.num, zo r.num, .imm n.toNat]
  | .vpermq d r o => .op "vpermq" [zo d.num, zo r.num, .imm o.toNat]
  | .vpmadd52 hi d a b => .op (madd52Name hi) [zo d.num, zo a.num, zo b.num]
  | .vpermw d a b => .op "vpermw" [zo d.num, zo a.num, zo b.num]
  | .vpermt2d d a b => .op "vpermt2d" [zo d.num, zo a.num, zo b.num]
  | .vpsrlvw d a b => .op "vpsrlvw" [zo d.num, zo a.num, zo b.num]
  | .vpermqv d a b => .op "vpermq" [zo d.num, zo a.num, zo b.num]
  | .vprolvq d a b => .op "vprolvq" [zo d.num, zo a.num, zo b.num]
  | .vextracti32x4 d r n => .op "vextracti32x4" [xo d.num, zo r.num, .imm n.toNat]

def EBinOp.name : EBinOp → String
  | .vpaddq => "vpaddq" | .vpsubq => "vpsubq" | .vpxorq => "vpxorq" | .vpandq => "vpandq" | .vporq => "vporq"
  | .vpshufb => "vpshufb" | .vpaddb => "vpaddb" | .vpaddw => "vpaddw"
  | .vpsubb => "vpsubb" | .vpsubusb => "vpsubusb" | .vpandd => "vpandd"
  | .vpandnd => "vpandnd" | .vpxord => "vpxord" | .vpord => "vpord"
  | .vpmaxud => "vpmaxud" | .vpmaxub => "vpmaxub" | .vpsadbw => "vpsadbw"
  | .vpmaddubsw => "vpmaddubsw" | .vpmaddwd => "vpmaddwd"

/-- The mnemonics of `Evex.lean`, which the assembler encodes with EVEX for
`ymm16`–`ymm31` and may encode with VEX for the others where a VEX form with
the same operation exists (`vpermq`, `vpbroadcastq`, `vmovq`, the shifts by an
immediate but `vpsraq`, and those of `EBinOp.vex`, `Encode.lean`): the VEX forms
compute the same 256 (or 128) bits and zero the bits above them too (see `State.setV`). -/
def EOp.ins : EOp → Ins
  | .bin op d a b => .op op.name [yo d.num, yo a.num, yo b.num]
  | .shift op d r n => .op op.name [yo d.num, yo r.num, .imm n.toNat]
  | .vpermq d r o => .op "vpermq" [yo d.num, yo r.num, .imm o.toNat]
  | .valignq d a b n => .op "valignq" [yo d.num, yo a.num, yo b.num, .imm n.toNat]
  | .vpbroadcastq d r => .op "vpbroadcastq" [yo d.num, xo r.num]
  | .vmovq d r => .op "vmovq" [xo d.num, r64 r]
  | .vmovqx d r => .op "vmovq" [xo d.num, xo r.num]
  | .vpmadd52 hi d a b => .op (madd52Name hi) [yo d.num, yo a.num, yo b.num]
  | .vpternlogq d a b n => .op "vpternlogq" [yo d.num, yo a.num, yo b.num, .imm n.toNat]
  | .vprorq d r n => .op "vprorq" [yo d.num, yo r.num, .imm n.toNat]
  | .vpsraq d r n => .op "vpsraq" [yo d.num, yo r.num, .imm n.toNat]
  | .vmovdqa64 d r => .op "vmovdqa64" [yo d.num, yo r.num]
  | .xbin op d a b => .op op.name [xo d.num, xo a.num, xo b.num]
  | .xshift op d r n => .op op.name [xo d.num, xo r.num, .imm n.toNat]
  | .xternlogd d a b n => .op "vpternlogd" [xo d.num, xo a.num, xo b.num, .imm n.toNat]
  | .vextracti32x4 d r n => .op "vextracti32x4" [xo d.num, yo r.num, .imm n.toNat]

def E5Op.ins : E5Op → Ins
  | .bin op d a b => .op op.name [zo d.num, zo a.num, zo b.num]
  | .shift op d r n => .op op.name [zo d.num, zo r.num, .imm n.toNat]
  | .vpermq d r o => .op "vpermq" [zo d.num, zo r.num, .imm o.toNat]
  | .vpmadd52 hi d a b => .op (madd52Name hi) [zo d.num, zo a.num, zo b.num]
  | .vinserti64x4 d a b n => .op "vinserti64x4" [zo d.num, zo a.num, yo b.num, .imm n.toNat]
  | .vpternlogq d a b n => .op "vpternlogq" [zo d.num, zo a.num, zo b.num, .imm n.toNat]
  | .vprorq d r n => .op "vprorq" [zo d.num, zo r.num, .imm n.toNat]
  | .vpsraq d r n => .op "vpsraq" [zo d.num, zo r.num, .imm n.toNat]
  | .vmovdqa64 d r => .op "vmovdqa64" [zo d.num, zo r.num]
  | .dbin op d a b => .op op.zbin.name [zo d.num, zo a.num, zo b.num]
  | .vpermt2d d a b => .op "vpermt2d" [zo d.num, zo a.num, zo b.num]
  | .vvar op d a b => .op op.name [zo d.num, zo a.num, zo b.num]
  | .valignd d a b n => .op "valignd" [zo d.num, zo a.num, zo b.num, .imm n.toNat]
  | .valignq d a b n => .op "valignq" [zo d.num, zo a.num, zo b.num, .imm n.toNat]
  | .vpternlogd d a b n => .op "vpternlogd" [zo d.num, zo a.num, zo b.num, .imm n.toNat]
  | .vpermd d i r => .op "vpermd" [zo d.num, zo i.num, zo r.num]
  | .vpermi2d d a b => .op "vpermi2d" [zo d.num, zo a.num, zo b.num]
  | .vprolvq d a b => .op "vprolvq" [zo d.num, zo a.num, zo b.num]
  | .vpermqv d a b => .op "vpermq" [zo d.num, zo a.num, zo b.num]
  | .vpermi2q d a b => .op "vpermi2q" [zo d.num, zo a.num, zo b.num]
  | .vpmovzxbd d r => .op "vpmovzxbd" [zo d.num, xo r.num]
  | .vpmovzxbw d r => .op "vpmovzxbw" [zo d.num, yo r.num]
  | .vextracti32x4 d r n => .op "vextracti32x4" [xo d.num, zo r.num, .imm n.toNat]
  | .vextracti64x4 d r n => .op "vextracti64x4" [yo d.num, zo r.num, .imm n.toNat]
  | .vgf2p8affineqb d a b n => .op "vgf2p8affineqb" [zo d.num, zo a.num, zo b.num, .imm n.toNat]
  | .vpbroadcastr z d r => match z with
    | .b => .op "vpbroadcastb" [zo d.num, r32 r]
    | .w => .op "vpbroadcastw" [zo d.num, r32 r]
    | .d => .op "vpbroadcastd" [zo d.num, r32 r]
    | .q => .op "vpbroadcastq" [zo d.num, r64 r]

def AluOp.name : AluOp → String
  | .add => "add" | .adc => "adc" | .sub => "sub" | .sbb => "sbb" | .and => "and"
  | .or => "or" | .xor => "xor" | .cmp => "cmp" | .test => "test"

def ShiftOp.name : ShiftOp → String
  | .ror => "ror" | .shr => "shr" | .shl => "shl" | .rol => "rol" | .sar => "sar"

def VarShiftOp.name : VarShiftOp → String
  | .shl => "shl" | .shr => "shr" | .sar => "sar"

def ShiftxOp.name : ShiftxOp → String
  | .shlx => "shlx" | .shrx => "shrx"

def Cond.name : Cond → String
  | .e => "e" | .ne => "ne" | .b => "b" | .ae => "ae" | .a => "a" | .be => "be" | .s => "s" | .ns => "ns" | .l => "l"
  | .ge => "ge" | .le => "le" | .g => "g"

def StoreOp.name : StoreOp → String
  | .add => "add" | .sub => "sub" | .or => "or"

/-- The probe after `sub rsp, bytes` (see "Probes" in the module docs). -/
def probeAsm : String := "test byte ptr [rsp], 0"

/-- The `sub` of `rsp` by `bytes`; for 128 bytes, `add rsp, -128`, whose
immediate fits in a byte (see `Instr.subRsp`). -/
def subRspAsm (bytes : Nat) : String :=
  if bytes = 128 then "add rsp, -128" else s!"sub rsp, {bytes}"

/-- `kmovw k1, <r32>`, `kmovd k1, <r32>` or `kmovq k1, <r64>`: the mask of
an AVX-512 instruction into `k1`. -/
def kIn (mnem : String) (r : Opnd) : Ins := .op mnem [.k 1, r]

/-- `kxorw k1, k1, k1`: `k1` cleared after its use. -/
def kClear : Ins := .op "kxorw" [.k 1, .k 1, .k 1]

def EPubOp.ins (op : EPubOp) (d : VReg) : Ins :=
  match op with
  | .vpermb a b => .op "vpermb" [zo d.num, zo a.num, zo b.num]
  | .ypermb a b => .op "vpermb" [.vec d.num 256, .vec a.num 256, .vec b.num 256]
  | .xpermb a b => .op "vpermb" [xo d.num, xo a.num, xo b.num]
  | .vpermi2b a b => .op "vpermi2b" [zo d.num, zo a.num, zo b.num]
  | .vpmaxsd a b => .op "vpmaxsd" [zo d.num, zo a.num, zo b.num]
  | .vpmultishiftqb a b => .op "vpmultishiftqb" [zo d.num, zo a.num, zo b.num]
  | .vpopcntb a => .op "vpopcntb" [zo d.num, zo a.num]
  | .vpexpandb k a => { mnem := "vpexpandb", ops := [zo d.num, zo a.num], mask := (Enc.kNum k, false) }
  | .vpcompressb k a => { mnem := "vpcompressb", ops := [zo d.num, zo a.num], mask := (Enc.kNum k, false) }

def EPubLoadOp.ins (op : EPubLoadOp) (d : VReg) (m : MemOp) : Ins :=
  match op with
  | .ypermb a => .op "vpermb" [.vec d.num 256, .vec a.num 256, .mem m 256]
  | .vpexpandb k => { mnem := "vpexpandb", ops := [zo d.num, .mem m 512], mask := (Enc.kNum k, true) }

/-- `k<n>`. -/
def ko (k : KReg) : Opnd := .k (Enc.kNum k)

/-- A compare into `d` under `m`, printed only if it is not `k0`. -/
def KCmpOp.ins (op : KCmpOp) (d m : KReg) (a : VReg) (b : Opnd) : Ins :=
  let (mnem, imm) : String × List Opnd := match op with
    | .vptestmb => ("vptestmb", []) | .vptestnmb => ("vptestnmb", []) | .vpcmpeqb => ("vpcmpeqb", [])
    | .vpcmpubNlt => ("vpcmpub", [.imm 5]) | .vpcmpubNle => ("vpcmpub", [.imm 6])
  { mnem, ops := [ko d, zo a.num, b] ++ imm, mask := if m = KReg.k0 then none else some (Enc.kNum m, false) }

def KOp.ins : KOp → Ins
  | .kmovq d r => .op "kmovq" [ko d, r64 r]
  | .knotq d k => .op "knotq" [ko d, ko k]
  | .kbin .kandnq d a b => .op "kandnq" [ko d, ko a, ko b]
  | .kbin .korq d a b => .op "korq" [ko d, ko a, ko b]
  | .kbin .kxorq d a b => .op "kxorq" [ko d, ko a, ko b]
  | .kshiftrq d k n => .op "kshiftrq" [ko d, ko k, .imm n.toNat]
  | .vpmovb2m d r => .op "vpmovb2m" [ko d, zo r.num]
  | .cmp op d m a b => op.ins d m a (zo b.num)

/-- A masked instruction, its opmask `mask`. -/
def EKOp.ins (op : EKOp) (d : VReg) (mask : Nat × Bool) : Ins :=
  match op with
  | .vmovdqa32 r => { mnem := "vmovdqa32", ops := [zo d.num, zo r.num], mask }
  | .vmovdqu8 r => { mnem := "vmovdqu8", ops := [zo d.num, zo r.num], mask }
  | .bin op a b => { mnem := op.name, ops := [zo d.num, zo a.num, zo b.num], mask }
  | .vpblendmb a b => { mnem := "vpblendmb", ops := [zo d.num, zo a.num, zo b.num], mask }
  | .vpblendmq a b => { mnem := "vpblendmq", ops := [zo d.num, zo a.num, zo b.num], mask }

def EMemOp.ins (op : EMemOp) (d : VReg) (m : MemOp) : Ins :=
  let v : Opnd := .mem m (8 * op.bytes)
  match op with
  | .vmovdqu32 => .op "vmovdqu32" [zo d.num, v]
  | .vmovdqa64 => .op "vmovdqa64" [zo d.num, v]
  | .vbroadcasti32x4 => .op "vbroadcasti32x4" [zo d.num, v]
  | .vpbroadcastd => .op "vpbroadcastd" [zo d.num, v]
  | .vpbroadcastq => .op "vpbroadcastq" [zo d.num, v]
  | .vpmovzxbq => .op "vpmovzxbq" [zo d.num, v]
  | .bin op a => .op op.name [zo d.num, zo a.num, v]
  | .dbin op a => .op op.zbin.name [zo d.num, zo a.num, v]
  | .vpternlogd a n => .op "vpternlogd" [zo d.num, zo a.num, .mem m 32 (some 16), .imm n.toNat]
  | .vprolvq a => .op "vprolvq" [zo d.num, zo a.num, v]
  | .xmovdqu64 => .op "vmovdqu64" [xo d.num, v]
  | .xbin op a => .op op.name [xo d.num, xo a.num, v]
  | .xternlogd a n => .op "vpternlogd" [xo d.num, xo a.num, .mem m 32 (some 4), .imm n.toNat]

/-- Each instruction of the text of an instruction (see "Instructions"). -/
def Instr.ins : Instr → List Ins
  | .mov d s => [.gp 64 "mov" [r64 d, s.opnd 64]]
  | .store m r => [.gp 64 "mov" [.mem m 64, r64 r]]
  | .storeImm m v => [.gp 64 "mov" [.mem m 64, .imm v.toInt]]
  | .alu op d s => [.gp 64 op.name [r64 d, s.opnd 64]]
  | .aluTbl op d m .. => [.gp 64 op.name [r64 d, .mem m 64]]
  | .mov32 d s => [.gp 32 "mov" [r32 d, s.opnd 32]]
  | .store32 m r => [.gp 32 "mov" [.mem m 32, r32 r]]
  | .alu32 op d s => [.gp 32 op.name [r32 d, s.opnd 32]]
  | .shift32 op d n => [.gp 32 op.name [r32 d, .imm n]]
  | .bswap32 d => [.gp 32 "bswap" [r32 d]]
  | .rorx32 d r n => [.gp 32 "rorx" [r32 d, r32 r, .imm n]]
  | .andn32 d a b => [.gp 32 "andn" [r32 d, r32 a, r32 b]]
  | .rorx d r n => [.gp 64 "rorx" [r64 d, r64 r, .imm n]]
  | .andn d a b => [.gp 64 "andn" [r64 d, r64 a, r64 b]]
  | .movzx8 d m => [.gp 32 "movzx" [r32 d, .mem m 8]]
  | .movzx16 d m => [.gp 32 "movzx" [r32 d, .mem m 16]]
  | .store8 m r => [.gp 8 "mov" [.mem m 8, .gpr r 8]]
  | .store16 m r => [.gp 16 "mov" [.mem m 16, .gpr r 16]]
  | .storeImm8 m v => [.gp 8 "mov" [.mem m 8, .imm8 v]]
  | .movLow8 d m => [.gp 8 "mov" [.gpr d 8, .mem m 8]]
  | .movLow16 d m => [.gp 16 "mov" [.gpr d 16, .mem m 16]]
  | .movzx8r d r => [.gp 32 "movzx" [r32 d, .gpr r 8]]
  | .movzx16r d r => [.gp 32 "movzx" [r32 d, .gpr r 16]]
  | .movzx16rq d r => [.gp 64 "movzx" [r64 d, .gpr r 16]]
  | .cmp8 a b => [.gp 8 "cmp" [.gpr a 8, .gpr b 8]]
  | .cmpMem sz m r => [.gp sz.bits "cmp" [.mem m sz.bits, .gpr r sz.bits]]
  | .shl8 d n => [.gp 8 "shl" [.gpr d 8, .imm n]]
  | .bswap d => [.gp 64 "bswap" [r64 d]]
  | .shift op d n => [.gp 64 op.name [r64 d, .imm n]]
  | .shiftCl op d => [.gp 64 op.name [r64 d, .cl]]
  | .shiftx op d r c => [.gp 64 op.name [r64 d, r64 r, r64 c]]
  -- `movabs` selects the `REX.W + B8+rd io` encoding, whatever the value.
  | .movImm64 d v => [.gp 64 (if Enc.fitsI32 v.toInt then "mov" else "movabs") [r64 d, .imm v.toInt]]
  | .leaSym d name => [.op "lea" [r64 d, .raw s!"[rip + {name}]"]]
  | .lea d m => [.gp 64 "lea" [r64 d, .mem m 64]]
  | .inc d => [.gp 64 "inc" [r64 d]]
  | .dec d => [.gp 64 "dec" [r64 d]]
  | .lea32 d m => [.gp 32 "lea" [r32 d, .mem m 32]]
  | .inc32 d => [.gp 32 "inc" [r32 d]]
  | .dec32 d => [.gp 32 "dec" [r32 d]]
  | .neg d => [.gp 64 "neg" [r64 d]]
  | .movdquLoad d m => [.op "movdqu" [xo d.num, .mem m 128]]
  | .movdquStore m r => [.op "movdqu" [.mem m 128, xo r.num]]
  | .movdqaStore m r => [.op "movdqa" [.mem m 128, xo r.num]]
  | .movqR d r => [.op "movq" [r64 d, xo r.num]]
  | .pmovmskb d r => [.op "pmovmskb" [r32 d, xo r.num]]
  | .xop op => [op.ins]
  | .vop op => [op.ins]
  | .vmovdquLoad l d m => [.op "vmovdqu" [vo l d.num, .mem m l.bits]]
  | .vmovdquTbl d m .. => [.op "vmovdqu" [yo d.num, .mem m 256]]
  | .movdquTbl d m .. => [.op "movdqu" [xo d.num, .mem m 128]]
  | .vmovdquStore l m r => [.op "vmovdqu" [.mem m l.bits, vo l r.num]]
  | .vbroadcasti128 d m => [.op "vbroadcasti128" [yo d.num, .mem m 128]]
  | .vmovqLoad d m => [.op "vmovq" [xo d.num, .mem m 64]]
  | .vpbroadcastqLoad d m => [.op "vpbroadcastq" [yo d.num, .mem m 64]]
  | .vbinLoad op l d a m => [.op op.name [vo l d.num, vo l a.num, .mem m l.bits]]
  | .vpmovmskb l d r => [.op "vpmovmskb" [r32 d, vo l r.num]]
  | .zop op => [op.ins]
  | .vmovdqu32Load d m | .vmovdqu32Tbl d m .. => [.op "vmovdqu32" [zo d.num, .mem m 512]]
  | .vmovdqu32Store m r => [.op "vmovdqu32" [.mem m 512, zo r.num]]
  | .vbroadcasti32x4H d m => [.op "vbroadcasti32x4" [zo d.num, .mem m 128]]
  | .vbroadcasti32x4 d m => [.op "vbroadcasti32x4" [zo d.num, .mem m 128]]
  | .zbcst op d a m => [.op op.name [zo d.num, zo a.num, .mem m 64 (some 8)]]
  | .vmovshdupLoad d m => [.op "vmovshdup" [zo d.num, .mem m 512]]
  | .vpbroadcastdZ d m => [.op "vpbroadcastd" [zo d.num, .mem m 32]]
  | .zbcstd op d a m => [.op op.name [zo d.num, zo a.num, .mem m 32 (some 16)]]
  | .vpmadd52Load hi d a m => [.op (madd52Name hi) [yo d.num, yo a.num, .mem m 256]]
  | .eop op => [op.ins]
  | .evLoad d m => [.op "vmovdqu64" [yo d.num, .mem m 256]]
  | .evStore m r => [.op "vmovdqu64" [.mem m 256, yo r.num]]
  | .evMadd52Load hi d a m => [.op (madd52Name hi) [yo d.num, yo a.num, .mem m 256]]
  | .e5op op => [op.ins]
  | .evBroadcastLoad d m => [.op "vpbroadcastq" [yo d.num, .mem m 64]]
  | .e5InsertLoad d a m n => [.op "vinserti64x4" [zo d.num, zo a.num, .mem m 256, .imm n.toNat]]
  | .e5ExtractStore m r n => [.op "vextracti64x4" [.mem m 256, zo r.num, .imm n.toNat]]
  | .e5Load d m => [.op "vmovdqu64" [zo d.num, .mem m 512]]
  | .e5Store m r => [.op "vmovdqu64" [.mem m 512, zo r.num]]
  | .e5Broadcast d m => [.op "vbroadcasti64x4" [zo d.num, .mem m 256]]
  | .kLoad k d m =>
    [kIn "kmovw" (r32 k), { mnem := "vmovdqu64", ops := [zo d.num, .mem m 512], mask := (1, true) }]
  | .kStore m k r =>
    [kIn "kmovw" (r32 k), { mnem := "vmovdqu64", ops := [.mem m 512, zo r.num], mask := (1, false) }]
  | .kLoad8 k d m =>
    [kIn "kmovq" (r64 k), { mnem := "vmovdqu8", ops := [zo d.num, .mem m 512], mask := (1, true) }]
  | .kStore8 m k r =>
    [kIn "kmovq" (r64 k), { mnem := "vmovdqu8", ops := [.mem m 512, zo r.num], mask := (1, false) }]
  | .evMaskAddQ k d a b => [kIn "kmovw" (r32 k),
      { mnem := "vpaddq", ops := [yo d.num, yo a.num, yo b.num], mask := (1, false) }, kClear]
  | .evCmpUq gt d a b => [.op "vpcmpuq" [.k 1, yo a.num, yo b.num, .imm (if gt then 6 else 0)],
      .op "kmovw" [r32 d, .k 1], kClear]
  | .vpcompressw d k r =>
    [kIn "kmovd" (r32 k), { mnem := "vpcompressw", ops := [zo d.num, zo r.num], mask := (1, true) }]
  | .vpcmpltuw d a b => [.op "vpcmpuw" [.k 1, zo a.num, zo b.num, .imm 1], .op "kmovd" [r32 d, .k 1]]
  | .kmovwK d r => [.op "kmovw" [.k (Enc.kNum d), r32 r]]
  | .kmovwR d k => [.op "kmovw" [r32 d, .k (Enc.kNum k)]]
  | .kxorw d a b => [.op "kxorw" [.k (Enc.kNum d), .k (Enc.kNum a), .k (Enc.kNum b)]]
  | .vpblendmq d k a b =>
    [{ mnem := "vpblendmq", ops := [zo d.num, zo a.num, zo b.num], mask := (Enc.kNum k, false) }]
  | .kBroadcastLoad d k m =>
    [{ mnem := "vpbroadcastq", ops := [zo d.num, .mem m 64], mask := (Enc.kNum k, false) }]
  | .kAddSub sub d k a b =>
    [{ mnem := if sub then "vpsubq" else "vpaddq", ops := [yo d.num, yo a.num, yo b.num],
       mask := (Enc.kNum k, false) }]
  | .kAddSubBcst sub d k a m =>
    [{ mnem := if sub then "vpsubq" else "vpaddq", ops := [yo d.num, yo a.num, .mem m 64 (some 4)],
       mask := (Enc.kNum k, false) }]
  | .epub op d => [op.ins d]
  | .epubLoad op d m => [op.ins d m]
  | .pdep d r k => [.gp 64 "pdep" [r64 d, r64 r, r64 k]]
  | .kop op => [op.ins]
  | .kmovqR d k => [.op "kmovq" [r64 d, ko k]]
  | .kmovqLoad d m => [.op "kmovq" [ko d, .mem m 64]]
  | .kmovqStore m k => [.op "kmovq" [.mem m 64, ko k]]
  | .kortestq a b => [.op "kortestq" [ko a, ko b]]
  | .kcmpLoad op d k a m => [op.ins d k a (.mem m 512)]
  | .ekop op d k z => [op.ins d (Enc.kNum k, z)]
  | .emem op d m | .ememTbl op d m .. => [op.ins d m]
  | .evMaskLoad8 wide d k m =>
    let b := if wide then 512 else 128
    [{ mnem := "vmovdqu8", ops := [.vec d.num b, .mem m b], mask := (Enc.kNum k, true) }]
  | .evMaskStore8 m k r => [{ mnem := "vmovdqu8", ops := [.mem m 512, zo r.num], mask := (Enc.kNum k, false) }]
  | .e5Store32 m r => [.op "vmovdqu32" [.mem m 512, zo r.num]]
  | .evStore128 m r => [.op "vmovdqu64" [.mem m 128, xo r.num]]
  | .evmovqR d r => [.op "vmovq" [r64 d, xo r.num]]
  | .neg32 d => [.gp 32 "neg" [r32 d]]
  | .stmxcsr m => [.op "stmxcsr" [.mem m 32]]
  | .ldmxcsr m => [.op "ldmxcsr" [.mem m 32]]
  | .lfence => [.op "lfence" []]
  | .mul r => [.gp 64 "mul" [r64 r]]
  | .callr r => [.op "call" [r64 r]]
  | .callm m => [.op "call" [.mem m 64]]
  | .imul d r => [.gp 64 "imul" [r64 d, r64 r]]
  | .imul32 d r => [.gp 32 "imul" [r32 d, r32 r]]
  | .imul3 d r v => [.gp 64 "imul" [r64 d, r64 r, .imm v.toInt]]
  | .imul32Imm d r v => [.gp 32 "imul" [r32 d, r32 r, .imm v.toInt]]
  | .shld d r n => [.gp 64 "shld" [r64 d, r64 r, .imm n]]
  | .popcnt d r => [.gp 64 "popcnt" [r64 d, r64 r]]
  | .bitScan .bsf d r => [.gp 64 "bsf" [r64 d, r64 r]]
  | .bitScan .bsr d r => [.gp 64 "bsr" [r64 d, r64 r]]
  | .bitScan .tzcnt d r => [.gp 64 "tzcnt" [r64 d, r64 r]]
  | .btr d n => [.gp 64 "btr" [r64 d, .imm n]]
  | .bt32 r n => [.gp 32 "bt" [r32 r, .imm n]]
  | .bts32 d r => [.gp 32 "bts" [r32 d, r32 r]]
  | .bts d r => [.gp 64 "bts" [r64 d, r64 r]]
  | .bzhi d r i => [.gp 64 "bzhi" [r64 d, r64 r, r64 i]]
  | .bextr d r c => [.gp 64 "bextr" [r64 d, r64 r, r64 c]]
  | .rolCl d => [.gp 64 "rol" [r64 d, .cl]]
  | .movzxAh d => [.gp 32 "movzx" [r32 d, .ah]]
  | .movsx16 d m => [.gp 64 "movsx" [r64 d, .mem m 16]]
  | .cmpImm16 a v => [.gp 16 "cmp" [.gpr a 16, .imm v.toInt]]
  | .cmpMemImm m v => [.gp 64 "cmp" [.mem m 64, .imm v.toInt]]
  | .aluStore op m r => [.gp 64 op.name [.mem m 64, r64 r]]
  | .orStoreImm m v => [.gp 64 "or" [.mem m 64, .imm v.toInt]]
  | .incMem m => [.gp 64 "inc" [.mem m 64]]
  | .decMem m => [.gp 64 "dec" [.mem m 64]]
  | .setcc c d => [.op ("set" ++ c.name) [.gpr d 8]]
  | .movupsLoad d m => [.op "movups" [xo d.num, .mem m 128]]
  | .movupsStore m r => [.op "movups" [.mem m 128, xo r.num]]
  | .popcnt32 d r => [.gp 32 "popcnt" [r32 d, r32 r]]
  | .bzhi32 d r i => [.gp 32 "bzhi" [r32 d, r32 r, r32 i]]
  | .test8 a v => [.gp 8 "test" [.gpr a 8, .imm8 v]]
  | .not32 d => [.gp 32 "not" [r32 d]]
  | .addLoad16 d m => [.gp 16 "add" [.gpr d 16, .mem m 16]]
  | .movzxBh d => [.gp 32 "movzx" [r32 d, .bh]]
  | .vmovdR d r => [.op "vmovd" [r32 d, xo r.num]]
  | .vmovdStore m r => [.op "vmovd" [.mem m 32, xo r.num]]
  | .vmovqR d r => [.op "vmovq" [r64 d, xo r.num]]
  | .vmovqStore m r => [.op "vmovq" [.mem m 64, xo r.num]]
  | .vinserti128Load d a m n => [.op "vinserti128" [yo d.num, yo a.num, .mem m 128, .imm n.toNat]]
  | .vextracti128Store m r n => [.op "vextracti128" [.mem m 128, yo r.num, .imm n.toNat]]
  | .vpbroadcastdLoad d m => [.op "vpbroadcastd" [yo d.num, .mem m 32]]
  | .vpmovzxbwLoad d m => [.op "vpmovzxbw" [yo d.num, .mem m 128]]
  | .mulx hi lo s => [.gp 64 "mulx" [r64 hi, r64 lo, s.opnd 64]]
  | .adcx d s => [.gp 64 "adcx" [r64 d, s.opnd 64]]
  | .adox d s => [.gp 64 "adox" [r64 d, s.opnd 64]]
  | .cmov c d s => [.gp 64 ("cmov" ++ c.name) [r64 d, s.opnd 64]]
  | .cmov32 c d r => [.gp 32 ("cmov" ++ c.name) [r32 d, r32 r]]
  | .push rs => rs.map fun r => .gp 64 "push" [r64 r]
  | .pop r k => List.replicate k (.gp 64 "pop" [r64 r])
  | .subRsp bytes => (frameSteps probeStep bytes).flatMap fun b => [.text (subRspAsm b), .text probeAsm]
  | .addRsp bytes => [.text (if bytes = 128 then "sub rsp, -128" else s!"add rsp, {bytes}")]
  | .allocDyn r tmp _ => List.map .text [s!"mov {tmp.name}, rsp", s!"sub {tmp.name}, {r.name}",
      s!"add {tmp.name}, {probeStep - 8}", "jmp 5f", "4:", s!"sub rsp, {probeStep}", probeAsm,
      "5:", s!"cmp rsp, {tmp.name}", "ja 4b", s!"lea rsp, [{tmp.name} - {probeStep}]",
      s!"lea {tmp.name}, [rsp + {r.name} + 8]", s!"mov QWORD PTR [rsp], {tmp.name}"]
  | .freeDyn => [.text "pop rsp"]

/-- The text of an instruction, in Intel's syntax: a line for each instruction
of `Instr.ins`. -/
def Instr.asm (i : Instr) : List String := i.ins.map Ins.intel

/-- Whether the displacement of `m` fits in the 32-bit field it is encoded
in, which the processor sign-extends: `-2^31 ≤ disp < 2^31`. SDM Vol. 2
§2.1.5, "Addressing-Mode Encoding of ModR/M and SIB Bytes" (Tables 2-2 and
2-3: the displacement of a ModR/M or SIB memory operand is `disp8` or
`disp32`), and §2.2.1.3, "Displacement", on 64-bit mode: "The ModR/M and
SIB displacement sizes do not change. They remain 8 bits or 32 bits and are
sign-extended to 64 bits." The model adds `disp` to the address as an
unbounded integer (`State.ea`), and an assembler given a wider one may
silently truncate it (LLVM before 22 does), so such an operand must not be
printed. -/
def MemOp.dispOk (m : MemOp) : Bool := decide (-2 ^ 31 ≤ m.disp ∧ m.disp < 2 ^ 31)

def Src.memOps : Src → List MemOp
  | .reg _ | .imm _ => []
  | .mem m => [m]

/-- The memory operands of an instruction, those of `lea` and `lea32` included. -/
def Instr.memOps : Instr → List MemOp
  | .mov _ s | .alu _ _ s | .mov32 _ s | .alu32 _ _ s | .mulx _ _ s | .adcx _ s | .adox _ s
  | .cmov _ _ s => s.memOps
  | .aluTbl _ _ m .. => [m]
  | .store m _ | .storeImm m _ | .lea _ m | .store32 m _ | .movzx8 _ m | .movzx16 _ m | .store8 m _ | .store16 m _ | .movdquLoad _ m
  | .movdquStore m _ | .movdquTbl _ m .. | .vmovqLoad _ m | .vpbroadcastqLoad _ m
  | .vmovdquLoad _ _ m | .vmovdquStore _ m _ | .vmovdquTbl _ m .. | .vbroadcasti128 _ m | .vbinLoad _ _ _ _ m
  | .vmovdqu32Load _ m | .vmovdqu32Store m _ | .vmovdqu32Tbl _ m .. | .vbroadcasti32x4 _ m | .vbroadcasti32x4H _ m | .zbcst _ _ _ m | .vpmadd52Load _ _ _ m
  | .vpbroadcastdZ _ m | .zbcstd _ _ _ m | .vmovshdupLoad _ m
  | .evLoad _ m | .evStore m _ | .evMadd52Load _ _ _ m | .kLoad _ _ m | .kStore m _ _
  | .kLoad8 _ _ m | .kStore8 m _ _ | .evBroadcastLoad _ m | .e5InsertLoad _ _ m _ | .e5ExtractStore m _ _ | .e5Load _ m | .e5Store m _
  | .e5Broadcast _ m | .kBroadcastLoad _ _ m | .kAddSubBcst _ _ _ _ m
  | .epubLoad _ _ m
  | .kmovqLoad _ m | .kmovqStore m _ | .kcmpLoad _ _ _ _ m | .emem _ _ m | .ememTbl _ _ m .. | .evMaskLoad8 _ _ _ m
  | .evMaskStore8 m _ _ | .e5Store32 m _ | .evStore128 m _
  | .stmxcsr m | .ldmxcsr m | .callm m
  | .storeImm8 m _ | .movLow8 _ m | .movLow16 _ m | .cmpMem _ m _ | .lea32 _ m | .movdqaStore m _
  | .movsx16 _ m | .cmpMemImm m _ | .aluStore _ m _ | .orStoreImm m _ | .incMem m | .decMem m
  | .movupsLoad _ m | .movupsStore m _ | .addLoad16 _ m | .vmovdStore m _ | .vmovqStore m _
  | .vinserti128Load _ _ m _ | .vextracti128Store m _ _ | .vpbroadcastdLoad _ m | .vpmovzxbwLoad _ m => [m]
  | .shift32 .. | .bswap32 _ | .rorx32 .. | .andn32 .. | .rorx .. | .andn .. | .bswap _
  | .shift .. | .shiftCl .. | .shiftx .. | .movImm64 .. | .leaSym .. | .inc _ | .dec _ | .movqR .. | .pmovmskb .. | .xop _ | .vop _
  | .vpmovmskb .. | .zop _ | .eop _ | .e5op _ | .vpcmpltuw .. | .vpcompressw .. | .evCmpUq .. | .evMaskAddQ ..
  | .kmovwK .. | .kmovwR .. | .kxorw .. | .vpblendmq .. | .kAddSub ..
  | .epub .. | .pdep ..
  | .kop _ | .kmovqR .. | .kortestq .. | .ekop .. | .evmovqR .. | .neg32 _
  | .lfence | .mul _ | .imul .. | .imul3 .. | .shld .. | .btr .. | .popcnt .. | .bitScan ..
  | .movzx8r .. | .movzx16r .. | .movzx16rq .. | .cmp8 .. | .shl8 .. | .inc32 _ | .dec32 _ | .neg _
  | .imul32 .. | .imul32Imm .. | .bt32 .. | .bts32 .. | .cmov32 ..
  | .bts .. | .bzhi .. | .bextr .. | .rolCl _ | .movzxAh _ | .cmpImm16 .. | .setcc ..
  | .popcnt32 .. | .bzhi32 .. | .test8 .. | .not32 _ | .movzxBh _ | .vmovdR .. | .vmovqR ..
  | .push _ | .pop .. | .subRsp _ | .addRsp _ | .allocDyn .. | .freeDyn | .callr _ => []

/-- The lines of an instruction: each of its instructions' text (`asm`) with
that instruction's bytes (`encode`), a `Line.code`, but the text of a line
with no bytes, a branch or label of `allocDyn`'s loop, which the assembler
lays out (as `Printer.lower`'s, with labels of their own, `4` and `5`); its
text if it has no encoding (`leaSym`, printed by `symLines`, or an
instruction that `unencodable` reports, which the emitter refuses). -/
def Instr.code (i : Instr) : List Line :=
  match i.encode with
  | some bs => (i.asm.zip bs).map fun (t, b) => if b.isEmpty then .text t else .code t b
  | none => i.asm.map .text

/-- The mnemonics of Intel's list of the instructions MXCSR-configuration-dependent
timing affects ("MCDT Data Operand Independent Timing Instructions", Table 1),
as `ci/check_mcdt.py` lists them; the model has only some of them (see "MCDT"
in `Isa.lean`). -/
def mcdtMnemonics : List String :=
  ["pmaddubsw", "pmaddwd", "pmuldq", "pmulhrsw", "pmulhuw", "pmulhw", "pmulld", "pmullw",
    "pmuludq", "vplzcntd", "vplzcntq", "vpmadd52huq", "vpmadd52luq", "vpmaddubsw", "vpmaddwd",
    "vpmuldq", "vpmulhrsw", "vpmulhuw", "vpmulhw", "vpmulld", "vpmullq", "vpmullw", "vpmuludq"]

/-- The first characters of `mcdtMnemonics`. -/
def mcdtInitials : List Char := (mcdtMnemonics.map (·.front)).eraseDups

/-- Whether the text of `i` (`asm`) has an instruction of Intel's list: one
whose mnemonic, its first word, is among `mcdtMnemonics`. Only a line that
starts with the first character of one of them (`mcdtInitials`) can be one,
and few do: the others are not split. -/
def Instr.mcdt (i : Instr) : Bool :=
  i.asm.any fun t => mcdtInitials.contains t.front &&
    mcdtMnemonics.contains ((t.splitOn " ").headD "")

/-- `test eax, eax` and a branch on `e` (`je`), after a call of `vg_mcdt_enter`:
the branch is taken exactly when it returned 0 (ZF is set exactly when
`eax`, its `u32` result, is 0), so that the code it skips runs only once it
has returned 1 (`Printer.mcdtGuard`). -/
def Instr.mcdtGuard : Instr → Cond → Bool
  | .alu32 .test .rax (.reg .rax), .e => true
  | _, _ => false

def printer : Printer isa where
  instr := Instr.code
  branch c l := [.text s!"j{c.name} {l}"]
  jump l := s!"jmp {l}"
  ret := [.code "ret" retBytes]
  call := "call"
  -- The static's RIP-relative address, which `TCB/Rust.lean` writes with
  -- its symbol; `asm` gives the same text, for reading.
  symLines
    | .leaSym d name => some [.sym s!"lea {d.name}, " .ripRel name]
    | _ => none
  tables
    | .aluTbl _ _ _ name ws => [(name, ws)]
    | .vmovdquTbl _ _ name ws => [(name, ws)]
    | .vmovdqu32Tbl _ _ name ws => [(name, ws)]
    | .ememTbl _ _ _ name ws => [(name, ws)]
    | .movdquTbl _ _ name ws => [(name, ws)]
    | _ => []
  /- Every function starts on a 64-byte boundary, a cache line: the unit
  AMD's op cache builds its entries from (Zen 4 Software Optimization Guide,
  57647, §2.9.1), and one of the 16- and 32-byte windows Intel's decoders and
  decoded ICache work in. So where a function's code, and its loops, lie
  relative to them is fixed by the function alone: a change to other code
  cannot move them, and with them its performance. -/
  funcAlign := [".p2align 6"]
  mcdt := Instr.mcdt
  mcdtGuard := Instr.mcdtGuard
  unencodable
    | .leaSym .. => none
    | i => match i.memOps.filter (!·.dispOk) with
      | [] => match i.encode with
        | none => some "an operand does not fit its field"
        | some bs => if i.asm.length == bs.length then none
          else some "its text and its encoding have different numbers of instructions"
      | m :: _ => some s!"the displacement of the memory operand {m.addr} does not fit in 32 bits"

/-- What the emitter needs of the target (`Emitter`): its printer, its Rust `cfg`
and ABI string, and how documentation names its calling convention's
argument area and reserved memory (`abi`'s `argArea` and `reserved`). Every
artifact of the target is emitted with it (`Emit.driver`). -/
def emitter : Emitter isa where
  printer := printer
  -- x32 targets (`x86_64-unknown-linux-gnux32`) have 32-bit pointers. The
  -- model's baseline includes SSE2 (see `Instr.requires`), which
  -- `x86_64-unknown-none` and `x86_64-unknown-uefi` turn off; there the Rust
  -- caller would also not save the SSE registers, of which UEFI's convention
  -- (the Microsoft x64 one) makes `xmm6`–`xmm15` callee-saved.
  rustCfg := "all(target_arch = \"x86_64\", target_pointer_width = \"64\", \
    target_feature = \"sse2\")"
  rustAbi := "sysv64"
  argAreaDoc ws := if ws.length - argRegs.length = 0 then none else
    some ("the arguments on the stack", false)
  reservedDoc n := some (if n = 0 then "the return address on the stack" else
    s!"the return address on the stack or the {n} bytes of stack below it")
  callBytes := 8
  frameBytes
    | .push rs => 8 * rs.length
    | .subRsp bytes => bytes
    | .allocDyn _ _ max => max + 8
    | _ => 0
  frameAccesses
    | .push _ => [0]
    | .subRsp bytes => stepOffsets (frameSteps probeStep bytes)
    | .allocDyn _ _ max => stepOffsets (loopSteps probeStep (max + 8))
    | _ => []

end VG.X86_64
