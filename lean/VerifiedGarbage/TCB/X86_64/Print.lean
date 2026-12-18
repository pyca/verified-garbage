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

/-- The Intel names of the general-purpose registers, at each size. -/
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

def KReg.name (k : KReg) : String := s!"k{k.ctorIdx}"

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
  | .pmuldq => "pmuldq" | .pminud => "pminud"
  | .pmaddwd => "pmaddwd" | .pmulhrsw => "pmulhrsw" | .pcmpgtw => "pcmpgtw"
  | .packsswb => "packsswb"

def XShiftOp.name : XShiftOp → String
  | .pslld => "pslld" | .psrld => "psrld" | .psllq => "psllq" | .psrlq => "psrlq"
  | .pslldq => "pslldq" | .psrldq => "psrldq" | .psllw => "psllw" | .psrlw => "psrlw"
  | .psraw => "psraw" | .psrad => "psrad"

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
  | .vpmuldq => "vpmuldq" | .vpminud => "vpminud"

def VVarOp.name : VVarOp → String
  | .vpsllvd => "vpsllvd" | .vpsrlvd => "vpsrlvd" | .vpsllvq => "vpsllvq" | .vpsrlvq => "vpsrlvq"

def ZBinOp.name : ZBinOp → String
  | .vpaddd => "vpaddd" | .vpxord => "vpxord"
  | .vpunpckldq => "vpunpckldq" | .vpunpckhdq => "vpunpckhdq"
  | .vpunpcklqdq => "vpunpcklqdq" | .vpunpckhqdq => "vpunpckhqdq"
  | .vpaddq => "vpaddq" | .vpmuludq => "vpmuludq" | .vpandq => "vpandq" | .vporq => "vporq"
  | .vpandnq => "vpandnq"
  | .vaesenc => "vaesenc" | .vaesenclast => "vaesenclast" | .vaesdec => "vaesdec"
  | .vaesdeclast => "vaesdeclast" | .vpshufb => "vpshufb"
  | .vpsubq => "vpsubq" | .vpmuldq => "vpmuldq" | .vpsubd => "vpsubd" | .vpminud => "vpminud"
  | .vpaddw => "vpaddw" | .vpsubw => "vpsubw" | .vpmullw => "vpmullw" | .vpmulhw => "vpmulhw"
  | .vpmaddwd => "vpmaddwd"

def ZShiftOp.name : ZShiftOp → String
  | .vpsllq => "vpsllq" | .vpsrlq => "vpsrlq" | .vpslld => "vpslld" | .vpsrld => "vpsrld" | .vpsrad => "vpsrad"

def ZBcstOp.name : ZBcstOp → String
  | .vpmuludq => "vpmuludq" | .vpandq => "vpandq" | .vporq => "vporq"

def ZBcstDOp.name : ZBcstDOp → String
  | .vpaddd => "vpaddd"

def ZKeyOp.name : ZKeyOp → String
  | .vpxord => "vpxord" | .vaesenc => "vaesenc" | .vaesenclast => "vaesenclast"
  | .vpaddd => "vpaddd"

def EBinOp.name : EBinOp → String
  | .vpaddq => "vpaddq" | .vpsubq => "vpsubq" | .vpxorq => "vpxorq" | .vpandq => "vpandq" | .vporq => "vporq"
  | .vpshufb => "vpshufb"

def AluOp.name : AluOp → String
  | .add => "add" | .adc => "adc" | .sub => "sub" | .sbb => "sbb" | .and => "and"
  | .or => "or" | .xor => "xor" | .cmp => "cmp" | .test => "test"

def ShiftOp.name : ShiftOp → String
  | .ror => "ror" | .shr => "shr" | .shl => "shl"

def VarShiftOp.name : VarShiftOp → String
  | .shl => "shl" | .shr => "shr" | .sar => "sar"

def ShiftxOp.name : ShiftxOp → String
  | .shlx => "shlx" | .shrx => "shrx"

def Cond.name : Cond → String
  | .e => "e" | .ne => "ne" | .b => "b" | .ae => "ae"

/-! ## Each instruction once, in both syntaxes

An instruction's text is a list of `Form`s, one for each of its lines, as in
`TCB/AArch64/Print.lean`. A form has its mnemonic and its operands in Intel's
order, which `Form.arm` writes, and says how Go's assembler writes the same
instruction (`Form.go` in `TCB/X86_64/Go/Print.lean`): Go's mnemonic (`goName`)
and the order of its operands (`goOrd`, `none` for the reverse of Intel's,
which most are: the destination last, an immediate first). So each instruction
is listed once, with both syntaxes' texts computed from it. -/

/-- A memory operand's size, which Intel's syntax writes before `PTR`. -/
inductive Mw where
  | byte | word | dword | qword | xmmword | ymmword | zmmword
  deriving DecidableEq

def Mw.ptr : Mw → String
  | .byte => "BYTE" | .word => "WORD" | .dword => "DWORD" | .qword => "QWORD"
  | .xmmword => "XMMWORD" | .ymmword => "YMMWORD" | .zmmword => "ZMMWORD"

/-- The width of a vector register: `xmm`, `ymm` or `zmm`. -/
inductive Vw where
  | xmm | ymm | zmm
  deriving DecidableEq

def Vw.arm : Vw → String
  | .xmm => "xmm" | .ymm => "ymm" | .zmm => "zmm"

/-- The size of a memory operand of a register of this width. -/
def Vw.mem : Vw → Mw
  | .xmm => .xmmword | .ymm => .ymmword | .zmm => .zmmword

def VLen.vw : VLen → Vw
  | .l128 => .xmm | .l256 => .ymm

/-- The size of a general-purpose register: `rax`, `eax`, `ax` or `al`. -/
inductive GSz where
  | b | w | l | q
  deriving DecidableEq

/-- The size of a memory operand of a register of this size. -/
def GSz.mem : GSz → Mw
  | .b => .byte | .w => .word | .l => .dword | .q => .qword

/-- Go's suffix of a general-purpose instruction of this size: `ADDQ`, `ADDL`. -/
def GSz.suffix : GSz → String
  | .b => "B" | .w => "W" | .l => "L" | .q => "Q"

/-- An operand of an instruction. Intel's syntax and Go's assembler write each
kind of operand differently: `Opd.arm` here, `Opd.go` in `Go/Print.lean`. -/
inductive Opd where
  /-- A general-purpose register at a size: `rax`, `eax`, `ax`, `al`; Go's
  `AX` at every size, `AL` for the low byte. -/
  | gpr (sz : GSz) (r : Reg)
  /-- `cl`, the count of a variable shift; Go's `CX`. -/
  | cl
  /-- A vector register of a width, by its number (`xmm16`–`xmm31` too); Go's
  `X`, `Y` or `Z` and the same number. -/
  | vec (w : Vw) (n : Nat)
  /-- An opmask register, `k<n>`; Go's `K<n>`. -/
  | kreg (k : KReg)
  /-- An immediate, in decimal; Go's `$n`. -/
  | imm (v : Int)
  /-- The count of an SSE shift: an unsigned byte in Intel's syntax, a signed
  one in Go's, which assembles to the same byte (`$-1` for `255`). -/
  | count (v : BitVec 8)
  /-- A memory operand of a size: `QWORD PTR [rdi+8]`; Go's `8(DI)`. -/
  | mem (w : Mw) (m : MemOp)
  /-- A memory operand of a size, broadcast to `n` lanes: `QWORD PTR [r10+96]{1to8}`. -/
  | bcst (w : Mw) (m : MemOp) (n : Nat)
  /-- An operand with an opmask: `{k1}`, and `{z}` to zero what it masks in Intel's
  syntax; Go's `K1` before the operand, with `.Z` on the mnemonic. -/
  | masked (zero : Bool) (k : KReg) (d : Opd)
  /-- Text of one syntax only: `intel` in Intel's, `go` in Go's. -/
  | raw (intel go : String)

/-- The Intel text of an operand. -/
def Opd.arm : Opd → String
  | .gpr .q r => r.name
  | .gpr .l r => r.name32
  | .gpr .w r => r.name16
  | .gpr .b r => r.name8
  | .cl => "cl"
  | .vec w n => s!"{w.arm}{n}"
  | .kreg k => k.name
  | .imm v => toString v
  | .count v => toString v.toNat
  | .mem w m => s!"{w.ptr} PTR {m.addr}"
  | .bcst w m n => s!"{w.ptr} PTR {m.addr}" ++ "{1to" ++ toString n ++ "}"
  | .masked zero k d => d.arm ++ " {" ++ k.name ++ "}" ++ (if zero then "{z}" else "")
  | .raw intel _ => intel

/-- An instruction's text (one of its lines): its mnemonic and operands, in Intel's
order, and how Go's assembler writes it. `goName` is Go's mnemonic, `none` for an
instruction Go's assembler does not have; `goOrd` is the order of Go's operands, as
indices into `ops`, `none` for the reverse of Intel's order. -/
structure Form where
  mnem : String
  ops : List Opd
  goName : Option String := none
  goOrd : Option (List Nat) := none

/-- The Intel text of a form, as the assembler reads it. -/
def Form.arm (f : Form) : String :=
  match f.ops with
  | [] => f.mnem
  | _ => f.mnem ++ " " ++ ", ".intercalate (f.ops.map Opd.arm)

/-- An SSE or VEX or EVEX instruction, whose Go name is its mnemonic in capitals. -/
def uf (m : String) (ops : List Opd) : Form :=
  { mnem := m, ops := ops, goName := some m.toUpper }

/-- An instruction Go's assembler does not have. -/
def xf (m : String) (ops : List Opd) : Form :=
  { mnem := m, ops := ops }

/-- A general-purpose instruction, whose Go name has the suffix of its size. -/
def gf (sz : GSz) (m : String) (ops : List Opd) : Form :=
  { mnem := m, ops := ops, goName := some (m.toUpper ++ sz.suffix) }

/-- An ALU instruction, whose Go name has the suffix of its size. Go's `CMP` keeps
Intel's operand order (`CMPQ AX, DX` is `cmp rax, rdx`); the others reverse it. -/
def aluF (op : AluOp) (sz : GSz) (ops : List Opd) : Form :=
  { mnem := op.name, ops := ops, goName := some (op.name.toUpper ++ sz.suffix),
    goOrd := match op with | .cmp => some [0, 1] | _ => none }

/-- A masked instruction, whose Go name has `.Z` when it zeroes what it masks. -/
def mf (m : String) (zero : Bool) (ops : List Opd) : Form :=
  { mnem := m, ops := ops, goName := some (m.toUpper ++ if zero then ".Z" else "") }

/-- The operand of a source of an instruction of size `sz` (`Src`): its register,
immediate or memory operand. -/
def Src.opd (sz : GSz) : Src → Opd
  | .reg r => .gpr sz r
  | .imm v => .imm v.toInt
  | .mem m => .mem sz.mem m

/-- An `xmm`, `ymm` or `zmm` register of `w`, by the `XReg` `r` (`xmm<n>`). -/
def xo (w : Vw) (r : XReg) : Opd := .vec w (Enc.xreg r)

/-- The same by the `HReg` `r`, `xmm16`–`xmm31`. -/
def ho (w : Vw) (r : HReg) : Opd := .vec w (Enc.hreg r)

/-- The same by the `VReg` `r`. -/
def vo (w : Vw) (r : VReg) : Opd := .vec w (Enc.vreg r)

/-- Intel's and Go's names of the SSE instructions whose Go name is not their
mnemonic in capitals (`cmd/internal/obj/x86/anames.go`). -/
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

/-- Go's suffix of a condition: `CMOVQEQ` is `cmove`, `CMOVQCS` `cmovb`. -/
def Cond.goSuffix : Cond → String
  | .e => "EQ" | .ne => "NE" | .b => "CS" | .ae => "CC"

/-- The SSE instruction of an `XOp`, as its form. -/
def XOp.form : XOp → Form
  | .bin op d r => { mnem := op.name, ops := [xo .xmm d, xo .xmm r], goName := some op.go }
  -- Go's assembler takes the count of an SSE shift as a signed byte: `$-128`
  -- for `0x80`, which it encodes as the same byte.
  | .shift op d n => { mnem := op.name, ops := [xo .xmm d, .count n], goName := some op.go }
  | .pshufd d r o => uf "pshufd" [xo .xmm d, xo .xmm r, .imm o.toNat]
  | .palignr d r n => uf "palignr" [xo .xmm d, xo .xmm r, .imm n.toNat]
  | .pblendw d r n => uf "pblendw" [xo .xmm d, xo .xmm r, .imm n.toNat]
  -- Its third operand, `xmm0`, implicit in its encoding, which Go writes.
  | .sha256rnds2 d r => uf "sha256rnds2" [xo .xmm d, xo .xmm r, xo .xmm .xmm0]
  | .sha1rnds4 d r n => uf "sha1rnds4" [xo .xmm d, xo .xmm r, .imm n.toNat]
  | .movq d r => uf "movq" [xo .xmm d, .gpr .q r]
  | .aeskeygenassist d r n => uf "aeskeygenassist" [xo .xmm d, xo .xmm r, .imm n.toNat]
  | .pclmulqdq d r n => uf "pclmulqdq" [xo .xmm d, xo .xmm r, .imm n.toNat]

/-- The VEX instruction of a `VOp`, as its form. -/
def VOp.form : VOp → Form
  | .vbin op l d a b => uf op.name [xo l.vw d, xo l.vw a, xo l.vw b]
  | .vpclmulqdq l d a b n => uf "vpclmulqdq" [xo l.vw d, xo l.vw a, xo l.vw b, .imm n.toNat]
  | .vmovdqa l d r => uf "vmovdqa" [xo l.vw d, xo l.vw r]
  | .vshift op l d r n => uf ("v" ++ op.name) [xo l.vw d, xo l.vw r, .imm n.toNat]
  | .vpshufd l d r o => uf "vpshufd" [xo l.vw d, xo l.vw r, .imm o.toNat]
  | .vpalignr l d a b n => uf "vpalignr" [xo l.vw d, xo l.vw a, xo l.vw b, .imm n.toNat]
  | .vpblendd l d a b n => uf "vpblendd" [xo l.vw d, xo l.vw a, xo l.vw b, .imm n.toNat]
  | .vpblendw l d a b n => uf "vpblendw" [xo l.vw d, xo l.vw a, xo l.vw b, .imm n.toNat]
  | .vvar op l d a b => uf op.name [xo l.vw d, xo l.vw a, xo l.vw b]
  | .vpbroadcastd l d r => uf "vpbroadcastd" [xo l.vw d, xo .xmm r]
  | .vpbroadcastq l d r => uf "vpbroadcastq" [xo l.vw d, xo .xmm r]
  | .vpermq d r o => uf "vpermq" [xo .ymm d, xo .ymm r, .imm o.toNat]
  | .vpermd d i r => uf "vpermd" [xo .ymm d, xo .ymm i, xo .ymm r]
  | .vperm2i128 d a b n => uf "vperm2i128" [xo .ymm d, xo .ymm a, xo .ymm b, .imm n.toNat]
  | .vinserti128 d a b n => uf "vinserti128" [xo .ymm d, xo .ymm a, xo .xmm b, .imm n.toNat]
  | .vextracti128 d r n => uf "vextracti128" [xo .xmm d, xo .ymm r, .imm n.toNat]
  | .vmovq d r => uf "vmovq" [xo .xmm d, .gpr .q r]
  | .vzeroupper => uf "vzeroupper" []
  -- Go's assembler has no SHA-512 instructions.
  | .vsha512rnds2 d a b => xf "vsha512rnds2" [xo .ymm d, xo .ymm a, xo .xmm b]
  | .vsha512msg1 d r => xf "vsha512msg1" [xo .ymm d, xo .xmm r]
  | .vsha512msg2 d r => xf "vsha512msg2" [xo .ymm d, xo .ymm r]
  | .vpmadd52luq l d a b => uf "vpmadd52luq" [xo l.vw d, xo l.vw a, xo l.vw b]
  | .vpmadd52huq l d a b => uf "vpmadd52huq" [xo l.vw d, xo l.vw a, xo l.vw b]
  | .vprold l d r n => uf "vprold" [xo l.vw d, xo l.vw r, .imm n.toNat]
  | .vpternlogd l d a b n => uf "vpternlogd" [xo l.vw d, xo l.vw a, xo l.vw b, .imm n.toNat]
  | .vprorq l d r n => uf "vprorq" [xo l.vw d, xo l.vw r, .imm n.toNat]

/-- The name of a `vpmadd52` instruction: its high or its low half. -/
def vpmadd52Name (hi : Bool) : String := if hi then "vpmadd52huq" else "vpmadd52luq"

/-- The EVEX.512 instruction of a `ZOp`, as its form. -/
def ZOp.form : ZOp → Form
  | .zbinH op d a b => uf op.name [xo .zmm d, xo .zmm a, ho .zmm b]
  | .zbin op d a b => uf op.name [xo .zmm d, xo .zmm a, xo .zmm b]
  | .vpclmulqdq d a b n => uf "vpclmulqdq" [xo .zmm d, xo .zmm a, xo .zmm b, .imm n.toNat]
  | .vprold d r n => uf "vprold" [xo .zmm d, xo .zmm r, .imm n.toNat]
  | .vpshufd d r o => uf "vpshufd" [xo .zmm d, xo .zmm r, .imm o.toNat]
  | .vshufi32x4 d a b n => uf "vshufi32x4" [xo .zmm d, xo .zmm a, xo .zmm b, .imm n.toNat]
  | .vshift op d r n => uf op.name [xo .zmm d, xo .zmm r, .imm n.toNat]
  | .vpslldq d r n => uf "vpslldq" [xo .zmm d, xo .zmm r, .imm n.toNat]
  | .vpsrldq d r n => uf "vpsrldq" [xo .zmm d, xo .zmm r, .imm n.toNat]
  | .vpbroadcastq d r => uf "vpbroadcastq" [xo .zmm d, xo .xmm r]
  | .vmovdqa64 d r => uf "vmovdqa64" [xo .zmm d, xo .zmm r]
  | .vpternlogd d a b n => uf "vpternlogd" [xo .zmm d, xo .zmm a, xo .zmm b, .imm n.toNat]
  | .vprorq d r n => uf "vprorq" [xo .zmm d, xo .zmm r, .imm n.toNat]
  | .vpermq d r o => uf "vpermq" [xo .zmm d, xo .zmm r, .imm o.toNat]
  | .vpmadd52 hi d a b => uf (vpmadd52Name hi) [xo .zmm d, xo .zmm a, xo .zmm b]
  | .vpermw d a b => uf "vpermw" [xo .zmm d, xo .zmm a, xo .zmm b]
  | .vpermt2d d a b => uf "vpermt2d" [xo .zmm d, xo .zmm a, xo .zmm b]
  | .vpsrlvw d a b => uf "vpsrlvw" [xo .zmm d, xo .zmm a, xo .zmm b]
  | .vpermqv d a b => uf "vpermq" [xo .zmm d, xo .zmm a, xo .zmm b]
  | .vprolvq d a b => uf "vprolvq" [xo .zmm d, xo .zmm a, xo .zmm b]
  | .vextracti32x4 d r n => uf "vextracti32x4" [xo .xmm d, xo .zmm r, .imm n.toNat]

/-- The EVEX.256 instruction of an `EOp`, as its form. -/
def EOp.form : EOp → Form
  | .bin op d a b => uf op.name [vo .ymm d, vo .ymm a, vo .ymm b]
  | .shift op d r n => uf op.name [vo .ymm d, vo .ymm r, .imm n.toNat]
  | .vpermq d r o => uf "vpermq" [vo .ymm d, vo .ymm r, .imm o.toNat]
  | .valignq d a b n => uf "valignq" [vo .ymm d, vo .ymm a, vo .ymm b, .imm n.toNat]
  | .vpbroadcastq d r => uf "vpbroadcastq" [vo .ymm d, vo .xmm r]
  | .vmovq d r => uf "vmovq" [vo .xmm d, .gpr .q r]
  | .vmovqx d r => uf "vmovq" [vo .xmm d, vo .xmm r]
  | .vpmadd52 hi d a b => uf (vpmadd52Name hi) [vo .ymm d, vo .ymm a, vo .ymm b]
  | .vpternlogq d a b n => uf "vpternlogq" [vo .ymm d, vo .ymm a, vo .ymm b, .imm n.toNat]
  | .vprorq d r n => uf "vprorq" [vo .ymm d, vo .ymm r, .imm n.toNat]
  | .vpsraq d r n => uf "vpsraq" [vo .ymm d, vo .ymm r, .imm n.toNat]
  | .vmovdqa64 d r => uf "vmovdqa64" [vo .ymm d, vo .ymm r]

/-- The EVEX.512 instruction of an `E5Op`, as its form. -/
def E5Op.form : E5Op → Form
  | .bin op d a b => uf op.name [vo .zmm d, vo .zmm a, vo .zmm b]
  | .shift op d r n => uf op.name [vo .zmm d, vo .zmm r, .imm n.toNat]
  | .vpermq d r o => uf "vpermq" [vo .zmm d, vo .zmm r, .imm o.toNat]
  | .vpmadd52 hi d a b => uf (vpmadd52Name hi) [vo .zmm d, vo .zmm a, vo .zmm b]
  | .vinserti64x4 d a b n => uf "vinserti64x4" [vo .zmm d, vo .zmm a, vo .ymm b, .imm n.toNat]
  | .vpternlogq d a b n => uf "vpternlogq" [vo .zmm d, vo .zmm a, vo .zmm b, .imm n.toNat]
  | .vprorq d r n => uf "vprorq" [vo .zmm d, vo .zmm r, .imm n.toNat]
  | .vpsraq d r n => uf "vpsraq" [vo .zmm d, vo .zmm r, .imm n.toNat]
  | .vmovdqa64 d r => uf "vmovdqa64" [vo .zmm d, vo .zmm r]

/-- The forms of an instruction's lines, in order (each line of its text). The
frame's lines (`subRsp`, `addRsp`, `allocDyn`, `freeDyn`) are text, not forms:
`Instr.asm` writes them. -/
def Instr.forms : Instr → List Form
  | .mov d s => [gf .q "mov" [.gpr .q d, Src.opd .q s]]
  | .store m r => [gf .q "mov" [.mem .qword m, .gpr .q r]]
  | .alu op d s => [aluF op .q [.gpr .q d, Src.opd .q s]]
  | .aluTbl op d m .. => [aluF op .q [.gpr .q d, .mem .qword m]]
  | .mov32 d s => [gf .l "mov" [.gpr .l d, Src.opd .l s]]
  | .store32 m r => [gf .l "mov" [.mem .dword m, .gpr .l r]]
  | .alu32 op d s => [aluF op .l [.gpr .l d, Src.opd .l s]]
  | .shift32 op d n => [gf .l op.name [.gpr .l d, .imm n]]
  | .bswap32 d => [gf .l "bswap" [.gpr .l d]]
  | .rorx32 d r n => [gf .l "rorx" [.gpr .l d, .gpr .l r, .imm n]]
  | .andn32 d a b => [gf .l "andn" [.gpr .l d, .gpr .l a, .gpr .l b]]
  | .rorx d r n => [gf .q "rorx" [.gpr .q d, .gpr .q r, .imm n]]
  | .andn d a b => [gf .q "andn" [.gpr .q d, .gpr .q a, .gpr .q b]]
  | .movzx8 d m => [{ mnem := "movzx", ops := [.gpr .l d, .mem .byte m], goName := some "MOVBLZX" }]
  | .movzx16 d m => [{ mnem := "movzx", ops := [.gpr .l d, .mem .word m], goName := some "MOVWLZX" }]
  -- Go's assembler does not take `SPB` as `MOVB`'s source.
  | .store8 m .rsp => [xf "mov" [.mem .byte m, .gpr .b .rsp]]
  | .store8 m r => [gf .b "mov" [.mem .byte m, .gpr .b r]]
  | .store16 m r => [gf .w "mov" [.mem .word m, .gpr .w r]]
  | .bswap d => [gf .q "bswap" [.gpr .q d]]
  | .shift op d n => [gf .q op.name [.gpr .q d, .imm n]]
  | .shiftCl op d => [gf .q op.name [.gpr .q d, .cl]]
  | .shiftx op d r c => [gf .q op.name [.gpr .q d, .gpr .q r, .gpr .q c]]
  -- `movabs` selects the `REX.W + B8+rd io` encoding, whatever the value.
  | .movImm64 d v =>
    [{ mnem := if Enc.fitsI32 v.toInt then "mov" else "movabs", ops := [.gpr .q d, .imm v.toInt],
       goName := some "MOVQ" }]
  | .leaSym d name => [xf "lea" [.gpr .q d, .raw s!"[rip + {name}]" ""]]
  | .movdquLoad d m => [{ mnem := "movdqu", ops := [xo .xmm d, .mem .xmmword m], goName := some "MOVOU" }]
  | .movdquStore m r => [{ mnem := "movdqu", ops := [.mem .xmmword m, xo .xmm r], goName := some "MOVOU" }]
  | .movqR d r => [uf "movq" [.gpr .q d, xo .xmm r]]
  | .xop op => [op.form]
  | .vop op => [op.form]
  | .vmovdquLoad l d m => [uf "vmovdqu" [xo l.vw d, .mem l.vw.mem m]]
  | .vmovdquTbl d m .. => [uf "vmovdqu" [xo .ymm d, .mem .ymmword m]]
  | .movdquTbl d m .. => [{ mnem := "movdqu", ops := [xo .xmm d, .mem .xmmword m], goName := some "MOVOU" }]
  | .vmovdquStore l m r => [uf "vmovdqu" [.mem l.vw.mem m, xo l.vw r]]
  | .vbroadcasti128 d m => [uf "vbroadcasti128" [xo .ymm d, .mem .xmmword m]]
  | .vmovqLoad d m => [uf "vmovq" [xo .xmm d, .mem .qword m]]
  | .vpbroadcastqLoad d m => [uf "vpbroadcastq" [xo .ymm d, .mem .qword m]]
  | .vbinLoad op l d a m => [uf op.name [xo l.vw d, xo l.vw a, .mem l.vw.mem m]]
  | .vpmovmskb l d r => [uf "vpmovmskb" [.gpr .l d, xo l.vw r]]
  | .zop op => [op.form]
  | .vmovdqu32Load d m | .vmovdqu32Tbl d m .. => [uf "vmovdqu32" [xo .zmm d, .mem .zmmword m]]
  | .vmovdqu32Store m r => [uf "vmovdqu32" [.mem .zmmword m, xo .zmm r]]
  | .vbroadcasti32x4H d m => [uf "vbroadcasti32x4" [ho .zmm d, .mem .xmmword m]]
  | .vbroadcasti32x4 d m => [uf "vbroadcasti32x4" [xo .zmm d, .mem .xmmword m]]
  | .zbcst op d a m =>
    [{ mnem := op.name, ops := [xo .zmm d, xo .zmm a, .bcst .qword m 8],
       goName := some (op.name.toUpper ++ ".BCST") }]
  | .vmovshdupLoad d m => [uf "vmovshdup" [xo .zmm d, .mem .zmmword m]]
  | .vpbroadcastdZ d m => [uf "vpbroadcastd" [xo .zmm d, .mem .dword m]]
  | .zbcstd op d a m =>
    [{ mnem := op.name, ops := [xo .zmm d, xo .zmm a, .bcst .dword m 16],
       goName := some (op.name.toUpper ++ ".BCST") }]
  | .vpmadd52Load hi d a m => [uf (vpmadd52Name hi) [xo .ymm d, xo .ymm a, .mem .ymmword m]]
  | .eop op => [op.form]
  | .evLoad d m => [uf "vmovdqu64" [vo .ymm d, .mem .ymmword m]]
  | .evStore m r => [uf "vmovdqu64" [.mem .ymmword m, vo .ymm r]]
  | .evMadd52Load hi d a m => [uf (vpmadd52Name hi) [vo .ymm d, vo .ymm a, .mem .ymmword m]]
  | .e5op op => [op.form]
  | .evBroadcastLoad d m => [uf "vpbroadcastq" [vo .ymm d, .mem .qword m]]
  | .e5InsertLoad d a m n => [uf "vinserti64x4" [vo .zmm d, vo .zmm a, .mem .ymmword m, .imm n.toNat]]
  | .e5ExtractStore m r n => [uf "vextracti64x4" [.mem .ymmword m, vo .zmm r, .imm n.toNat]]
  | .e5Load d m => [uf "vmovdqu64" [vo .zmm d, .mem .zmmword m]]
  | .e5Store m r => [uf "vmovdqu64" [.mem .zmmword m, vo .zmm r]]
  | .e5Broadcast d m => [uf "vbroadcasti64x4" [vo .zmm d, .mem .ymmword m]]
  -- The opmask is set from a general-purpose register by `kmov`, then used.
  | .kLoad k d m =>
    [uf "kmovw" [.kreg .k1, .gpr .l k], mf "vmovdqu64" true [.masked true .k1 (xo .zmm d), .mem .zmmword m]]
  | .kStore m k r =>
    [uf "kmovw" [.kreg .k1, .gpr .l k], mf "vmovdqu64" false [.masked false .k1 (.mem .zmmword m), xo .zmm r]]
  | .kLoad8 k d m =>
    [uf "kmovq" [.kreg .k1, .gpr .q k], mf "vmovdqu8" true [.masked true .k1 (xo .zmm d), .mem .zmmword m]]
  | .kStore8 m k r =>
    [uf "kmovq" [.kreg .k1, .gpr .q k], mf "vmovdqu8" false [.masked false .k1 (.mem .zmmword m), xo .zmm r]]
  | .evMaskAddQ k d a b =>
    [uf "kmovw" [.kreg .k1, .gpr .l k], uf "vpaddq" [.masked false .k1 (vo .ymm d), vo .ymm a, vo .ymm b],
     uf "kxorw" [.kreg .k1, .kreg .k1, .kreg .k1]]
  | .evCmpUq gt d a b =>
    [uf "vpcmpuq" [.kreg .k1, vo .ymm a, vo .ymm b, .imm (if gt then 6 else 0)],
     uf "kmovw" [.gpr .l d, .kreg .k1], uf "kxorw" [.kreg .k1, .kreg .k1, .kreg .k1]]
  | .vpcompressw d k r =>
    [uf "kmovd" [.kreg .k1, .gpr .l k], mf "vpcompressw" true [.masked true .k1 (xo .zmm d), xo .zmm r]]
  | .vpcmpltuw d a b => [uf "vpcmpuw" [.kreg .k1, xo .zmm a, xo .zmm b, .imm 1], uf "kmovd" [.gpr .l d, .kreg .k1]]
  | .kmovwK d r => [uf "kmovw" [.kreg d, .gpr .l r]]
  | .kmovwR d k => [uf "kmovw" [.gpr .l d, .kreg k]]
  | .kxorw d a b => [uf "kxorw" [.kreg d, .kreg a, .kreg b]]
  -- Go's assembler does not take `K0` as an opmask.
  | .vpblendmq d .k0 a b => [xf "vpblendmq" [.masked false .k0 (vo .zmm d), vo .zmm a, vo .zmm b]]
  | .vpblendmq d k a b => [uf "vpblendmq" [.masked false k (vo .zmm d), vo .zmm a, vo .zmm b]]
  | .kBroadcastLoad d .k0 m => [xf "vpbroadcastq" [.masked false .k0 (vo .zmm d), .mem .qword m]]
  | .kBroadcastLoad d k m => [uf "vpbroadcastq" [.masked false k (vo .zmm d), .mem .qword m]]
  | .stmxcsr m => [uf "stmxcsr" [.mem .dword m]]
  | .ldmxcsr m => [uf "ldmxcsr" [.mem .dword m]]
  | .lfence => [uf "lfence" []]
  | .mul r => [gf .q "mul" [.gpr .q r]]
  -- Calls are Go's `CALL` of a register or of a symbol in `callGo`, and `callm` is refused.
  | .callr r => [xf "call" [.gpr .q r]]
  | .callm m => [xf "call" [.mem .qword m]]
  | .imul d r => [gf .q "imul" [.gpr .q d, .gpr .q r]]
  | .imul3 d r v => [{ mnem := "imul", ops := [.gpr .q d, .gpr .q r, .imm v.toInt], goName := some "IMUL3Q" }]
  -- `shld dst, src, n`, which Go writes as a `SHLQ` of three operands.
  | .shld d r n => [{ mnem := "shld", ops := [.gpr .q d, .gpr .q r, .imm n], goName := some "SHLQ" }]
  | .btr d n => [gf .q "btr" [.gpr .q d, .imm n]]
  | .popcnt d r => [gf .q "popcnt" [.gpr .q d, .gpr .q r]]
  | .mulx hi lo s => [gf .q "mulx" [.gpr .q hi, .gpr .q lo, Src.opd .q s]]
  | .adcx d s => [gf .q "adcx" [.gpr .q d, Src.opd .q s]]
  | .adox d s => [gf .q "adox" [.gpr .q d, Src.opd .q s]]
  | .cmov c d s =>
    [{ mnem := "cmov" ++ c.name, ops := [.gpr .q d, Src.opd .q s], goName := some ("CMOVQ" ++ c.goSuffix) }]
  | .push rs => rs.map fun r => xf "push" [.gpr .q r]
  | .pop r k => List.replicate k (xf "pop" [.gpr .q r])
  | .subRsp _ | .addRsp _ | .allocDyn .. | .freeDyn => []

/-- The probe after `sub rsp, bytes` (see "Probes" in the module docs). -/
def probeAsm : String := "test byte ptr [rsp], 0"

/-- The `sub` of `rsp` by `bytes`; for 128 bytes, `add rsp, -128`, whose
immediate fits in a byte (see `Instr.subRsp`). -/
def subRspAsm (bytes : Nat) : String :=
  if bytes = 128 then "add rsp, -128" else s!"sub rsp, {bytes}"

/-- The text of each line of an instruction, in Intel's syntax: the `Form.arm` of
`Instr.forms`, except for the frame's, which are written here: a `sub` and its
probe for each step of a frame, `add rsp` for a release, and `allocDyn`'s loop
(its branches are text, see the module docs). -/
def Instr.asm : Instr → List String
  | .subRsp bytes => (frameSteps probeStep bytes).flatMap fun b => [subRspAsm b, probeAsm]
  | .addRsp bytes => [if bytes = 128 then "sub rsp, -128" else s!"add rsp, {bytes}"]
  | .allocDyn r tmp _ => [s!"mov {tmp.name}, rsp", s!"sub {tmp.name}, {r.name}",
      s!"add {tmp.name}, {probeStep - 8}", "jmp 5f", "4:", s!"sub rsp, {probeStep}", probeAsm,
      "5:", s!"cmp rsp, {tmp.name}", "ja 4b", s!"lea rsp, [{tmp.name} - {probeStep}]",
      s!"lea {tmp.name}, [rsp + {r.name} + 8]", s!"mov QWORD PTR [rsp], {tmp.name}"]
  | .freeDyn => ["pop rsp"]
  | i => i.forms.map Form.arm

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

/-- The memory operands of an instruction. -/
def Instr.memOps : Instr → List MemOp
  | .mov _ s | .alu _ _ s | .mov32 _ s | .alu32 _ _ s | .mulx _ _ s | .adcx _ s | .adox _ s
  | .cmov _ _ s => s.memOps
  | .aluTbl _ _ m .. => [m]
  | .store m _ | .store32 m _ | .movzx8 _ m | .movzx16 _ m | .store8 m _ | .store16 m _ | .movdquLoad _ m
  | .movdquStore m _ | .movdquTbl _ m .. | .vmovqLoad _ m | .vpbroadcastqLoad _ m
  | .vmovdquLoad _ _ m | .vmovdquStore _ m _ | .vmovdquTbl _ m .. | .vbroadcasti128 _ m | .vbinLoad _ _ _ _ m
  | .vmovdqu32Load _ m | .vmovdqu32Store m _ | .vmovdqu32Tbl _ m .. | .vbroadcasti32x4 _ m | .vbroadcasti32x4H _ m | .zbcst _ _ _ m | .vpmadd52Load _ _ _ m
  | .vpbroadcastdZ _ m | .zbcstd _ _ _ m | .vmovshdupLoad _ m
  | .evLoad _ m | .evStore m _ | .evMadd52Load _ _ _ m | .kLoad _ _ m | .kStore m _ _
  | .kLoad8 _ _ m | .kStore8 m _ _ | .evBroadcastLoad _ m | .e5InsertLoad _ _ m _ | .e5ExtractStore m _ _ | .e5Load _ m | .e5Store m _
  | .e5Broadcast _ m | .kBroadcastLoad _ _ m
  | .stmxcsr m | .ldmxcsr m | .callm m => [m]
  | .shift32 .. | .bswap32 _ | .rorx32 .. | .andn32 .. | .rorx .. | .andn .. | .bswap _
  | .shift .. | .shiftCl .. | .shiftx .. | .movImm64 .. | .leaSym .. | .movqR .. | .xop _ | .vop _
  | .vpmovmskb .. | .zop _ | .eop _ | .e5op _ | .vpcmpltuw .. | .vpcompressw .. | .evCmpUq .. | .evMaskAddQ ..
  | .kmovwK .. | .kmovwR .. | .kxorw .. | .vpblendmq ..
  | .lfence | .mul _ | .imul .. | .imul3 .. | .shld .. | .btr .. | .popcnt ..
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
