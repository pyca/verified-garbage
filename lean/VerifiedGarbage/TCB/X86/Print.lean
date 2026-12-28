module

public import VerifiedGarbage.TCB.X86.Encode
public import VerifiedGarbage.TCB.Print
public import VerifiedGarbage.TCB.X86.Target

/-!
# Intel-syntax printer for the x86 (32-bit) model

**Trusted.** Emits Intel syntax without register prefixes, which is the
default dialect of Rust's `asm!`/`naked_asm!` on x86.

Each straight-line instruction, and the return, is printed as its machine
code (`Encode.lean`), a line of its bytes with the instruction's text
(`Line.code`): the emitter writes the bytes in the module's code and the
text in its assembly file (`Rust.template`, `Rust.assembly`), so the
assembler only copies the bytes. The branches (`jcc`, `jmp`), the call and
the address of a static (`symPush`) are printed as text, for the assembler
and linker to lay out.

## Probes

After it moves the stack pointer, `alloc` probes the stack it takes, `test byte
ptr [esp], 0` (`probeAsm`, `probeBytes`), as x86-64's `subRsp` does; a frame of
more than a page is a `lea` and a probe for each of its steps (`frameSteps
probeStep`), so that the stack is accessed as it is taken, a page at most below
what was before, and frames that nest, in one function or
across calls, never reach past the guard page below the stack before an access
faults in it (`Rust.checkProbes`). The model's `alloc` is both instructions (SDM
Vol. 2, "TEST—Logical Compare"): `TEMP := SRC1 AND SRC2` only sets the flags,
"The OF and CF flags are set to 0. The SF, ZF, and PF flags are set according
to the result", and writes no register and no memory; the model leaves the
flags undefined. Its address is `esp`'s, which is public, and in the frame. It
is a load of one byte, not a read-modify-write: nothing waits for it, and any
one store before it that wrote the byte forwards it.

`allocDyn r tmp max`, whose frame's size is in `r`, is a loop, as x86-64's
is: it moves `esp` down a page and probes there while it is more than a page
above the frame's bottom (`loopSteps`), then moves it to the bottom and
stores the back chain there, which accesses the stack at the stack pointer
it leaves. Its branches are text, with labels of their own (`4` and `5`,
which `Printer.lower`'s never are), as the structured code's are.

`align k` (`Isa.lean`) prints as `.p2align k`, which the assembler fills, in
a code section, with NOPs (the GNU assembler's `.p2align`: "In a text
section the fill is a no-op instruction"; on x86 the single-byte `NOP`, 90,
and the multi-byte `NOP` forms, 0F 1F /0 with 66 prefixes, of SDM Vol. 2,
"NOP—No Operation", Table 4-12, "Recommended Multi-Byte Sequence of NOP
Instruction"). So where the code before it falls through, the padding is
executed, and `align` is a NOP in the model: "This instruction performs no
operation. It is a one-byte or multi-byte NOP that takes up space in the
instruction stream but does not impact machine context, except for the EIP
register." The one-byte `NOP` is in every x86 processor, and the assembler
uses the multi-byte forms (`0F 1F`, which the SDM lists for the P6 family
on) only for a target CPU that has them, so `align` requires no feature.
Every function already starts on a 64-byte boundary (`funcAlign`), so `align k` places what follows it at a fixed
offset in a cache line, whatever code precedes the function. The printer
refuses any `k` but 4, 5 and 6 (16-, 32- and 64-byte boundaries), as
AArch64's and ARMv7's do: padding to more than a function's own 64-byte
alignment would not align anything relative to it.
-/

@[expose] public section

namespace VG.X86

def Reg.name : Reg → String
  | .eax => "eax" | .ecx => "ecx" | .edx => "edx" | .ebx => "ebx"
  | .esp => "esp" | .ebp => "ebp" | .esi => "esi" | .edi => "edi"

def Reg8.name : Reg8 → String
  | .al => "al" | .cl => "cl" | .dl => "dl" | .bl => "bl"

/-- The probe after `lea esp, [esp - bytes]` (see "Probes" in the module docs). -/
def probeAsm : String := "test byte ptr [esp], 0"

/-- `[base+disp]` -/
def MemOp.addr (m : MemOp) : String :=
  let d := if m.disp = 0 then "" else s!"+{m.disp}"
  s!"[{m.base.name}{d}]"

def MemOp.str (m : MemOp) : String := s!"DWORD PTR {m.addr}"

def MemOp.str8 (m : MemOp) : String := s!"BYTE PTR {m.addr}"

def Src.str : Src → String
  | .reg r => r.name
  | .imm v => toString v.toInt
  | .mem m => m.str

def AluOp.name : AluOp → String
  | .add => "add" | .adc => "adc" | .sub => "sub" | .sbb => "sbb" | .and => "and"
  | .or => "or" | .xor => "xor" | .cmp => "cmp" | .test => "test"

def ShiftOp.name : ShiftOp → String
  | .ror => "ror" | .shr => "shr"

def XReg.name : XReg → String
  | .xmm0 => "xmm0" | .xmm1 => "xmm1" | .xmm2 => "xmm2" | .xmm3 => "xmm3"
  | .xmm4 => "xmm4" | .xmm5 => "xmm5" | .xmm6 => "xmm6" | .xmm7 => "xmm7"

def MemOp.str128 (m : MemOp) : String := s!"XMMWORD PTR {m.addr}"

def MemOp.str64 (m : MemOp) : String := s!"QWORD PTR {m.addr}"

def MReg.name : MReg → String
  | .mm0 => "mm0" | .mm1 => "mm1" | .mm2 => "mm2" | .mm3 => "mm3"
  | .mm4 => "mm4" | .mm5 => "mm5" | .mm6 => "mm6" | .mm7 => "mm7"

def MSrc.str : MSrc → String
  | .reg r => r.name
  | .mem m => m.str64

def MBinOp.name : MBinOp → String
  | .paddq => "paddq" | .pxor => "pxor" | .por => "por" | .pand => "pand" | .pandn => "pandn"

def MShiftOp.name : MShiftOp → String
  | .psllq => "psllq" | .psrlq => "psrlq"

def MOp.asm : MOp → String
  | .bin op d s => s!"{op.name} {d.name}, {s.str}"
  | .shift op d n => s!"{op.name} {d.name}, {n.toNat}"
  | .movq d s => s!"movq {d.name}, {s.str}"
  | .punpckldq d r => s!"punpckldq {d.name}, {r.name}"
  | .movd d r => s!"movd {d.name}, {r.name}"
  | .movq2dq d r => s!"movq2dq {d.name}, {r.name}"
  | .movdq2q d r => s!"movdq2q {d.name}, {r.name}"

def XBinOp.name : XBinOp → String
  | .movdqa => "movdqa" | .paddd => "paddd" | .pxor => "pxor" | .por => "por"
  | .pand => "pand" | .pandn => "pandn"
  | .punpckldq => "punpckldq" | .punpckhdq => "punpckhdq"
  | .punpcklqdq => "punpcklqdq" | .punpckhqdq => "punpckhqdq"
  | .pshufb => "pshufb" | .sha256msg1 => "sha256msg1" | .sha256msg2 => "sha256msg2"
  | .aesenc => "aesenc" | .aesenclast => "aesenclast"
  | .paddq => "paddq" | .sha1msg1 => "sha1msg1" | .sha1msg2 => "sha1msg2"
  | .sha1nexte => "sha1nexte" | .aesdec => "aesdec" | .aesdeclast => "aesdeclast"
  | .aesimc => "aesimc"
  | .paddw => "paddw" | .psubw => "psubw" | .packssdw => "packssdw"
  | .punpcklwd => "punpcklwd" | .punpckhwd => "punpckhwd"

def XShiftOp.name : XShiftOp → String
  | .pslld => "pslld" | .psrld => "psrld" | .psllq => "psllq" | .psrlq => "psrlq"
  | .pslldq => "pslldq" | .psrldq => "psrldq" | .psraw => "psraw"

def XOp.asm : XOp → String
  | .bin op d r => s!"{op.name} {d.name}, {r.name}"
  | .shift op d n => s!"{op.name} {d.name}, {n.toNat}"
  | .pshufd d r o => s!"pshufd {d.name}, {r.name}, {o.toNat}"
  | .pshuflw d r o => s!"pshuflw {d.name}, {r.name}, {o.toNat}"
  | .pshufhw d r o => s!"pshufhw {d.name}, {r.name}, {o.toNat}"
  | .palignr d r n => s!"palignr {d.name}, {r.name}, {n.toNat}"
  | .sha256rnds2 d r => s!"sha256rnds2 {d.name}, {r.name}, xmm0"
  | .sha1rnds4 d r n => s!"sha1rnds4 {d.name}, {r.name}, {n.toNat}"
  | .movd d r => s!"movd {d.name}, {r.name}"
  | .aeskeygenassist d r n => s!"aeskeygenassist {d.name}, {r.name}, {n.toNat}"
  | .pclmulqdq d r n => s!"pclmulqdq {d.name}, {r.name}, {n.toNat}"

def Instr.asm : Instr → List String
  | .symPush d name => ["call 2f", "2:", s!"mov {d.name}, DWORD PTR [esp]",
      s!".byte 0x81, {192 + d.ctorIdx}", s!".long {name} - 2b"]
  | .mov d s => [s!"mov {d.name}, {s.str}"]
  | .store m r => [s!"mov {m.str}, {r.name}"]
  | .alu op d s => [s!"{op.name} {d.name}, {s.str}"]
  | .shift op d n => [s!"{op.name} {d.name}, {n}"]
  | .bswap d => [s!"bswap {d.name}"]
  | .movzx8 d m => [s!"movzx {d.name}, {m.str8}"]
  | .store8 m r => [s!"mov {m.str8}, {r.name}"]
  | .push rs => rs.map fun r => s!"push {r.name}"
  | .pop r k => List.replicate k s!"pop {r.name}"
  | .alloc bytes => (frameSteps probeStep bytes).flatMap fun b => [s!"lea esp, [esp-{b}]", probeAsm]
  | .free bytes => [s!"lea esp, [esp+{bytes}]"]
  | .allocDyn r tmp _ => [s!"mov {tmp.name}, esp", s!"sub {tmp.name}, {r.name}",
      s!"add {tmp.name}, {probeStep - 4}", "jmp 5f", "4:", s!"sub esp, {probeStep}", probeAsm,
      "5:", s!"cmp esp, {tmp.name}", "ja 4b", s!"lea esp, [{tmp.name} - {probeStep}]",
      s!"lea {tmp.name}, [esp + {r.name} + 4]", s!"mov DWORD PTR [esp], {tmp.name}"]
  | .freeDyn => ["pop esp"]
  | .mul r => [s!"mul {r.name}"]
  | .imul3 d r v => [s!"imul {d.name}, {r.name}, {v.toInt}"]
  | .callr r => [s!"call {r.name}"]
  | .movdquLoad d m => [s!"movdqu {d.name}, {m.str128}"]
  | .movdquStore m r => [s!"movdqu {m.str128}, {r.name}"]
  | .movqLoad d m => [s!"movq {d.name}, {m.str64}"]
  | .movqStore m r => [s!"movq {m.str64}, {r.name}"]
  | .movdX d r => [s!"movd {d.name}, {r.name}"]
  | .movdquTbl d m .. => [s!"movdqu {d.name}, {m.str128}"]
  | .movqTbl d m .. => [s!"movq {d.name}, {m.str64}"]
  | .xop op => [op.asm]
  | .mop op => [op.asm]
  | .mmxStore m r => [s!"movq {m.str64}, {r.name}"]
  -- The push of an MMX frame is no instruction.
  | .mmxEnter => []
  | .emms => ["emms"]
  | .pmuludq d r => [s!"pmuludq {d.name}, {r.name}"]
  | .pmullw d r => [s!"pmullw {d.name}, {r.name}"]
  | .pmulhw d r => [s!"pmulhw {d.name}, {r.name}"]
  -- Intel's MCDT prologue and epilogue, as `ci/check_mcdt.py` checks them.
  | .mcdtEnter r => ["lea esp, [esp-12]", "stmxcsr DWORD PTR [esp+4]", s!"mov {r.name}, 8127",
      s!"mov DWORD PTR [esp], {r.name}", "ldmxcsr DWORD PTR [esp]", "lfence"]
  | .mcdtLeave => ["lfence", "ldmxcsr DWORD PTR [esp+4]", "lea esp, [esp+12]"]
  | .align k => [s!".p2align {k}"]

def Cond.name : Cond → String
  | .e => "e" | .ne => "ne" | .b => "b" | .ae => "ae"

/-- The lines of an instruction: each of its instructions' text (`asm`) with
that instruction's bytes (`encode`), a `Line.code`, but the text of a line
with no bytes, a branch or label of `allocDyn`'s loop, which the assembler
lays out (as `Printer.lower`'s, with labels of their own, `4` and `5`); its
text if it has no encoding (`align`, `symPush`, printed by `symLines`, or an
instruction that `unencodable` reports, which the emitter refuses). -/
def Instr.code (i : Instr) : List Line :=
  match i.encode with
  | some bs => (i.asm.zip bs).map fun (t, b) => if b.isEmpty then .text t else .code t b
  | none => i.asm.map .text

def printer : Printer isa where
  instr := Instr.code
  -- Label 2 is private to this adjacent call/address pair. Structured
  -- control flow uses 20, 21, ...; repeated pairs use the nearest 2b/2f.
  -- LLVM's Intel-syntax parser rejects symbol differences as ADD operands.
  -- Spell ADD r32, imm32 as its SDM encoding (81 /0 id), with the immediate
  -- in a .long so the assembler emits a PC-relative relocation. Reg's
  -- constructor order is the ModR/M encoding, EAX=0 through EDI=7.
  symLines
    | .symPush d name => some [.text "call 2f", .text "2:",
        .text s!"mov {d.name}, DWORD PTR [esp]",
        .text s!".byte 0x81, {192 + d.ctorIdx}", .sym ".long " .x86PcRel name]
    | _ => none
  tables
    | .movdquTbl _ _ name ws => [(name, ws)]
    | .movqTbl _ _ name ws => [(name, ws)]
    | _ => []
  branch c l := [.text s!"j{c.name} {l}"]
  jump l := s!"jmp {l}"
  ret := [.code "ret" retBytes]
  call := "call"
  /- Every function starts on a 64-byte boundary, a cache line: the unit
  AMD's op cache builds its entries from (Zen 4 Software Optimization Guide,
  57647, §2.9.1), and one of the 16- and 32-byte windows Intel's decoders and
  decoded ICache work in. So where a function's code, and its loops, lie
  relative to them is fixed by the function alone: a change to other code
  cannot move them, and with them its performance. -/
  funcAlign := [".p2align 6"]
  unencodable
    | .align k =>
      if k ∈ [4, 5, 6] then none else some s!"`.p2align {k}`: only 4, 5 and 6 are allowed"
    | .symPush .. => none
    | i => match i.encode with
      | none => some "an operand does not fit its field"
      | some bs => if i.asm.length == bs.length then none
        else some "its text and its encoding have different numbers of instructions"

/-- What the emitter needs of the target (`Emitter`): its printer, its Rust `cfg`
and ABI string, and how documentation names its calling convention's
argument area and reserved memory (`abi`'s `argArea` and `reserved`). Every
artifact of the target is emitted with it (`Emit.driver`). -/
def emitter : Emitter isa where
  printer := printer
  -- The model's baseline is i686 with SSE2 (`TCB/X86/Isa.lean`), which the
  -- `i586-*` targets and `i686-unknown-uefi` lack.
  rustCfg := "all(target_arch = \"x86\", target_feature = \"sse2\")"
  rustAbi := "C"
  argAreaDoc ws := if argBytes ws = 0 then none else some ("the arguments on the stack", true)
  reservedDoc n := some (if n = 0 then "the return address on the stack" else
    s!"the return address on the stack or the {n} bytes of stack below it")
  callBytes := 4
  frameBytes
    | .push rs => 4 * rs.length
    | .alloc bytes => bytes
    | .allocDyn _ _ max => max + 4
    | .symPush .. => 4
    | .mcdtEnter _ => 12
    | _ => 0
  frameAccesses
    | .push _ | .symPush .. | .mcdtEnter _ => [0]
    | .alloc bytes => stepOffsets (frameSteps probeStep bytes)
    | .allocDyn _ _ max => stepOffsets (loopSteps probeStep (max + 4))
    | _ => []

end VG.X86
