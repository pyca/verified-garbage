module

public import VerifiedGarbage.TCB.PPC64LE.Encode
public import VerifiedGarbage.TCB.Print
public import VerifiedGarbage.TCB.PPC64LE.Target

/-!
# Printer for the 64-bit little-endian PowerPC model

**Trusted.** Emits the GNU/LLVM assembler syntax used by Rust's
`asm!`/`naked_asm!` on PowerPC, with registers written `%rN` (and `%cr0`)
so that they cannot be read as numbers. The rotates and shifts are printed
as the base instructions (`rlwinm`, `rldicl`, `rldicr`) whose operands the
model's semantics describes, not as extended mnemonics.

Each straight-line instruction, the comparison of each branch and the
return are printed as their machine code (`Encode.lean`), a line of the
bytes of each instruction's word with its text (`Line.code`): the emitter
writes the bytes in the module's code and the text in its assembly file
(`Rust.template`, `Rust.assembly`), so the assembler only copies the bytes. The
branches (`beq`, `bne`, `b`), the call (`bl`) and the address of a static
(`symLines`) are printed as text, for the assembler and linker to lay out.

`allocDyn r tmp max`, whose frame's size is in `r`, is a loop: it moves `r1`
down a page with `stdu`, storing a back chain there, while it is more than a
page above the frame's bottom (`loopSteps`), then moves it to the bottom
with `stdux`, storing a back chain there, which `std` then replaces with the
stack pointer before the push: it accesses the stack at each
stack pointer it leaves, as `alloc` does. Its branches are text, with
labels of their own (`4` and `5`, which `Printer.lower`'s never are), as the
structured code's are.
-/

@[expose] public section

namespace VG.PPC64LE

/-- `%r<n>`. -/
def Reg.name (r : Reg) : String := s!"%r{r.index}"

def LogicOp.name : LogicOp → String
  | .and => "and" | .or => "or" | .xor => "xor" | .andc => "andc"

/-- A 16-bit immediate, as an unsigned number. -/
def imm16 (v : BitVec 16) : String := toString v.toNat

/-- VMX operands use VR numbers; VSX operands use the aliased VSR number. -/
def VReg.name (r : VReg) : String := s!"%v{r.ctorIdx}"
def VReg.vsx (r : VReg) : String := toString (r.ctorIdx + 32)

def VOp.asm : VOp → String
  | .cipher inv last d n m =>
    let op := if inv then "vncipher" else "vcipher"
    s!"{op}{if last then "last" else ""} {d.name}, {n.name}, {m.name}"
  | .sbox d n => s!"vsbox {d.name}, {n.name}"
  | .sha256 d n st six => s!"vshasigmaw {d.name}, {n.name}, {st.toNat}, {six}"
  | .sha512 d n st six => s!"vshasigmad {d.name}, {n.name}, {st.toNat}, {six}"
  | .pmsumd d n m => s!"vpmsumd {d.name}, {n.name}, {m.name}"
  | .logic op d n m =>
    let op := match op with | .and => "vand" | .or => "vor" | .xor => "vxor" | .andc => "vandc"
    s!"{op} {d.name}, {n.name}, {m.name}"
  | .sel d n m mask => s!"vsel {d.name}, {n.name}, {m.name}, {mask.name}"
  | .add dw d n m => s!"{if dw then "vaddudm" else "vadduwm"} {d.name}, {n.name}, {m.name}"
  | .perm d n m c => s!"vperm {d.name}, {n.name}, {m.name}, {c.name}"
  | .sldoi d n m sh => s!"vsldoi {d.name}, {n.name}, {m.name}, {sh}"
  | .rlw d n m => s!"vrlw {d.name}, {n.name}, {m.name}"
  | .rld d n m => s!"vrld {d.name}, {n.name}, {m.name}"
  | .addh d n m => s!"vadduhm {d.name}, {n.name}, {m.name}"
  | .sub w d n m => s!"{if w then "vsubuwm" else "vsubuhm"} {d.name}, {n.name}, {m.name}"
  | .minu w d n m => s!"{if w then "vminuw" else "vminuh"} {d.name}, {n.name}, {m.name}"
  | .mulu odd w d n m =>
    s!"vmul{if odd then "o" else "e"}u{if w then "w" else "h"} {d.name}, {n.name}, {m.name}"
  | .muluwm d n m => s!"vmuluwm {d.name}, {n.name}, {m.name}"
  | .mladduhm d n m c => s!"vmladduhm {d.name}, {n.name}, {m.name}, {c.name}"
  | .shifth r d n m => s!"{if r then "vsrh" else "vslh"} {d.name}, {n.name}, {m.name}"
  | .splat w d n uim => s!"{if w then "vspltw" else "vsplth"} {d.name}, {n.name}, {uim}"
  | .splatImm w d sim => s!"{if w then "vspltisw" else "vspltish"} {d.name}, {sim}"

def Instr.asm : Instr → List String
  | .vop op => [op.asm]
  | .lxvd2x d a b | .lxvd2xTbl d a b .. => [s!"lxvd2x {d.vsx}, {a.name}, {b.name}"]
  | .stxvd2x n a b => [s!"stxvd2x {n.vsx}, {a.name}, {b.name}"]
  | .mtvsrd d n => [s!"mtvsrd {d.vsx}, {n.name}"]
  | .mfvsrd d n => [s!"mfvsrd {d.name}, {n.vsx}"]
  | .xxlogic op d n m =>
    let op := match op with | .and => "xxland" | .or => "xxlor" | .xor => "xxlxor" | .andc => "xxlandc"
    [s!"{op} {d.index}, {n.index}, {m.index}"]
  | .dcbz a b => [s!"dcbz {a.name}, {b.name}"]
  | .add d n m => [s!"add {d.name}, {n.name}, {m.name}"]
  | .sub d n m => [s!"subf {d.name}, {m.name}, {n.name}"]
  | .mul d n m => [s!"mulld {d.name}, {n.name}, {m.name}"]
  | .mulhu d n m => [s!"mulhdu {d.name}, {n.name}, {m.name}"]
  | .addc d n m => [s!"addc {d.name}, {n.name}, {m.name}"]
  | .adde d n m => [s!"adde {d.name}, {n.name}, {m.name}"]
  | .addze d n => [s!"addze {d.name}, {n.name}"]
  | .subc d n m => [s!"subfc {d.name}, {m.name}, {n.name}"]
  | .sube d n m => [s!"subfe {d.name}, {m.name}, {n.name}"]
  | .addi d n imm => [s!"addi {d.name}, {n.name}, {imm}"]
  | .subi d n imm => [s!"addi {d.name}, {n.name}, -{imm}"]
  | .li d imm => [s!"li {d.name}, {imm}"]
  -- `lis` takes a signed immediate: print the 16 bits as one.
  | .lis d imm => [s!"lis {d.name}, {imm.toInt}"]
  | .ori d n imm => [s!"ori {d.name}, {n.name}, {imm16 imm}"]
  | .oris d n imm => [s!"oris {d.name}, {n.name}, {imm16 imm}"]
  | .xori d n imm => [s!"xori {d.name}, {n.name}, {imm16 imm}"]
  | .xoris d n imm => [s!"xoris {d.name}, {n.name}, {imm16 imm}"]
  | .logic op d n m => [s!"{op.name} {d.name}, {n.name}, {m.name}"]
  | .rotr .w d n sh => [s!"rlwinm {d.name}, {n.name}, {(32 - sh) % 32}, 0, 31"]
  | .rotr .d d n sh => [s!"rldicl {d.name}, {n.name}, {(64 - sh) % 64}, 0"]
  | .lsr .w d n sh => [s!"rlwinm {d.name}, {n.name}, {(32 - sh) % 32}, {sh}, 31"]
  | .lsr .d d n sh => [s!"rldicl {d.name}, {n.name}, {(64 - sh) % 64}, {sh}"]
  | .lsl d n sh => [s!"rldicr {d.name}, {n.name}, {sh}, {63 - sh}"]
  | .load .w t n off => [s!"lwz {t.name}, {off}({n.name})"]
  | .load .d t n off => [s!"ld {t.name}, {off}({n.name})"]
  | .store .w t n off => [s!"stw {t.name}, {off}({n.name})"]
  | .store .d t n off => [s!"std {t.name}, {off}({n.name})"]
  | .lbz t n off => [s!"lbz {t.name}, {off}({n.name})"]
  | .stb t n off => [s!"stb {t.name}, {off}({n.name})"]
  | .loadRev .w t a b => [s!"lwbrx {t.name}, {a.name}, {b.name}"]
  | .loadRev .d t a b => [s!"ldbrx {t.name}, {a.name}, {b.name}"]
  | .storeRev .w t a b => [s!"stwbrx {t.name}, {a.name}, {b.name}"]
  | .storeRev .d t a b => [s!"stdbrx {t.name}, {a.name}, {b.name}"]
  | .mflr d => [s!"mflr {d.name}"]
  | .bctrl => [s!"mtctr {Reg.r12.name}", "bctrl"]
  | .mtlr r => [s!"mtlr {r.name}"]
  | .adrSym d name => ["bcl 20, 31, 2f", "2:", s!"mflr {d.name}",
      s!"addis {d.name}, {d.name}, ({name} - 2b)@ha", s!"addi {d.name}, {d.name}, ({name} - 2b)@l"]
  | .push r => ["stdu %r1, -48(%r1)", s!"std {r.name}, 32(%r1)"]
  | .pop r => [s!"ld {r.name}, 32(%r1)", "addi %r1, %r1, 48"]
  | .alloc bytes => (frameSteps probeStep bytes).map fun b => s!"stdu %r1, -{b}(%r1)"
  | .free bytes => [s!"addi %r1, %r1, {bytes}"]
  | .pushLr => ["mflr %r0", "std %r0, 16(%r1)", "stdu %r1, -32(%r1)"]
  | .popLr => ["addi %r1, %r1, 32"]
  | .allocDyn r tmp _ =>
    let t := tmp.name
    [s!"subf {t}, {r.name}, %r1", s!"addi {t}, {t}, {probeStep - 32}", "b 5f", "4:",
      s!"stdu %r1, -{probeStep}(%r1)", "5:", s!"cmpld %cr0, %r1, {t}", "bgt %cr0, 4b",
      s!"subf {t}, %r1, {t}", s!"addi {t}, {t}, -{probeStep}", s!"stdux %r1, %r1, {t}",
      s!"add {t}, %r1, {r.name}", s!"addi {t}, {t}, 32", s!"std {t}, 0(%r1)"]
  | .freeDyn => ["ld %r1, 0(%r1)"]
  | .addSp d imm => [s!"addi {d.name}, %r1, {imm}"]

/-- The comparison with zero of a condition. -/
def Cond.cmp : Cond → String
  | .zero .w r | .nonzero .w r => s!"cmplwi %cr0, {r.name}, 0"
  | .zero .d r | .nonzero .d r => s!"cmpldi %cr0, {r.name}, 0"

def Cond.branch : Cond → String
  | .zero .. => "beq"
  | .nonzero .. => "bne"

/-- Whether a line of an instruction's text is a label or a branch, which
only `allocDyn`'s loop has: text, with no word (`Instr.encode`), which the
assembler lays out (as `Printer.lower`'s, with labels of their own, `4` and
`5`). -/
def Instr.textOnly (t : String) : Bool :=
  t.endsWith ":" || t.startsWith "b " || t.startsWith "bgt "

/-- The lines of an instruction: each of its instructions' text (`asm`) with
the bytes of that instruction's word (`encode`, `wordBytes`), a `Line.code`,
but a label or branch (`textOnly`), its text; its text if it has no
encoding (`adrSym`, printed by `symLines`, or an instruction that
`unencodable` reports, which the emitter refuses). -/
def Instr.code (i : Instr) : List Line :=
  match i.encode with
  | some ws => go i.asm ws
  | none => i.asm.map .text
where
  go : List String → List Nat → List Line
    | [], _ => []
    | t :: ts, ws =>
      if Instr.textOnly t then .text t :: go ts ws
      else match ws with
        | w :: ws => .code t (wordBytes w) :: go ts ws
        | [] => [.text t]

def printer : Printer isa where
  instr := Instr.code
  branch c l := [.code c.cmp (wordBytes c.cmpWord), .text s!"{c.branch} %cr0, {l}"]
  jump l := s!"b {l}"
  ret := [.code "blr" (wordBytes retWord)]
  call := "bl"
  -- Label 2 is private to `adrSym`, the `mflr` after its `bcl`: structured
  -- control flow uses 20, 21, …; repeated sequences use the nearest 2b.
  symLines
    | .adrSym d name => some [.text "bcl 20, 31, 2f", .text "2:", .text s!"mflr {d.name}",
        .sym s!"addis {d.name}, {d.name}, (" .ppcHa name, .sym s!"addi {d.name}, {d.name}, (" .ppcLo name]
    | _ => none

  tables
    | .lxvd2xTbl _ _ _ name ws => [(name, ws)]
    | _ => []
  unencodable
    | .adrSym .. => none
    | i => match i.encode with
      | none => some "an operand does not fit its field"
      | some ws => if (i.asm.filter (!Instr.textOnly ·)).length == ws.length then none
        else some "its text and its encoding have different numbers of instructions"

/-- What the emitter needs of the target (`Emitter`): its printer, its Rust `cfg`
and ABI string, and how documentation names its calling convention's
argument area and reserved memory (`abi`'s `argArea` and `reserved`). Every
artifact of the target is emitted with it (`Emit.driver`). -/
def emitter : Emitter isa where
  printer := printer
  rustCfg := "all(target_arch = \"powerpc64\", target_endian = \"little\")"
  rustAbi := "C"
  argAreaDoc ws := if ws.length - argRegs.length = 0 then none else
    some ("the arguments on the stack", false)
  reservedDoc n := if n = 0 then none else
    some s!"the {n} bytes of stack below the stack pointer or the doubleword 16 bytes above it (the LR save doubleword of the caller's frame)"
  callBytes := 0
  frameBytes
    | .push _ => 48
    | .pushLr => 32
    | .alloc bytes => bytes
    | .allocDyn _ _ max => max + 32
    | _ => 0
  -- `stdu` stores the back chain at the new stack pointer, at each step of
  -- `alloc` and `allocDyn` (whose `stdux` stores it at the frame's bottom).
  frameAccesses
    | .push _ | .pushLr => [0]
    | .alloc bytes => stepOffsets (frameSteps probeStep bytes)
    | .allocDyn _ _ max => stepOffsets (loopSteps probeStep (max + 32))
    | _ => []

end VG.PPC64LE
