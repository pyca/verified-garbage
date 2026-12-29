module

public import VerifiedGarbage.TCB.AArch64.Encode
public import VerifiedGarbage.TCB.Print
public import VerifiedGarbage.TCB.AArch64.Target

/-!
# Printer for the AArch64 model

**Trusted.** Emits the GNU/LLVM assembler syntax used by Rust's
`asm!`/`naked_asm!` on AArch64.

Each straight-line instruction, and the return, is printed as its machine
code (`Encode.lean`), `.inst <word>`, after a line `// <the instruction's
text>`, which the emitter writes in the module's assembly file, not in its code
(`Rust.assembly`): the
assembler only copies the words. The branches (`cbz`, `cbnz`, `tbz`, `tbnz`, `b.cond`, `b`), the call
(`bl`), the address of a static (`adrp` and `add`, `symLines`) and
alignment (`.p2align`) are printed as text, for the assembler and linker to
lay out.

`align k` (`Isa.lean`) prints as `.p2align k`, which the assembler fills, in
a code section, with NOPs (`HINT #0`, `0xD503201F`: every A64 instruction is
four bytes, and every offset in a function a multiple of four, so NOPs
cover any padding). Unlike the padding after a function's `ret`
(`funcAlign`), this padding is executed when the code before it falls
through, so `align` is a NOP in the model: DDI 0487 C6.2, "NOP": "No
Operation does nothing, other than advance the value of the program counter
by 4. This instruction can be used for instruction alignment purposes." NOP
is in the base A64 instruction set, so `align` requires no feature. The
printer refuses any `k` but 4, 5 and 6 (16-, 32- and 64-byte boundaries):
padding to more than a function's own 64-byte alignment (`funcAlign`) would
not align anything relative to it.

## Probes

After it moves the stack pointer, `alloc` loads the lowest doubleword of the
stack it takes into `xzr` (`ldr xzr, [sp]`); a frame of more than a page is a
`sub` and a load for each of its steps (`frameSteps probeStep`), so that the
stack is accessed as it is taken, a page at most below what was before, and frames that nest, in one function or across calls, never
reach past the guard page below the stack before an access faults in it
(`Rust.checkProbes`). The model has no such load, which it would not see: it
changes no memory, and no register (DDI 0487, C6.2 "LDR (immediate)": `X[t,
64] = data`, and `Rt = 31` names `xzr`, whose writes are ignored). Its address
is `sp`'s, which is public, and in the frame, which is writable. Every other
push of a frame stores at the stack pointer it leaves.

`allocDyn r tmp max`, whose frame's size is in `r`, is a loop: it moves `sp`
down a page and probes there while it is more than a page above the frame's
bottom (`loopSteps`), then moves it to the bottom and stores the back chain
there, which accesses the stack at the stack pointer it leaves. Its
branches are text, with labels of their own (`4` and `5`, which
`Printer.lower`'s never are), as the structured code's are.
-/

@[expose] public section

namespace VG.AArch64

/-- A condition code's mnemonic suffix. -/
def CondCode.name : CondCode → String
  | .eq => "eq" | .ne => "ne" | .hs => "hs" | .lo => "lo" | .mi => "mi" | .pl => "pl"
  | .vs => "vs" | .vc => "vc" | .hi => "hi" | .ls => "ls" | .ge => "ge" | .lt => "lt"
  | .gt => "gt" | .le => "le"

/-- `w<n>` or `x<n>`. -/
def Reg.name (sz : Size) (r : Reg) : String :=
  match sz with
  | .w => s!"w{r.index}"
  | .x => s!"x{r.index}"

/-- `v<n>.<t>` -/
def VReg.arr (r : VReg) (t : String) : String := s!"v{r.index}.{t}"

/-- `v<n>.16b` -/
def VReg.b (r : VReg) : String := r.arr "16b"

/-- `q<n>` -/
def VReg.q (r : VReg) : String := s!"q{r.index}"

/-- `s<n>` -/
def VReg.s (r : VReg) : String := s!"s{r.index}"

def VArr.name : VArr → String
  | .s4 => "4s" | .d2 => "2d" | .b16 => "16b" | .h8 => "8h"

/-- The element size of an arrangement, in an element operand (`v<n>.<t>[i]`). -/
def VArr.elem : VArr → String
  | .s4 => "s" | .d2 => "d" | .b16 => "b" | .h8 => "h"

def VLogicOp.name : VLogicOp → String
  | .and => "and" | .orr => "orr" | .eor => "eor" | .bic => "bic" | .orn => "orn"

def VShiftOp.name : VShiftOp → String
  | .shl => "shl" | .ushr => "ushr" | .sri => "sri" | .sli => "sli" | .sshr => "sshr"
  | .usra => "usra" | .ssra => "ssra"

def VSelOp.name : VSelOp → String
  | .bsl => "bsl" | .bit => "bit" | .bif => "bif"

def VPermOp.name : VPermOp → String
  | .zip1 => "zip1" | .zip2 => "zip2" | .trn1 => "trn1" | .trn2 => "trn2" | .uzp1 => "uzp1"
  | .uzp2 => "uzp2"

def VMulHOp.name : VMulHOp → String
  | .mul => "mul" | .mla => "mla" | .mls => "mls" | .sqdmulh => "sqdmulh" | .sqrdmulh => "sqrdmulh"

def VCmpOp.name : VCmpOp → String
  | .hi => "cmhi" | .hs => "cmhs"

def RegShift.name : RegShift → String
  | .lsl => "lsl" | .lsr => "lsr"

/-- What follows `ldr`, `str`, `ldur` or `stur` in the mnemonic of an access of
this size. -/
def MemSize.suffix : MemSize → String
  | .b => "b" | .h => "h" | .w | .x => ""

/-- The size of the register in the text of an access of this size. -/
def MemSize.reg : MemSize → Size
  | .b | .h | .w => .w | .x => .x

def Sha1Op.name : Sha1Op → String
  | .c => "sha1c" | .p => "sha1p" | .m => "sha1m"

/-! ## Instructions

Each instruction's text is given once, by `Instr.ins`: its mnemonic and its
operands, in Arm's order (`Ins`). `Ins.text` prints it in Arm's syntax, the
text of the module's assembly file (`Instr.asm`), and the Go printer
(`TCB/AArch64/Go/Print.lean`) in Go's, so that the two syntaxes name the same
operands of the same instruction. -/

/-- An operand of an instruction's text. -/
inductive Opnd where
  /-- A general-purpose register, `w<n>` or `x<n>`. -/
  | gpr (r : Reg) (sz : Size)
  /-- `xzr`, the zero register, as the target of a load, the data of a store or
  the source of an `orr` or a `mov`. -/
  | xzr
  /-- `sp`, the stack pointer. -/
  | sp
  /-- `#n` -/
  | imm (n : Nat)
  /-- `#0x<n>`: a logical immediate, in hexadecimal. -/
  | hex (n : Nat)
  /-- `#imm, lsl #sh`: a wide immediate of `movz`, `movn` or `movk`, or a
  shifted one of an `add`, `sub`, `subs` or `cmp`. -/
  | wide (imm sh : Nat)
  /-- `<r>, ror #sh`: a register rotated right. -/
  | ror (r : Reg) (sz : Size) (sh : Nat)
  /-- `<r>, lsl #sh` or `<r>, lsr #sh`: a shifted register. -/
  | shift (r : Reg) (sz : Size) (st : RegShift) (sh : Nat)
  | cond (c : CondCode)
  /-- `v<n>.<arr>`: a vector register of the arrangement `arr` (`4s`, `16b`, …). -/
  | vec (r : VReg) (arr : String)
  /-- `v<n>.<e>[i]`: an element of a vector register. -/
  | elem (r : VReg) (e : String) (i : Nat)
  /-- `<p><n>`: a vector register as a scalar (`q<n>`, `s<n>`, …). -/
  | scalar (p : String) (r : VReg)
  /-- `q<n>`: the register of a load or store of 128 bits. -/
  | q (r : VReg)
  /-- `{v<n>.16b, …}`: the `len` registers from `r`. -/
  | list (r : VReg) (len : Nat)
  /-- `[<base>, #off]`, `[<base>]` if `off` is `none`; `sp` if `base` is `none`. -/
  | mem (base : Option Reg) (off : Option Int)
  /-- `[<base>, <m>]`, or `[<base>, <m>, lsl #sh]`. -/
  | memR (base m : Reg) (sh : Option Nat)
  /-- `[<base>], #off`: post-index. -/
  | memPost (base : Reg) (off : Nat)
  /-- `[<base>], <m>`: post-index by a register. -/
  | memPostR (base m : Reg)
  /-- Text only Arm's syntax has (a label, a symbol, an SVE register), or that the
  Go printer has no form for (`{v<n>.8h}`, `[<base>, xzr]`). -/
  | raw (t : String)

/-- `{vn.16b, …}`: the `len` registers from `n`. -/
def tableList (n : VReg) (len : Nat) : String :=
  "{" ++ ", ".intercalate ((List.range len).map fun i => (Nat.repeat VReg.succ i n).b) ++ "}"

def Opnd.text : Opnd → String
  | .gpr r sz => r.name sz
  | .xzr => "xzr"
  | .sp => "sp"
  | .imm n => s!"#{n}"
  | .hex n => s!"#0x{String.ofList (Nat.toDigits 16 n)}"
  | .wide v sh => s!"#{v}, lsl #{sh}"
  | .ror r sz sh => s!"{r.name sz}, ror #{sh}"
  | .shift r sz st sh => s!"{r.name sz}, {st.name} #{sh}"
  | .cond c => c.name
  | .vec r a => r.arr a
  | .elem r e i => s!"v{r.index}.{e}[{i}]"
  | .scalar p r => s!"{p}{r.index}"
  | .q r => r.q
  | .list r len => tableList r len
  | .mem b off =>
    let base := match b with | some n => n.name .x | none => "sp"
    match off with
    | some o => s!"[{base}, #{o}]"
    | none => s!"[{base}]"
  | .memR b m sh =>
    match sh with
    | some k => s!"[{b.name .x}, {m.name .x}, lsl #{k}]"
    | none => s!"[{b.name .x}, {m.name .x}]"
  | .memPost b off => s!"[{b.name .x}], #{off}"
  | .memPostR b m => s!"[{b.name .x}], {m.name .x}"
  | .raw t => t

/-- An instruction of the text: its mnemonic and its operands in Arm's
order, the destination first. -/
structure Ins where
  mnem : String
  ops : List Opnd := []

/-- An instruction of `ops`. -/
def Ins.op (mnem : String) (ops : List Opnd) : Ins := { mnem, ops }

/-- A line of text that only Arm's syntax prints. -/
def Ins.raw (t : String) : Ins := { mnem := "", ops := [.raw t] }

/-- The instruction in Arm's syntax: `mnem dst, src, …`. -/
def Ins.text (i : Ins) : String :=
  let ops := i.ops.map Opnd.text
  if ops.isEmpty then i.mnem
  else if i.mnem.isEmpty then ", ".intercalate ops
  else i.mnem ++ " " ++ ", ".intercalate ops

/-- `[<n>, #off]` -/
def Opnd.at (n : Reg) (off : Nat) : Opnd := .mem (some n) (some off)

/-- `v<n>.16b` -/
def VReg.ob (r : VReg) : Opnd := .vec r "16b"

/-- `w<n>` and `x<n>` -/
def Reg.ow (r : Reg) : Opnd := .gpr r .w
def Reg.ox (r : Reg) : Opnd := .gpr r .x

/-- The prefix of the scalar register of a lane of the arrangement (`b`,
`h`, `s`, `d`), or of twice its size if `long`, as in ADDV and UADDLV. -/
def VArr.scalar (a : VArr) (long : Bool) : String :=
  match a, long with
  | .b16, false => "b" | .h8, false | .b16, true => "h" | .s4, false | .h8, true => "s"
  | .d2, false | .s4, true => "d" | .d2, true => "q"

def VOp.insn : VOp → Ins
  | .mov d n => .op "mov" [d.ob, n.ob]
  | .movi0 d => .op "movi" [.vec d "2d", .imm 0]
  | .moviB d imm => .op "movi" [d.ob, .imm imm]
  | .dup .s4 d n => .op "dup" [.vec d "4s", n.ow]
  | .dup .d2 d n => .op "dup" [.vec d "2d", n.ox]
  | .ins .s4 d i n => .op "mov" [.elem d "s" i, n.ow]
  | .ins .d2 d i n => .op "mov" [.elem d "d" i, n.ox]
  | .dup .b16 d n => .op "dup" [d.ob, n.ow]
  | .ins .b16 d i n => .op "mov" [.elem d "b" i, n.ow]
  | .dup .h8 d n => .op "dup" [.vec d "8h", n.ow]
  | .ins .h8 d i n => .op "mov" [.elem d "h" i, n.ow]
  | .dupS d n i => .op "dup" [.scalar "s" d, .elem n "s" i]
  | .dupE a d n i => .op "dup" [.vec d a.name, .elem n a.elem i]
  | .insE a d i n j => .op "mov" [.elem d a.elem i, .elem n a.elem j]
  | .cmeq a d n m => .op "cmeq" [.vec d a.name, .vec n a.name, .vec m a.name]
  | .cmp op a d n m => .op op.name [.vec d a.name, .vec n a.name, .vec m a.name]
  | .bsel op d n m => .op op.name [d.ob, n.ob, m.ob]
  | .logic op d n m => .op op.name [d.ob, n.ob, m.ob]
  | .not d n => .op "not" [d.ob, n.ob]
  | .add a d n m => .op "add" [.vec d a.name, .vec n a.name, .vec m a.name]
  | .sub a d n m => .op "sub" [.vec d a.name, .vec n a.name, .vec m a.name]
  | .addv a d n => .op "addv" [.scalar (a.scalar false) d, .vec n a.name]
  | .uaddlv a d n => .op "uaddlv" [.scalar (a.scalar true) d, .vec n a.name]
  | .addv8 d n => .op "addv" [.scalar "b" d, .vec n "8b"]
  | .uaddlv8 d n => .op "uaddlv" [.scalar "h" d, .vec n "8b"]
  | .cnt8 d n => .op "cnt" [.vec d "8b", .vec n "8b"]
  | .addpB d n m => .op "addp" [d.ob, n.ob, m.ob]
  | .cmtstB d n m => .op "cmtst" [d.ob, n.ob, m.ob]
  | .ushl a d n m => .op "ushl" [.vec d a.name, .vec n a.name, .vec m a.name]
  | .shift op a d n sh => .op op.name [.vec d a.name, .vec n a.name, .imm sh]
  | .ext d n m imm => .op "ext" [d.ob, n.ob, m.ob, .imm imm]
  | .rev .rev32b d n => .op "rev32" [d.ob, n.ob]
  | .rev .rev32h d n => .op "rev32" [.vec d "8h", .vec n "8h"]
  | .rev .rev64b d n => .op "rev64" [d.ob, n.ob]
  | .rev .rev64s d n => .op "rev64" [.vec d "4s", .vec n "4s"]
  | .perm op a d n m => .op op.name [.vec d a.name, .vec n a.name, .vec m a.name]
  | .tbl d n m => .op "tbl" [d.ob, .list n 1, m.ob]
  | .tbl8 d n m => .op "tbl" [.vec d "8b", .list n 1, .vec m "8b"]
  | .tblN x len d n m => .op (if x then "tbx" else "tbl") [d.ob, .list n len, m.ob]
  | .umull false d n m => .op "umull" [.vec d "2d", .vec n "2s", .vec m "2s"]
  | .umull true d n m => .op "umull2" [.vec d "2d", .vec n "4s", .vec m "4s"]
  | .umlal false d n m => .op "umlal" [.vec d "2d", .vec n "2s", .vec m "2s"]
  | .umlal true d n m => .op "umlal2" [.vec d "2d", .vec n "4s", .vec m "4s"]
  | .umullH false d n m => .op "umull" [.vec d "4s", .vec n "4h", .vec m "4h"]
  | .umullH true d n m => .op "umull2" [.vec d "4s", .vec n "8h", .vec m "8h"]
  | .umlalH false d n m => .op "umlal" [.vec d "4s", .vec n "4h", .vec m "4h"]
  | .umlalH true d n m => .op "umlal2" [.vec d "4s", .vec n "8h", .vec m "8h"]
  | .smull false d n m => .op "smull" [.vec d "2d", .vec n "2s", .vec m "2s"]
  | .smull true d n m => .op "smull2" [.vec d "2d", .vec n "4s", .vec m "4s"]
  | .smlal false d n m => .op "smlal" [.vec d "2d", .vec n "2s", .vec m "2s"]
  | .smlal true d n m => .op "smlal2" [.vec d "2d", .vec n "4s", .vec m "4s"]
  | .smlalH false d n m => .op "smlal" [.vec d "4s", .vec n "4h", .vec m "4h"]
  | .smlalH true d n m => .op "smlal2" [.vec d "4s", .vec n "8h", .vec m "8h"]
  | .smullE d n m i => .op "smull" [.vec d "2d", .vec n "2s", .elem m "s" i]
  | .smlalE d n m i => .op "smlal" [.vec d "2d", .vec n "2s", .elem m "s" i]
  | .uaddw false d n m => .op "uaddw" [.vec d "8h", .vec n "8h", .vec m "8b"]
  | .uaddw true d n m => .op "uaddw2" [.vec d "8h", .vec n "8h", m.ob]
  | .mul d n m => .op "mul" [.vec d "4s", .vec n "4s", .vec m "4s"]
  | .mla d n m => .op "mla" [.vec d "4s", .vec n "4s", .vec m "4s"]
  | .mls d n m => .op "mls" [.vec d "4s", .vec n "4s", .vec m "4s"]
  | .sqdmulh d n m => .op "sqdmulh" [.vec d "4s", .vec n "4s", .vec m "4s"]
  | .umin d n m => .op "umin" [.vec d "4s", .vec n "4s", .vec m "4s"]
  | .uminB d n m => .op "umin" [d.ob, n.ob, m.ob]
  | .umaxB d n m => .op "umax" [d.ob, n.ob, m.ob]
  | .mulH op d n m => .op op.name [.vec d "8h", .vec n "8h", .vec m "8h"]
  | .mulHE op d n m i => .op op.name [.vec d "8h", .vec n "8h", .elem m "h" i]
  | .pmull false d n m => .op "pmull" [.vec d "1q", .vec n "1d", .vec m "1d"]
  | .pmull true d n m => .op "pmull2" [.vec d "1q", .vec n "2d", .vec m "2d"]
  | .pmull8 false d n m => .op "pmull" [.vec d "8h", .vec n "8b", .vec m "8b"]
  | .pmull8 true d n m => .op "pmull2" [.vec d "8h", .vec n "16b", .vec m "16b"]
  | .aese d n => .op "aese" [d.ob, n.ob]
  | .aesd d n => .op "aesd" [d.ob, n.ob]
  | .aesmc d n => .op "aesmc" [d.ob, n.ob]
  | .aesimc d n => .op "aesimc" [d.ob, n.ob]
  | .sha1 op d n m => .op op.name [.scalar "q" d, .scalar "s" n, .vec m "4s"]
  | .sha1h d n => .op "sha1h" [.scalar "s" d, .scalar "s" n]
  | .sha1su0 d n m => .op "sha1su0" [.vec d "4s", .vec n "4s", .vec m "4s"]
  | .sha1su1 d n => .op "sha1su1" [.vec d "4s", .vec n "4s"]
  | .sha256h d n m => .op "sha256h" [.scalar "q" d, .scalar "q" n, .vec m "4s"]
  | .sha256h2 d n m => .op "sha256h2" [.scalar "q" d, .scalar "q" n, .vec m "4s"]
  | .sha256su0 d n => .op "sha256su0" [.vec d "4s", .vec n "4s"]
  | .sha256su1 d n m => .op "sha256su1" [.vec d "4s", .vec n "4s", .vec m "4s"]
  | .sha512h d n m => .op "sha512h" [.scalar "q" d, .scalar "q" n, .vec m "2d"]
  | .sha512h2 d n m => .op "sha512h2" [.scalar "q" d, .scalar "q" n, .vec m "2d"]
  | .sha512su0 d n => .op "sha512su0" [.vec d "2d", .vec n "2d"]
  | .sha512su1 d n m => .op "sha512su1" [.vec d "2d", .vec n "2d", .vec m "2d"]
  | .sm4e d n => .op "sm4e" [.vec d "4s", .vec n "4s"]
  | .sm4ekey d n m => .op "sm4ekey" [.vec d "4s", .vec n "4s", .vec m "4s"]
  | .sm3ss1 d n m a => .op "sm3ss1" [.vec d "4s", .vec n "4s", .vec m "4s", .vec a "4s"]
  | .sm3tt op d n m i =>
    let name := match op with
      | .tt1a => "sm3tt1a" | .tt1b => "sm3tt1b" | .tt2a => "sm3tt2a" | .tt2b => "sm3tt2b"
    .op name [.vec d "4s", .vec n "4s", .elem m "s" i]
  | .sm3partw1 d n m => .op "sm3partw1" [.vec d "4s", .vec n "4s", .vec m "4s"]
  | .sm3partw2 d n m => .op "sm3partw2" [.vec d "4s", .vec n "4s", .vec m "4s"]
  | .eor3 d n m a => .op "eor3" [d.ob, n.ob, m.ob, a.ob]
  | .bcax d n m a => .op "bcax" [d.ob, n.ob, m.ob, a.ob]
  | .rax1 d n m => .op "rax1" [.vec d "2d", .vec n "2d", .vec m "2d"]
  | .xar d n m imm => .op "xar" [.vec d "2d", .vec n "2d", .vec m "2d", .imm imm]
  | .xarS d m rot =>
    .op "xar" [.raw s!"z{d.index}.s", .raw s!"z{d.index}.s", .raw s!"z{m.index}.s", .imm rot]

def LogicOp.name : LogicOp → String
  | .and => "and" | .orr => "orr" | .eor => "eor"

/-- The probe after `sub sp, sp, #n` (see "Probes" in the module docs). -/
def probeIns : Ins := .op "ldr" [.xzr, .mem none none]

/-- Each instruction of the text of an instruction (see "Instructions"). -/
def Instr.ins : Instr → List Ins
  | .add sz d n m => [.op "add" [.gpr d sz, .gpr n sz, .gpr m sz]]
  | .sub sz d n m => [.op "sub" [.gpr d sz, .gpr n sz, .gpr m sz]]
  | .adds sz d n m => [.op "adds" [.gpr d sz, .gpr n sz, .gpr m sz]]
  | .adcs sz d n m => [.op "adcs" [.gpr d sz, .gpr n sz, .gpr m sz]]
  | .subs sz d n m => [.op "subs" [.gpr d sz, .gpr n sz, .gpr m sz]]
  | .sbcs sz d n m => [.op "sbcs" [.gpr d sz, .gpr n sz, .gpr m sz]]
  | .adc sz d n m => [.op "adc" [.gpr d sz, .gpr n sz, .gpr m sz]]
  | .sbc sz d n m => [.op "sbc" [.gpr d sz, .gpr n sz, .gpr m sz]]
  | .csel sz d n m => [.op "csel" [.gpr d sz, .gpr n sz, .gpr m sz, .cond .hs]]
  | .tst sz n m => [.op "tst" [.gpr n sz, .gpr m sz]]
  | .tstImm n bitN immr imms => [.op "tst" [n.ox, .hex (decodeBitMask bitN immr imms).toNat]]
  | .cmp n m => [.op "cmp" [n.ox, m.ox]]
  | .cmpImm n imm => [.op "cmp" [n.ox, .imm imm]]
  | .cmnImm n imm => [.op "cmn" [n.ox, .imm imm]]
  | .subsImm d n imm => [.op "subs" [d.ox, n.ox, .imm imm]]
  | .ccmp sz n imm nzcv cond => [.op "ccmp" [.gpr n sz, .imm imm, .imm nzcv, .cond cond]]
  | .ccmpR sz n m nzcv cond => [.op "ccmp" [.gpr n sz, .gpr m sz, .imm nzcv, .cond cond]]
  | .cmp32 n m => [.op "cmp" [n.ow, m.ow]]
  | .cmpImm32 n imm => [.op "cmp" [n.ow, .imm imm]]
  | .subsImm32 d n imm => [.op "subs" [d.ow, n.ow, .imm imm]]
  | .cmpImm12 sz n imm => [.op "cmp" [.gpr n sz, .wide imm 12]]
  | .subsImm12 sz d n imm => [.op "subs" [.gpr d sz, .gpr n sz, .wide imm 12]]
  | .addImm12 sz d n imm => [.op "add" [.gpr d sz, .gpr n sz, .wide imm 12]]
  | .subImm12 sz d n imm => [.op "sub" [.gpr d sz, .gpr n sz, .wide imm 12]]
  | .addShift st sz d n m sh => [.op "add" [.gpr d sz, .gpr n sz, .shift m sz st sh]]
  | .subShift st sz d n m sh => [.op "sub" [.gpr d sz, .gpr n sz, .shift m sz st sh]]
  | .neg d m => [.op "neg" [d.ox, m.ox]]
  | .neg32 d m => [.op "neg" [d.ow, m.ow]]
  | .addsShift st sz d n m sh => [.op "adds" [.gpr d sz, .gpr n sz, .shift m sz st sh]]
  | .cmpShift st sz n m sh => [.op "cmp" [.gpr n sz, .shift m sz st sh]]
  | .subsShift st sz d n m sh => [.op "subs" [.gpr d sz, .gpr n sz, .shift m sz st sh]]
  | .addZr d n => [.op "add" [d.ox, n.ox, .xzr]]
  | .subZr d n => [.op "sub" [d.ox, n.ox, .xzr]]
  | .cselc sz d n m cond => [.op "csel" [.gpr d sz, .gpr n sz, .gpr m sz, .cond cond]]
  | .cselz d n cond => [.op "csel" [d.ox, n.ox, .xzr, .cond cond]]
  | .cselZr d m cond => [.op "csel" [d.ox, .xzr, m.ox, .cond cond]]
  | .csinc sz d n m cond => [.op "csinc" [.gpr d sz, .gpr n sz, .gpr m sz, .cond cond]]
  | .csneg sz d n m cond => [.op "csneg" [.gpr d sz, .gpr n sz, .gpr m sz, .cond cond]]
  | .csinv sz d n m cond => [.op "csinv" [.gpr d sz, .gpr n sz, .gpr m sz, .cond cond]]
  | .cset d cond => [.op "cset" [d.ox, .cond cond]]
  | .adrSym d name => [.op "adrp" [d.ox, .raw name], .op "add" [d.ox, d.ox, .raw s!":lo12:{name}"]]
  | .addImm sz d n imm => [.op "add" [.gpr d sz, .gpr n sz, .imm imm]]
  | .subImm sz d n imm => [.op "sub" [.gpr d sz, .gpr n sz, .imm imm]]
  | .logic op sz d n m => [.op op.name [.gpr d sz, .gpr n sz, .gpr m sz]]
  | .logicRor op sz d n m sh => [.op op.name [.gpr d sz, .gpr n sz, .ror m sz sh]]
  | .bicRor sz d n m sh => [.op "bic" [.gpr d sz, .gpr n sz, .ror m sz sh]]
  | .logicShift op st sz d n m sh => [.op op.name [.gpr d sz, .gpr n sz, .shift m sz st sh]]
  | .bic sz d n m => [.op "bic" [.gpr d sz, .gpr n sz, .gpr m sz]]
  | .andImm d n bitN immr imms => [.op "and" [d.ox, n.ox, .hex (decodeBitMask bitN immr imms).toNat]]
  | .andImm32 d n immr imms => [.op "and" [d.ow, n.ow, .hex ((decodeBitMask 0 immr imms).setWidth 32).toNat]]
  | .andsImm d n bitN immr imms => [.op "ands" [d.ox, n.ox, .hex (decodeBitMask bitN immr imms).toNat]]
  | .orrImm d n bitN immr imms => [.op "orr" [d.ox, n.ox, .hex (decodeBitMask bitN immr imms).toNat]]
  | .orrImm32 d n immr imms => [.op "orr" [d.ow, n.ow, .hex ((decodeBitMask 0 immr imms).setWidth 32).toNat]]
  | .eorImm d n bitN immr imms => [.op "eor" [d.ox, n.ox, .hex (decodeBitMask bitN immr imms).toNat]]
  | .eorImm32 d n immr imms => [.op "eor" [d.ow, n.ow, .hex ((decodeBitMask 0 immr imms).setWidth 32).toNat]]
  | .mov32 d n => [.op "mov" [d.ow, n.ow]]
  | .mov d n => [.op "mov" [d.ox, n.ox]]
  | .movZr d => [.op "mov" [d.ox, .xzr]]
  | .movBitmask d bitN immr imms => [.op "orr" [d.ox, .xzr, .hex (decodeBitMask bitN immr imms).toNat]]
  | .ror sz d n sh => [.op "ror" [.gpr d sz, .gpr n sz, .imm sh]]
  | .extr sz d n m lsb => [.op "extr" [.gpr d sz, .gpr n sz, .gpr m sz, .imm lsb]]
  | .lsr sz d n sh => [.op "lsr" [.gpr d sz, .gpr n sz, .imm sh]]
  | .lsl sz d n sh => [.op "lsl" [.gpr d sz, .gpr n sz, .imm sh]]
  | .asr sz d n sh => [.op "asr" [.gpr d sz, .gpr n sz, .imm sh]]
  | .shiftv st sz d n m => [.op st.name [.gpr d sz, .gpr n sz, .gpr m sz]]
  | .ubfx d n lsb width => [.op "ubfx" [d.ox, n.ox, .imm lsb, .imm width]]
  | .bfxil d n lsb width => [.op "bfxil" [d.ox, n.ox, .imm lsb, .imm width]]
  | .madd sz d n m a => [.op "madd" [.gpr d sz, .gpr n sz, .gpr m sz, .gpr a sz]]
  | .mul sz d n m => [.op "mul" [.gpr d sz, .gpr n sz, .gpr m sz]]
  | .umulh d n m => [.op "umulh" [d.ox, n.ox, m.ox]]
  | .smulh d n m => [.op "smulh" [d.ox, n.ox, m.ox]]
  | .umaddl d n m a => [.op "umaddl" [d.ox, n.ow, m.ow, a.ox]]
  | .umull d n m => [.op "umull" [d.ox, n.ow, m.ow]]
  | .clz sz d n => [.op "clz" [.gpr d sz, .gpr n sz]]
  | .rbit sz d n => [.op "rbit" [.gpr d sz, .gpr n sz]]
  | .rev32 d n => [.op "rev" [d.ow, n.ow]]
  | .rev d n => [.op "rev" [d.ox, n.ox]]
  | .movz sz d imm hw => [.op "movz" [.gpr d sz, .wide imm.toNat (16 * hw)]]
  | .movn sz d imm hw => [.op "movn" [.gpr d sz, .wide imm.toNat (16 * hw)]]
  | .movk sz d imm hw => [.op "movk" [.gpr d sz, .wide imm.toNat (16 * hw)]]
  | .ldr sz t n off => [.op "ldr" [.gpr t sz, .at n off]]
  | .str sz t n off => [.op "str" [.gpr t sz, .at n off]]
  | .ldrb t n off => [.op "ldrb" [t.ow, .at n off]]
  | .strb t n off => [.op "strb" [t.ow, .at n off]]
  | .ldrh t n off => [.op "ldrh" [t.ow, .at n off]]
  | .strh t n off => [.op "strh" [t.ow, .at n off]]
  | .ldurh t n imm9 => [.op "ldurh" [t.ow, .mem (some n) (some imm9.toInt)]]
  | .ldur ms t n imm9 => [.op ("ldur" ++ ms.suffix) [.gpr t ms.reg, .mem (some n) (some imm9.toInt)]]
  | .stur ms t n imm9 => [.op ("stur" ++ ms.suffix) [.gpr t ms.reg, .mem (some n) (some imm9.toInt)]]
  | .ldrR ms t n m scaled =>
    [.op ("ldr" ++ ms.suffix) [.gpr t ms.reg, .memR n m (if scaled then some ms.log else none)]]
  | .strR ms t n m scaled =>
    [.op ("str" ++ ms.suffix) [.gpr t ms.reg, .memR n m (if scaled then some ms.log else none)]]
  | .ldrsh t n off => [.op "ldrsh" [t.ox, .at n off]]
  | .ldrshR t n m => [.op "ldrsh" [t.ox, .memR n m (some 1)]]
  | .ldrPost ms t n off => [.op ("ldr" ++ ms.suffix) [.gpr t ms.reg, .memPost n off]]
  | .strPost ms t n off => [.op ("str" ++ ms.suffix) [.gpr t ms.reg, .memPost n off]]
  | .ldp t1 t2 n off => [.op "ldp" [t1.ox, t2.ox, .at n off]]
  | .ldp32 t1 t2 n off => [.op "ldp" [t1.ow, t2.ow, .at n off]]
  | .ldpPost t1 t2 n off => [.op "ldp" [t1.ox, t2.ox, .memPost n off]]
  | .stp t1 t2 n off => [.op "stp" [t1.ox, t2.ox, .at n off]]
  | .stp32 t1 t2 n off => [.op "stp" [t1.ow, t2.ow, .at n off]]
  | .strz n off => [.op "str" [.xzr, .at n off]]
  | .stpz n off => [.op "stp" [.xzr, .xzr, .at n off]]
  | .blr n => [.op "blr" [n.ox]]
  | .push r => [.raw s!"str {r.name .x}, [sp, #-16]!"]
  | .pop r => [.raw s!"ldr {r.name .x}, [sp], #16"]
  | .pushPair t1 t2 bytes => [.raw s!"stp {t1.name .x}, {t2.name .x}, [sp, #-{bytes}]!"]
  | .popPair t1 t2 bytes => [.raw s!"ldp {t1.name .x}, {t2.name .x}, [sp], #{bytes}"]
  | .strLrPre bytes => [.raw s!"str x30, [sp, #-{bytes}]!"]
  | .ldrLrPost bytes => [.raw s!"ldr x30, [sp], #{bytes}"]
  | .sturFp => [.raw "stur x29, [sp, #-8]"]
  | .ldurFp => [.raw "ldur x29, [sp, #-8]"]
  | .addSp d imm => [.op "add" [d.ox, .sp, .imm imm]]
  | .subSp d imm => [.op "sub" [d.ox, .sp, .imm imm]]
  | .alloc bytes => (frameSteps probeStep bytes).flatMap fun b => [.op "sub" [.sp, .sp, .imm b], probeIns]
  | .free bytes => (freeParts bytes).map fun b => .op "add" [.sp, .sp, .imm b]
  | .allocDyn r tmp _ =>
    let t := tmp.name .x
    List.map .raw [s!"mov {t}, sp", s!"sub {t}, {t}, {r.name .x}", s!"add {t}, {t}, #{probeStep - 16}",
      "b 5f", "4:", s!"sub sp, sp, #{probeStep}", "ldr xzr, [sp]", "5:", s!"cmp sp, {t}", "b.hi 4b",
      s!"sub sp, {t}, #{probeStep}", s!"add {t}, sp, {r.name .x}", s!"add {t}, {t}, #16",
      s!"str {t}, [sp]"]
  | .freeDyn tmp => [.raw s!"ldr {tmp.name .x}, [sp]", .raw s!"mov sp, {tmp.name .x}"]
  | .ldrSp t off => [.op "ldr" [t.ox, .mem none (some off)]]
  | .ldrSp32 t off => [.op "ldr" [t.ow, .mem none (some off)]]
  | .ldrbSp t off => [.op "ldrb" [t.ow, .mem none (some off)]]
  | .ldpSp t1 t2 off => [.op "ldp" [t1.ox, t2.ox, .mem none (some off)]]
  | .strSp t off => [.op "str" [t.ox, .mem none (some off)]]
  | .strSp32 t off => [.op "str" [t.ow, .mem none (some off)]]
  | .strbSp t off => [.op "strb" [t.ow, .mem none (some off)]]
  | .vop op => [op.insn]
  | .ldrq t n off => [.op "ldr" [.q t, .at n off]]
  | .ldurq t n imm9 => [.op "ldur" [.q t, .mem (some n) (some imm9.toInt)]]
  | .sturq t n imm9 => [.op "stur" [.q t, .mem (some n) (some imm9.toInt)]]
  | .ldrd t n off => [.op "ldr" [.scalar "d" t, .at n off]]
  | .ldrdPost t n off => [.op "ldr" [.scalar "d" t, .memPost n off]]
  | .ldrdR t n m scaled => [.op "ldr" [.scalar "d" t, .memR n m (if scaled then some 3 else none)]]
  | .strdR t n m scaled => [.op "str" [.scalar "d" t, .memR n m (if scaled then some 3 else none)]]
  | .strdZr t n => [.op "str" [.scalar "d" t, .raw s!"[{n.name .x}, xzr]"]]
  | .ldrqTbl t n off .. => [.op "ldr" [.q t, .at n off]]
  | .ldrTbl sz t n off .. => [.op "ldr" [.gpr t sz, .at n off]]
  | .strq t n off => [.op "str" [.q t, .at n off]]
  | .ldpq t1 t2 n off => [.op "ldp" [.q t1, .q t2, .at n off]]
  | .stpq t1 t2 n off => [.op "stp" [.q t1, .q t2, .at n off]]
  | .ldpqPost t1 t2 n off => [.op "ldp" [.q t1, .q t2, .memPost n off]]
  | .stpqPost t1 t2 n off => [.op "stp" [.q t1, .q t2, .memPost n off]]
  | .ld1Post t n => [.op "ld1" [.list t 1, .memPost n 16]]
  | .ld1 t n => [.op "ld1" [.list t 1, .mem (some n) none]]
  | .ld1PostR t n m => [.op "ld1" [.list t 1, .memPostR n m]]
  | .ld1x4 t n => [.op "ld1" [.list t 4, .mem (some n) none]]
  | .ld1x4Post t n => [.op "ld1" [.list t 4, .memPost n 64]]
  | .ld1rPost t n => [.op "ld1r" [.raw ("{" ++ t.arr "8h" ++ "}"), .memPost n 2]]
  | .st1 t n => [.op "st1" [.list t 1, .mem (some n) none]]
  | .st1Post t n => [.op "st1" [.list t 1, .memPost n 16]]
  | .st1PostR t n m => [.op "st1" [.list t 1, .memPostR n m]]
  | .st1x4 t n => [.op "st1" [.list t 4, .mem (some n) none]]
  | .st1x4Post t n => [.op "st1" [.list t 4, .memPost n 64]]
  | .umov .w d n i => [.op "umov" [d.ow, .elem n "s" i]]
  | .umov .x d n i => [.op "umov" [d.ox, .elem n "d" i]]
  | .umovH d n i => [.op "umov" [d.ow, .elem n "h" i]]
  | .umovB d n i => [.op "umov" [d.ow, .elem n "b" i]]
  | .fmovDX d n => [.op "fmov" [.scalar "d" d, n.ox]]
  | .fmovXD d n => [.op "fmov" [d.ox, .scalar "d" n]]
  | .fmovSW d n => [.op "fmov" [.scalar "s" d, n.ow]]
  | .fmovWS d n => [.op "fmov" [d.ow, .scalar "s" n]]
  | .mrsDit t => [.raw s!"mrs {t.name .x}, DIT"]
  | .msrDitImm on => [.raw s!"msr DIT, #{on.toNat}"]
  | .barrier .dsbSy => [.op "dsb" [.raw "sy"]]
  | .barrier .isb => [.op "isb" []]
  | .barrier .sb => [.op "sb" []]
  | .align k => [.raw s!".p2align {k}"]

/-- The text of an instruction, in Arm's syntax: a line for each instruction
of `Instr.ins`. -/
def Instr.asm (i : Instr) : List String := i.ins.map Ins.text

/-- Whether a line of an instruction's text is a label or a branch, which
only `allocDyn`'s loop has: text, with no word (`Instr.encode`), which the
assembler lays out (as `Printer.lower`'s, with labels of their own, `4` and
`5`). -/
def Instr.textOnly (t : String) : Bool :=
  t.endsWith ":" || t.startsWith "b " || t.startsWith "b."

/-- The lines of an instruction: each of its instructions' text (`asm`) as a
comment, then that instruction's word (`encode`), but a label or branch
(`textOnly`), its text; its text if it has no encoding (`align`, `adrSym`,
printed by `symLines`, or an instruction that `unencodable` reports, which
the emitter refuses). -/
def Instr.code (i : Instr) : List String :=
  match i.encode with
  | some ws => go i.asm ws
  | none => i.asm
where
  go : List String → List Nat → List String
    | [], _ => []
    | t :: ts, ws =>
      if Instr.textOnly t then t :: go ts ws
      else match ws with
        | w :: ws => s!"// {t}" :: instLine w :: go ts ws
        | [] => [t]

def printer : Printer isa where
  instr i := i.code.map .text
  branch c l := match c with
    | .zero sz r => [.text s!"cbz {r.name sz}, {l}"]
    | .nonzero sz r => [.text s!"cbnz {r.name sz}, {l}"]
    | .bitClear r b => [.text s!"tbz {r.name .x}, #{b}, {l}"]
    | .bitSet r b => [.text s!"tbnz {r.name .x}, #{b}, {l}"]
    | .eq => [.text s!"b.eq {l}"]
    | .ne => [.text s!"b.ne {l}"]
    | .hs => [.text s!"b.hs {l}"]
    | .lo => [.text s!"b.lo {l}"]
    | .mi => [.text s!"b.mi {l}"]
    | .pl => [.text s!"b.pl {l}"]
    | .hi => [.text s!"b.hi {l}"]
    | .ls => [.text s!"b.ls {l}"]
    | .ge => [.text s!"b.ge {l}"]
    | .lt => [.text s!"b.lt {l}"]
    | .gt => [.text s!"b.gt {l}"]
    | .le => [.text s!"b.le {l}"]
  jump l := s!"b {l}"
  ret := [.text "// ret", .text (instLine retWord)]
  call := "bl"
  -- The static's page and offset, in the syntax of the object format
  -- (`TCB/Rust.lean`); `asm` gives ELF's, for reading.
  symLines
    | .adrSym d name => some [.sym s!"adrp {d.name .x}, " .page name,
        .sym s!"add {d.name .x}, {d.name .x}, " .pageOff name]
    | _ => none
  tables
    | .ldrqTbl _ _ _ name ws => [(name, ws)]
    | .ldrTbl _ _ _ _ name ws => [(name, ws)]
    | _ => []
  /- Every function starts on a 64-byte boundary, a cache line, and so on
  the 32-byte boundaries the Arm Neoverse N1 Software Optimization Guide
  (§4.8, "Branch instruction alignment") recommends for subroutine entry
  points, for the fetch after the branch to them. So where a function's
  code, and its loops, lie relative to the fetch blocks and cache lines is
  fixed by the function alone: a change to other code cannot move them,
  and with them its performance. -/
  funcAlign := [".p2align 6"]
  unencodable
    | .align k =>
      if k ∈ [4, 5, 6] then none else some s!"`.p2align {k}`: only 4, 5 and 6 are allowed"
    | .adrSym .. => none
    | .strLrPre _ | .ldrLrPost _ | .sturFp | .ldurFp =>
      some "it is of Go's frames, which keep a word below the stack pointer, where only Go leaves it alone"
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
  -- `aarch64_be` targets are big-endian, and ILP32 ones (`aarch64-unknown-linux-gnu_ilp32`)
  -- have 32-bit pointers. The model's baseline includes AdvSIMD (NEON: see
  -- `Instr.requires`), which `aarch64-unknown-none-softfloat` turns off.
  rustCfg := "all(target_arch = \"aarch64\", target_endian = \"little\", \
    target_pointer_width = \"64\", target_feature = \"neon\")"
  rustAbi := "C"
  argAreaDoc ws := if ws.length - argRegs.length = 0 then none else
    some ("the arguments on the stack", false)
  reservedDoc n := if n = 0 then none else some s!"the {n} bytes of stack below the stack pointer"
  callBytes := 0
  frameBytes
    | .push _ => 16
    | .pushPair _ _ bytes | .alloc bytes | .strLrPre bytes => bytes
    | .sturFp => 8
    | .allocDyn _ _ max => max + 16
    | _ => 0
  frameAccesses
    | .push _ | .pushPair .. | .strLrPre _ | .sturFp => [0]
    | .alloc bytes => stepOffsets (frameSteps probeStep bytes)
    | .allocDyn _ _ max => stepOffsets (loopSteps probeStep (max + 16))
    | _ => []

end VG.AArch64
