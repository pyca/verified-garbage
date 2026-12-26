module

public import VerifiedGarbage.TCB.RISCV64.Encode
public import VerifiedGarbage.TCB.Print
public import VerifiedGarbage.TCB.RISCV64.Target

/-!
# Printer for the 64-bit RISC-V model

**Trusted.** Emits the GNU/LLVM assembler syntax used by Rust's
`asm!`/`naked_asm!` on RISC-V.

Each straight-line instruction, and the return, is printed as its machine
code (`Encode.lean`), a line of the bytes of each base instruction with its
text (`Line.code`): the emitter writes the bytes in the module's code and
the text in its assembly file (`Rust.template`, `Rust.assembly`), so the
assembler only copies the bytes. The text
(`Instr.asm`) is the base instruction the model's semantics describes, with
registers written by their ABI names (`a0`, `sp`, `zero`); a frame of 2048
bytes or more (`alloc`, `free`) is its `addi`s (`allocAddis`, `freeAddis`,
see `push` in `Isa.lean`).

## Probes

After it moves the stack pointer, an `alloc` loads the lowest doubleword of its
frame into `zero` (`ld zero, 0(sp)`); a frame of more than `probeStep` bytes is
the `addi`s and a load for each of its steps (`frameSteps probeStep`), so that
the stack it takes is accessed as it takes it, at most a page below what was
before, and frames that nest, in one function or across calls, never reach
past the guard page below the stack before an access faults in it
(`Rust.checkProbes`). The model has no such load, which it would not see: it
changes no memory, and no register, since `zero` discards it (RV32I, "Load and
Store Instructions": "Loads with a destination of `x0` must still raise any
exceptions and cause any other side effects even though the load value is
discarded"; stack memory has no other side effects); its address is `sp`'s,
which is public, and in the frame, which is writable.

`allocDyn r tmp max`, whose frame's size is in `r`, is a loop: it moves `sp`
down `loopStep` bytes and probes there, as `alloc` does, while it is more
than that above the frame's bottom (`loopSteps`), then moves it to the
bottom and stores the back chain there, which accesses the stack at the stack
pointer it leaves. Its branches and labels (`4` and `5`, which
`Printer.lower`'s never are) are text, as the structured code's are.

The branches (`beqz`, `bnez`, `beq`, `bne`, `bltu`, `bgeu`), the jump (`j`)
and `call`, whose bytes depend on where their target is, are printed as
text for the assembler and linker to lay out, as is `lla` (see `Isa.lean`),
whose operand is the static's symbol (`SymPart.bare`), which the assembler
expands to `auipc` and `addi` with their relocations. `call` and the
branches on zero are pseudoinstructions of one instruction each, but for
`call`'s `auipc` and `jalr` (see `Isa.lean`).

`align k` (`Isa.lean`) prints as `.p2align k`, which the assembler fills, in
a code section, with NOPs (the GNU assembler's `.p2align`: "In a text
section the fill is a no-op instruction"; on RISC-V `nop`, `addi x0, x0,
0`, and with the C extension `c.nop`). So where the code before it falls
through, the padding is executed, and `align` is a NOP in the model: RV32I,
"NOP Instruction": "The NOP instruction does not change any architecturally
visible state, except for advancing the pc and incrementing any applicable
performance counters"; RVC, "NOP Instruction": "C.NOP is a CI-format
instruction that does not change any user-visible state, except for
advancing the pc and incrementing any applicable performance counters".
`nop` is in RV64I, and the assembler uses `c.nop` only where the C
extension is enabled, as it is in every function (`.option arch, +m, +c`),
so `align` requires no feature beyond what the target already has. Every
function starts on a 64-byte boundary (`funcAlign`), so `align k` places
what follows it at a fixed offset in a cache line, whatever code precedes
the function. The printer refuses any `k` but 4, 5 and 6 (16-, 32- and
64-byte boundaries), as AArch64's, ARMv7's and x86's do: padding to more
than a function's own 64-byte alignment would not align anything relative
to it.
-/

@[expose] public section

namespace VG.RISCV64

def Reg.name : Reg → String
  | .ra => "ra" | .t0 => "t0" | .t1 => "t1" | .t2 => "t2" | .s0 => "s0" | .s1 => "s1"
  | .a0 => "a0" | .a1 => "a1" | .a2 => "a2" | .a3 => "a3" | .a4 => "a4" | .a5 => "a5"
  | .a6 => "a6" | .a7 => "a7" | .s2 => "s2" | .s3 => "s3" | .s4 => "s4" | .s5 => "s5"
  | .s6 => "s6" | .s7 => "s7" | .s8 => "s8" | .s9 => "s9" | .s10 => "s10" | .s11 => "s11"
  | .t3 => "t3" | .t4 => "t4" | .t5 => "t5" | .t6 => "t6"

def LogicOp.name : LogicOp → String
  | .and => "and" | .or => "or" | .xor => "xor"

def ShiftOp.name : ShiftOp → String
  | .sll => "sll" | .srl => "srl" | .sra => "sra"

/-- The mnemonic of a load: zero-extending. -/
def Width.load : Width → String
  | .b => "lbu" | .h => "lhu" | .w => "lwu" | .d => "ld"

def Width.store : Width → String
  | .b => "sb" | .h => "sh" | .w => "sw" | .d => "sd"

def Instr.asm : Instr → List String
  | .add d n m => [s!"add {d.name}, {n.name}, {m.name}"]
  | .sub d n m => [s!"sub {d.name}, {n.name}, {m.name}"]
  | .addw d n m => [s!"addw {d.name}, {n.name}, {m.name}"]
  | .subw d n m => [s!"subw {d.name}, {n.name}, {m.name}"]
  | .sltu d n m => [s!"sltu {d.name}, {n.name}, {m.name}"]
  | .mul d n m => [s!"mul {d.name}, {n.name}, {m.name}"]
  | .mulhu d n m => [s!"mulhu {d.name}, {n.name}, {m.name}"]
  | .logic op d n m => [s!"{op.name} {d.name}, {n.name}, {m.name}"]
  | .addi d n imm => [s!"addi {d.name}, {n.name}, {imm}"]
  | .addiw d n imm => [s!"addiw {d.name}, {n.name}, {imm}"]
  | .logicImm op d n imm => [s!"{op.name}i {d.name}, {n.name}, {imm}"]
  | .li d imm => [s!"addi {d.name}, zero, {imm}"]
  | .lui d imm => [s!"lui {d.name}, {imm.toNat}"]
  | .shift op .d d n sh => [s!"{op.name}i {d.name}, {n.name}, {sh}"]
  | .shift op .w d n sh => [s!"{op.name}iw {d.name}, {n.name}, {sh}"]
  | .shiftReg op .d d n m => [s!"{op.name} {d.name}, {n.name}, {m.name}"]
  | .shiftReg op .w d n m => [s!"{op.name}w {d.name}, {n.name}, {m.name}"]
  | .load wd t n off => [s!"{wd.load} {t.name}, {off}({n.name})"]
  | .store wd t n off => [s!"{wd.store} {t.name}, {off}({n.name})"]
  | .push r => ["addi sp, sp, -16", s!"sd {r.name}, 8(sp)"]
  | .pop r => [s!"ld {r.name}, 8(sp)", "addi sp, sp, 16"]
  | .pushRa r => ["addi sp, sp, -16", "sd ra, 8(sp)", s!"sd {r.name}, 0(sp)"]
  | .popRa r => [s!"ld {r.name}, 0(sp)", "ld ra, 8(sp)", "addi sp, sp, 16"]
  | .alloc bytes => (frameSteps probeStep bytes).flatMap fun b =>
    (allocAddis b).map (fun i => s!"addi sp, sp, {i}") ++ ["ld zero, 0(sp)"]
  | .free bytes => (freeAddis bytes).map fun i => s!"addi sp, sp, {i}"
  | .allocDyn r tmp _ => [s!"sub {tmp.name}, sp, {r.name}", s!"addi {tmp.name}, {tmp.name}, {loopStep - 16}",
      "4:", s!"bgeu {tmp.name}, sp, 5f", s!"addi sp, sp, -{loopStep}", "ld zero, 0(sp)", "j 4b", "5:",
      s!"addi sp, {tmp.name}, -{loopStep}", s!"add {tmp.name}, sp, {r.name}",
      s!"addi {tmp.name}, {tmp.name}, 16", s!"sd {tmp.name}, 0(sp)"]
  | .freeDyn => ["ld sp, 0(sp)"]
  | .addSp d imm => [s!"addi {d.name}, sp, {imm}"]
  | .lla d name => [s!"lla {d.name}, {name}"]
  | .jalr n => [s!"jalr ra, 0({n.name})"]
  | .align k => [s!".p2align {k}"]

/-- Whether a line of an instruction's text is a label or a branch, which
only `allocDyn`'s loop has: text, with no word (`Instr.encode`), which the
assembler lays out (as `Printer.lower`'s, with labels of their own, `4` and
`5`). -/
def Instr.textOnly (t : String) : Bool :=
  t.endsWith ":" || t.startsWith "j " || t.startsWith "bgeu "

/-- The lines of an instruction: each of its base instructions' text
(`asm`) with the bytes of that instruction's word (`encode`, `insnBytes`),
a `Line.code`, but a label or branch (`textOnly`), its text; its text if it
has no encoding (`align`, `lla`, printed by `symLines`, or an instruction
that `unencodable` reports, which the emitter refuses). -/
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
        | w :: ws => .code t (insnBytes w) :: go ts ws
        | [] => [.text t]

/-- Why `i` has no encoding (`encode`): an operand that does not fit its
field, or a text of another number of instructions than its words; `none`
for `lla`, which is text, and for `align` with `k` 4, 5 or 6, the only ones
printed. -/
def Instr.unencodable : Instr → Option String
  | .lla .. => none
  | .align k => if k ∈ [4, 5, 6] then none else some s!"`.p2align {k}`: only 4, 5 and 6 are allowed"
  | i => match i.encode with
    | none => some "an operand does not fit its field"
    | some ws => if (i.asm.filter (!Instr.textOnly ·)).length == ws.length then none
      else some "its text and its encoding have different numbers of instructions"

def Cond.asm (c : Cond) (l : String) : String :=
  match c with
  | .zero r => s!"beqz {r.name}, {l}"
  | .nonzero r => s!"bnez {r.name}, {l}"
  | .eq a b => s!"beq {a.name}, {b.name}, {l}"
  | .ne a b => s!"bne {a.name}, {b.name}, {l}"
  | .ltu a b => s!"bltu {a.name}, {b.name}, {l}"
  | .geu a b => s!"bgeu {a.name}, {b.name}, {l}"

def printer : Printer isa where
  instr := Instr.code
  branch c l := [.text (c.asm l)]
  jump l := s!"j {l}"
  ret := [.code "ret" (insnBytes retWord)]
  call := "call"
  symLines
    | .lla d name => some [.sym s!"lla {d.name}, " .bare name]
    | _ => none
  /- Every function starts on a 64-byte boundary, a cache line, as on
  AArch64, x86 and x86-64. So where a function's code, and its loops, lie
  relative to the fetch blocks and cache lines is fixed by the function
  alone: a change to other code cannot move them, and with them its
  performance. On the riscv64 benchmark runner, moving the whole library by
  8 bytes made identical ECDH code up to 4.5% slower or faster. -/
  funcAlign := [".p2align 6"]
  unencodable := Instr.unencodable

/-- What the emitter needs of the target (`Emitter`): its printer, its Rust `cfg`
and ABI string, and how documentation names its calling convention's
argument area and reserved memory (`abi`'s `argArea` and `reserved`). Every
artifact of the target is emitted with it (`Emit.driver`). -/
def emitter : Emitter isa where
  printer := printer
  rustCfg := "all(target_arch = \"riscv64\", target_endian = \"little\", target_feature = \"m\", \
    target_feature = \"c\")"
  rustAbi := "C"
  argAreaDoc ws := if ws.length - argRegs.length = 0 then none else
    some ("the arguments on the stack", false)
  reservedDoc n := if n = 0 then none else some s!"the {n} bytes of stack below the stack pointer"
  callBytes := 0
  frameBytes
    | .push _ | .pushRa _ => 16
    | .alloc bytes => bytes
    | .allocDyn _ _ max => max + 16
    | _ => 0
  frameAccesses
    | .push _ => [8]
    | .pushRa _ => [8, 0]
    | .alloc bytes => stepOffsets (frameSteps probeStep bytes)
    | .allocDyn _ _ max => stepOffsets (loopSteps loopStep (max + 16))
    | _ => []

end VG.RISCV64
