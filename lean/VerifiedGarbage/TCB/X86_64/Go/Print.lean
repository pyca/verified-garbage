module

public import VerifiedGarbage.TCB.X86_64.Print
public import VerifiedGarbage.TCB.X86_64.Go.Target

/-!
# Go (Plan 9) assembly printer for the x86-64 model

**Trusted.** Prints the x86-64 model's code for Go's assembler on
`GOARCH=amd64` (`go tool asm`; "A Quick Guide to Go's Assembler",
https://go.dev/doc/asm, and `cmd/internal/obj/x86`). As the System V printer
(`TCB/X86_64/Print.lean`) gives each straight-line instruction as its machine
code (`TCB/X86_64/Encode.lean`), it prints each as the bytes of that code,
`BYTE $<byte>; …`, which the assembler only copies, followed by a comment
with the instruction's text (`Instr.asm`): so the code Go runs is, byte for
byte, the code the Rust crate has, and no Go mnemonic or operand order
stands between the model and the machine. Only what the assembler must see
is printed as Go instructions:

* the frames: `push` and `pop` as `PUSHQ` and `POPQ`, and `subRsp` and
  `addRsp` as `ADJSP`, which the assembler records in the function's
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
* the return, `RET`.

The printer is partial, and the emitter refuses code with an instruction it
refuses (`Printer.unencodable`): what the System V printer refuses, and a
call through a register or memory (`callr`, `callm`), whose stack the
linker would not count and which no Go stub needs (they refuse tables of
functions).
-/

@[expose] public section

namespace VG.X86_64

/-- Go's name of a general-purpose register. -/
def Reg.go : Reg → String
  | .rax => "AX" | .rcx => "CX" | .rdx => "DX" | .rbx => "BX"
  | .rsp => "SP" | .rbp => "BP" | .rsi => "SI" | .rdi => "DI"
  | .r8 => "R8" | .r9 => "R9" | .r10 => "R10" | .r11 => "R11"
  | .r12 => "R12" | .r13 => "R13" | .r14 => "R14" | .r15 => "R15"

end VG.X86_64

namespace VG.X86_64Go

open VG.X86_64

/-- `0x` and the two hexadecimal digits of a byte. -/
def hexByte (b : Nat) : String :=
  let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  "0x" ++ String.ofList [d (b / 16 % 16), d (b % 16)]

/-- The bytes `bs` of an instruction whose text is `t`, as Go's assembler
copies them: `BYTE $0x48; BYTE $0x89; BYTE $0xd8 // mov rax, rbx`. -/
def bytesLine (t : String) (bs : List Nat) : String :=
  "; ".intercalate (bs.map fun b => s!"BYTE ${hexByte b}") ++ s!"\t// {t}"

/-- The Go instructions of a frame's push or pop, which the assembler must
see (see the module docs), one for each instruction of its text
(`Instr.asm`); `none` for every other instruction. -/
def frameGo : Instr → Option (List String)
  | .push rs => some (rs.map fun r => s!"PUSHQ {r.go}")
  | .pop r k => some (List.replicate k s!"POPQ {r.go}")
  | .subRsp bytes => some [s!"ADJSP ${bytes}"]
  | .addRsp bytes => some [s!"ADJSP $-{bytes}"]
  | _ => none

/-- The lines of an instruction: a frame's as Go instructions (`frameGo`),
and otherwise each instruction of its encoding as its bytes (`bytesLine`);
each a `Line.code` with the bytes of the model's encoding (`Instr.encode`).
An instruction with no encoding is its text, which the emitter refuses
(`unencodable`), but `leaSym`, which `symLines` prints. -/
def Instr.goCode (i : Instr) : List Line :=
  match i.encode with
  | none => i.asm.map .text
  | some bs =>
    match frameGo i with
    | some gs => if gs.length == bs.length then (gs.zip bs).map fun (g, b) => .code g b
      else i.asm.map .text
    | none => if i.asm.length == bs.length then (i.asm.zip bs).map fun (t, b) => .code (bytesLine t b) b
      else i.asm.map .text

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
    -- A tail jump's (`Code.tail`): `JMP <name><>(SB)`, which the emitter
    -- writes from the symbol, as a call.
    | .jmpSym name _ => some [.jump "JMP" name]
    | _ => none
  tables := X86_64.printer.tables
  -- Go aligns the function with `PCALIGN` at its start, which the emitter writes.
  funcAlign := []
  mcdt := Instr.mcdt
  mcdtGuard := Instr.mcdtGuard
  unencodable i := X86_64.printer.unencodable i <|>
    match i with
    | .leaSym .. | .jmpSym .. => none
    | .callr _ | .callm _ => some "it calls through a register or memory, which no Go stub needs"
    | _ => (Instr.goCode i).findSome? fun
      | .text t => some s!"the Go printer cannot write `{t}`"
      | _ => none

/-- What the emitter needs of the target (`Emitter`): the System V one's, but
its printer. The Rust `cfg` and ABI string are not used: the Go emitter
(`TCB/Go.lean`) writes Go. -/
def emitter : Emitter isa := { X86_64.emitter with printer := printer }

end VG.X86_64Go
