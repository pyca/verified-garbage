module

public import VerifiedGarbage.TCB.X86_64.Print
public import VerifiedGarbage.TCB.X86_64.Go.Target

/-!
# Go (Plan 9) syntax of the x86-64 printer's text

**Trusted.** The Go target prints the x86-64 model's instructions with the
System V printer (`TCB/X86_64/Print.lean`, `Instr.asm`), whose Intel-syntax
text it rewrites into the syntax of Go's assembler for `GOARCH=amd64`
(`go tool asm`; "A Quick Guide to Go's Assembler", https://go.dev/doc/asm,
and the instruction names of `cmd/internal/obj/x86`), which encodes it, as
the assemblers of the targets printed as text do. The rewriting knows
operands and a few rules, not instructions:

* operands in reverse, an immediate first (`$n`), but for `CMP`, whose
  operands keep Intel's order;
* registers by Go's names (`AX`, …, `R15` at every width, `X0`–`X31`,
  `Y…`, `Z…`, `K1`), memory operands as `disp(base)(index*scale)`;
* a general-purpose instruction's operand size as its mnemonic's suffix (`Q`,
  `L`, `W`, `B`), with Go's names of `movzx` (`MOVBLZX`, …), `cmovcc`
  (`CMOVQEQ`, …), `shld` (`SHLQ`), three-operand `imul` (`IMUL3Q`) and the
  stack pointer's adjustment (`ADJSP`, which the assembler records in the
  function's stack-pointer table, `TCB/X86_64/Go/Target.lean`);
* the legacy SSE instructions Go names otherwise (`goSse`: `MOVOU`, `PADDL`,
  …), and an AVX-512 mask (`{k1}`) as an operand before the destination,
  zeroing (`{z}`) as the suffix `.Z`.

Text it cannot rewrite (a broadcast, a register or operand it does not
know) is refused by the emitter (`Printer.unencodable`), as is what the
System V printer refuses; a name Go's assembler does not know fails the
build of the package.

Branches and calls are text for the assembler to lay out. Labels are Go
labels, local to their `TEXT` (`L20`, … for the structured code's `20:`, …,
`TCB/Print.lean`); a call is of a file-local function (`CALL name<>(SB)`).
The address of a table of constants (`leaSym`) is `LEAQ name<>(SB), reg`,
of a file-local symbol, which `-dynlink` does not route through `R15` and
the GOT (`TCB/X86_64/Go/Target.lean`).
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

/-- Each general-purpose register's Intel names (`Reg.name`, `name32`,
`name16`, `name8`), with its Go name and the width each name reads. -/
def gprNames : List (String × String × Nat) :=
  ([.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
    .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] : List Reg).flatMap fun r =>
    [(r.name, r.go, 64), (r.name32, r.go, 32), (r.name16, r.go, 16), (r.name8, r.go, 8)]

/-- An operand of the System V printer's text, in Go's syntax: a
general-purpose register or memory of a width, which sizes the mnemonic;
another register; or an immediate. -/
inductive Opnd where
  | gpr (go : String) (w : Nat)
  | mem (go : String) (w : Nat)
  | other (go : String)
  | imm (go : String)

def Opnd.go : Opnd → String
  | .gpr g _ | .mem g _ | .other g | .imm g => g

/-- The width of an operand that sizes a general-purpose instruction. -/
def Opnd.width : Opnd → Option Nat
  | .gpr _ w | .mem _ w => some w
  | _ => none

/-- `[base+index*scale+disp]` (`MemOp.addr`) as `disp(BASE)(INDEX*scale)`. -/
def memGo (a : String) : Option String := do
  let terms := (a.replace "-" "+-").splitOn "+" |>.filter (!·.isEmpty)
  let reg (n : String) : Option String := (gprNames.find? (·.1 == n)).map (·.2.1)
  let (base, idx, disp) ← terms.foldlM (init := ((none : Option String), (none : Option String), (0 : Int)))
    fun (b, i, d) t =>
      match t.splitOn "*" with
      | [r, sc] => do
        let g ← reg r
        if i.isSome || !(["1", "2", "4", "8"].contains sc) then none
        else some (b, some s!"({g}*{sc})", d)
      | _ => match t.toInt? with
        | some v => some (b, i, d + v)
        | none => do
          let g ← reg t
          if b.isSome then none else some (some g, i, d)
  let base ← base
  return s!"{if disp == 0 then "" else toString disp}({base}){idx.getD ""}"

/-- An operand of the text (without its AVX-512 decorations). -/
def opnd (s : String) : Option Opnd :=
  let ptrs : List (String × Nat) := [("BYTE", 8), ("WORD", 16), ("DWORD", 32), ("QWORD", 64),
    ("XMMWORD", 128), ("YMMWORD", 256), ("ZMMWORD", 512)]
  match s.splitOn " PTR [" with
  | [sz, a] => do
    let w ← ptrs.lookup sz
    unless a.endsWith "]" do none
    return .mem (← memGo (a.dropEnd 1).toString) w
  | _ =>
    match gprNames.find? (·.1 == s) with
    | some (_, g, w) => some (.gpr g w)
    | none =>
      let vec (p g : String) : Option Opnd :=
        if s.startsWith p && (s.drop p.length).toString.toNat?.isSome then
          some (.other (g ++ (s.drop p.length).toString)) else none
      match vec "xmm" "X" <|> vec "ymm" "Y" <|> vec "zmm" "Z" <|> vec "k" "K" with
      | some o => some o
      | none => s.toInt?.map fun v => .imm s!"${v}"

/-- Go's suffix of an operand size. -/
def sizeSuffix : Nat → Option String
  | 8 => some "B" | 16 => some "W" | 32 => some "L" | 64 => some "Q" | _ => none

/-- The general-purpose instructions, whose Go mnemonic is the Intel one,
in uppercase, and the operand size (`sizeSuffix`). -/
def sized : List String :=
  ["mov", "add", "adc", "sub", "sbb", "and", "or", "xor", "cmp", "test", "shl", "shr", "sar",
   "ror", "rol", "bswap", "rorx", "andn", "mul", "imul", "popcnt", "btr", "mulx", "adcx", "adox",
   "shlx", "shrx", "push", "pop"]

/-- Go's name of a condition code of `cmovcc` (`Cond.name`). -/
def goCond : String → Option String
  | "e" => some "EQ" | "ne" => some "NE" | "b" => some "CS" | "ae" => some "CC" | _ => none

/-- The legacy SSE instructions whose Go name is not the Intel one in
uppercase (Go's `L` for a doubleword, `O` for an octoword). -/
def goSse : List (String × String) :=
  [("movdqa", "MOVO"), ("movdqu", "MOVOU"), ("paddd", "PADDL"), ("psubd", "PSUBL"),
   ("pmuludq", "PMULULQ"), ("pslld", "PSLLL"), ("psrld", "PSRLL"), ("psrad", "PSRAL"),
   ("pslldq", "PSLLO"), ("psrldq", "PSRLO"), ("punpckldq", "PUNPCKLLQ"),
   ("punpckhdq", "PUNPCKHLQ"), ("pcmpeqd", "PCMPEQL")]

/-- Go's mnemonic of the Intel one `m` with the operands `ops`, or `none`:
the stack pointer's adjustment is `adjsp`'s. -/
def mnemonic (m : String) (ops : List Opnd) : Option String :=
  let sz := (ops.findSome? Opnd.width).bind sizeSuffix
  let sized' (p : String) := sz.map (p ++ ·)
  if (m == "sub" || m == "add") && (ops.head?.map Opnd.go) == some "SP" then none
  else if m == "movzx" then
    match ops with
    | [d, s] => do pure s!"MOV{← s.width.bind sizeSuffix}{← d.width.bind sizeSuffix}ZX"
    | _ => none
  else if m.startsWith "cmov" then do pure s!"CMOV{← sz}{← goCond (m.drop 4).toString}"
  else if m == "movabs" then sized' "MOV"
  else if m == "shld" then sized' "SHL"
  else if m == "imul" && ops.length == 3 then sized' "IMUL3"
  else if sized.contains m then sized' m.toUpper
  else some ((goSse.lookup m).getD m.toUpper)

/-- One instruction of the System V printer's text in Go's syntax, or `none`
if it has a form the rewriting does not know. -/
def ofIntel (t : String) : Option String := do
  let (m, rest) := match t.splitOn " " with
    | m :: r => (m, " ".intercalate r)
    | [] => (t, "")
  let parts := if rest.isEmpty then [] else rest.splitOn ", "
  -- The destination's AVX-512 decorations, `{k1}` and `{z}`, and no other.
  let (parts, mask, zero) ← match parts with
    | d :: r =>
      match d.splitOn " {" with
      | [d] => pure (d :: r, false, false)
      | [d, "k1}"] => pure (d :: r, true, false)
      | [d, "k1}{z}"] => pure (d :: r, true, true)
      | _ => none
    | [] => pure ([], false, false)
  let ops ← parts.mapM opnd
  let mnem ← mnemonic m ops
  let mnem := if zero then mnem ++ ".Z" else mnem
  let gos := ops.map Opnd.go
  let imms := ops.filterMap fun o => match o with | .imm g => some g | _ => none
  let regs := (ops.filter fun o => match o with | .imm _ => false | _ => true).map Opnd.go |>.reverse
  let regs := if mask then regs.dropLast ++ ["K1"] ++ regs.getLast?.toList else regs
  let args := if m == "cmp" then gos else imms ++ regs
  return if args.isEmpty then mnem else s!"{mnem} {", ".intercalate args}"

/-- The stack pointer's adjustment (`subRsp`, `addRsp`) as Go's `ADJSP`. -/
def adjsp : Instr → Option String
  | .subRsp bytes => some s!"ADJSP ${bytes}"
  | .addRsp bytes => some s!"ADJSP $-{bytes}"
  | _ => none

/-- The lines of an instruction: the System V printer's (`Instr.code`), each
in Go's syntax (`ofIntel`, `adjsp`); text the emitter refuses where it has
none. -/
def Instr.goCode (i : Instr) : List Line :=
  match adjsp i, i.encode with
  | some g, some [b] => [.code g b]
  | _, _ => i.code.map fun
    | .code t b => match ofIntel t with
      | some g => .code g b
      | none => .text t
    | l => l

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
    | _ => (Instr.goCode i).findSome? fun
      | .text t => some s!"the Go printer cannot write `{t}`"
      | _ => none

/-- What the emitter needs of the target (`Emitter`): the System V one's, but
its printer. The Rust `cfg` and ABI string are not used: the Go emitter
(`TCB/X86_64/Go/Emit.lean`) writes Go. -/
def emitter : Emitter isa := { X86_64.emitter with printer := printer }

end VG.X86_64Go
