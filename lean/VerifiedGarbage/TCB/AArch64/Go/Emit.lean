module

public import VerifiedGarbage.TCB.Rust
public import VerifiedGarbage.TCB.AArch64.Go.Print

/-!
# The Go emitter: verified functions as a Go package's arm64 assembly

**Trusted.** What `EmitGo.lean` runs for arm64: from the artifacts of the
AArch64 Go ABI0 target (`TCB/AArch64/Go/Target.lean`), the AArch64
registrations' artifacts of the functions `EmitGo.lean` names, it writes, as
the amd64 emitter does (`TCB/X86_64/Go/Emit.lean`), for one Go package:

* `vg_arm64.s`, Go assembly (`TCB/AArch64/Go/Print.lean`):
  * every table of constants as file-local read-only data
    (`DATA`/`GLOBL name<>(SB), RODATA|NOPTR`);
  * every artifact and every internal function (`Rust.internalsOf`) as a
    file-local function, `TEXT name<>(SB), NOSPLIT|NOFRAME|TOPFRAME, $0-0`,
    its code as the model runs it, aligned to 64 bytes (`PCALIGN $64`, as
    the AAPCS64 printer's `.p2align 6`). Its code writes the stack pointer
    only in its frames (`alloc`, `free`; the printer refuses the other
    forms), which the printer writes as `SUB`/`ADD` of `RSP`, which the
    assembler records in its `pcsp` table: so the linker's `NOSPLIT` check
    (`StackNosplitBase`, 800 bytes) adds up the stack of every chain of
    calls from a stub, every call being direct (`BL`). (See "Stack" and
    "Tracebacks".)
  * for every artifact, an ABI0 *stub*, `TEXT ·name(SB), NOSPLIT, $16-N`,
    which Go code calls through the declaration in `vg_arm64.go` (see
    "Stubs").
* `vg_arm64.go`: the stubs' declarations (`//go:noescape`), and each
  function's dispatcher, `name_auto` in Go's mixed caps (`vgEcdhP384Auto`).
  Every function has one implementation on arm64, which needs no CPU
  feature (`checkStub` refuses one that does, and one chosen by vendor), so
  the dispatcher calls it, and the file imports nothing: the module's and Go's
  standard library's copies are the same text.
* the module's `vg_export_arm64.go`, which exports each dispatcher for the
  module's tests, as on amd64.

It runs the checks every emitter runs on a target's artifacts
(`Rust.Checked.check`: every call is of the code the model runs for it, every
instruction is one the printer can print, so none names `x28`, the calls and
frames take no more stack than the contract is for, …), refuses a function
any of whose lines names `R28` (a branch on `x28`: `checkG`), and refuses
what the Go stubs cannot call (`checkStub`): tables of functions, functions
of public address, a parameter that is not an integer, an array or a slice,
more arguments than argument registers, a result that is not a `u32`, an
implementation that requires CPU features or is chosen by vendor, `extra`
features or `notWith`, and a function whose stack is over what the linker
allows a `NOSPLIT` chain (`checkStackBudget`).

## Tracebacks: `TOPFRAME`

Each file-local function is marked `TOPFRAME`: Go's unwinder (`runtime`'s
`unwinder.resolveInternal`) stops at a function so marked, at once, without
reading a return address (`frame.lr = 0`, and the traceback ends without an
error). The code keeps its return address in `x30`, a vector lane, a
register or its frame, wherever its proof put it, not where Go's unwinder
would look for it (at `0(RSP)` with a frame open, in `R30` without one:
`cmd/compile/abi-internal.md`, "arm64 architecture"): an unwinder that
followed it would read a word of the frame or a register as a return
address, which could be secret, and Go 1.27's throws "traceback stuck"
where it reads the address of the instruction it is at, which a sample
taken right after a `BL` made with no frame open does. With `TOPFRAME`, a
CPU profile's sample taken in the code has the function it is in and
nothing above it; the stub and its Go callers are in every other sample.
No other unwinding starts inside the code: the garbage collector never
stops a goroutine in assembly (`isAsyncSafePoint` refuses
`abi.FuncFlagAsm`), the code calls no Go code, and a panic needs a fault,
which the contracts exclude.

## Stack

The linker's `NOSPLIT` check adds up the heights of the `pcsp` tables of
every chain of `NOSPLIT` functions from a stub, which are exact: the
printer prints every write of the stack pointer as an instruction the
assembler tracks. It allows a chain `StackNosplitBase` (800) bytes, less
the call into the stub; the emitter refuses a function whose stack, with
the stub's frame and the 16 bytes it reserves below it (`stubFrame`), is
over 792 bytes (`checkStackBudget`), so that the error is the emitter's,
not the linker's.

## Stubs

A stub is the Go ABI0 function Go code calls. It declares a frame of 16
bytes, in which Go's prologue saves the link register (`0(RSP)`) and,
below its stack pointer, the caller's frame pointer (`-8(RSP)`), as every
Go arm64 function does (`cmd/internal/obj/arm64/obj7.go`, `preprocess`).
Go's own functions leave the word below their stack pointer to their
caller, by reserving the top of their frames; the verified code's
contracts let it write anything below its stack pointer
(`Abi.reserved`). So the stub:

1. loads the arguments from the argument frame (`name+off(FP)`) into the
   AAPCS64 argument registers, in the order of the signature's words
   (`AArch64.argRegs`, `AArch64.abi`), a 32-bit one with `MOVWU`;
2. moves the stack pointer down 16 bytes (`SUB $16, RSP`), below the saved
   frame pointer, which the function's stack then does not reach;
3. calls the function (`BL`);
4. moves the stack pointer back (`ADD $16, RSP`), and stores the result
   (`MOVW R0, ret+off(FP)`).

What the function leaves below the stack pointer is what its caller left
there and public data (`AArch64.NoResidue`). It leaves `x28` (`g`), `x29`
(which the model has not) and `x30`, the stub's return into itself, as it
found them (`AArch64Go.abiPreserved`).

The Go-specific text that does not depend on the architecture (labels,
symbols, tables of constants, the Go types and names of a signature, doc
comments) is the amd64 emitter's, repeated here: a module of one target
imports none of another's (`ci/check_lean_imports.py`).
-/

@[expose] public section

namespace VG.GoEmit.AArch64

open VG.Rust VG.AArch64

/-- The Go target with its printer. -/
def target : EmitTarget := .of AArch64Go.target AArch64Go.emitter

/-! ## What does not depend on the architecture (as on amd64) -/

/-- The structured code's label line `20:` as Go's `L20:`; other text as it is. -/
def labelLine (s : String) : String :=
  if s.endsWith ":" && (s.dropEnd 1).toString.all Char.isDigit && s.length > 1 then
    "L" ++ s
  else s

/-- A file-local symbol. -/
def local_ (n : String) : String := n ++ "<>(SB)"

/-- Whether a line is a label (no instruction). -/
def isLabel : Line → Bool
  | .text s => (labelLine s).endsWith ":"
  | _ => false

/-- `0x` and 16 hexadecimal digits. -/
def hex64 (w : BitVec 64) : String :=
  let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  "0x" ++ String.ofList ((List.range 16).reverse.map fun i => d (w.toNat / 16 ^ i % 16))

/-- A table of constants as file-local read-only data. -/
def tableData (n : String) (ws : List (BitVec 64)) : String :=
  String.join (ws.zipIdx.map fun (w, i) => s!"DATA {n}<>+{8 * i}(SB)/8, ${hex64 w}\n") ++
    s!"GLOBL {local_ n}, RODATA|NOPTR, ${8 * ws.length}\n"

/-- Go's reserved words, which no parameter may be named. -/
def goKeywords : List String :=
  ["break", "case", "chan", "const", "continue", "default", "defer", "else", "fallthrough",
    "for", "func", "go", "goto", "if", "import", "interface", "map", "package", "range",
    "return", "select", "struct", "switch", "type", "var", "ok", "ret"]

/-- A parameter name is a Go identifier of lowercase letters, digits and
underscores, not a reserved word nor the stub's result's name. -/
def goIdent (n : String) : Bool :=
  !goKeywords.contains n && (n.toList.headD '0').isLower &&
    n.all fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_'

def goElem : Elem → Option String
  | .u8 => some "byte" | .u16 => some "uint16" | .u32 => some "uint32" | .u64 => some "uint64"
  | .array .. => none

def goInt : IntTy → String | .u32 => "uint32" | .u64 => "uint64" | .usize => "uint"

/-- One argument word of the stub: its Go name and type, and its size. -/
structure Word where
  name : String
  ty : String
  size : Nat

/-- The Go words of a parameter, or why the stub cannot take it. -/
def paramWords : String × Param → Except String (List Word)
  | (n, .int ty _) => pure [⟨n, goInt ty, if ty == .u32 then 4 else 8⟩]
  | (n, .array _ e k) => match goElem e with
    | some t => pure [⟨n, s!"*[{k}]{t}", 8⟩]
    | none => throw s!"the parameter {n} is an array of arrays"
  | (n, .slice _ e l) => match goElem e with
    | some t => pure [⟨n, s!"*{t}", 8⟩, ⟨l, "uint", 8⟩]
    | none => throw s!"the parameter {n} is a slice of arrays"
  | (n, _) => throw s!"the parameter {n} is neither an integer, an array nor a slice"

/-- `n` rounded up to a multiple of `a`. -/
def roundUp (n a : Nat) : Nat := (n + a - 1) / a * a

/-- Each word with its offset in the ABI0 argument frame (each aligned to its
size, in order), the result's offset (after them, aligned to 8), and the
argument frame's size (the result's end, as Go's `vet` asmdecl expects). -/
def layout (ws : List Word) : List (Word × Nat) × Nat × Nat :=
  let (offs, end_) := ws.foldl (init := ([], 0)) fun (acc, off) w =>
    let o := roundUp off w.size
    (acc ++ [(w, o)], o + w.size)
  let r := roundUp end_ 8
  (offs, r, r + 4)

/-- The stub's words of a signature, or why there are none. -/
def wordsOf (sig : Sig) : Except String (List Word) := do
  return (← sig.params.mapM paramWords).flatten

/-- The words, or none if `checkStub` failed. -/
def wordsOrNil (sig : Sig) : List Word :=
  match wordsOf sig with
  | .ok ws => ws
  | .error _ => []

/-- The Go name of the function `n`, in Go's mixed caps: `vg_ecdh_p384`
gives `vgEcdhP384`. The stubs and dispatchers of the Go package have their
functions' names so; the verified functions, file-local symbols of the
assembly (`localFunction`), keep theirs. -/
def goName (n : String) : String :=
  match n.splitOn "_" with
  | [] => n
  | h :: t => h ++ String.join (t.map String.capitalize)

/-- The words of `l` as lines of at most `w` characters (or a longer word
alone), the first after `first` and the rest after `rest`. -/
def wrapLine (w : Nat) (first rest l : String) : List String :=
  let words := (l.splitOn " ").filter (!·.isEmpty)
  let (done, cur) := words.foldl (init := (([] : List String), first)) fun (done, cur) word =>
    if cur == first || cur == rest then (done, cur ++ word)
    else if cur.length + 1 + word.length ≤ w then (done, cur ++ " " ++ word)
    else (done ++ [cur], rest ++ word)
  done ++ [cur]

/-- `doc`, the Rust emitter's documentation of the function the Go package
names `name` (`Rust.fullDoc`), as a Go doc comment, as on amd64. -/
def goDoc (name doc : String) : String :=
  let doc := ((doc.replace "Rust object" "Go object").replace "target feature" "CPU feature").replace
    "`" ""
  let doc := s!"{name} implements " ++ doc
  String.join ((doc.splitOn "\n").map fun l =>
    if l.isEmpty then "//\n"
    else if l.startsWith "* " then
      String.join ((wrapLine 80 "//   - " "//     " (l.drop 2).toString).map (· ++ "\n"))
    else String.join ((wrapLine 80 "// " "// " l).map (· ++ "\n")))

def header : String :=
  "// Code generated by lean/EmitGo.lean of verified-garbage. DO NOT EDIT.\n"

/-! ## arm64 -/

/-- The Go text of a line of a function's body. -/
def goLine : Line → String
  | .text s => labelLine s
  | .call n => s!"BL {local_ n}"
  | .sym reg _ n => s!"MOVD ${local_ n}, {reg}"
  | .code asm _ => asm

/-- A file-local function: its `TEXT`, alignment and lines. -/
def localFunction (name : String) (lines : List Line) : String :=
  s!"\nTEXT {local_ name}, NOSPLIT|NOFRAME|TOPFRAME, $0-0\n\tPCALIGN $64\n" ++
    String.join (lines.map fun l =>
      if isLabel l then goLine l ++ "\n" else "\t" ++ goLine l ++ "\n")

/-- Whether a line of Go text names `R28` (`Reg.go`), which Go's assembler
calls `g`. -/
def namesR28 (s : String) : Bool :=
  ((s.map fun c => if c.isAlphanum then c else ' ').splitOn " ").any (· == "R28")

/-- No line of the function `name` names `x28`: none of its instructions
does (`Printer.unencodable`), and this checks its other lines, its branches
(`CBZ R28`, …), which name registers too. -/
def checkG (t name : String) (lines : List Line) : Except String Unit := do
  for l in lines do
    if namesR28 (goLine l) then
      throw s!"{t}: {name}: `{goLine l}` names x28, which holds Go's g at every instruction"

/-- The stack the stub uses below its caller's stack pointer: its frame, of
16 bytes of locals, 8 for the link register and 8 more for the frame
pointer (`preprocess`'s `extrasize`), and the 16 it reserves below it. -/
def stubFrame : Nat := 48

/-- The most stack a chain of `NOSPLIT` functions from a stub may use on
arm64: `StackNosplitBase` (800 bytes), less the call into the stub, as the
linker's check counts it (`cmd/link/internal/ld/stackcheck.go`). -/
def nosplitLimit : Nat := 792

/-- `a`'s stack and its stub's fit what the linker allows (see "Stack"). -/
def checkStackBudget (a : EmitArtifact) : Except String Unit := do
  unless a.stack + stubFrame ≤ nosplitLimit do
    throw s!"{a.target.name}: {a.name} uses {a.stack} bytes of stack, which with its stub's \
      {stubFrame} is over the {nosplitLimit} bytes the Go linker allows a NOSPLIT chain"

/-- What the stub of an artifact is: its words. -/
structure Stub where
  art : EmitArtifact
  words : List Word

/-- `a` has a stub: why it has none, if not. -/
def checkStub (a : EmitArtifact) : Except String Unit := do
  let t := a.target.name
  unless a.tables.isEmpty && a.fns.isEmpty do
    throw s!"{t}: {a.name} takes tables of functions, which a Go stub cannot pass"
  unless a.vendor.isNone && a.extra.isEmpty && a.notWith.isEmpty do
    throw s!"{t}: {a.name} is chosen by vendor, extra features or microarchitecture, which the \
      Go dispatcher does not choose by"
  unless a.features.isEmpty do
    throw s!"{t}: {a.name} requires CPU features, which the arm64 Go dispatcher does not test"
  unless a.sig.ret == some .u32 do
    throw s!"{t}: {a.name} does not return a u32"
  let ws ← wordsOf a.sig
  unless ws.length == (a.sig.words 64).length do
    throw s!"{t}: {a.name}'s words are not its signature's"
  unless ws.length ≤ argRegs.length do
    throw s!"{t}: {a.name} takes arguments on the stack, which a Go stub does not pass"
  for w in ws do
    unless goIdent w.name do
      throw s!"{t}: {a.name}'s parameter {w.name} is not a Go identifier the stub may use"
  checkStackBudget a

/-- The stub of `a` (after `checkStub`). -/
def stubOf (a : EmitArtifact) : Stub := ⟨a, wordsOrNil a.sig⟩

/-- The parameters of the stub's Go declaration. -/
def decl (s : Stub) : String := ", ".intercalate (s.words.map fun w => s!"{w.name} {w.ty}")

/-- The stub's text (see "Stubs"). -/
def stubText (s : Stub) : String :=
  let (offs, r, size) := layout s.words
  let loads := (offs.zip argRegs).map fun ((w, o), reg) =>
    if w.size == 4 then s!"\tMOVWU {w.name}+{o}(FP), {reg.go}\n"
    else s!"\tMOVD {w.name}+{o}(FP), {reg.go}\n"
  s!"\n// func {goName s.art.name}({decl s}) (ret uint32)\n" ++
  s!"TEXT ·{goName s.art.name}(SB), NOSPLIT, $16-{size}\n" ++
  String.join loads ++
  s!"\tSUB $16, RSP\n\tBL {local_ s.art.name}\n\tADD $16, RSP\n" ++
  s!"\tMOVW R0, ret+{r}(FP)\n\tRET\n"

/-- The stub's Go declaration, with its function's documentation as the
Rust emitter writes it. -/
def stubDecl (s : Stub) : String :=
  let a := s.art
  let doc := Rust.fullDoc.fullDocWith a a.name a.stack [] a.features (Rust.residueDoc [a])
  s!"\n{goDoc (goName a.name) doc}//\n//go:noescape\nfunc {goName a.name}({decl s}) (ret uint32)\n"

/-- The Go name of the dispatcher of the function whose base is `b`
(`Rust.dispatcher`'s `<name>_auto`). -/
def autoName (b : EmitArtifact) : String := goName s!"{b.name}_auto"

/-- The dispatcher of the function whose only implementation is `s`,
documented as the Rust emitter documents its dispatcher. -/
def dispatcher (s : Stub) : String :=
  let args := ", ".intercalate (s.words.map (·.name))
  let b := s.art
  let note := s!"It runs {goName b.name}, the function's only implementation on arm64."
  let doc := Rust.fullDoc.fullDocWith b s!"{b.name}_auto" b.stack [] [] (note :: Rust.residueDoc [b])
  s!"\n{goDoc (autoName b) doc}" ++
  s!"func {autoName b}({decl s}) uint32 \{\n\treturn {goName b.name}({args})\n}\n"

/-- The exported name of the dispatcher of `b` (`autoName`, capitalized:
`VgEcdhP384Auto`), as on amd64. -/
def exportName (b : EmitArtifact) : String := (autoName b).capitalize

/-- The module's `vg_export_arm64.go` of the package `pkg`, for its tests:
a variable that exports the dispatcher of each base `bs`, as on amd64. -/
def exportFile (pkg : String) (bs : List EmitArtifact) : String :=
  let exportOf (b : EmitArtifact) : String :=
    s!"\n// {exportName b} is {autoName b}, for the module's tests.\n" ++
    s!"var {exportName b} = {autoName b}\n"
  header ++ "\n//go:build !purego\n\npackage " ++ pkg ++ "\n" ++ String.join (bs.map exportOf)

/-- The generated text of the package: `vg_arm64.s`, `vg_arm64.go`, the
same in the module and in Go's standard library (it imports nothing), and
the module's `vg_export_arm64.go`. -/
structure Output where
  asm : String
  go : String
  exports : String

/-- The package `pkg` of the artifacts `as`, after the checks of every
emitter (`Rust.Checked.check`), `checkG`'s and the stubs' (`checkStub`). -/
def output (pkg : String) (as : List (Artifact AArch64Go.target)) : Except String Output := do
  let c := Rust.Checked.of target as
  c.check
  let fns : List (String × List Line) :=
    c.ps.map (fun p => (p.own.name, p.lines)) ++ c.l.hs.map fun h => (h.name, h.lines)
  for (n, ls) in fns do checkG target.name n ls
  forMPar c.arts checkStub
  let stubs := c.arts.map stubOf
  -- Every function has one implementation (its artifacts require no feature
  -- and are chosen by nothing), its base.
  let groups := c.modules.flatMap fun m => groupsOf (c.inModule m)
  for g in groups do
    unless g.members.isEmpty do
      throw s!"{target.name}: {g.base.name} has implementations other than its base, which the \
        arm64 Go dispatcher does not choose between"
  let bases := groups.map (·.base)
  let dispatchers := bases.filterMap fun b => (stubs.find? (·.art.name == b.name)).map dispatcher
  -- The tables, each once.
  let tables := (c.ps.flatMap (·.tables) ++ c.l.hs.flatMap (·.tables)).foldl (init := [])
    fun acc (n, ws) => if acc.any (·.1 == n) then acc else acc ++ [(n, ws)]
  let asm := header ++ "\n//go:build !purego\n\n#include \"textflag.h\"\n\n" ++
    String.join (tables.map fun (n, ws) => tableData n ws) ++
    String.join (fns.map fun (n, ls) => localFunction n ls) ++
    String.join (stubs.map stubText)
  let go := header ++ "\n//go:build !purego\n\npackage " ++ pkg ++ "\n" ++
    String.join (stubs.map stubDecl) ++ String.join dispatchers
  return { asm, go, exports := exportFile pkg bases }

/-- The generated files of the module `go/`, as paths relative to its
directory `generated/`, as on amd64 (`VG.GoEmit.Output.moduleFiles`). -/
def Output.moduleFiles (o : Output) : List (String × String) :=
  [("nistec/vg_arm64.s", o.asm), ("nistec/vg_arm64.go", o.go),
   ("nistec/vg_export_arm64.go", o.exports)]

/-- The generated files of Go's `crypto/internal/fips140/nistec`. -/
def Output.stdFiles (o : Output) : List (String × String) :=
  [("vg_arm64.s", o.asm), ("vg_arm64.go", o.go)]

/-- The files of the package of the artifacts `all`, of the functions `apis`:
Go's standard library's if `std`, the module's otherwise; or why there are
none. The amd64 emitter writes them with its own (`VG.GoEmit.run`'s `more`). -/
def files (apis : List String) (all : List (Artifact AArch64Go.target)) (std : Bool) :
    Except String (List (String × String)) := do
  for n in apis do
    unless all.any (·.api.name == n) do
      throw s!"{n}: no AArch64 artifact implements it"
  let o ← output "nistec" all
  return if std then o.stdFiles else o.moduleFiles

end VG.GoEmit.AArch64
