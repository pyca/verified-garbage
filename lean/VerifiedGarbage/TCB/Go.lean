module

public import VerifiedGarbage.TCB.Rust

/-!
# The Go emitter: verified functions as the assembly of a Go package

**Trusted.** What `EmitGo.lean` runs. As `TCB/Rust.lean` writes a target's
artifacts as a Rust crate, this writes those of a Go target (`Arch`: Go's
ABI0 on amd64, `TCB/X86_64/Go/`, and on arm64, `TCB/AArch64/Go/`) as two
files of a Go package, for each architecture:

* `vg_<goarch>.s`, Go assembly:
  * every table of constants as file-local read-only data
    (`DATA`/`GLOBL name<>(SB), RODATA|NOPTR`);
  * every artifact and every internal function (`Rust.internalsOf`) as a
    file-local function, `TEXT name<>(SB), <Arch.textFlags>, $0-0`, its code
    as the model runs it and as the target's printer prints it, aligned to
    64 bytes (`PCALIGN $64`, as the other printers' `.p2align 6`);
  * for every function Go code calls (`Rust.Checked.callable`), an ABI0
    *stub*, `TEXT ·name(SB), NOSPLIT, $<frame>-<args>`, which loads the
    arguments from Go's argument frame into the registers of the calling
    convention the code is proven on, and calls it. The stub is trusted,
    not proven: its text is the architecture's (`Arch.stub`).
* `vg_<goarch>.go`: the stubs' declarations (`//go:noescape`), and each
  function's *dispatcher*, `<name>Auto`, which calls the first of its
  implementations, in the order of their registration file, whose variable
  allows it (`useVar`), as Go's own dispatchers do, and as `Rust.dispatcher`
  chooses (`Rust.Group.arms`).

## The generated files import nothing

The generated files are the same text wherever the package is: in this
repository's module (`go/`), and in a copy of them in another tree (Go's
standard library keeps such code in `crypto/internal/fips140/`). What
differs between the two, where the CPU's features are read from and where
implementations are registered for tests, is not in them: `vg_<goarch>.go`
imports no package, and names

* `vgHas<FEATURE>` (`featureVar`), a `bool`, for each CPU feature an
  implementation requires (`ISA.requires`'s names): whether the CPU has it;
* `vgRegister(function, implementation string, available *bool)`, which it
  calls once for each implementation a dispatcher chooses by a feature, so
  that tests can choose each (as `crypto/internal/impl.Register`),

which a hand-written file of the package defines (`go/nistec/deps_amd64.go`
here). A feature that file has no variable for fails the package's build.

## What the emitter owns

The files it writes are named `vg_*`, and it owns every file of that name
under the module's directory: it removes any other (with `--check`, fails on
one), as `Emit.sync` does the crates' `.rs` and `.s` files. Every other
file is hand-written, and reviewed.

## Checks

It runs the checks every emitter runs on a target's artifacts
(`Rust.Checked.check`: every call is of the code the model runs for it, the
features each artifact declares are those its code requires, every
instruction is one the printer can print, the calls and frames take no more
stack than the contract is for, the implementations of a function have its
signature and a dispatcher that may choose each, …), and refuses what a
stub cannot call (`checkStub`): tables of functions, functions of public
address, a parameter that is not an integer, an array or a slice, more
arguments than argument registers, a result that is not a `u32`, an
implementation chosen by vendor, `extra` features or microarchitecture, and
what the architecture refuses (`Arch.refuse`, `Arch.refuseLine`).

## Who sets the mode

`Arch.mode` (`Rust.ModeOwner`) says who sets the mode the code's timing
rests on (`Abi.mode`) for code Go calls. Where it is the stub
(`ModeOwner.stub`, amd64's MXCSR), a stub may find that it cannot set it,
and then does not run the function: it has a second result, `ok`, and the
dispatcher panics unless it is true (`modeCheck`).
-/

@[expose] public section

namespace VG.Go

open VG.Rust

/-! ## Go assembly -/

/-- The structured code's label line `20:` as Go's `L20:`; other text as it is. -/
def labelLine (s : String) : String :=
  if s.endsWith ":" && (s.dropEnd 1).toString.all Char.isDigit && s.length > 1 then
    "L" ++ s
  else s

/-- A file-local symbol. -/
def local_ (n : String) : String := n ++ "<>(SB)"

/-- `0x` and `digits` hexadecimal digits of `n`. -/
def hex (digits n : Nat) : String :=
  let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  "0x" ++ String.ofList ((List.range digits).reverse.map fun i => d (n / 16 ^ i % 16))

/-- A table of constants as file-local read-only data. -/
def tableData (n : String) (ws : List (BitVec 64)) : String :=
  String.join (ws.zipIdx.map fun (w, i) => s!"DATA {n}<>+{8 * i}(SB)/8, ${hex 16 w.toNat}\n") ++
    s!"GLOBL {local_ n}, RODATA|NOPTR, ${8 * ws.length}\n"

/-! ## Go declarations -/

/-- Go's reserved words, and the stubs' results' names, which no parameter
may be named. -/
def goKeywords : List String :=
  ["break", "case", "chan", "const", "continue", "default", "defer", "else", "fallthrough",
    "for", "func", "go", "goto", "if", "import", "interface", "map", "package", "range",
    "return", "select", "struct", "switch", "type", "var", "ok", "ret"]

/-- A parameter name is a Go identifier of lowercase letters, digits and
underscores, not a reserved word nor a stub's result's name. -/
def goIdent (n : String) : Bool :=
  !goKeywords.contains n && (n.toList.headD '0').isLower &&
    n.all fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_'

def goElem : Elem → Option String
  | .u8 => some "byte" | .u16 => some "uint16" | .u32 => some "uint32" | .u64 => some "uint64"
  | .array .. => none

def goInt : IntTy → String | .u32 => "uint32" | .u64 => "uint64" | .usize => "uint"

/-- One argument word of a stub: its Go name and type, and its size. -/
structure Word where
  name : String
  ty : String
  size : Nat
  deriving Repr, DecidableEq

/-- The Go words of a parameter, or why a stub cannot take it. -/
def paramWords : String × Param → Except String (List Word)
  | (n, .int ty _) => pure [⟨n, goInt ty, if ty == .u32 then 4 else 8⟩]
  | (n, .array _ e k) => match goElem e with
    | some t => pure [⟨n, s!"*[{k}]{t}", 8⟩]
    | none => throw s!"the parameter {n} is an array of arrays"
  | (n, .slice _ e l) => match goElem e with
    | some t => pure [⟨n, s!"*{t}", 8⟩, ⟨l, "uint", 8⟩]
    | none => throw s!"the parameter {n} is a slice of arrays"
  | (n, _) => throw s!"the parameter {n} is neither an integer, an array nor a slice"

/-- The stub's words of a signature, or why there are none. -/
def wordsOf (sig : Sig) : Except String (List Word) := do
  return (← sig.params.mapM paramWords).flatten

/-- `n` rounded up to a multiple of `a`. -/
def roundUp (n a : Nat) : Nat := (n + a - 1) / a * a

/-- A stub's ABI0 argument frame: each word with its offset (each aligned to
its size, in order); the offset of the result `ret`, a `uint32` (after them,
aligned to 8); that of `ok`, a `bool` right after it, if the stub has one;
and the frame's size (the last result's end, unaligned, as Go's `vet`
asmdecl expects). -/
structure Frame where
  args : List (Word × Nat)
  ret : Nat
  ok : Option Nat
  size : Nat
  deriving Repr, DecidableEq

/-- The argument frame of a stub of the words `ws`, with `ok` or not. -/
def Frame.of (ws : List Word) (ok : Bool) : Frame :=
  let (args, end_) := ws.foldl (init := ([], 0)) fun (acc, off) w =>
    let o := roundUp off w.size
    (acc ++ [(w, o)], o + w.size)
  let r := roundUp end_ 8
  { args, ret := r, ok := if ok then some (r + 4) else none, size := if ok then r + 5 else r + 4 }

/-- The Go name of the function `n`, in Go's mixed caps: `vg_ecdh_p384_ifma`
gives `vgEcdhP384Ifma`. The stubs, dispatchers and variables of the Go
package have their functions' names so; the verified functions, file-local
symbols of the assembly, keep theirs. -/
def goName (n : String) : String :=
  match n.splitOn "_" with
  | [] => n
  | h :: t => h ++ String.join (t.map String.capitalize)

/-- The variable of the package that says whether the CPU has the feature
`f` (`ISA.requires`'s names), which a hand-written file of the package
defines (see the module docs): `vgHas` and the name's letters and digits, in
capitals (`vgHasAVX512IFMA`, `vgHasSSE41` of `sse4.1`). -/
def featureVar (f : String) : String :=
  "vgHas" ++ String.ofList ((f.toList.filter Char.isAlphanum).map Char.toUpper)

/-- The function of the package the generated code registers each
implementation with, which a hand-written file of the package defines (see
the module docs). -/
def registerName : String := "vgRegister"

/-! ## Architectures -/

/-- A Go architecture: a target Go code calls, and what of the package's
text depends on it. -/
structure Arch where
  /-- The target with its printer. -/
  target : EmitTarget
  /-- Go's name of the architecture (`GOARCH`), in the generated files'
  names: `vg_<goarch>.s`, `vg_<goarch>.go`. -/
  goarch : String
  /-- Who sets the mode of the target (`Abi.mode`) for code Go calls. -/
  mode : ModeOwner
  /-- The flags of a file-local function's `TEXT`. -/
  textFlags : String
  /-- The line of a function's body that forms the address of the file-local
  symbol `sym` (`local_`) in the register the printer names `reg`
  (`Line.sym`). -/
  symLine : (reg sym : String) → String
  /-- How many arguments the calling convention passes in registers: a stub
  passes no more. -/
  argRegs : Nat
  /-- The bytes of the stub's frame, the `$<frame>` of its `TEXT`. -/
  stubFrame : Nat
  /-- The body of the stub of the file-local function `fn`, after its
  `TEXT`: it loads the arguments of `frame` into the calling convention's
  registers, calls `fn`, and stores its result, and `ok` if `frame` has
  one. With `enter`, the file-local function that sets the mode
  (`ModeOwner.stub`), which it calls first. -/
  stub : (fn : String) → (frame : Frame) → (enter : Option String) → String
  /-- What `Arch.dispatchers`' `modeCheck` says the mode is, in a panic and
  in documentation, where a stub sets it (`ModeOwner.stub`). -/
  modeDoc : String := ""
  /-- Why Go cannot call `a` on this architecture, or `none`. -/
  refuse : EmitArtifact → Option String := fun _ => none
  /-- Why a line of a function's Go text cannot be in it, or `none`. -/
  refuseLine : String → Option String := fun _ => none

variable (A : Arch)

/-- Whether the stubs have the result `ok` (see "Who sets the mode"). -/
def Arch.hasOk : Bool := A.mode = .stub

/-- The Go text of a line of a function's body. -/
def Arch.goLine : Line → String
  | .text s => labelLine s
  | .call n => s!"{A.target.printer.call} {local_ n}"
  | .sym reg _ n => A.symLine reg (local_ n)
  | .code asm _ => asm

/-- Whether a line is a label (no instruction). -/
def isLabel : Line → Bool
  | .text s => (labelLine s).endsWith ":"
  | _ => false

/-- A file-local function: its `TEXT`, alignment and lines. -/
def Arch.localFunction (name : String) (lines : List Line) : String :=
  s!"\nTEXT {local_ name}, {A.textFlags}, $0-0\n\tPCALIGN $64\n" ++
    String.join (lines.map fun l =>
      if isLabel l then A.goLine l ++ "\n" else "\t" ++ A.goLine l ++ "\n")

/-- No line of the function `name` is one the architecture refuses. -/
def Arch.checkLines (name : String) (lines : List Line) : Except String Unit := do
  for l in lines do
    if let some why := A.refuseLine (A.goLine l) then
      throw s!"{A.target.name}: {name}: `{A.goLine l}` {why}"

/-! ## Stubs -/

/-- What the stub of an artifact is: its words, and the function that sets
the mode, if it calls it first. -/
structure Stub where
  art : EmitArtifact
  words : List Word
  enter : Option String

/-- `a` has a stub: why it has none, if not. -/
def Arch.checkStub (a : EmitArtifact) : Except String Unit := do
  let t := a.target.name
  unless a.tables.isEmpty && a.fns.isEmpty do
    throw s!"{t}: {a.name} takes tables of functions, which a Go stub cannot pass"
  unless a.vendor.isNone && a.extra.isEmpty && a.notWith.isEmpty do
    throw s!"{t}: {a.name} is chosen by vendor, extra features or microarchitecture, which the \
      Go dispatcher does not choose by"
  unless a.sig.ret == some .u32 do
    throw s!"{t}: {a.name} does not return a u32"
  let ws ← wordsOf a.sig
  unless ws.length == (a.sig.words 64).length do
    throw s!"{t}: {a.name}'s words are not its signature's"
  unless ws.length ≤ A.argRegs do
    throw s!"{t}: {a.name} takes arguments on the stack, which a Go stub does not pass"
  for w in ws do
    unless goIdent w.name do
      throw s!"{t}: {a.name}'s parameter {w.name} is not a Go identifier the stub may use"
  if let some why := A.refuse a then
    throw s!"{t}: {a.name} {why}"

/-- The stub of `a` (after `checkStub`): with the function that sets the
mode where the stub does and `needs a` (`Rust.needsMcdtIn`). -/
def Arch.stubOf (needs : EmitArtifact → Bool) (a : EmitArtifact) : Stub :=
  { art := a
    words := match wordsOf a.sig with | .ok ws => ws | .error _ => []
    enter := if A.mode = .stub && needs a then some mcdtEnter else none }

/-- The parameters of the stub's Go declaration. -/
def Stub.decl (s : Stub) : String := ", ".intercalate (s.words.map fun w => s!"{w.name} {w.ty}")

/-- The results of a stub's Go declaration. -/
def Arch.results : String := if A.hasOk then "(ret uint32, ok bool)" else "(ret uint32)"

/-- The text of the stub of the function `name`, whose Go arguments are `ws`. -/
def Arch.stubAsm (name : String) (ws : List Word) (enter : Option String) : String :=
  let frame := Frame.of ws A.hasOk
  let decl := ", ".intercalate (ws.map fun w => s!"{w.name} {w.ty}")
  s!"\n// func {goName name}({decl}) {A.results}\n" ++
  s!"TEXT ·{goName name}(SB), NOSPLIT, ${A.stubFrame}-{frame.size}\n" ++
  A.stub name frame enter

def Arch.stubText (s : Stub) : String := A.stubAsm s.art.name s.words s.enter

/-! ## Documentation -/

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
names `name` (`Rust.fullDoc`), as a Go doc comment: it starts with `name`
("`name` implements …"), its paragraphs are wrapped at 80 columns, its lists'
items are gofmt's `  - `, and it has no Markdown code spans, which Go's
documentation shows as text. What it says of Rust objects holds of Go's,
which never overlap one another or a goroutine's stack below its stack
pointer either, and a Rust target feature is a CPU feature. -/
def goDoc (name doc : String) : String :=
  let doc := ((doc.replace "Rust object" "Go object").replace "target feature" "CPU feature").replace
    "`" ""
  let doc := s!"{name} implements " ++ doc
  String.join ((doc.splitOn "\n").map fun l =>
    if l.isEmpty then "//\n"
    else if l.startsWith "* " then
      String.join ((wrapLine 80 "//   - " "//     " (l.drop 2).toString).map (· ++ "\n"))
    else String.join ((wrapLine 80 "// " "// " l).map (· ++ "\n")))

/-- `doc` with the paragraph `p` before its `# Safety` section, if it has one. -/
def insertBeforeSafety (doc p : String) : String :=
  match doc.splitOn "\n\n# Safety\n\n" with
  | [d, rest] => d ++ "\n\n" ++ p ++ "\n\n# Safety\n\n" ++ rest
  | _ => doc ++ "\n\n" ++ p

/-- What a stub's `ok` says, where it has one: whether it ran the function,
which it does unless it calls the function that sets the mode and that
function returns 0. -/
def Arch.okDoc (s : Stub) : String :=
  match s.enter with
  | some enter =>
    s!"This is its ABI0 stub, which returns ok false and ret 0, without running it, if and \
      only if {enter} returns 0: if {A.modeDoc}; and otherwise ok true and ret what it returns."
  | none => "This is its ABI0 stub, which returns ok true and ret what it returns."

/-- The stub's Go declaration, with its function's documentation as the
Rust emitter writes it (but the bytes it writes, which the Go package has no
constant for), and what `ok` says, if it has one. -/
def Arch.stubDecl (s : Stub) : String :=
  let a := s.art
  let doc := Rust.fullDoc.fullDocWith a a.name a.stack [] a.features (Rust.residueDoc [a])
  let doc := if A.hasOk then insertBeforeSafety doc (A.okDoc s) else doc
  s!"\n{goDoc (goName a.name) doc}//\n//go:noescape\nfunc {goName a.name}({s.decl}) {A.results}\n"

/-! ## Dispatchers -/

/-- The condition under which the dispatcher may call `a`: every feature it
requires (`Artifact.features`). -/
def cond (a : EmitArtifact) : String :=
  match a.features with
  | [] => "true"
  | fs => " && ".intercalate (fs.map featureVar)

/-- The name of the function the dispatchers call with their stub's `ok`,
which panics unless it is true (`modeCheck`). -/
def modeCheckName : String := "vgCheckMode"

/-- That function, once in the package, where the stubs have `ok`: a stub's
`ok` is false only if the mode is not one Go code leaves it in, so no test
makes it panic: its panic is marked as code no test can cover. -/
def Arch.modeCheck : String :=
  String.join ((wrapLine 80 "// " "// " s!"{modeCheckName} panics unless ok: a stub returns ok \
    false only if {A.modeDoc} (see each stub's documentation).").map (· ++ "\n")) ++
  s!"func {modeCheckName}(ok bool) \{\n" ++
  "\tif !ok {\n" ++
  "\t\t// Go code never does that: no test can make a stub fail.\n" ++
  "\t\t// NO-COVERAGE-START\n" ++
  s!"\t\tpanic(\"verified-garbage: {A.modeDoc}\")\n" ++
  "\t\t// NO-COVERAGE-END\n\t}\n}\n"

/-- The variable that says whether the dispatcher runs the implementation
`a`: set once, from the CPU's features (`cond`), and registered
(`registration`), as Go's own implementations' are, so that tests can
choose each implementation. -/
def useVar (a : EmitArtifact) : String := s!"use{(goName a.name).capitalize}"

/-- The Go name of the dispatcher of the function whose base is `b`
(`Rust.dispatcher`'s `<name>_auto`). -/
def autoName (b : EmitArtifact) : String := goName s!"{b.name}_auto"

/-- The name `a`, an implementation of the function whose base is `b`, is
registered under, in capitals as Go names its own (`AVX2`, `SHA-NI`): its
suffix (`IFMA` of `vg_ecdh_p384_ifma`), or its name. -/
def implName (b a : EmitArtifact) : String :=
  if a.name.startsWith (b.name ++ "_") then (a.name.drop (b.name.length + 1)).toString.toUpper
  else a.name

/-- The registration of `a`, of the function whose base is `b`: under the
function's name and its own (`implName`). -/
def registration (b a : EmitArtifact) : String :=
  s!"\t{registerName}(\"{b.name}\", \"{implName b a}\", &{useVar a})\n"

/-- The dispatcher of a function whose implementations are `ss`, in order,
and then `base`, which needs no feature, documented as the Rust emitter
documents its dispatcher: the base's documentation, for the largest stack of
its implementations and without CPU features; before it, each
implementation's variable (`useVar`). -/
def Arch.dispatcher (base : Stub) (ss : List Stub) : String :=
  let args := ", ".intercalate (base.words.map (·.name))
  let vars := ss.map fun s =>
    "\n" ++ String.join ((wrapLine 80 "// " "// " s!"{useVar s.art} is whether \
      {autoName base.art} may run {goName s.art.name}: whether the CPU has the features it \
      requires, unless a test chose another implementation.").map (· ++ "\n")) ++
    s!"var {useVar s.art} = {cond s.art}\n"
  let b := base.art
  let all := b :: ss.map (·.art)
  let stack := all.foldl (fun n a => max n a.stack) 0
  let order := if ss.isEmpty then
      s!"It runs {goName b.name}, the function's only implementation here"
    else
      s!"It runs the first of these implementations that its variable allows (`use…`), in \
        the order of their registration file: " ++
      ", ".intercalate ((ss ++ [base]).map (goName ·.art.name))
  let note := order ++ (if A.hasOk then
      s!", and panics ({modeCheckName}) if its stub did not run it: if {A.modeDoc}."
    else ".")
  let doc := Rust.fullDoc.fullDocWith b s!"{b.name}_auto" stack [] [] (note :: Rust.residueDoc all)
  let body := if A.hasOk then
      "\tvar r uint32\n\tvar ok bool\n\t" ++
      String.join (ss.map fun s =>
        s!"if {useVar s.art} \{\n\t\tr, ok = {goName s.art.name}({args})\n\t} else ") ++
      s!"\{\n\t\tr, ok = {goName b.name}({args})\n\t}\n\t{modeCheckName}(ok)\n\treturn r\n"
    else
      String.join (ss.map fun s =>
        s!"\tif {useVar s.art} \{\n\t\treturn {goName s.art.name}({args})\n\t}\n") ++
      s!"\treturn {goName b.name}({args})\n"
  String.join vars ++ s!"\n{goDoc (autoName b) doc}" ++
  s!"func {autoName b}({base.decl}) uint32 \{\n" ++ body ++ "}\n"

/-! ## A package's files -/

def header : String :=
  "// Code generated by lean/EmitGo.lean of verified-garbage. DO NOT EDIT.\n"

/-- The artifacts of `as` the Go package of the functions `apis` is made
from: the implementations of those functions, and of the functions that set
the mode (`Api.mode`), which the stubs call where they set it, that nothing
but the CPU's features chooses. An implementation chosen by vendor, `extra`
features or microarchitecture (`Artifact.vendor`, `extra`, `notWith`) is
left out: the Go dispatchers choose by features alone, and run the
function's next implementation in its place. -/
def select {T : Target} (apis : List String) (as : List (Artifact T)) : List (Artifact T) :=
  as.filter fun a => (apis.contains a.api.name || a.api.mode.isSome) &&
    a.vendor.isNone && a.extra.isEmpty && a.notWith.isEmpty

/-- The generated files of the package `pkg` on the architecture `A`, of the
functions `apis` and the artifacts `as` (`select`'s), as paths relative to
the module's directory, after the checks of every emitter
(`Rust.Checked.check`), the stubs' (`checkStub`) and the architecture's
(`checkLines`); an error also if no artifact implements a function of
`apis`, or if a function has no dispatcher (its base requires CPU features),
which Go code could then not call. -/
def Arch.files (pkg : String) (apis : List String) (as : List (Artifact A.target.toTarget)) :
    Except String (List (String × String)) := do
  let t := A.target.name
  let c := Rust.Checked.of A.target as A.mode
  c.check
  let own := c.callable
  for n in apis do
    unless own.any (·.api.name == n) do
      throw s!"{t}: {n}: no artifact Go can call implements it"
  let fns : List (String × List Line) :=
    c.ps.map (fun p => (p.own.name, p.lines)) ++ c.l.hs.map fun h => (h.name, h.lines)
  for (n, ls) in fns do A.checkLines n ls
  forMPar own A.checkStub
  let stubs := own.map (A.stubOf c.needs)
  let stubOfName (n : String) := stubs.find? (·.art.name == n)
  let groups := c.modules.flatMap fun m => groupsOf ((c.inModule m).filter (·.api.mode.isNone))
  for g in groups do
    unless g.base.features.isEmpty do
      throw s!"{t}: {g.base.name}, a function's base implementation, requires CPU features"
  let dispatched : List (Stub × List Stub) := groups.filterMap fun g =>
    (stubOfName g.base.name).map fun b => (b, g.arms.filterMap fun a => stubOfName a.impl.name)
  let dispatchers := dispatched.map fun (b, ss) => A.dispatcher b ss
  let registrations := dispatched.flatMap fun (b, ss) => ss.map (registration b.art ·.art)
  -- The tables, each once.
  let tables := (c.ps.flatMap (·.tables) ++ c.l.hs.flatMap (·.tables)).foldl (init := [])
    fun acc (n, ws) => if acc.any (·.1 == n) then acc else acc ++ [(n, ws)]
  let asm := header ++ "\n//go:build !purego\n\n#include \"textflag.h\"\n\n" ++
    String.join (tables.map fun (n, ws) => tableData n ws) ++
    String.join (fns.map fun (n, ls) => A.localFunction n ls) ++
    String.join (stubs.map A.stubText)
  let go := header ++ "\n//go:build !purego\n\npackage " ++ pkg ++ "\n" ++
    String.join (stubs.map A.stubDecl) ++ String.join dispatchers ++
    (if A.hasOk && !dispatchers.isEmpty then "\n" ++ A.modeCheck else "") ++
    (if registrations.isEmpty then "" else
      "\nfunc init() {\n" ++ String.join registrations ++ "}\n")
  return [(s!"{pkg}/vg_{A.goarch}.s", asm), (s!"{pkg}/vg_{A.goarch}.go", go)]

/-! ## Writing the files -/

/-- The module's directory, from `lean/`. -/
def moduleDir : String := "../go"

/-- Whether the emitter owns the file `p`: one named `vg_*` (see "What the
emitter owns"). -/
def owned (p : System.FilePath) : Bool :=
  (p.fileName.getD "").startsWith "vg_"

/-- `[--check] [DIR]`: writes the generated files `files` (each
architecture's `Arch.files`, or why it has none) under `DIR`, the module's
directory (`moduleDir`, the default), and removes every other file the
emitter owns there (`owned`); or, with `--check`, writes nothing and fails
if those on disk differ or another such file is there. -/
def run (args : List String) (files : List (Except String (List (String × String)))) :
    IO UInt32 := do
  let some (check, dir) := (match args with
      | [] => some (false, moduleDir)
      | ["--check"] => some (true, moduleDir)
      | [d] => if d.startsWith "-" then none else some (false, d)
      | ["--check", d] => if d.startsWith "-" then none else some (true, d)
      | _ => none : Option (Bool × String)) | do
    IO.eprintln "usage: lake env lean --run EmitGo.lean [--check] [DIR]"
    return 2
  let dir : System.FilePath := dir
  let mut fs : List (String × String) := []
  for f in files do
    match f with
    | .ok l => fs := fs ++ l
    | .error e => do IO.eprintln e; return 1
  if let some (n, _) := fs.find? fun (n, _) => (fs.filter (·.1 == n)).length > 1 then
    IO.eprintln s!"{n} is written twice"
    return 1
  let mut ok := true
  for (n, text) in fs do
    let p := dir / n
    if check then
      let cur ← if ← p.pathExists then IO.FS.readFile p else pure ""
      if cur != text then
        IO.eprintln s!"{p} is out of date"
        ok := false
    else
      if let some d := p.parent then IO.FS.createDirAll d
      IO.FS.writeFile p text
      IO.println s!"wrote {p}"
  if ← dir.pathExists then
    let expected := fs.map fun (n, _) => (dir / n).normalize
    for p in ← dir.walkDir do
      if (← p.isDir) || !owned p || expected.contains p.normalize then continue
      if check then
        IO.eprintln s!"{p} is not generated from any artifact"
        ok := false
      else
        IO.FS.removeFile p
        IO.println s!"removed stale {p}"
  unless ok do
    IO.eprintln "run `lake env lean --run EmitGo.lean` in lean/ and commit the result"
  return if ok then 0 else 1

end VG.Go
