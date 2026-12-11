module

public import VerifiedGarbage.TCB.Rust
public import VerifiedGarbage.TCB.X86_64.Go.Print

/-!
# The Go emitter: verified functions as a Go package's amd64 assembly

**Trusted.** What `EmitGo.lean` runs: from the artifacts of the Go ABI0
target (`TCB/X86_64/Go/Target.lean`), the x86-64 registrations' artifacts
of the functions `EmitGo.lean` names, it writes two files for one Go package,
and the table of the CPU features its dispatchers test:

* `vg_amd64.s`, Go assembly (`TCB/X86_64/Go/Print.lean`):
  * every table of constants as file-local read-only data
    (`DATA`/`GLOBL name<>(SB), RODATA|NOPTR`);
  * every artifact and every internal function (`Rust.internalsOf`) as a
    file-local function, `TEXT name<>(SB), NOSPLIT|NOFRAME, $0-0`, its code
    as the model runs it, aligned to 64 bytes (`PCALIGN $64`, as the System
    V printer's `.p2align 6`). Its code writes the stack pointer only in
    its frames' pushes and pops (`Artifact.spSafe`), which the printer
    writes as `PUSHQ`/`POPQ` and `ADJSP`, and in its calls (`CALL`, `RET`):
    the assembler records each of them in the function's `pcsp` table, so
    that Go's tracebacks unwind through the function, and the linker's
    `NOSPLIT` check (`StackNosplitBase`, 800 bytes) adds up the stack of
    every chain of calls from a stub, every call being direct;
  * for every artifact, an ABI0 *stub*, `TEXT ·name(SB), NOSPLIT, $8-N`,
    which Go code calls through the declaration in `vg_amd64.go` (see
    "Stubs").
* `vg_amd64.go`: the stubs' declarations (`//go:noescape`), and each
  function's *dispatcher*, `name_auto`, which calls the first of its
  implementations, in the order of their registration file, whose variable
  allows it (`useVar`), as Go's own dispatchers do: each variable says, once,
  whether the CPU has the features the implementation requires (as
  `Rust.dispatcher` tests them), which a package of variables reports, and
  is registered with a package `impl` (`registration`), whose `Select` a
  test runs each implementation with. Those packages are the standard
  library's (`crypto/internal/fips140deps/cpu`, `crypto/internal/impl`), or
  the module's (`stdDeps`, `moduleDeps`). The two outputs differ only there.
* the module's `vg_export_amd64.go`, which exports each dispatcher for the
  module's tests (`exportFile`);
* the module's `cpu/vg_features.go`, the variables of the features the
  dispatchers test, from `golang.org/x/sys/cpu` (`featuresFile`).

The module's generated files are its directory `generated/`, which holds no
other file: so that what is reviewed of the module, its tests, is what is
outside it (`run`).

It runs the checks every emitter runs on a target's artifacts
(`Rust.Checked.check`, the System V crate's: every call is of the code the model
runs for it, the features each artifact declares are those its code
requires, every instruction is one the printer can print, the calls and
frames take no more stack than the contract is for, the implementations of a
function have its signature and a dispatcher that may choose each, …), and
refuses what the Go stubs cannot call (`checkStub`): tables of functions,
functions of public address, a parameter that is not an integer, an array or
a slice, more arguments than argument registers, a result that is not a
`u32`, an implementation chosen by vendor, `extra` features or `notWith`.

## Stubs

A stub is the Go ABI0 function Go code calls. It declares a frame of 8
bytes, and:

1. saves MXCSR in its frame (`STMXCSR 0(SP)`): Go's ABI
   makes its status bits callee-save, and `vg_mcdt_enter` sets them;
2. if the function's code, or a function it calls, has an instruction
   MXCSR-configuration-dependent timing affects (`Rust.needsMcdtAll`, as the
   System V dispatchers decide), calls `vg_mcdt_enter`, and if it returns
   other than 1, restores MXCSR and returns `ok = false` without calling the
   function (the dispatcher panics, as `verified_garbage_cpu::mcdt_entered`
   asserts on System V);
3. loads the arguments from the argument frame (`name+off(FP)`) into the
   System V argument registers, in the order of the signature's words
   (`X86_64.argRegs`, `X86_64.abi`), a 32-bit one with `MOVL`;
4. calls the function;
5. restores MXCSR (`LDMXCSR 0(SP)`), and stores the result and `ok = true`.

The frame is public memory: what the function leaves below its stack
pointer is what its caller left there and public data (`X86_64.NoResidue`),
and the frame is the caller's of it.
-/

@[expose] public section

namespace VG.GoEmit

open VG.Rust VG.X86_64

/-- The Go target with its printer. -/
def target : EmitTarget := .of X86_64Go.target X86_64Go.emitter

/-- The structured code's label line `20:` as Go's `L20:`; other text as it is. -/
def labelLine (s : String) : String :=
  if s.endsWith ":" && (s.dropEnd 1).toString.all Char.isDigit && s.length > 1 then
    "L" ++ s
  else s

/-- A file-local symbol. -/
def local_ (n : String) : String := n ++ "<>(SB)"

/-- The Go text of a line of a function's body. -/
def goLine : Line → String
  | .text s => labelLine s
  | .call n => s!"CALL {local_ n}"
  | .sym reg _ n => s!"LEAQ {local_ n}, {reg}"
  | .code asm _ => asm

/-- Whether a line is a label (no instruction). -/
def isLabel : Line → Bool
  | .text s => (labelLine s).endsWith ":"
  | _ => false

/-- A file-local function: its `TEXT`, alignment and lines. -/
def localFunction (name : String) (lines : List Line) : String :=
  s!"\nTEXT {local_ name}, NOSPLIT|NOFRAME, $0-0\n\tPCALIGN $64\n" ++
    String.join (lines.map fun l =>
      if isLabel l then goLine l ++ "\n" else "\t" ++ goLine l ++ "\n")

/-- `0x` and 16 hexadecimal digits. -/
def hex64 (w : BitVec 64) : String :=
  let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  "0x" ++ String.ofList ((List.range 16).reverse.map fun i => d (w.toNat / 16 ^ i % 16))

/-- A table of constants as file-local read-only data. -/
def tableData (n : String) (ws : List (BitVec 64)) : String :=
  String.join (ws.zipIdx.map fun (w, i) => s!"DATA {n}<>+{8 * i}(SB)/8, ${hex64 w}\n") ++
    s!"GLOBL {local_ n}, RODATA|NOPTR, ${8 * ws.length}\n"

/-! ## Go declarations -/

/-- Go's reserved words, which no parameter may be named. -/
def goKeywords : List String :=
  ["break", "case", "chan", "const", "continue", "default", "defer", "else", "fallthrough",
    "for", "func", "go", "goto", "if", "import", "interface", "map", "package", "range",
    "return", "select", "struct", "switch", "type", "var", "ok", "ret"]

/-- A parameter name is a Go identifier of lowercase letters, digits and
underscores, not a reserved word nor the stub's results' names. -/
def goIdent (n : String) : Bool :=
  !goKeywords.contains n && (n.toList.headD '0').isLower &&
    n.all fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_'

def goElem : Elem → Option String
  | .u8 => some "byte" | .u16 => some "uint16" | .u32 => some "uint32" | .u64 => some "uint64"
  | .array .. => none

def goInt : IntTy → String | .u32 => "uint32" | .u64 => "uint64" | .usize => "uint"

/-- One argument word of the stub: its Go name and type, its size, and the
register it goes in. -/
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
size, in order), the result's offset (after them, aligned to 8), `ok`'s, and
the argument frame's size (`ok`'s end, unaligned, as Go's `vet` asmdecl expects). -/
def layout (ws : List Word) : List (Word × Nat) × Nat × Nat × Nat :=
  let (offs, end_) := ws.foldl (init := ([], 0)) fun (acc, off) w =>
    let o := roundUp off w.size
    (acc ++ [(w, o)], o + w.size)
  let r := roundUp end_ 8
  (offs, r, r + 4, r + 5)

/-- What the stub of an artifact is: its words and the stack it gives the call. -/
structure Stub where
  art : EmitArtifact
  words : List Word
  mcdt : Bool

/-- The Go feature variable of `crypto/internal/fips140deps/cpu` that reports
the CPU feature `f` (`ISA.requires`'s names), or `none`. -/
def featureVar (f : String) : Option String :=
  ([("adx", "X86HasADX"), ("aes", "X86HasAES"), ("avx", "X86HasAVX"), ("avx2", "X86HasAVX2"),
    ("bmi1", "X86HasBMI1"), ("bmi2", "X86HasBMI2"), ("pclmulqdq", "X86HasPCLMULQDQ"),
    ("sha", "X86HasSHA"), ("sse4.1", "X86HasSSE41"), ("ssse3", "X86HasSSSE3"),
    ("popcnt", "X86HasPOPCNT"), ("avx512f", "X86HasAVX512F"), ("avx512vl", "X86HasAVX512VL"),
    ("avx512bw", "X86HasAVX512BW"), ("avx512dq", "X86HasAVX512DQ"),
    ("avx512ifma", "X86HasAVX512IFMA")] : List (String × String)).lookup f

/-- The stub's words of a signature, or why there are none. -/
def wordsOf (sig : Sig) : Except String (List Word) := do
  return (← sig.params.mapM paramWords).flatten

/-- The words, or none if `checkStub` failed. -/
def wordsOrNil (sig : Sig) : List Word :=
  match wordsOf sig with
  | .ok ws => ws
  | .error _ => []

/-- `a` has a stub: why it has none, if not. -/
def checkStub (a : EmitArtifact) : Except String Unit := do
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
  unless ws.length ≤ argRegs.length do
    throw s!"{t}: {a.name} takes arguments on the stack, which a Go stub does not pass"
  for w in ws do
    unless goIdent w.name do
      throw s!"{t}: {a.name}'s parameter {w.name} is not a Go identifier the stub may use"
  for f in a.features do
    unless (featureVar f).isSome do
      throw s!"{t}: {a.name} requires the CPU feature {f}, which the Go dispatcher cannot test"

/-- The stub of `a` (after `checkStub`). -/
def stubOf (needs : EmitArtifact → Bool) (a : EmitArtifact) : Stub :=
  ⟨a, wordsOrNil a.sig, needs a⟩

/-- The Go name of the function `n`, in Go's mixed caps: `vg_ecdh_p384_ifma`
gives `vgEcdhP384Ifma`. The stubs, dispatchers and variables of the Go
package have their functions' names so; the verified functions, file-local
symbols of the assembly (`localFunction`), keep theirs. -/
def goName (n : String) : String :=
  match n.splitOn "_" with
  | [] => n
  | h :: t => h ++ String.join (t.map String.capitalize)

/-- The stub's text. -/
def stubText (s : Stub) : String :=
  let (offs, r, ok, size) := layout s.words
  let loads := (offs.zip argRegs).map fun ((w, o), reg) =>
    if w.size == 4 then s!"\tMOVL {w.name}+{o}(FP), {Reg.go reg}\n"
    else s!"\tMOVQ {w.name}+{o}(FP), {Reg.go reg}\n"
  let call (n : String) := s!"\tCALL {local_ n}\n"
  s!"\n// func {goName s.art.name}({decl s}) (ret uint32, ok bool)\n" ++
  s!"TEXT ·{goName s.art.name}(SB), NOSPLIT, $8-{size}\n" ++
  s!"\tSTMXCSR 0(SP)\n" ++
  (if s.mcdt then call mcdtEnter ++ "\tCMPL AX, $1\n\tJNE mcdt_failed\n" else "") ++
  String.join loads ++ call s.art.name ++
  s!"\tLDMXCSR 0(SP)\n\tMOVL AX, ret+{r}(FP)\n\tMOVB $1, ok+{ok}(FP)\n\tRET\n" ++
  (if s.mcdt then
    s!"mcdt_failed:\n\tLDMXCSR 0(SP)\n\tMOVL $0, ret+{r}(FP)\n\tMOVB $0, ok+{ok}(FP)\n\tRET\n"
  else "")
where
  decl (s : Stub) : String := ", ".intercalate (s.words.map fun w => s!"{w.name} {w.ty}")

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

/-- What a stub's `ok` says: whether it ran the function, which it does
unless it needs Intel's mitigation of MCDT and `vg_mcdt_enter` finds MXCSR's
control bits other than the default. -/
def okDoc (s : Stub) : String :=
  if s.mcdt then
    s!"This is its ABI0 stub, which returns ok false and ret 0, without running it, if and \
      only if {mcdtEnter} returns 0: if MXCSR's control bits are not the default \
      (`VG.Spec.Mcdt.enterApi`); and otherwise ok true and ret what it returns."
  else "This is its ABI0 stub, which returns ok true and ret what it returns."

/-- The stub's Go declaration, with its function's documentation as the
Rust emitter writes it (but the bytes it writes, which the Go package has no
constant for), and what `ok` says. -/
def stubDecl (s : Stub) : String :=
  let a := s.art
  let doc := Rust.fullDoc.fullDocWith a a.name a.stack [] a.features (Rust.residueDoc [a])
  s!"\n{goDoc (goName a.name) (insertOk doc (okDoc s))}" ++
  s!"//\n//go:noescape\nfunc {goName a.name}({stubText.decl s}) (ret uint32, ok bool)\n"
where
  /-- `doc` with the paragraph `p` before its `# Safety` section, if it has one. -/
  insertOk (doc p : String) : String :=
    match doc.splitOn "\n\n# Safety\n\n" with
    | [d, rest] => d ++ "\n\n" ++ p ++ "\n\n# Safety\n\n" ++ rest
    | _ => doc ++ "\n\n" ++ p

/-- The condition under which the dispatcher calls `a`: every feature it
requires (`Artifact.features`), or `true`. -/
def cond (a : EmitArtifact) : String := condOf a.features
where
  /-- The test that the CPU has the features `fs`, or `true`. -/
  condOf (fs : List String) : String :=
    match fs.filterMap featureVar with
    | [] => "true"
    | vs => " && ".intercalate (vs.map ("cpu." ++ ·))

/-- The name of the function the dispatchers call with their stub's `ok`,
which panics unless it is true (`mxcsrCheck`). -/
def mxcsrCheckName : String := "vgCheckMXCSR"

/-- That function, once in the package: a stub's `ok` is false only if
MXCSR's control bits are not the default, which Go code never changes, so
no test makes it panic: its panic is marked as code no test can cover. -/
def mxcsrCheck : String :=
  s!"\n// {mxcsrCheckName} panics unless ok: a stub returns ok false only if MXCSR's control\n" ++
  "// bits are not the default (see each stub's documentation).\n" ++
  s!"func {mxcsrCheckName}(ok bool) \{\n" ++
  "\tif !ok {\n" ++
  "\t\t// Go code never changes MXCSR's control bits: no test can make a stub fail.\n" ++
  "\t\t// NO-COVERAGE-START\n" ++
  "\t\tpanic(\"verified-garbage: MXCSR's control bits are not the default\")\n" ++
  "\t\t// NO-COVERAGE-END\n\t}\n}\n"

/-- The variable that says whether the dispatcher runs the implementation
`a`: set once, from the CPU's features (`cond`), and registered with `impl`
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

/-- The registration of `a`, of the function whose base is `b`, with
`impl.Register`: under the function's name, which has no slash, and its
own (`implName`). -/
def registration (b a : EmitArtifact) : String :=
  s!"\timpl.Register(\"{b.name}\", \"{implName b a}\", &{useVar a})\n"

/-- The dispatcher of a function whose implementations are `ss`, in order
(the base, which needs no feature, last), documented as the Rust emitter
documents its dispatcher: the base's documentation, for the largest stack of
its implementations and without CPU features; before it, each
implementation's variable (`useVar`). -/
def dispatcher (base : Stub) (ss : List Stub) : String :=
  let args := ", ".intercalate (base.words.map (·.name))
  let vars := ss.map fun s =>
    "\n" ++ String.join ((wrapLine 80 "// " "// " s!"{useVar s.art} is whether \
      {autoName base.art} may run {goName s.art.name}: whether the CPU has the features it \
      requires, unless a test chose another implementation.").map (· ++ "\n")) ++
    s!"var {useVar s.art} = {cond s.art}\n"
  let arms := ss.map fun s =>
    s!"if {useVar s.art} \{\n\t\tr, ok = {goName s.art.name}({args})\n\t} else "
  let b := base.art
  let all := b :: ss.map (·.art)
  let stack := all.foldl (fun n a => max n a.stack) 0
  let note := s!"It runs the first of these implementations that its variable allows (`use…`), in \
    the order of their registration file: " ++
    ", ".intercalate ((ss ++ [base]).map (goName ·.art.name)) ++
    s!", and panics ({mxcsrCheckName}) if its stub did not run it: if MXCSR's control bits are \
    not the default."
  let doc := Rust.fullDoc.fullDocWith b s!"{b.name}_auto" stack [] [] (note :: Rust.residueDoc all)
  String.join vars ++ s!"\n{goDoc (autoName b) doc}" ++
  s!"func {autoName b}({stubText.decl base}) uint32 \{\n\tvar r uint32\n\tvar ok bool\n" ++
    "\t" ++ String.join arms ++ s!"\{\n\t\tr, ok = {goName b.name}({args})\n\t}\n" ++
    s!"\t{mxcsrCheckName}(ok)\n" ++
    "\treturn r\n}\n"

def header : String :=
  "// Code generated by lean/EmitGo.lean of verified-garbage. DO NOT EDIT.\n"

/-- The packages `vg_amd64.go` imports: `cpu`, whose variables say the
CPU's features (`featureVar`), and `impl`, which registers the
implementations (`registration`). -/
structure Deps where
  cpu : String
  impl : String

/-- Go's standard library's: `crypto/internal/fips140deps/cpu` and
`crypto/internal/impl`. -/
def stdDeps : Deps := ⟨"crypto/internal/fips140deps/cpu", "crypto/internal/impl"⟩

/-- The module `go/`'s: its own `cpu`, which reads the features from
`golang.org/x/sys/cpu` (`featuresFile`), and its own `impl`, which has the
standard library's API. -/
def moduleDeps : Deps :=
  ⟨"github.com/pyca/verified-garbage/go/generated/cpu", "github.com/pyca/verified-garbage/go/impl"⟩

/-- An import of `vg_amd64.go`'s, as a line of its `import` block. -/
def Deps.line (p : String) : String := s!"\t\"{p}\""

/-- The module's `cpu/vg_features.go`: a variable of each feature `fs`
(`featureVar`'s name), the dispatchers' tests of the CPU, which
`golang.org/x/sys/cpu` reports, as Go's `crypto/internal/fips140deps/cpu`
names them. -/
def featuresFile (fs : List String) : String :=
  let vs := ((fs.mergeSort (· ≤ ·)).filterMap featureVar)
  -- Padded as gofmt aligns them.
  let pad (n : Nat) (t : String) := t ++ "".pushn ' ' (n - t.length)
  let wv := vs.foldl (fun n v => max n v.length) 0
  header ++ "\npackage cpu\n\nimport \"golang.org/x/sys/cpu\"\n\nvar (\n" ++
    String.join (vs.map fun v => s!"\t{pad wv v} = cpu.X86.{(v.drop 3).toString}\n") ++ ")\n"

/-- The exported name of the dispatcher of `b` (`autoName`, capitalized:
`VgEcdhP384Auto`). -/
def exportName (b : EmitArtifact) : String := (autoName b).capitalize

/-- The module's `vg_export_amd64.go` of the package `pkg`, for its tests,
which are outside it: a variable that exports the dispatcher of each base
`bs` (`exportName`). -/
def exportFile (pkg : String) (bs : List EmitArtifact) : String :=
  let exportOf (b : EmitArtifact) : String :=
    s!"\n// {exportName b} is {autoName b}, for the module's tests.\n" ++
    s!"var {exportName b} = {autoName b}\n"
  header ++ "\n//go:build !purego\n\npackage " ++ pkg ++ "\n" ++ String.join (bs.map exportOf)

/-- The generated text of the package `pkg`: `vg_amd64.s`, and
`vg_amd64.go` for the packages it imports (`Deps`), which are only its
`import`. -/
structure Output where
  asm : String
  go : Deps → String
  /-- The module's `cpu/vg_features.go` (`featuresFile`). -/
  features : String
  /-- The module's `vg_export_amd64.go` of the package (`exportFile`). -/
  exports : String

/-- The package `pkg` of the artifacts `as`, after the checks of every
emitter (`Rust.Checked.check`), and the stubs' (`checkStub`); an error also if a
function has no dispatcher (its base requires CPU features), which Go code
could then not call. -/
def output (pkg : String) (as : List (Artifact X86_64Go.target)) :
    Except String Output := do
  let c := Rust.Checked.of target as
  c.check
  let own := c.arts.filter (·.name != mcdtEnter)
  forMPar own checkStub
  let stubs := own.map (stubOf c.needs)
  let stubOfName (n : String) := stubs.find? (·.art.name == n)
  let groups := c.modules.flatMap fun m => groupsOf ((c.inModule m).filter (·.name != mcdtEnter))
  let fs := groups.filter (·.base.features.isEmpty)
  unless groups.length == fs.length do
    throw s!"{target.name}: a function's base implementation requires CPU features"
  let dispatched : List (Stub × List Stub) := fs.filterMap fun g =>
    match stubOfName g.base.name with
    | none => none
    | some b => some (b, g.arms.filterMap fun a => stubOfName a.impl.name)
  let dispatchers := dispatched.map fun (b, ss) => dispatcher b ss
  let registrations := dispatched.flatMap fun (b, ss) => ss.map (registration b.art ·.art)
  -- The tables, each once.
  let tables := (c.ps.flatMap (·.tables) ++ c.l.hs.flatMap (·.tables)).foldl (init := [])
    fun acc (n, ws) => if acc.any (·.1 == n) then acc else acc ++ [(n, ws)]
  let fns : List (String × List Line) :=
    c.ps.map (fun p => (p.own.name, p.lines)) ++ c.l.hs.map fun h => (h.name, h.lines)
  let asm := header ++ "\n//go:build !purego\n\n#include \"textflag.h\"\n\n" ++
    String.join (tables.map fun (n, ws) => tableData n ws) ++
    String.join (fns.map fun (n, ls) => localFunction n ls) ++
    String.join (stubs.map stubText)
  let body := String.join (stubs.map stubDecl) ++ String.join dispatchers ++
    (if dispatchers.isEmpty then "" else mxcsrCheck) ++
    (if registrations.isEmpty then "" else
      "\nfunc init() {\n" ++ String.join registrations ++ "}\n")
  let go (d : Deps) := header ++ "\n//go:build !purego\n\npackage " ++ pkg ++ "\n\n" ++
    s!"import (\n{Deps.line d.cpu}\n{Deps.line d.impl}\n)\n" ++ body
  return { asm, go, features := featuresFile (dedup (stubs.flatMap (·.art.features)))
           exports := exportFile pkg (fs.map (·.base)) }

/-- The generated files of the module `go/`, as paths relative to its
directory `generated/`: the package `nistec`, whose dispatchers read the
CPU's features from the package `cpu` (`moduleDeps`), and that package's
table of them. -/
def Output.moduleFiles (o : Output) : List (String × String) :=
  [("nistec/vg_amd64.s", o.asm), ("nistec/vg_amd64.go", o.go moduleDeps),
   ("nistec/vg_export_amd64.go", o.exports), ("cpu/vg_features.go", o.features)]

/-- The generated files of Go's `crypto/internal/fips140/nistec`, whose
dispatchers read the CPU's features from the standard library (`stdDeps`). -/
def Output.stdFiles (o : Output) : List (String × String) :=
  [("vg_amd64.s", o.asm), ("vg_amd64.go", o.go stdDeps)]

/-- Checks that the two `vg_amd64.go` of `o`, the module's and Go's, differ
only in the lines of their imports (`Deps`), which each has once: so that
what the module's tests and checks find of its package hold of Go's copy,
whose `vg_amd64.s` is the same text (`Output.asm`), but that copy's imports. -/
def checkStd (o : Output) : Except String Unit := do
  let m := (o.go moduleDeps).splitOn "\n"
  let s := (o.go stdDeps).splitOn "\n"
  unless m.length == s.length do
    throw "vg_amd64.go: Go's copy has other lines than the module's"
  let diff := (m.zip s).filter fun (a, b) => a != b
  let imports := [moduleDeps.cpu, moduleDeps.impl].map Deps.line
  unless diff == [(Deps.line moduleDeps.cpu, Deps.line stdDeps.cpu),
      (Deps.line moduleDeps.impl, Deps.line stdDeps.impl)] &&
      imports.all (m.count · == 1) do
    throw "vg_amd64.go: Go's copy differs from the module's other than in its imports"

/-- The options of `run`. -/
structure Options where
  check : Bool := false
  std : Bool := false
  dir : Option String := none

def parseArgs : List String → Options → Option Options
  | [], o => if o.std && o.dir.isNone then none else some o
  | "--check" :: r, o => parseArgs r { o with check := true }
  | "--std" :: r, o => parseArgs r { o with std := true }
  | d :: r, o => if o.dir.isNone && !d.startsWith "-" then parseArgs r { o with dir := some d }
    else none

/-- The module's directory of generated files, from `lean/`. -/
def moduleDir : String := "../go/generated"

/-- `[--check] [DIR]`: writes the generated files of the module
(`Output.moduleFiles`) into `DIR`, the module's `generated/` (`moduleDir`, the
default), and removes every other file there, or, with `--check`, writes
nothing and fails if those on disk differ or another file is there.
`--std DIR` writes Go's `src/crypto/internal/fips140/nistec`'s
(`Output.stdFiles`) into `DIR` instead: the same `vg_amd64.s`, and a
`vg_amd64.go` that imports the standard library's `cpu` and `impl`.
Either way it first checks that the two `vg_amd64.go` differ only there
(`checkStd`). It writes (or checks) with its own the files of the other
architectures' emitters, `more std` (arm64's, `TCB/AArch64/Go/Emit.lean`),
which are files of the same package: so that none is another's to remove. -/
def run (apis : List String) (all : List (Artifact X86_64Go.target)) (args : List String)
    (more : Bool → Except String (List (String × String)) := fun _ => .ok []) :
    IO UInt32 := do
  let some o := parseArgs args {} | do
    IO.eprintln "usage: lake env lean --run EmitGo.lean [--check] [--std] [DIR]"
    return 2
  for n in apis do
    unless all.any (·.api.name == n) do
      IO.eprintln s!"{n}: no x86-64 artifact implements it"
      return 1
  let out ← match output "nistec" all with
    | .ok out => pure out
    | .error e => do IO.eprintln e; return 1
  if let .error e := checkStd out then
    IO.eprintln e
    return 1
  let more ← match more o.std with
    | .ok fs => pure fs
    | .error e => do IO.eprintln e; return 1
  let fs := (if o.std then out.stdFiles else out.moduleFiles) ++ more
  let dir : System.FilePath := o.dir.getD moduleDir
  let mut ok := true
  for (n, text) in fs do
    let p := dir / n
    unless o.check do
      if let some d := p.parent then IO.FS.createDirAll d
    if o.check then
      let cur ← if ← p.pathExists then IO.FS.readFile p else pure ""
      if cur != text then
        IO.eprintln s!"{p} is out of date"
        ok := false
    else
      IO.FS.writeFile p text
      IO.println s!"wrote {p}"
  -- Every other file of the module's `generated/` (Go's tree holds others).
  if !o.std && (← dir.pathExists) then
    for p in ← dir.walkDir do
      if (← p.isDir) || fs.any (fun (n, _) => dir / n == p) then continue
      if o.check then
        IO.eprintln s!"{p} is not generated"
        ok := false
      else
        IO.FS.removeFile p
        IO.println s!"removed {p}"
  return if ok then 0 else 1

end VG.GoEmit
