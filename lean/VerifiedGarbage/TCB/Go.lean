module

public import VerifiedGarbage.TCB.Rust

/-!
# The Go emitter: verified functions as the assembly of a Go package

**Trusted.** What `Emit.lean` runs for a Go target (`Emit.goTargets`,
`TCB/Emit.lean`). As `TCB/Rust.lean` writes a target's
artifacts as a Rust crate, this writes those of a Go target (`Arch`: Go's
ABI0 on amd64, `TCB/X86_64/Go/`, and on arm64, `TCB/AArch64/Go/`) as two
files of each of its Go packages, one per algorithm (`packages`), for each
architecture:

* `vg_<goarch>.s`, Go assembly:
  * every table of constants as file-local read-only data
    (`DATA`/`GLOBL name<>(SB), RODATA|NOPTR`);
  * every artifact and every internal function (`Rust.internalsOf`) as a
    file-local function, `TEXT name<>(SB), <Arch.textFlags>, $0-0` (or with
    the frame its code opens with: `Arch.frame`), its code
    as the model runs it and as the target's printer prints it, with no
    alignment of its own (no `PCALIGN`, where the other printers end a
    function with `.p2align 6`), in
    Go's syntax where its assembler has the instruction, and otherwise as
    the model's machine code (see "What Go's assembler is trusted with");
  * for every function Go code calls (`Rust.Checked.callable`), an ABI0
    *stub*, `TEXT ·name(SB), $<frame>-<args>`, whose prologue, which Go's
    assembler writes, grows the goroutine's stack if it must ("The stack"),
    and which loads the arguments from Go's argument frame into the
    registers of the calling convention the code is proven on, and those
    that convention passes on the stack into the stub's own frame, where the
    callee finds them
    (`Arch.stubFrame`), and calls it. The stub is trusted,
    not proven: its text is the architecture's (`Arch.stub`).
* `vg_<goarch>.go`: the stubs' declarations (`//go:noescape`), and each
  function's *dispatcher*, `<name>Auto`, which calls the first of its
  implementations, in the order of their registration file, whose variable
  allows it (`useVar`), as Go's own dispatchers do, and as `Rust.dispatcher`
  chooses (`Rust.Group.arms`).

## The generated package and the package it imports

Each algorithm's functions are a package of their own, alone in its
directory, as Go's own tree has `crypto/internal/fips140/{nistec,mlkem,mldsa}`:
`packages` names each algorithm's package (`packageOf` of an `Api`'s module:
the NIST curves' `ec`, `ecdh` and `ecdsa` are `nistec`, `mlkem768` is
`mlkem`), and `packageDir` its directory (`internal/generated/nistec` under
this repository's module, `go/`), so that what is generated and what is
written by hand are told apart by directory. A package's files have its
functions and what they call, and nothing of another package: each has its
own internal functions, tables, variables and `init`, and the function that
sets the mode (`Api.mode`), which only its stubs call (`packageArts`). Go code
calls its exported names: each function's dispatcher (`autoName`:
`ECDHP384Auto`), and `CheckMode` (`modeCheck`), for the tests.

What differs between this module and a copy of the package in another tree
(Go's standard library keeps such code in `crypto/internal/fips140/`),
where the CPU's features are read from and where implementations are
registered for tests, is not in it. `vg_<goarch>.go` imports one package
for that, `deps` (`depsImport`, which the other tree writes for itself, and
whose import path is all that changes in the generated files), and only
where an implementation requires a CPU feature. It names

* `deps.<CPU>Has<FEATURE>` (`Arch.featureVar`: `deps.X86HasAVX2`), a `bool`,
  for each CPU feature an implementation requires (`ISA.requires`'s names):
  whether the CPU has it, named as Go's `crypto/internal/fips140deps/cpu`
  names its own (`cpu.X86HasAVX2`);
* `deps.Register(pkg, name string, available *bool)`, which it calls as Go's
  packages call `crypto/internal/impl.Register`, with the package's name,
  once for each implementation a dispatcher chooses by a feature, so that
  tests can choose each.

`deps` is hand-written (`go/internal/deps/` here). A feature it has no
variable for fails the generated package's build.

## What Go's assembler is trusted with

The proofs are about the model's machine code of each instruction
(`Instr.encode`). The printer prints an instruction in Go's syntax where
Go's assembler has it (`PUSHQ BX`, `Ins.go`), and Go's assembler encodes it:
as for the text the Rust crates leave to their assembler (ARM's code, and
the branches, calls, addresses of statics and directives of the others), Go's
assembler is trusted to encode what it is given as the instruction it names.
An instruction it does not have is printed as the model's bytes
(`BYTE`/`WORD`, with its text as a comment), which it only copies. Labels,
branches and calls, the address of a table (`Line.sym`) and the stubs are
Go's text too.

## What the emitter owns

It owns every file under the directory of generated packages
(`generatedDir`) of the module's directory: it removes any it does not write
(with `--check`, fails on one), as `Emit.sync` does the crates' `.rs` and
`.s` files. Every file elsewhere in the module is hand-written, and
reviewed.

## Checks

It runs the checks every emitter runs on a target's artifacts
(`Rust.Checked.check`: every call is of the code the model runs for it, the
features each artifact declares are those its code requires, every
instruction is one the printer can print, the calls and frames take no more
stack than the contract is for, the implementations of a function have its
signature and a dispatcher that may choose each, …), and refuses what a
stub cannot call (`checkStub`): tables of functions (not `Artifact.fns`,
which the code takes the addresses of itself), a parameter that is not an integer, an array or a slice (a Go
slice, `paramOf`), a result other than a `u32`, an
implementation chosen by vendor, `extra` features or microarchitecture, a
stack over the budget ("The stack"), and what the
architecture refuses (`Arch.refuse`, `Arch.refuseLine`).

It does not check how far apart the code accesses the stack
(`Rust.checkProbes`), and the printers write no probes: a goroutine's stack
has no guard page to run into, but is checked before it is used ("The
stack").

## The stack

A goroutine's stack is small, and grows: a function's prologue, which Go's
assembler writes from the frame size its `TEXT` declares, compares the stack
pointer less the frame with the goroutine's limit, and where too little is
left calls `runtime·morestack`, which moves the stack to a larger one and
starts the function again (`runtime/stack.go`, "Stack layout parameters";
`stacksplit` in `cmd/internal/obj/x86/obj6.go` and `arm64/obj7.go`). A
`NOSPLIT` function has no such check, and uses the `StackNosplitBase` (800)
bytes (`internal/abi/stack.go`) that every check leaves below the frame.

* **The stubs check** (they are not `NOSPLIT`), as Go's own P-256 point
  addition, which Go code calls, does (`p256PointAddAsm`). When a stub's prologue moves the stack, nothing has run
  yet: the stub's arguments are in its caller's argument frame, where the
  runtime adjusts those that point into the stack that moved, which it knows
  from the stub's Go declaration, and the stub loads them after.
* **The verified functions are `NOSPLIT`**, as Go's own assembly that only
  assembly calls is (`p256MulInternal`): they take their arguments in
  registers, which `runtime·morestack` does not keep in ABI0, and keep
  pointers in registers and in their frames, which the runtime could not
  adjust. So the stack does not move while one runs.
* **What they use is at most what the stub's check leaves.** Go's linker
  checks it for every chain of `NOSPLIT` functions, but takes an indirect
  call's target to check its own stack and does not count it
  (`cmd/link/internal/ld/stackcheck.go`, `computeHeight`), nor how far a
  function that checks its stack moves the stack pointer in its body. So the
  emitter checks it too, on every architecture (`Arch.checkStackBudget`): a
  function's stack (`Artifact.stack`, which covers each candidate of each
  indirect call: `Rust.stackSeen`), with what its stub adds to it below the
  frame it declares (`Arch.stubStack`), must be at most `Arch.nosplitLimit`.

So a stub may be called at any depth of a goroutine's stack, and by any Go
function.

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

/-- Go's reserved words, the stubs' results' names, and `g`, which no
parameter may be named: Go's arm64 assembler reads `g+off(FP)` as an operand
of the register `g` (`R28`), not as the argument named `g`. -/
def goKeywords : List String :=
  ["break", "case", "chan", "const", "continue", "default", "defer", "else", "fallthrough",
    "for", "func", "go", "goto", "if", "import", "interface", "map", "package", "range",
    "return", "select", "struct", "switch", "type", "var", "ok", "ret", "g"]

/-- A parameter name is a Go identifier of lowercase letters, digits and
underscores, not a reserved word nor a stub's result's name. -/
def goIdent (n : String) : Bool :=
  !goKeywords.contains n && (n.toList.headD '0').isLower &&
    n.all fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_'

def goElem : Elem → Option String
  | .u8 => some "byte" | .u16 => some "uint16" | .u32 => some "uint32" | .u64 => some "uint64"
  | .array .. => none

def goInt : IntTy → String | .u32 => "uint32" | .u64 => "uint64" | .usize => "uint"

/-- One word of a stub's argument frame: its name there (`name+off(FP)`),
its size, and whether the stub passes it to the function. -/
structure Word where
  name : String
  size : Nat
  pass : Bool
  deriving Repr, DecidableEq

/-- A parameter of a stub's Go declaration: its name, its Go type, and its
words in the argument frame. -/
structure GoParam where
  name : String
  ty : String
  words : List Word
  deriving Repr, DecidableEq

/-- The Go parameter of a parameter, or why a stub cannot take it. An array
is a pointer to a Go array. A slice (a pointer and its length, two words of
the signature) is a Go slice, as Go's own assembly takes one: the words
Go's `vet` names `<n>_base`, `<n>_len`, which the stub passes, and `<n>_cap`,
which it does not; its length must be named `<n>_len`, as its documentation
then names it. -/
def paramOf : String × Param → Except String GoParam
  | (n, .int ty _) => pure ⟨n, goInt ty, [⟨n, if ty == .u32 then 4 else 8, true⟩]⟩
  | (n, .array _ e k) => match goElem e with
    | some t => pure ⟨n, s!"*[{k}]{t}", [⟨n, 8, true⟩]⟩
    | none => throw s!"the parameter {n} is an array of arrays"
  | (n, .slice _ e l) => match goElem e with
    | some t =>
      if l == n ++ "_len" then
        pure ⟨n, s!"[]{t}", [⟨n ++ "_base", 8, true⟩, ⟨l, 8, true⟩, ⟨n ++ "_cap", 8, false⟩]⟩
      else throw s!"the length of the slice {n} is named {l}, not {n}_len"
    | none => throw s!"the parameter {n} is a slice of arrays"
  | (n, _) => throw s!"the parameter {n} is neither an integer, an array nor a slice"

/-- The stub's Go parameters of a signature, or why there are none. -/
def paramsOf (sig : Sig) : Except String (List GoParam) := sig.params.mapM paramOf

/-- `n` rounded up to a multiple of `a`. -/
def roundUp (n a : Nat) : Nat := (n + a - 1) / a * a

/-- A stub's ABI0 argument frame: each word the stub passes with its offset
(every word aligned to its size, in order); the offset of the result `ret`,
a `uint32`, if the function returns one, and that of `ok`, a `bool`, if the
stub has one, the results starting after the arguments, aligned to 8, `ok`
right after `ret`; and the frame's size: the last result's end, or with no
result the last argument's, unaligned, as Go's `vet` asmdecl computes it
(`asmParseDecl`: it aligns the offset to the pointer size only before
results, and does not align the end). -/
structure Frame where
  args : List (Word × Nat)
  ret : Option Nat
  ok : Option Nat
  size : Nat
  deriving Repr, DecidableEq

/-- The argument frame of a stub of the words `ws`, with the result `ret` or
not, and with `ok` or not. -/
def Frame.of (ws : List Word) (ret ok : Bool) : Frame :=
  let (args, end_) := ws.foldl (init := ([], 0)) fun (acc, off) w =>
    let o := roundUp off w.size
    (if w.pass then acc ++ [(w, o)] else acc, o + w.size)
  let r := roundUp end_ 8
  let okOff := if ret then r + 4 else r
  { args
    ret := if ret then some r else none
    ok := if ok then some okOff else none
    size := if ok then okOff + 1 else if ret then r + 4 else end_ }

/-- The algorithm an `Api`'s module names: its first word, without the digits
it ends in (its parameters): `ec` of `ec_p384_compressed`, `mlkem` of
`mlkem768`. -/
def algorithmOf (module : String) : String :=
  String.ofList (((module.splitOn "_").headD "").toList.reverse.dropWhile Char.isDigit).reverse

/-- The words of a function's name that Go writes in capitals, as it does
initialisms (`ECDH`, `AVX2`): add a new algorithm's or feature's here. One
that is missing is only written `Ecdh`. -/
def goInitialisms : List String :=
  ["ec", "ecdh", "ecdsa", "mcdt", "mldsa", "mlkem", "adx", "avx", "avx2", "avx512", "bmi2",
    "ifma", "neon", "shani", "sve", "vbmi2"]

/-- A word of a name as Go's mixed caps have it after the first: in capitals
if it is an initialism, or one followed by digits (`MLKEM768` of `mlkem768`). -/
def goWord (w : String) : String :=
  if goInitialisms.contains w || goInitialisms.contains (algorithmOf w) then w.toUpper
  else w.capitalize

/-- The Go name of the function `n`, in Go's mixed caps: `vg_ecdh_p384_ifma`
gives `vgECDHP384IFMA`. The stubs of the Go package have their functions'
names so; the verified functions, file-local symbols of the assembly, keep
theirs. -/
def goName (n : String) : String :=
  match n.splitOn "_" with
  | [] => n
  | h :: t => h ++ String.join (t.map goWord)

/-- The exported Go name of the function `n`, which other packages call: its
words after the first (`vg`), in Go's mixed caps. `vg_ecdh_p384_auto` gives
`ECDHP384Auto`. -/
def exportedName (n : String) : String :=
  String.join (((n.splitOn "_").drop 1).map goWord)

/-- A CPU feature's name as Go writes it: its letters and digits, in
capitals (`AVX512IFMA`, `SSE41` of `sse4.1`). -/
def featureName (f : String) : String :=
  String.ofList ((f.toList.filter Char.isAlphanum).map Char.toUpper)

/-- The Go packages the functions are emitted into, one per algorithm, as
Go's own tree has `crypto/internal/fips140/{nistec,mlkem,mldsa}`: each word
that names an algorithm (`algorithmOf` of an `Api`'s module) with the
package (its name, and its directory's, `packageDir`) its functions are in.
A function of an algorithm that is not here is refused: add it here. -/
def packages : List (String × String) :=
  [("ec", "nistec"), ("ecdh", "nistec"), ("ecdsa", "nistec"), ("mlkem", "mlkem"),
    ("mldsa", "mldsa")]

/-- The Go package of the functions of an `Api` of the module `m`
(`packages`), if it has one. -/
def packageOf (m : String) : Option String := packages.lookup (algorithmOf m)

/-- The directory of the generated packages, relative to the module's: the
emitter owns every file under it (`Emit.syncGo`), and nothing there is
written by hand. -/
def generatedDir : String := "internal/generated"

/-- The directory of the generated package `pkg`, relative to the module's. -/
def packageDir (pkg : String) : String := s!"{generatedDir}/{pkg}"

/-- The import path of the hand-written package the generated code reads
the CPU's features from and registers its implementations with (see the
module docs), which it names `deps`. -/
def depsImport : String := "github.com/pyca/verified-garbage/go/internal/deps"

/-- The function of `deps` the generated code registers each implementation
with. -/
def registerName : String := "deps.Register"

/-! ## Architectures -/

/-- A Go architecture: a target Go code calls, and what of the package's
text depends on it. -/
structure Arch where
  /-- The target with its printer. -/
  target : EmitTarget
  /-- Go's name of the architecture (`GOARCH`), in the generated files'
  names: `vg_<goarch>.s`, `vg_<goarch>.go`. -/
  goarch : String
  /-- Go's name of the CPU in its features' variables (`featureVar`): `X86`
  of `cpu.X86HasAVX2`. -/
  cpu : String
  /-- Who sets the mode of the target (`Abi.mode`) for code Go calls. -/
  mode : ModeOwner
  /-- The flags of a file-local function's `TEXT`, which declares a frame
  (`frame`) or not. -/
  textFlags : (framed : Bool) → String
  /-- Of code that is one frame of the instructions Go's assembler writes for
  the frame a `TEXT` declares: the bytes to declare, and the code in it. -/
  frame : Prog target.isa → Option (Nat × Prog target.isa) := fun _ => none
  /-- Why the code under a `TEXT` (that in its frame, if it declares one)
  cannot be there, or `none`. -/
  refuseCode : (framed : Bool) → Prog target.isa → Option String := fun _ _ => none
  /-- The line of a function's body that forms the address of the file-local
  symbol `sym` (`local_`) in the register the printer names `reg`
  (`Line.sym`). -/
  symLine : (reg sym : String) → String
  /-- How many arguments the calling convention passes in registers: a stub
  stores the others in its frame, where the convention passes them. -/
  argRegs : Nat
  /-- The bytes of the frame of a stub that passes `n` arguments on the stack,
  the `$<frame>` of its `TEXT`. -/
  stubFrame : (n : Nat) → Nat
  /-- The body of the stub of the file-local function `fn`, after its
  `TEXT`: it loads the arguments of `frame` into the calling convention's
  registers, and stores those after them in its frame, where the convention
  passes them on the stack (`argRegs`, `stubFrame`), calls `fn`, and stores its result if `frame` has one, and `ok`
  if `frame` has one. With `enter`, the file-local function that sets the mode
  (`ModeOwner.stub`), which it calls first. -/
  stub : (fn : String) → (frame : Frame) → (enter : Option String) → String
  /-- What `Arch.dispatchers`' `modeCheck` says the mode is, in a panic and
  in documentation, where a stub sets it (`ModeOwner.stub`). -/
  modeDoc : String := ""
  /-- The stack a stub with `n` arguments on the stack adds to its function's,
  below the frame it declares, which its prologue checks ("The stack"). -/
  stubStack : (n : Nat) → Nat
  /-- The most stack a chain of `NOSPLIT` functions from a stub may use, below
  the return address of the stub's call. -/
  nosplitLimit : Nat
  /-- Why Go cannot call `a` on this architecture (beyond its stack), or `none`. -/
  refuse : EmitArtifact → Option String := fun _ => none
  /-- Why a line of a function's Go text cannot be in it, or `none`. -/
  refuseLine : String → Option String := fun _ => none

variable (A : Arch)

/-- The number of `a`'s arguments passed on the stack. -/
def Arch.stackArgs (a : EmitArtifact) : Nat := (a.sig.words 64).length - A.argRegs

/-- Why `a`'s stack and its stub's are over the budget ("The stack"), or `none`. -/
def Arch.checkStackBudget (a : EmitArtifact) : Option String :=
  let n := A.stackArgs a
  if a.stack + A.stubStack n ≤ A.nosplitLimit then none else
    some s!"uses {a.stack} bytes of stack, which with the {A.stubStack n} its stub adds is over the \
      {A.nosplitLimit} bytes the Go linker allows a NOSPLIT chain"

/-- The variable of `deps` that says whether the CPU has the feature `f`
(`ISA.requires`'s names; see the module docs): `deps.X86HasAVX512IFMA`, as
Go's `cpu.X86HasAVX512IFMA`. -/
def Arch.featureVar (f : String) : String := s!"deps.{A.cpu}Has{featureName f}"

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

/-- A file-local function: its `TEXT` and the lines under it. -/
structure Text where
  name : String
  flags : String
  frame : Nat
  lines : List Line

/-- The function `name` of the code `c`, whose lines are `lines`: they are
written under a `TEXT` with no frame, but where Go's assembler writes the
frame the code is (`Arch.frame`), those of the code in it are, under a `TEXT`
that declares it. -/
def Arch.text (name : String) (c : Prog A.target.isa) (lines : List Line) : Except String Text := do
  let (framed, t, body) := match A.frame c with
    | none => (false, ⟨name, A.textFlags false, 0, lines⟩, c)
    | some (n, b) => (true, ⟨name, A.textFlags true, n, A.target.printer.function b⟩, b)
  if let some why := A.refuseCode framed body then throw s!"{A.target.name}: {name}: {why}"
  return t

def Arch.localFunction (t : Text) : String :=
  s!"\nTEXT {local_ t.name}, {t.flags}, ${t.frame}-0\n" ++
    String.join (t.lines.map fun l =>
      if isLabel l then A.goLine l ++ "\n" else "\t" ++ A.goLine l ++ "\n")

/-- No line of the function `name` is one the architecture refuses. -/
def Arch.checkLines (name : String) (lines : List Line) : Except String Unit := do
  for l in lines do
    if let some why := A.refuseLine (A.goLine l) then
      throw s!"{A.target.name}: {name}: `{A.goLine l}` {why}"

/-! ## Stubs -/

/-- What the stub of an artifact is: its Go parameters, and the function
that sets the mode, if it calls it first. -/
structure Stub where
  art : EmitArtifact
  params : List GoParam
  enter : Option String

/-- The words of the stub's argument frame. -/
def Stub.words (s : Stub) : List Word := s.params.flatMap (·.words)

/-- Whether the function returns a result, a `u32` (after `checkStub`),
which the stub returns as `ret`. -/
def Stub.hasRet (s : Stub) : Bool := s.art.sig.ret.isSome

/-- `a` has a stub: why it has none, if not. -/
def Arch.checkStub (a : EmitArtifact) : Except String Unit := do
  let t := a.target.name
  unless a.tables.isEmpty do
    throw s!"{t}: {a.name} takes tables of functions, which a Go stub cannot pass"
  unless a.vendor.isNone && a.extra.isEmpty && a.notWith.isEmpty do
    throw s!"{t}: {a.name} is chosen by vendor, extra features or microarchitecture, which the \
      Go dispatcher does not choose by"
  unless a.sig.ret == some .u32 || a.sig.ret.isNone do
    throw s!"{t}: {a.name} returns a result other than a u32"
  let ps ← paramsOf a.sig
  let ws := (ps.flatMap (·.words)).filter (·.pass)
  unless ws.length == (a.sig.words 64).length do
    throw s!"{t}: {a.name}'s words are not its signature's"
  for p in ps do
    unless goIdent p.name do
      throw s!"{t}: {a.name}'s parameter {p.name} is not a Go identifier the stub may use"
  if let some why := A.checkStackBudget a then
    throw s!"{t}: {a.name} {why}"
  if let some why := A.refuse a then
    throw s!"{t}: {a.name} {why}"

/-- The stub of `a` (after `checkStub`): with the function that sets the
mode where the stub does and `needs a` (`Rust.needsMcdtIn`). -/
def Arch.stubOf (needs : EmitArtifact → Bool) (a : EmitArtifact) : Stub :=
  { art := a
    params := match paramsOf a.sig with | .ok ps => ps | .error _ => []
    enter := if A.mode = .stub && needs a then some mcdtEnter else none }

/-- The parameters of the stub's Go declaration. -/
def Stub.decl (s : Stub) : String := ", ".intercalate (s.params.map fun p => s!"{p.name} {p.ty}")

/-- The results of the Go declaration of a stub that returns `ret` or not:
`ret`, and `ok` where the stubs have it. -/
def Arch.results (ret : Bool) : String :=
  match ret, A.hasOk with
  | true, true => "(ret uint32, ok bool)"
  | true, false => "(ret uint32)"
  | false, true => "(ok bool)"
  | false, false => ""

/-- A Go signature's parameters and its results `res`, if any. -/
def withResults (params res : String) : String :=
  if res.isEmpty then s!"({params})" else s!"({params}) {res}"

/-- The text of the stub of the function `name`, whose Go parameters are
`decl`, whose argument words are `ws` and which returns `ret` or not: before
it, as Go's generated assembly has them, its declaration and the CPU
features it requires (`needs`). -/
def Arch.stubAsm (name decl : String) (ws : List Word) (ret : Bool) (needs : List String)
    (enter : Option String) : String :=
  let frame := Frame.of ws ret A.hasOk
  let features := ", ".intercalate (needs.map featureName)
  s!"\n// func {goName name}{withResults decl (A.results ret)}\n" ++
  (if needs.isEmpty then "" else s!"// Requires: {features}\n") ++
  s!"TEXT ·{goName name}(SB), ${A.stubFrame (frame.args.length - A.argRegs)}-\
    {frame.size}\n" ++
  A.stub name frame enter

def Arch.stubText (s : Stub) : String :=
  A.stubAsm s.art.name s.decl s.words s.hasRet s.art.features s.enter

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
  match s.enter, s.hasRet with
  | some enter, true =>
    s!"This is its ABI0 stub, which returns ok false and ret 0, without running it, if and \
      only if {enter} returns 0: if {A.modeDoc}; and otherwise ok true and ret what it returns."
  | some enter, false =>
    s!"This is its ABI0 stub, which returns ok false, without running it, if and only if \
      {enter} returns 0: if {A.modeDoc}; and otherwise runs it and returns ok true."
  | none, true => "This is its ABI0 stub, which returns ok true and ret what it returns."
  | none, false => "This is its ABI0 stub, which runs it and returns ok true."

/-- The stub's Go declaration, with its function's documentation as the
Rust emitter writes it (but the bytes it writes, which the Go package has no
constant for), and what `ok` says, if it has one. -/
def Arch.stubDecl (s : Stub) : String :=
  let a := s.art
  let doc := Rust.fullDoc.fullDocWith a a.name a.stack [] a.features (Rust.residueDoc [a])
  let doc := if A.hasOk then insertBeforeSafety doc (A.okDoc s) else doc
  s!"\n{goDoc (goName a.name) doc}//\n//go:noescape\nfunc {goName a.name}\
    {withResults s.decl (A.results s.hasRet)}\n"

/-! ## Dispatchers -/

/-- The name of the function the dispatchers call with their stub's `ok`,
which panics unless it is true (`modeCheck`). -/
def modeCheckName : String := "CheckMode"

/-- That function, once in the package `pkg`, where the stubs have `ok`: a
stub's `ok` is false only if the mode is not one Go code leaves it in, so
only a test that calls it with false reaches its panic, for which it is
exported. -/
def Arch.modeCheck (pkg : String) : String :=
  String.join ((wrapLine 80 "// " "// " s!"{modeCheckName} panics unless ok: a stub returns ok \
    false only if {A.modeDoc} (see each stub's documentation).").map (· ++ "\n")) ++
  s!"func {modeCheckName}(ok bool) \{\n" ++
  "\tif !ok {\n" ++
  "\t\t// Go code never does that.\n" ++
  s!"\t\tpanic(\"{pkg}: internal error: {A.modeDoc}\")\n\t}\n}\n"

/-- The Go name of the dispatcher of the function whose base is `b`
(`Rust.dispatcher`'s `<name>_auto`). -/
def autoName (b : EmitArtifact) : String := exportedName s!"{b.name}_auto"

/-- The words that name `a`, an implementation of the function whose base
is `b`: its suffix's (`ifma` of `vg_ecdh_p384_ifma`), or its name's. -/
def implWords (b a : EmitArtifact) : List String :=
  if a.name.startsWith (b.name ++ "_") then (a.name.drop (b.name.length + 1)).toString.splitOn "_"
  else a.name.splitOn "_"

/-- The name `a` is registered under, in capitals as Go names its own
(`AVX2`, `SHA-NI`): `IFMA` of `vg_ecdh_p384_ifma`. -/
def implName (b a : EmitArtifact) : String := ("_".intercalate (implWords b a)).toUpper

/-- The variable that says whether the dispatchers run their implementations
of `a`'s name (`implName`): `useIFMA`, as Go's `useAVX2`. The package has
one for each name, as Go's packages do, not one for each function: it is
set once, from the CPU's features (`Arch.useVars`), and registered, as Go's
own implementations' are, so that tests can choose each implementation. -/
def useVar (b a : EmitArtifact) : String := "use" ++ String.join ((implWords b a).map goWord)

/-- The package's variables (`useVar`), one for each name its
implementations have, in the order the dispatchers first try one, and the
`init` that registers each under the package's name, `pkg`, and its own, as Go's
packages register theirs. A variable is whether the CPU has every feature
that any implementation of the name requires: so each dispatcher runs an
implementation only where the CPU has what it requires, and choosing a name
in a test (`impl.Select`), which sets its one variable, cannot run an
implementation the CPU lacks a feature of. -/
def Arch.useVars (pkg : String) (dispatched : List (Stub × List Stub)) : String :=
  let impls : List (String × String × List String) :=
    (dispatched.flatMap fun (b, ss) => ss.map fun s => (b.art, s.art)).foldl (init := [])
      fun acc (b, a) =>
        let v := useVar b a
        match acc.find? (·.1 == v) with
        | some (_, n, fs) =>
          acc.map fun e => if e.1 == v then (v, n, fs ++ a.features.filter (!fs.contains ·)) else e
        | none => acc ++ [(v, implName b a, a.features.eraseDups)]
  if impls.isEmpty then "" else
  String.join (impls.map fun (v, n, fs) =>
    "\n" ++ String.join ((wrapLine 80 "// " "// " s!"{v} is whether the dispatchers may run their       {n} implementations: whether the CPU has every feature they require, unless a test chose       another implementation.").map (· ++ "\n")) ++
    "var " ++ v ++ " = " ++ " && ".intercalate (fs.map A.featureVar) ++ "\n") ++
  "\nfunc init() {\n" ++
  String.join (impls.map fun (v, n, _) => s!"\t{registerName}(\"{pkg}\", \"{n}\", &{v})\n") ++
  "}\n"

/-- The dispatcher of a function whose implementations are `ss`, in order,
and then `base`, which needs no feature, documented as the Rust emitter
documents its dispatcher: the base's documentation, for the largest stack of
its implementations and without CPU features. -/
def Arch.dispatcher (base : Stub) (ss : List Stub) : String :=
  let args := ", ".intercalate (base.params.map (·.name))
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
  let ret := base.hasRet
  let body := match A.hasOk, ret with
    | true, _ =>
      let res := if ret then "r, ok" else "ok"
      (if ret then "\tvar r uint32\n" else "") ++ "\tvar ok bool\n\t" ++
      String.join (ss.map fun s =>
        s!"if {useVar base.art s.art} \{\n\t\t{res} = {goName s.art.name}({args})\n\t} else ") ++
      s!"\{\n\t\t{res} = {goName b.name}({args})\n\t}\n\t{modeCheckName}(ok)\n" ++
      (if ret then "\treturn r\n" else "")
    | false, true =>
      String.join (ss.map fun s =>
        s!"\tif {useVar base.art s.art} \{\n\t\treturn {goName s.art.name}({args})\n\t}\n") ++
      s!"\treturn {goName b.name}({args})\n"
    | false, false =>
      String.join (ss.map fun s =>
        s!"\tif {useVar base.art s.art} \{\n\t\t{goName s.art.name}({args})\n\t\treturn\n\t}\n") ++
      s!"\t{goName b.name}({args})\n"
  s!"\n{goDoc (autoName b) doc}" ++
  s!"func {autoName b}({base.decl}) {if ret then "uint32 " else ""}\{\n" ++ body ++ "}\n"

/-! ## A package's files -/

def header : String :=
  "// Code generated by lean/Emit.lean of verified-garbage. DO NOT EDIT.\n"

/-- The artifacts of `as` a Go target's registration file takes from those
of the target its proofs are on: the implementations of the functions `apis`
that nothing but the CPU's features chooses. An implementation chosen by
vendor, `extra` features or microarchitecture (`Artifact.vendor`, `extra`,
`notWith`) is left out: the Go dispatchers choose by features alone, and
run the function's next implementation in its place. -/
def select {T : Target} (apis : List Api) (as : List (Artifact T)) : List (Artifact T) :=
  as.filter fun a => apis.any (·.name == a.api.name) &&
    a.vendor.isNone && a.extra.isEmpty && a.notWith.isEmpty

/-- The artifacts of one Go target, those of each registration module with
its name, and the architecture they are emitted for (as
`TargetArtifacts`, which the emitter's driver makes of the other targets). -/
structure Artifacts where
  arch : Arch
  arts : List (String × List (Artifact arch.target.toTarget))

/-- The artifacts `arts` of the architecture `A`, checked against its target. -/
def Artifacts.of (A : Arch) (arts : List (String × List (Artifact A.target.toTarget))) :
    Artifacts :=
  ⟨A, arts⟩

/-- `g`, as the artifacts of its target. -/
def Artifacts.toTarget (g : Artifacts) : TargetArtifacts := ⟨g.arch.target, g.arts⟩

/-- The generated files of the package `pkg` on the architecture `A`,
of the artifacts `as` (`packageArts`), as paths relative to the module's directory, after
the checks of every emitter (`Rust.Checked.check`), the stubs'
(`checkStub`) and the architecture's (`checkLines`); an error also if a
function has no dispatcher (its base requires CPU features), which Go code
could then not call. -/
def Arch.files (pkg : String) (as : List (Artifact A.target.toTarget)) :
    Except String (List (String × String)) := do
  let t := A.target.name
  let c := Rust.Checked.of A.target as A.mode
  c.check
  let own := c.callable
  let fns := (← c.ps.mapM fun p => A.text p.own.name p.own.code p.lines) ++
    (← c.l.hs.mapM fun h => A.text h.name h.code h.lines)
  for f in fns do A.checkLines f.name f.lines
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
  -- The tables, each once.
  let tables := (c.ps.flatMap (·.tables) ++ c.l.hs.flatMap (·.tables)).foldl (init := [])
    fun acc (n, ws) => if acc.any (·.1 == n) then acc else acc ++ [(n, ws)]
  let asm := header ++ "\n//go:build !purego\n\n#include \"textflag.h\"\n\n" ++
    String.join (tables.map fun (n, ws) => tableData n ws) ++
    String.join (fns.map A.localFunction) ++
    String.join (stubs.map A.stubText)
  let useVars := A.useVars pkg dispatched
  let go := header ++ "\n//go:build !purego\n\npackage " ++ pkg ++ "\n" ++
    (if useVars.isEmpty then "" else s!"\nimport \"{depsImport}\"\n") ++ useVars ++
    String.join (stubs.map A.stubDecl) ++ String.join dispatchers ++
    (if A.hasOk && !dispatchers.isEmpty then "\n" ++ A.modeCheck pkg else "")
  return [(s!"{packageDir pkg}/vg_{A.goarch}.s", asm),
    (s!"{packageDir pkg}/vg_{A.goarch}.go", go)]

/-- The artifacts `as` of a Go target by package, in the order the packages
first have one: each package's (`packageOf` of its `Api`'s module), and with
them, in each package, the functions that change the mode (`Api.mode`), which
only stubs call and which belong to no algorithm, since a stub calls only a
function of its own file. An error if a function of another algorithm is in
no package (`packages`). -/
def packageArts {T : Target} (as : List (Artifact T)) :
    Except String (List (String × List (Artifact T))) :=
  let algos := as.filter (·.api.mode.isNone)
  match algos.find? (packageOf ·.api.module |>.isNone) with
  | some a => .error s!"{a.name}: its module {a.api.module} is of the algorithm \
      {algorithmOf a.api.module}, which has no Go package (`Go.packages`)"
  | none =>
    let pkgs := Rust.dedup (algos.filterMap (packageOf ·.api.module))
    .ok (pkgs.map fun p =>
      (p, as.filter fun a => a.api.mode.isSome || packageOf a.api.module == some p))

/-- The generated files of the Go targets `all`, each architecture's: those
of each of its packages (`packageArts`, `Arch.files`), of the artifacts of
all its registration modules; an error if two are of one architecture, whose
files would be the same ones. -/
def files (all : List Artifacts) : Except String (List (String × String)) := do
  let archs := all.map (·.arch.goarch)
  if let some a := archs.find? fun a => (archs.filter (· == a)).length > 1 then
    throw s!"two Go targets are of the architecture {a}"
  -- The same artifacts, with equal parts the same value in memory, as `Rust.files` makes
  -- them, and for its reason: `Rust.badCall` then prints the code of a function called
  -- many times once, not at every call.
  let all := ShareCommon.shareCommon' all
  let perArch ← all.mapM fun g =>
    match packageArts (g.arts.flatMap (·.2)) with
    | .error e => .error e
    | .ok pkgs => return (← pkgs.mapM fun (p, as) => g.arch.files p as).flatten
  return perArch.flatten

end VG.Go
