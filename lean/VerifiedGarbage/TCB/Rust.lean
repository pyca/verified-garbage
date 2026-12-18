module

public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.TCB.Unwind

/-!
# Rendering artifacts as Rust

**Trusted.** Every artifact becomes a Rust naked function whose entire body
is the printed assembly:

```rust
#[unsafe(naked)]
pub unsafe extern "<abi>" fn <name><sig> {
    core::arch::naked_asm!(
        r"<line>
<line>
…",
    )
}
```

A naked function has no compiler-generated prologue or epilogue, so the
machine code that runs is exactly the code that was verified (plus the
final `ret` from the printer). The functions of each target are a crate
of their own, `verified-garbage-asm-<target>` (`crateDir`, under `crates/`;
its `Cargo.toml` is written by hand), one file `<module>.rs` per `module`,
in its `src/` (`codeDir`), compiled only under the target's `cfg` (`targetRoot`). The
library depends on the crate of the target it is built for and names it
`crate::arch` (`Cargo.toml`, `src/lib.rs`).

The library calls verified code only through the dispatchers
(see "Dispatchers" below), which take a token, `verified_garbage_cpu::Dit`,
first. A naked function that is an implementation of a function with a
dispatcher is therefore `pub(crate)` (`visibilities`): only the crate's
generated code names it (the dispatchers, the `sym` operands
of its callers and `fn_tables`). The token proves nothing to the model and
changes no code that runs; it is for the Rust that calls the verified code.
The leakage model assumes that the data-independent-time instructions take
time independent of their data, which Arm guarantees only while PSTATE.DIT
is on (`TCB/AArch64/Isa.lean`), and a `Dit` can only be made by the code that
turns it on (`src/dit.rs`), or by an `unsafe` assertion that the call needs
no such guarantee (all of its inputs are public): so the compiler checks
that every call of verified code from the library starts where data
independent timing was seen to. A function with no dispatcher (its base
needs CPU features, as `vg_dit_enter`'s, which turns the mode on, does)
stays `pub`.

The functions are in crates of their own, rather than modules of the
library, for the time it takes to compile them: rustc puts naked functions
in LLVM's module-level assembly, and in a release build LLVM's ThinLTO
parses all of a codegen unit's module-level assembly again each time it
imports a function from that unit, which it does for the Rust functions it
shares a unit with. In a crate of their own they share a unit with none.

A call (`Code.call name body`) is a call instruction whose operand is the
symbol of the Rust function `name` (a `sym` operand). The model runs `body`
for it, so `files` checks that the function emitted as `name` has exactly the
printed code of `body`, and the tables of constants its instructions carry
(`Emission`), for every call, including the calls in `body`
itself; otherwise nothing is emitted. That function is the artifact `name`
of the same target, if there is one, and otherwise an *internal function*
(`Internal`), which the emitter writes from `body` itself: a function that
only the code of artifacts calls needs no `Api`, contract or proof of its
own, as the proof of every artifact that calls it covers its code. Each is a
naked function of no parameters in a file of its own, `internal/<name>.rs`
of the crate's `codeDir` (its text in `assembly/internal/<name>.s`), a
module that the file of one module calling it declares (`Internal.owner`,
`internalOwner`: that of the algorithm the function's name starts with, so
that changes to different algorithms change different files), `pub(crate)`,
so that only the generated code of the crate can name it:

```rust
// internal/<name>.rs
#[unsafe(naked)]
pub(crate) unsafe extern "<abi>" fn <name>() {
    core::arch::naked_asm!(…)
}

// <owner>.rs
#[rustfmt::skip]
#[path = "internal/<name>.rs"]
pub(crate) mod <name>;
```

Its name comes from code no one reviews (`Impl/`), so `files` checks that
it is a Rust function's (`internalName`); its file, like a table's, depends
on nothing but its name and code, so `EmitOne.lean` writes those its
artifacts call without touching the others (but where it is declared depends
on the modules of the artifacts calling it, all of which `Emit.lean` sees). Every table of constants it
names is one of each artifact that calls it, or one its instructions carry
(`checkInternalTables`): the contract of that artifact, which its proof
assumes when it runs the internal function's code, says the memory holds
its tables (`Abi.withConsts`), as an artifact the artifact calls must.

The documentation of each function is its `doc`, with what its contract
requires of the memory each buffer is valid for and of where its buffers are
added to its `# Safety` section (`fullDoc`, `Sig.validDoc`, `Sig.layoutDoc`):
the latter depends on the target's calling convention and on the stack the
code uses, and both are generated from the same signature, calling
convention, `writeArgs` and `stack` as the contract (`Artifact.ofSig`), so
the `doc` must not state them itself (`checkLayout`).

An artifact that reads tables of constants (`Artifact.consts`, and those
its instructions carry, `Printer.tables`: `tablesOf`) names each
by the name of a `static` holding it, which `files` writes once per target,
each in a file of its own, `consts/<name>.rs` of its crate's `codeDir` (its name in
lowercase), after checking that every artifact of the target with a table of
that name gives the same words and that the code names only its own tables
(`checkConsts`). `consts/mod.rs` declares `Table` and each table's module,
and re-exports its `static`, which the code names as `super::consts::<NAME>`:

```rust
#[repr(C, align(64))]
pub struct Table<const N: usize>(pub [u8; N]);

pub static <NAME>: Table<<8 n>> = Table(*b"\
    <the 8 bytes of word 0, least significant first, as \xHH>\
    …
");
```

A table's file depends on nothing but its name and words, so `EmitOne.lean`
writes those of its artifacts' tables without touching the others.

`Table` holds the bytes of the words at its start (`repr(C)`, one field),
each word little-endian as the contract's memory holds it
(`Abi.constsHeld`), so the static's address is that of word 0. It aligns each table to 64 bytes, a
cache line on every target, so that where a table's entries fall in cache
lines depends only on the table, not on the size of whatever the linker puts
before it (a change to one table would otherwise move the others, and their
functions' timing with them). Its name cannot be a table's (`tableName`).

The code forms a table's address from the static's symbol (a `sym`
operand), on AArch64 by `adrp` and `add` (`Line.sym`), whose operands
`vg_sym_page!` and `vg_sym_pageoff!` (each crate's `lib.rs`, `targetRoot`) write in the syntax
of the object format: `<sym>@PAGE` and `<sym>@PAGEOFF` for Mach-O, on
Apple's platforms, and `<sym>` and `:lo12:<sym>` for ELF and COFF; on
x86-64 by `lea` of the RIP-relative operand `[rip + <sym>]`, which is the
same in every object format (`SymPart.ripRel`); on IA-32, by a call to the
next instruction and an ADD of the difference between its return address
and the static (`SymPart.x86PcRel`, the ADD immediate emitted as `.long`
because LLVM's Intel-syntax operand parser rejects symbol differences); on
ARMv7, by `movw` and `movt` of the difference between the static and the
`pc` an `add` then adds (`SymPart.armPcRel`, the same text in ARM and Thumb
code, and position independent; ELF only, as COFF, for Windows' Thumb
targets, cannot represent the difference, so such code does not assemble
there); on PPC64LE, by `bcl 20, 31` to the next instruction, `mflr` of
the address it leaves in the link register, and `addis` and `addi` of the
high and low halves of the static's distance from there
(`SymPart.ppcHa`, `SymPart.ppcLo`: `(<sym> - 2b)@ha` and `@l`, the
relocations `R_PPC64_REL16_HA` and `R_PPC64_REL16_LO`, position
independent); on RISC-V, by `lla` of the symbol (`SymPart.bare`), which
the assembler expands to `auipc` and `addi` with the relocations
`R_RISCV_PCREL_HI20` and `R_RISCV_PCREL_LO12_I`, position independent. The
linker resolves them to the static's address, which the model gives
(`State.syms`, fixed for the run as a static's address is) and at which the
contract (`Abi.withConsts`) says the memory holds the table, readable,
apart from every writable region and at a multiple of 64 (`Table`'s
alignment): a `static` is a distinct immutable object, at a multiple of its
type's alignment.

An artifact may take tables of functions (`Artifact.tables`,
`Abi.withTables`): read-only arrays of pointer-sized words (`Param.table`,
`*const [usize; k]`), each holding one of the tables of an interface, the one
its signature names (`TableIface`), whose code calls their functions by
indirect calls (`Code.icall`). `files` writes each table once per target, in a file of its
own, `fn_tables/<name>.rs` (its name in lowercase), and `fn_tables/mod.rs`
declares the type of each interface, which only these statics have (its
fields are private to the module), and re-exports each table's items:

```rust
#[repr(C)]
pub struct <Iface> {
    fns: [*const (); <the number of its functions>],
    data: [usize; <the number of its words of data>],
}

// SAFETY: …
unsafe impl Sync for <Iface> {}

impl <Iface> {
    pub const fn as_ptr(&'static self) -> *const [usize; <k>] { … }
}

/// The CPU features `<NAME>` requires (`VG.FnTable`).
pub const <NAME>_FEATURES: verified_garbage_cpu::Features = …;

pub static <NAME>: super::<Iface> = super::<Iface> {
    fns: [crate::<module>::<function> as *const (), …],
    data: [<word>, …],
};
```

On a target with 32- or 64-bit pointers, which `checkFnTables` requires,
its words (`repr(C)`: the pointer-sized addresses, then the data, each a
`usize`) are those `Abi.withTables` says the memory holds where the
parameter points: word `i`, of the target's pointer width, at offset `i *
size_of::<usize>()`, the address of each function, the linker's resolution
of its symbol (`ISA.fnAddr`), then the data, which `checkFnTables` checks
fits in a word. `checkFnTables` checks that the registration lists tables
for each table parameter (`Param.table`) of the signature and for nothing
else, each one a table of the interface the signature gives the parameter
(`checkFnTable`: its interface, its shape, its name and the data a table of
that name starts with), and that it lists every table of the interface on
the target (the Rust caller may pass the `as_ptr()` of any static of the
type): so a registration cannot choose which tables its proof is about, nor
list tables that the contract says nothing of; that tables of one name
are one table and tables of one interface have one shape, and that every
function a table names is emitted, as an artifact or an internal function,
with the code the model runs for every call of it, indirect calls included
(`checkCalls`, over `Code.calls`, which has the functions an indirect call
may reach). The model of an indirect call runs the code of the function
whose address the instruction reads (`Code.icall`), so its proof covers the
code the processor runs. A table's constant of CPU features is those of its
functions (`fnTableFeatures`), and the documentation of a function taking
tables says the CPU must support those of the table it is given
(`fnTablesDoc`), which the caller's own (`Code.requiresDedup`) leave out.

An artifact whose code needs CPU features beyond the target's baseline
(`Artifact.features`) also gets a last `# Safety` item saying the CPU must
support them, and a constant of them, for the Rust that checks for them
before calling it: a `Features` set (the crate `verified_garbage_cpu`,
`crates/verified-garbage-cpu/`), the union of the bits
`verified_garbage_cpu::feature::<FEATURE>` of their names in uppercase
(`featureConst`), which does not compile with a name that crate does not
know (a constant it does not define):

```rust
/// The CPU features `<name>` requires (`Artifact.features`).
pub const <NAME>_FEATURES: verified_garbage_cpu::Features =
    verified_garbage_cpu::Features(verified_garbage_cpu::feature::<FEATURE> | …);
```

(rustc evaluates every constant of the crate, and an `|` of constants is a
few steps of its evaluator, where a call of a `const fn` on the names, as
these once were, cost it a tenth of a build of the crate.)

`files` checks that `features` are exactly the features the code requires.
(The functions get no `#[target_feature]` attribute: Rust does not allow one
on naked functions. Nor do they need an assembler directive enabling it: the
x86 and AArch64 printers emit each instruction of a feature as its machine
code, which the assembler copies without reading a mnemonic, and ARM's one
feature, `umaal`, which it prints as text, is compiled only where the target
assembles it, under its `cfg`.) A feature that some of the
target's configurations cannot assemble or must never run has a `cfg`
(`Printer.featureCfg`, ARMv7's `umaal`): the function and its constants are
compiled only under it, `#[cfg(<predicate>)]`.
-/

@[expose] public section

namespace VG

/-- An emitter's target with its unwind rules and their proof
(`TCB/Unwind.lean`), if the emitter writes unwind information for it: the
driver gives them (`Emit.unwindModule`), from a module that proves them. -/
structure EmitTarget.WithUnwind extends EmitTarget where
  unwind : Option (Unwind.Target toEmitTarget.isa) := none

/-- The target `T` with its `Emitter`, and its unwind rules `u`, if any. -/
def EmitTarget.WithUnwind.of (T : Target) (e : Emitter T.isa) (u : Option (Unwind.Target T.isa) := none) :
    EmitTarget.WithUnwind :=
  ⟨.of T e, u⟩

/-- A target without unwind rules. -/
instance : Coe EmitTarget EmitTarget.WithUnwind := ⟨fun T => { toEmitTarget := T }⟩

/-- The lines of a function of the target whose code is `c`: its printer's
(`Printer.function`), with its unwind rules' directives if it has them
(`Unwind.function`), those of a function called from outside the library. -/
def EmitTarget.WithUnwind.function (T : EmitTarget.WithUnwind) (c : Prog T.isa) : List Line :=
  match T.unwind with
  | none => T.printer.function c
  | some u => Unwind.function T.printer u.spec true c

/-- `EmitTarget.WithUnwind.function` of an internal function, which only the
library's verified code calls: the rules say nothing of a register it does
not preserve (`Unwind.function`). Its lines differ from `function`'s only by
the `.cfi_undefined` directives that `function` adds after the first line. -/
def EmitTarget.WithUnwind.internalFunction (T : EmitTarget.WithUnwind) (c : Prog T.isa) : List Line :=
  match T.unwind with
  | none => T.printer.function c
  | some u => Unwind.function T.printer u.spec false c

/-- What an artifact is emitted for (`EmitArtifact`). -/
structure EmitFor where
  target : EmitTarget

/-- An artifact with the target it is emitted for: the one its proof is on,
with its `Emitter`. The emitter makes every one it emits of the artifacts the driver gives it
(`TargetArtifacts`, `Prepared.art`). -/
structure EmitArtifact extends EmitFor, Artifact target.toTarget

/-- The artifact `a`, emitted with the emitter `e`. -/
def EmitArtifact.of {T : Target} (e : Emitter T.isa) (a : Artifact T) : EmitArtifact where
  target := .of T e
  toArtifact := a

/-- The artifacts of one target, those of each registration module with its name,
with the emitter's target (`EmitTarget`) they are all emitted for: in one type, so
that the code of two of them, and of their calls, is of one type (`ISA.ptrEq`). The
emitter's driver makes those of each target (`Emit.driver`). -/
structure TargetArtifacts where
  target : EmitTarget.WithUnwind
  arts : List (String × List (Artifact target.toTarget))

/-- The artifacts `arts` of the target `T`, emitted with the emitter `e`: both
named where it is applied (`Emit.driver`), and `arts` checked against `T`. -/
def TargetArtifacts.of (T : Target) (e : Emitter T.isa) (arts : List (String × List (Artifact T)))
    (u : Option (Unwind.Target T.isa) := none) : TargetArtifacts :=
  ⟨⟨.of T e, u⟩, arts⟩

end VG

namespace VG.Rust

universe u

/-- Values by name: in the list of the name's hash, of a fixed number of them. (Lean's
`Std.HashMap` would be a new import of the trusted base.) -/
structure ByName (α : Type u) where
  lists : Array (List (String × α)) := Array.replicate 1024 []

namespace ByName

variable {α : Type u}

/-- The value of `n`, if it has one. -/
def find? (m : ByName α) (n : String) : Option α :=
  (m.lists.getD ((hash n).toNat % m.lists.size) []).lookup n

/-- Whether `n` has a value. -/
def contains (m : ByName α) (n : String) : Bool := (m.find? n).isSome

/-- `m`, with the value `a` for `n`, in place of any it has. -/
def insert (m : ByName α) (n : String) (a : α) : ByName α :=
  ⟨m.lists.modify ((hash n).toNat % m.lists.size) fun l => (n, a) :: l⟩

/-- `m`, with the value `a` for `n`, unless it has one. -/
def insertIfNew (m : ByName α) (n : String) (a : α) : ByName α :=
  if m.contains n then m else m.insert n a

end ByName

/-- Escape a string for a Rust string literal that is also an `asm!`
template: `{`/`}` are template placeholders and must be doubled. -/
def escape (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '{' => acc ++ "{{"
    | '}' => acc ++ "}}"
    | '\\' => acc ++ "\\\\"
    | '"' => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | c => acc.push c

/-- `s` as an `asm!` template: `{`/`}` are placeholders and must be doubled. -/
def escapeBraces (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '{' => acc ++ "{{"
    | '}' => acc ++ "}}"
    | c => acc.push c

/-- A Rust string literal whose value is `s`: a raw string literal, which
rustc reads faster (it maps each character of an ordinary literal's
template back to the source by unescaping it), `r"…"`, or `r#"…"#` if `s`
has a `"` (`.base64`'s string, `packed`); an ordinary one if `s` has a
carriage return, which a raw string literal cannot hold, or a `"#`. -/
def literal (s : String) : String :=
  if s.contains '\r' || (s.splitOn "\"#").length > 1 then
    "\"" ++ s.foldl (init := "") (fun acc c =>
      match c with
      | '\\' => acc ++ "\\\\"
      | '"' => acc ++ "\\\""
      | '\n' => acc ++ "\\n"
      | '\r' => acc ++ "\\r"
      | c => acc.push c) ++ "\""
  else if s.contains '"' then "r#\"" ++ s ++ "\"#"
  else "r\"" ++ s ++ "\""

def header : String :=
  "// @generated by lean/Emit.lean. DO NOT EDIT.\n"

def docComment (indent doc : String) : String :=
  String.join ((doc.splitOn "\n").map fun l =>
    if l.isEmpty then s!"{indent}///\n" else s!"{indent}/// {l}\n")

/-- The distinct values of `as`, in first-seen order. -/
def dedup (as : List String) : List String :=
  as.foldl (init := []) fun acc a => if acc.contains a then acc else acc ++ [a]

/-- The text of one line of the `naked_asm!` template (`escapeBraces`): a
call names its function as the operand of the same name. `none` for the
page of a static's address or its offset in the page, which a macro writes
in the syntax of the object format (`line`), and for an encoded instruction,
whose bytes `template` packs. -/
def lineText (call : String) : Line → Option String
  | .text l => if Unwind.isCfi (.text l) then none else some (escapeBraces l)
  | .call n => some (escapeBraces call ++ " {" ++ n ++ "}")
  | .sym s .ripRel n => some (escapeBraces s ++ "[rip + {" ++ n ++ "}]")
  | .sym s .x86PcRel n => some (escapeBraces s ++ "{" ++ n ++ "} - 2b")
  | .sym s .armPcRel n => some (escapeBraces s ++ "{" ++ n ++ "} - (2f + 2 * (3f - 2f)))")
  | .sym s .ppcHa n => some (escapeBraces s ++ "{" ++ n ++ "} - 2b)@ha")
  | .sym s .ppcLo n => some (escapeBraces s ++ "{" ++ n ++ "} - 2b)@l")
  | .sym s .bare n => some (escapeBraces s ++ "{" ++ n ++ "}")
  | .sym _ .page _ | .sym _ .pageOff _ => none
  | .code .. => none

/-- One line of the `naked_asm!` template as an argument of its own. -/
def line (call : String) : Line → String
  | .text l => if Unwind.isCfi (.text l) then s!"        vg_cfi!(\"{escape l}\"),\n"
    else "        " ++ literal (escapeBraces l) ++ ",\n"
  | .sym s .page n => s!"        concat!(\"{escape s}\", vg_sym_page!(\"" ++ "{" ++ n ++ "}\")),\n"
  | .sym s .pageOff n =>
    s!"        concat!(\"{escape s}\", vg_sym_pageoff!(\"" ++ "{" ++ n ++ "}\")),\n"
  | l => "        " ++ literal ((lineText call l).getD "") ++ ",\n"

/-- The text of a comment line of a printer (`// <text>` on one line: the
text of an instruction that the printer emits as its machine code, in the
directive after it), which is not a line of the assembly: `template` leaves
it out, and the assembly file has it (`assembly`). -/
def commentOf : Line → Option String
  | .text l =>
    if l.startsWith "// " && !l.any (fun c => c == '\n' || c == '\r') then some l else none
  | _ => none

/-- The directive of a printer's encoded instructions, one word each, that
`pushLine` joins: `.inst` (AArch64's, `TCB/AArch64/Encode.lean`), which
marks its words as instructions (the object's mapping symbols), unlike the
data that `packed` writes. -/
def joinable : List String := [".inst "]

/-- The base64 encoding of the bytes `bs`, each taken modulo 256 (RFC 4648,
§4: the standard alphabet, padded with `=`). -/
def base64 (bs : List Nat) : String :=
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
  let digit (n : Nat) : Char := alphabet.getD (n % 64) '='
  String.ofList (go bs digit)
where
  go (bs : List Nat) (digit : Nat → Char) : List Char :=
    match bs with
    | a :: b :: c :: rest =>
      let v := a % 256 * 65536 + b % 256 * 256 + c % 256
      [digit (v / 262144), digit (v / 4096), digit (v / 64), digit v] ++ go rest digit
    | [a, b] =>
      let v := a % 256 * 65536 + b % 256 * 256
      [digit (v / 262144), digit (v / 4096), digit (v / 64), '=']
    | [a] => let v := a % 256 * 65536; [digit (v / 262144), digit (v / 4096), '=', '=']
    | [] => []

/-- The run of template lines `run` (reversed) with the bytes `acc`
(reversed) of the encoded instructions after it, if any, as one more line:
`.base64 "<their bytes>"` (the assembler's `.base64` directive, which emits
the bytes its string encodes: LLVM 22's, Rust 1.95's assembler, the
workspace's `rust-version`), so that rustc and the assembler read about 1.3
characters a byte, not one directive an instruction. -/
def packed : List (List Nat) → List String → List String
  | [], run => run
  | acc, run => (".base64 \"" ++ base64 acc.reverse.flatten ++ "\"") :: run

/-- The template line `t` added to the run of lines `run` (reversed): joined
to the line before it if both are lines of the same `joinable` directive, of
one word (`t`) and of fewer than 8 (the line before: fewer than 7 commas), as
`<directive> <words>,<word>`, which the assembler reads as the same words in
turn (GNU as, "`.inst`": "one or more expressions"); else a line of its own.
So a run of encoded instructions is a few lines for rustc and the assembler
to read, not one per instruction. -/
def pushLine (t : String) : List String → List String
  | p :: run =>
    match joinable.find? (t.startsWith ·) with
    | some d =>
      let w := (t.drop d.length).toString
      if p.startsWith d && !w.contains ',' &&
          p.foldl (fun n c => if c == ',' then n + 1 else n) 0 < 7 then
        (p ++ "," ++ w) :: run
      else t :: p :: run
    | none => t :: p :: run
  | [] => [t]

/-- The arguments of `naked_asm!` for the template lines `ls`: each run of
lines that are text alone (`lineText`) as one string literal (`literal`) of
those lines separated by newlines, the others as arguments of their own
(`line`).
`naked_asm!` joins its arguments with newlines, so the template is the same
as with one argument per line. A function's template is then a few tokens
for rustc to parse and expand, not one per line.
A comment line (`commentOf`) is not part of the template, nor of the Rust
code: the assembly file has it (`assembly`), so that neither rustc nor the
assembler reads it. Consecutive lines of an encoded instruction's directive
are joined (`pushLine`), and each run of encoded instructions (`Line.code`)
is one line, their bytes as `.base64` (`packed`). -/
def template (call : String) (ls : List Line) : String :=
  go (ls.filter (commentOf · |>.isNone)) [] []
where
  /-- The arguments for `ls`, after the run of text lines `run` (reversed)
  and the bytes `acc` (reversed) of the encoded instructions after them. -/
  go : List Line → List String → List (List Nat) → String
    | [], run, acc => flush (packed acc run)
    | .code _ bs :: ls, run, acc => go ls run (bs :: acc)
    | l :: ls, run, acc => match lineText call l with
      | some t => go ls (pushLine t (packed acc run)) []
      | none => flush (packed acc run) ++ line call l ++ go ls [] []
  /-- The run of text lines `run` as one string literal (reversed). -/
  flush : List String → String
    | [] => ""
    | run => "        " ++ literal ("\n".intercalate run.reverse) ++ ",\n"

/-- A line of a function's assembly file (`assembly`): a line of text as it is, a
call or the address of a static as `lineText` writes it, the static's name
an operand of `naked_asm!` (`{NAME}`). -/
def assemblyLine (call : String) : Line → String
  | .text l => l
  | .sym s _ n => s ++ "{" ++ n ++ "}"
  | .code asm _ => asm
  | l => (lineText call l).getD ""

/-- Whether a printed line is a directive: the machine code of the
instruction a comment before it is the text of. -/
def isDirective : Line → Bool
  | .text l => l.startsWith "."
  | _ => false

/-- The assembly file of the printed lines `ls` of a function: each line of its
assembly as text (`assemblyLine`), but for an instruction a printer emits as
its machine code, whose comment (`commentOf`) is its text, in place of the
directive after it. -/
def assembly (call : String) (ls : List Line) : List String :=
  go ls false
where
  /-- The assembly file of `ls`, after a comment if `after`, whose directive the
  first line of `ls` then is if it is one. -/
  go : List Line → Bool → List String
    | [], _ => []
    | l :: ls, after =>
      if after && isDirective l then go ls false
      else match commentOf l with
        | some c => (c.drop 3).toString :: go ls true
        | none => assemblyLine call l :: go ls false

/-- `fs` as an English list of code spans: "`a`, `b` and `c`". -/
def codeList : List String → String
  | [] => ""
  | [f] => s!"`{f}`"
  | [f, g] => s!"`{f}` and `{g}`"
  | f :: fs => s!"`{f}`, " ++ codeList fs

/-- `doc`, with the CPU features `fs` added as the last item of its
`# Safety` section (which `checkFeatures` requires it to end with). -/
def featureDoc (doc : String) : List String → String
  | [] => doc
  | fs => doc ++ s!"\n* The CPU must support the {codeList fs} target \
    feature{if fs.length == 1 then "" else "s"}."

/-- The name of the constant of the bit of the CPU feature `f` in a
`Features` (`crates/verified-garbage-cpu/`'s `feature` module): `f` in uppercase, with `_` for
each character that is not a letter or a digit (`sse4.1`'s is `SSE4_1`). -/
def featureConst (f : String) : String :=
  f.toUpper.map fun c => if c.isAlphanum then c else '_'

/-- The constant of the CPU features `fs` that the function `name`
requires: the union of their bits (`featureConst`), of visibility `vis`, its
documentation naming the field `field` that gives them; nothing if there are
none. -/
def featuresConst (name gate : String) (fs : List String) (vis : String := "pub")
    (field : String := "Artifact.features") : String :=
  match fs with
  | [] => ""
  | fs =>
    s!"/// The CPU features `{name}` requires (`{field}`).\n" ++ gate ++
    s!"{vis} const {name.toUpper}_FEATURES: verified_garbage_cpu::Features = \
      verified_garbage_cpu::Features(" ++
    " | ".intercalate (fs.map fun f => s!"verified_garbage_cpu::feature::{featureConst f}") ++ ");\n\n"

/-- The name of the constant of how much of its parameter `param` the
function `name` writes (`Artifact.written`). -/
def writtenName (name param : String) : String := s!"{name.toUpper}_{param.toUpper}_WRITTEN"

/-- The constants of how much of its parameters the function `name` writes
(`Artifact.written`), one per parameter; nothing if there are none. -/
def writtenConsts (name gate : String) (written : List (String × Nat)) : String :=
  String.join (written.map fun (p, n) =>
    s!"/// The bytes of `{p}` that `{name}` may write: it changes no byte of `{p}` at this \
      offset or beyond (`Artifact.written`).\n" ++ gate ++
    s!"pub const {writtenName name p}: usize = {n};\n\n")

/-- The paragraphs documenting how much of its parameters the function `name`
writes (`Artifact.written`). -/
def writtenDoc (name : String) (written : List (String × Nat)) : List String :=
  written.map fun (p, n) =>
    s!"It writes at most the first {n} bytes of `{p}` (`{writtenName name p}`): no byte of \
      `{p}` beyond them changes."

/-- The features that the function `name`, with documentation `doc`, declares
(`declared`) are exactly those its code requires (`required`, with
repetitions); and if there are any, `doc` ends with its `# Safety`
section, for `featureDoc` to add them to. -/
def featureCheck (name doc : String) (required declared : List String) :
    Except String Unit := do
  let required := dedup required
  for f in required do
    unless declared.contains f do
      throw s!"{name} requires the CPU feature {f} but does not declare it"
  for f in declared do
    unless required.contains f do
      throw s!"{name} declares the CPU feature {f}, which none of its code requires"
  unless declared.isEmpty do
    match doc.splitOn "\n# " with
    | [_] => throw s!"{name} needs CPU features but its doc has no `# Safety` section"
    | parts => unless parts.getLast!.startsWith "Safety\n" do
        throw s!"{name} needs CPU features but its doc does not end with its `# Safety` section"

/-- The first `some` of `f` over the instructions of `c`, but not those of
the functions it calls. -/
def ownFirstSome? {I C : Type} (f : I → Option String) : Code I C → Option String
  | .block is => is.findSome? f
  | .seq a b => ownFirstSome? f a <|> ownFirstSome? f b
  | .ite _ t e => ownFirstSome? f t <|> ownFirstSome? f e
  | .loop b _ => ownFirstSome? f b
  | .call _ _ => none
  | .frame i b j => f i <|> ownFirstSome? f b <|> f j
  | .icall i .. => f i

/-- `doc` with the paragraphs `notes` inserted before its `# Safety` section. -/
def insertNotes (doc : String) : List String → String
  | [] => doc
  | notes =>
    let sep := "\n\n# Safety\n\n"
    match (doc.splitOn sep).reverse with
    | safety :: rest@(_ :: _) =>
      sep.intercalate rest.reverse ++ String.join (notes.map ("\n\n" ++ ·)) ++ sep ++ safety
    | _ => doc

/-- `doc` with the items `items` first in its `# Safety` section (after
`"\n\n# Safety\n\n"`, which `checkLayout` requires it to have if there are
any), which may have no items of its own. -/
def prependSafety (doc : String) : List String → String
  | [] => doc
  | items =>
    let sep := "\n\n# Safety\n\n"
    match (doc.splitOn sep).reverse with
    | safety :: rest@(_ :: _) =>
      sep.intercalate rest.reverse ++ sep ++ "\n".intercalate (items.map ("* " ++ ·)) ++
        (if safety.isEmpty then "" else "\n" ++ safety)
    | _ => doc

/-- The `# Safety` items of the tables of functions `a` takes: each parameter
must hold the words of one of the tables of its interface (`Abi.withTables`),
and the CPU must have the features its functions need. -/
def fnTablesDoc (a : EmitArtifact) : List String :=
  a.tables.filterMap fun (x, ts) => ts.head?.map fun T =>
    s!"`{x}` must be the `as_ptr()` of one of the `{T.iface}` tables of functions of this crate \
      (`fn_tables`), and the CPU must support the features its constant `<TABLE>_FEATURES` \
      gives, if it has one."

/-- The note that a function returns without secret residue, if it runs one
of `as`: each proves it (`Artifact.verified`). -/
def residueDoc (as : List EmitArtifact) : List String :=
  if !as.isEmpty then
    ["It returns without secret residue: what it leaves in the registers, the flags and the \
      stack below the caller's stack pointer is determined by what its caller left there and \
      by public data (`Target.noResidue`)."]
  else []

/-- The documentation of `a` as emitted: its `doc`, with what its signature's
contract requires of the memory each buffer is valid for and of where its
buffers are (`Sig.layoutNote` before its `# Safety` section, `Sig.validDoc`
first in it and `Sig.layoutDoc` at the end), and the CPU features it needs
(`featureDoc`), what the tables of functions it takes must be
(`fnTablesDoc`), and that it returns without secret residue (`residueDoc`). -/
def fullDoc (a : EmitArtifact) : String :=
  fullDocWith a a.name a.stack a.written a.features (residueDoc [a])
where
  /-- `fullDoc a`, for a function named `name` whose calls and frames use
  `stack` bytes of stack, which writes at most `written` of its arrays and
  needs the CPU features `features`, with the paragraphs `notes` first
  among those before its `# Safety` section: what a dispatcher of `a`'s
  implementations documents (`dispatcher`). -/
  fullDocWith (a : EmitArtifact) (name : String) (stack : Nat) (written : List (String × Nat))
      (features notes : List String) : String :=
  let A := a.target.abi
  let items := Sig.layoutDoc a.target a.sig a.writeArgs stack ++ fnTablesDoc a
  featureDoc (prependSafety (insertNotes a.doc
      (notes ++ Sig.layoutNote a.target a.sig a.writeArgs ++ writtenDoc name written))
    (Sig.validDoc A a.sig) ++ String.join (items.map ("\n* " ++ ·))) features

/-- If the emitter adds anything to the documentation of `a` from its
signature (`fullDoc`), `doc` ends with its `# Safety` section, which starts
with `"\n\n# Safety\n\n"`; and `doc` does not itself state what memory a
buffer must be valid for, which the emitter generates (`Sig.validDoc`). -/
def checkLayout (a : EmitArtifact) : Except String Unit := do
  if (a.doc.splitOn "valid for").length > 1 then
    throw s!"{a.target.name}: {a.name}'s doc states what memory a buffer must be valid for, \
      which the emitter generates from its signature (`Sig.validDoc`)"
  let A := a.target.abi
  if (Sig.layoutDoc a.target a.sig a.writeArgs a.stack).isEmpty &&
      (Sig.layoutNote a.target a.sig a.writeArgs).isEmpty && (Sig.validDoc A a.sig).isEmpty then return
  let ok := match a.doc.splitOn "\n# " with
    | [_] => false
    | parts => parts.getLast!.startsWith "Safety\n" &&
        (a.doc.splitOn "\n\n# Safety\n\n").length > 1
  unless ok do
    throw s!"{a.target.name}: {a.name} has buffers but its doc does not end with its \
      `# Safety` section"

/-- The attribute compiling an item only under every predicate of `cs`
(`Printer.featureCfg` of the features a function needs); nothing if there
are none. -/
def cfgGate : List String → String
  | [] => ""
  | [c] => s!"#[cfg({c})]\n"
  | cs => s!"#[cfg(all({", ".intercalate cs}))]\n"

/-- Assembler directives that open, and close, the text of every function
of the target named `t`: the first and last lines of its template, so that
they apply to all of it and to nothing after it.

On RISC-V (`riscv64`), `.option push` and `.option arch, +m, +c`, then
`.option pop`, enable the M and C extensions for the function alone. The model's
multiplies, `mul` and `mulhu`, are M's (`TCB/RISCV64/Isa.lean`), and the
target compiles them only where Rust enables it (`target_feature = "m"`,
`TCB/RISCV64/Print.lean`'s `rustCfg`, `Emitter`), but rustc does not always tell the
assembler: in a release build with several codegen units, LLVM assembles
some units' module-level assembly (where naked functions go) without M,
rejecting `mul` as needing `Zmmul`. The RISC-V Assembly Programmer's Manual
(riscv-non-isa/riscv-asm-manual), ".option": `arch` enables "specific ISA
extensions for the following code regions, but without changing the arch
attribute and `EF_RISCV_RVC` in the ELF flags", and `push`/`pop` "Push/pop
current options to/from the options stack", the manual's recommended way to
bound an `.option arch, +` ("We recommend `.option arch, +` and
`.option arch, -` are used with `.option push`/`.option pop`"). So the
options after the function are what they were before it. The directives
emit no bytes and change no instruction: the assembler accepts the `mul` and
`mulhu` that the model describes, the only instructions of M the printer
emits. `+c` likewise enables the C extension, whose compressed encodings
the printer emits (`TCB/RISCV64/Encode.lean`'s `compress`), which the
assembler accepts as instructions only with it, and which the target
compiles only where Rust enables it (`target_feature = "c"`). (The Rust code
has the printer's instructions as their bytes, `packed`, which need neither
extension: the options are then for the branches, jumps and calls, which stay
text.) (They are keyed on the target here, rather than being a field of its
`Printer`, so that adding them did not change what every proof imports.) -/
def funcOptions : String → List String × List String
  | "riscv64" => ([".option push", ".option arch, +m, +c"], [".option pop"])
  | _ => ([], [])

/-- The `cfg` attribute of `a`'s function and constants (`cfgGate` of
`Printer.featureCfg` of its features). -/
def gateOf (a : EmitArtifact) : String := cfgGate (a.features.filterMap a.target.printer.featureCfg)

/-- The lines of a function on the target `T`, given its printed code
`lines`: the target's opening `funcOptions`, `lines`, the printer's
`funcAlign`, and the closing `funcOptions`. -/
def bodyLines (T : EmitTarget) (lines : List Line) : List Line :=
  let (start, stop) := funcOptions T.name
  start.map .text ++ lines ++ T.printer.funcAlign.map .text ++ stop.map .text

/-- The lines of `a`'s function, given its printed code `lines`
(`bodyLines`). -/
def bodyOf (a : EmitArtifact) (lines : List Line) : List Line :=
  bodyLines a.target lines

/-- The `naked_asm!` of a function of the target `T` whose lines are `body`:
its template, then the `sym` operand of each function it calls, at the path
`<root>::<module>::<name>` (`moduleOf` gives the module), and of each symbol
it names (`Line.sym`): a function of the target (one `moduleOf` knows, with a
module other than `""`) at the same path as a call of it, and a table of
constants at `<root>::consts::<name>`; `root` is the path of the crate's
root from the function's file. Which of the two a name is decides only how
the linker resolves it: `checkConsts` requires each named symbol to be one
of the artifact's tables or a function its code runs, whose code the model
runs at the symbol's address (`ISA.fnAddr`, `Code.icall`), as `checkCalls`
checks. -/
def asmOf (T : EmitTarget) (body : List Line) (moduleOf : String → String) (root : String) :
    String :=
  let callees := dedup (body.filterMap fun | .call n => some n | _ => none)
  let syms := dedup (body.filterMap fun | .sym _ _ n => some n | _ => none)
  let symPath (n : String) : String :=
    match moduleOf n with
    | "" => s!"{root}::consts::{n}"
    | m => s!"{root}::{m}::{n}"
  "    core::arch::naked_asm!(\n" ++
  template T.printer.call body ++
  String.join (callees.map fun n => s!"        {n} = sym {root}::{moduleOf n}::{n},\n") ++
  String.join (syms.map fun n => s!"        {n} = sym {symPath n},\n") ++
  "    )\n"

/-- The text of `a`'s function after its name, given `a`'s printed code
`lines`: its signature and its body, the `naked_asm!` of its code
(`function`, `asmOf`). -/
def codeOf (a : EmitArtifact) (lines : List Line) (moduleOf : String → String) : String :=
  s!"{a.sig.rust} " ++ "{\n" ++ asmOf a.target (bodyOf a lines) moduleOf "super" ++ "}\n"

/-- Clippy's `missing_safety_doc`, which asks every `pub unsafe fn` for a
`# Safety` section, allowed for a function whose documentation `doc` has
none (as one with no buffers and no requirements, `vg_selftest_add`, does
not: its contract asks nothing of the caller); nothing for any other. -/
def safetyAllow (doc : String) : String :=
  if (doc.splitOn "# Safety\n").length > 1 then "" else "#[allow(clippy::missing_safety_doc)]\n"

/-- One artifact as a Rust naked function; `moduleOf` gives the module of
each function it calls. The printer's `funcAlign` comes after the return
(`Printer.function`) and any directives that follow it, and only the
target's closing `funcOptions` after that, which close what its opening
ones, the first lines, opened. -/
def function (a : EmitArtifact) (moduleOf : String → String) : String :=
  functionOf a (a.target.printer.function a.code) moduleOf
where
  /-- `function a`, given `a`'s printed code `lines`
  (`a.target.printer.function a.code`). -/
  functionOf (a : EmitArtifact) (lines : List Line) (moduleOf : String → String) : String :=
  withCode a (codeOf a lines moduleOf)
  /-- `function a`, given the text of its function after its name, `code`
  (`codeOf`). -/
  withCode (a : EmitArtifact) (code : String) (vis : String := "pub") : String :=
  let gate := gateOf a
  let doc := fullDoc a
  featuresConst a.name gate a.features ++
  writtenConsts a.name gate a.written ++
  docComment "" doc ++
  gate ++
  safetyAllow doc ++
  "#[unsafe(naked)]\n" ++
  s!"{vis} unsafe extern \"{a.target.rustAbi}\" fn {a.name}" ++ code

/-- The tables of constants of `a`: those its contract gives it
(`Artifact.consts`) and those its instructions carry (`Printer.codeTables`,
x86-64's `aluTbl`). -/
def tablesOf (a : EmitArtifact) : List (String × List (BitVec 64)) :=
  a.consts ++ a.target.printer.codeTables a.code

/-- The distinct values of `f` over `as`, in first-seen order. -/
def distinct (as : List EmitArtifact) (f : EmitArtifact → String) : List String :=
  dedup (as.map f)

/-- What the emitter writes of the code of a function: its printed code
(`Printer.function`, with the unwind rules' directives where the target has
them: `EmitTarget.WithUnwind.internalFunction`), and the tables of constants its
instructions carry (`Printer.codeTables`), of which the printed code has only
the names. Code of the same `Emission` is emitted as the same function; code
that only prints the same may read other words, from a table of the same name. -/
structure Emission where
  lines : List Line
  tables : List (String × List (BitVec 64))
  deriving DecidableEq

/-- What the emitter writes of `c` (`Emission`), whose lines are `F c`. -/
def emission {M : ISA} (F : Prog M → List Line) (P : Printer M) (c : Prog M) : Emission :=
  ⟨F c, P.codeTables c⟩

/-- What the emitter writes of a function of the target whose code is `c`
(`Emission`), as the code of a call is compared with it (`badCall`): with the
lines of an internal function (`EmitTarget.WithUnwind.internalFunction`). -/
def _root_.VG.EmitTarget.WithUnwind.emission (T : EmitTarget.WithUnwind) (c : Prog T.isa) : Emission :=
  Rust.emission T.internalFunction T.printer c

/-- A function as emitted: its code and what is written of it, `E` it. -/
abbrev Emitted {M : ISA} (E : Prog M → Emission) : Type :=
  { f : Prog M × Emission // f.2 = E f.1 }

/-- Whether `b` and `b₀` call functions of the same names, in the same order (`Code.calls`),
and, if they do, whether they and those functions are emitted the same (`Emission`, `E`). -/
def sameEmission {M : ISA} (E : Prog M → Emission) (b b₀ : Prog M) : Bool :=
  b.calls.map (·.1) == b₀.calls.map (·.1) && E b == E b₀ &&
    b.calls.map (E ·.2) == b₀.calls.map (E ·.2)

/-- Every call in `c`, and in the code of the functions it calls, is of a function of
`fns` (the functions emitted, by name) that is emitted as the code the model runs for
the call is (`Emission`); or the first that is not: of no function of `fns`
(`(n, false)`), or of another code than the function's (`(n, true)`).

`seen` has the code of the first call of each function gone through, and the result
those and the ones `c` calls. A function can be called hundreds of times by one
artifact, and by many artifacts. A call is checked by comparing its code with the function
as emitted, then checking the calls in it, unless it is a later call that is emitted as
the first, and calls functions of the same names emitted the same
(`sameEmission`): those have been checked. Both comparisons are by `ISA.ptrEq`, which
returns at once if the two are the same value in memory, as they usually are
(`files`): so the code of each function is gone through once, and printed once. (It is not
refused if it calls others: an indirect call prints as its instruction alone, whatever
functions it may reach.) -/
def badCall {M : ISA} (P : Prog M → Emission) (fns : String → Option (Emitted P)) :
    Prog M → ByName (Prog M) → Except (String × Bool) (ByName (Prog M))
  | .block _, seen => pure seen
  | .seq a b, seen | .ite _ a b, seen => do badCall P fns b (← badCall P fns a seen)
  | .loop b _, seen | .frame _ b _, seen => badCall P fns b seen
  | .call n b, seen => do
    if checked n b seen then return seen
    check n b
    return (← badCall P fns b seen).insertIfNew n b
  | .icall _ n b next, seen => do
    let seen ← if checked n b seen then pure seen else do
      check n b
      pure ((← badCall P fns b seen).insertIfNew n b)
    badCall P fns next seen
where
  /-- Whether the call of `n`, of the code `b`, is a later call, as the first. -/
  checked (n : String) (b : Prog M) (seen : ByName (Prog M)) : Bool :=
    match seen.find? n with
    | some b₀ =>
      M.ptrEq b b₀ (fun _ => sameEmission P b b₀) (fun h => by simp [h, sameEmission])
    | none => false
  /-- The call of `n`, of the code `b`, is of the function as emitted. -/
  check (n : String) (b : Prog M) : Except (String × Bool) Unit :=
    match fns n with
    | none => throw (n, false)
    | some f =>
      unless M.ptrEq b f.1.1 (fun _ => P b == f.1.2) (fun h => by simp [h, f.2]) do
        throw (n, true)

/-- The functions that `c` calls, and that their code calls (`Code.calls`), but those of
`seen`, each with the code of its first call, after those of `acc` (reversed): `seen` has
the code of the first call of each gone through, and the result those too. A later call
is gone into only if the names of the functions its code calls are not those of the
first's, which are in `seen` too: `ISA.ptrEq` finds that they are at once if the two are
the same value in memory, as they usually are (`files`). -/
def newCalls {M : ISA} : Prog M → ByName (Prog M) × List (String × Prog M) →
    ByName (Prog M) × List (String × Prog M)
  | .block _, st => st
  | .seq a b, st | .ite _ a b, st => newCalls b (newCalls a st)
  | .loop b _, st | .frame _ b _, st => newCalls b st
  | .call n b, (seen, acc) =>
    match seen.find? n with
    | some b₀ => if same b b₀ then (seen, acc) else newCalls b (seen, acc)
    | none => newCalls b (seen.insert n b, (n, b) :: acc)
  | .icall _ n b next, (seen, acc) =>
    newCalls next <| match seen.find? n with
    | some b₀ => if same b b₀ then (seen, acc) else newCalls b (seen, acc)
    | none => newCalls b (seen.insert n b, (n, b) :: acc)
where
  /-- Whether the names of the functions that `b` and `b₀` call are the same. -/
  same (b b₀ : Prog M) : Bool :=
    M.ptrEq b b₀ (fun _ => b.calls.map (·.1) == b₀.calls.map (·.1)) (fun h => by simp [h])

/-- The names of the functions that `c` calls, and that their code calls, each once, in
first-seen order (`newCalls`). -/
def callNames {M : ISA} (c : Prog M) : List String :=
  (newCalls c ({}, [])).2.reverse.map (·.1)

/-- An artifact with what the checks read of it more than once, each computed
once: its printed code (`EmitTarget.WithUnwind.function`) and the tables of
constants its instructions carry (`Printer.codeTables`), and the names of the
functions its code calls (`callNames`). -/
structure Prepared (T : EmitTarget.WithUnwind) where
  own : Artifact T.toTarget
  lines : List Line
  carried : List (String × List (BitVec 64))
  calls : List String
  lines_eq : lines = T.function own.code
  carried_eq : carried = T.printer.codeTables own.code
  calls_eq : calls = callNames (M := T.isa) own.code

/-- The artifact, with its target. -/
abbrev Prepared.art {T : EmitTarget.WithUnwind} (p : Prepared T) : EmitArtifact := ⟨⟨T.toEmitTarget⟩, p.own⟩

/-- The artifact's tables of constants, `tablesOf` it. -/
def Prepared.tables {T : EmitTarget.WithUnwind} (p : Prepared T) : List (String × List (BitVec 64)) :=
  p.own.consts ++ p.carried

/-- The artifact's function as its calls are emitted: with the lines of an
internal function (`EmitTarget.WithUnwind.internalFunction`), which differ from
its own only by the `.cfi_undefined` directives after the first, which its
code decides. -/
def Prepared.emitted {T : EmitTarget.WithUnwind} (p : Prepared T) : Emitted T.emission :=
  ⟨(p.own.code, T.emission p.own.code), rfl⟩

def Prepared.of {T : EmitTarget.WithUnwind} (a : Artifact T.toTarget) : Prepared T :=
  ⟨a, _, _, _, rfl, rfl, rfl⟩

/-- The functions of a module, the artifacts of `ps` in order: each with the
text of its function after its name (`codeOf`). -/
def moduleItems {T : EmitTarget.WithUnwind} (moduleOf : String → String) (ps : List (Prepared T)) :
    List (Prepared T × String) :=
  ps.map fun p => (p, codeOf p.art p.lines moduleOf)

/-- The text of the functions of a module (`moduleItems`), each as `function`
writes it, with the visibility `vis` gives its name. -/
def moduleText {T : EmitTarget.WithUnwind} (items : List (Prepared T × String)) (vis : String → String := fun _ => "pub") :
    String :=
  String.join (items.map fun (p, code) => "\n" ++ function.withCode p.art code (vis p.art.name))

/-- The assembly file of the functions of a module (`moduleItems`), which the
crate does not compile: each function's name, then its lines (`assembly`),
each indented but its labels. -/
def moduleAssembly {T : EmitTarget.WithUnwind} (items : List (Prepared T × String)) : String :=
  String.join (items.map fun (p, _) =>
    functionAssembly T p.own.name (bodyOf p.art p.lines))
where
  /-- The function `name` of the target `T`, whose lines are `body`, in an
  assembly file: its name, then its lines (`assembly`), each indented but its
  labels. -/
  functionAssembly (T : EmitTarget.WithUnwind) (name : String) (body : List Line) : String :=
    s!"\n{name}:\n" ++ String.join ((assembly T.printer.call body).map fun l =>
      if l.endsWith ":" && !l.contains ' ' then l ++ "\n" else "\t" ++ l ++ "\n")

/-- `p`'s artifact declares exactly the CPU features its code requires
(`featureCheck`). -/
def checkFeatures {T : EmitTarget.WithUnwind} (p : Prepared T) : Except String Unit :=
  let a := p.art
  featureCheck s!"{a.target.name}: {a.name}" a.doc
    (Code.requiresDedup a.target.isa a.code (FnTable.tablesFns a.tables).contains) a.features

/-- The target's printer can encode every instruction of the code of `p`'s
artifact as the model describes it (`Printer.unencodable`): of the code that
is printed as its function, so not of the functions it calls, each of which
is an artifact or an internal function (`checkCalls`) with a check of its own
(`checkEncodableInternal`). -/
def checkEncodable {T : EmitTarget.WithUnwind} (p : Prepared T) : Except String Unit :=
  let a := p.art
  match ownFirstSome? a.target.printer.unencodable a.code with
  | none => pure ()
  | some e => throw s!"{a.target.name}: {a.name}: {e}"

/-- The artifact's `Api` has a contract (`Api.contracts`), which the artifact is
proven against (`Artifact.ofApi`). -/
def checkApi (a : EmitArtifact) : Except String Unit :=
  unless a.contracts.isSome do
    throw s!"{a.target.name}: {a.name} is of an `Api` with no contract (`Api.contracts`)"

/-- Each bound of `a.written` names a writable array parameter of its
signature, no parameter twice, and is at most the parameter's size in bytes:
so the constant `writtenConsts` exports for it is a bound on the bytes of
that buffer the function may change. -/
def checkWritten (a : EmitArtifact) : Except String Unit := do
  let names := a.written.map (·.1)
  for (p, n) in a.written do
    unless (names.filter (· == p)).length == 1 do
      throw s!"{a.target.name}: {a.name} bounds what it writes of `{p}` more than once"
    match a.sig.params.lookup p with
    | some (.array true e k) =>
      unless n ≤ k * e.size do
        throw s!"{a.target.name}: {a.name} bounds what it writes of `{p}` by {n} bytes, \
          more than its {k * e.size}"
    | some _ =>
      throw s!"{a.target.name}: {a.name} bounds what it writes of `{p}`, which is not a \
        writable array"
    | none => throw s!"{a.target.name}: {a.name} bounds what it writes of `{p}`, which is not \
        one of its parameters"

/-- No two artifacts of `as`, a target's, have the same name. -/
def checkUnique (as : List EmitArtifact) : Except String Unit :=
  discard <| as.foldlM (init := ({} : ByName Unit)) fun seen a => do
    if seen.contains a.name then throw s!"{a.target.name}: {a.name} is defined more than once"
    return seen.insert a.name ()

/-- A table's name is a Rust constant's starting with `VG_`: `VG_`, then
uppercase ASCII letters, digits and underscores; so its lowercase, the
module of its file, is never a Rust keyword or `mod`. -/
def tableName (n : String) : Bool :=
  match n.toList with
  | 'V' :: 'G' :: '_' :: c :: cs => (c :: cs).all fun c => ('A' ≤ c && c ≤ 'Z') || c.isDigit || c == '_'
  | _ => false

/-- Tables of the same name in `cs` and `ds` have the same words.

A table of hundreds of kilobytes is usually the same value in memory in
each artifact that has it (`files` shares them): `withPtrEq` finds that at
once, without comparing its words again. -/
def consistent (cs ds : List (String × List (BitVec 64))) : Bool :=
  cs.all fun (n, ws) => ds.all fun (m, vs) =>
    m != n || withPtrEq vs ws (fun _ => vs == ws) (fun h => by simp [h])

/-- Whether code may name the symbol `n` (`Line.sym`): `n` is one of the
tables of constants `tables` it has or carries, or one of the functions
`calls` its code runs (`Code.calls`, which has the candidates of its
indirect calls), at whose symbol the model runs that function's code
(`ISA.fnAddr`, `Code.icall`) and which `checkCalls` checks it is emitted
with. -/
def symNamed (tables calls : List String) (n : String) : Bool :=
  tables.contains n || calls.contains n

/-- Tables of the same name among `all`, the tables of each artifact and each internal
function of a target with its description, have the same words (`consistent`): those of
the first of that name, which are in `first`, each with the first that has it. -/
def checkTables (t : String) (all : List (String × List (String × List (BitVec 64)))) :
    Except String Unit :=
  discard <| all.foldlM (init := ({} : ByName (String × List (BitVec 64)))) fun first (a, ts) =>
    ts.foldlM (init := first) fun first (n, ws) =>
      match first.find? n with
      | none => return first.insert n (a, ws)
      | some (b, vs) => do
        unless consistent [(n, vs)] [(n, ws)] do
          throw (if a == b then s!"{t}: {a} gives a table of constants two lists of words"
            else s!"{t}: {a} and {b} give a table of constants different words")
        return first

/-- The tables of constants of `a` (`Artifact.consts`) have distinct names;
the name of each, and of those its instructions carry, is a Rust constant's; none is
named `consts` or the module of an artifact; its code names only these tables;
and its target's code can name a `static` (`Abi.sym`), if it has any. Of
`p`'s artifact. `checkTables` checks that every table of a name has the same words. -/
def checkConsts {T : EmitTarget.WithUnwind} (p : Prepared T) : Except String Unit := do
  let a := p.art
  let ts := p.tables
  unless ts.isEmpty || a.target.abi.sym.isSome do
    throw s!"{a.target.name}: {a.name} reads tables of constants, which its target's code cannot name"
  let names := a.consts.map (·.1)
  unless (dedup names).length == names.length do
    throw s!"{a.target.name}: {a.name} has two tables of constants of the same name"
  for (n, _) in ts do
    unless tableName n do
      throw s!"{a.target.name}: {a.name}'s table of constants {n} is not named as a Rust constant starting with `VG_`"
  if a.module == "consts" then
    throw s!"{a.target.name}: an artifact's module is `consts`, the module of the tables of constants"
  if a.module == "fn_tables" then
    throw s!"{a.target.name}: an artifact's module is `fn_tables`, the module of the tables of \
      functions"
  -- A symbol the code names (`adrSym`, `leaSym`, ...) is one of its tables, or the
  -- address of a function its code runs (a call or a candidate of an indirect
  -- call: `Code.calls`), whose emitted code `checkCalls` compares with the code
  -- the model runs at that address (`ISA.fnAddr`, `Code.icall`).
  let used := p.lines.filterMap fun | .sym _ _ n => some n | _ => none
  for n in used do
    unless symNamed (ts.map (·.1)) p.calls n do
      throw s!"{a.target.name}: {a.name} names the symbol {n}, which is neither a table it has \
        (`Artifact.consts`) or carries nor a function its code runs"

/-! ## Internal functions -/

/-- An *internal function* of a target: a function that the code of an
artifact calls (`Code.call name body`), or the code of a function it calls,
that is not an artifact of the target. It needs no `Api`, contract or proof
of its own: it is only ever run by a call in the code of an artifact (it is
`pub(crate)` in a module of its own of the target's crate, which has no other
code, and nothing outside the crate can name it), for which the model runs
its code, so the artifact's proof covers it, as it covers the code of every
function the artifact calls. `files` checks that every call of `name` runs the
code the function is emitted with (`checkCalls`).

Its fields are what the emitter reads of it: its target, name and code, its
printed code (`Printer.function`), the CPU features its code, and that of
the functions it calls, requires (`requiresDedup`), which its function's
`cfg` attribute follows, as an artifact's (`gateOf`); the tables of
constants its instructions carry (`Printer.codeTables`), and the tables its printed code names. -/
structure Internal (T : EmitTarget.WithUnwind) where
  name : String
  /-- The module whose file declares the internal function's (`internalOwner`). -/
  owner : String
  /-- The functions of its target's tables of functions. -/
  tabled : List String
  /-- Its code, that of the first call of it. -/
  code : Prog T.isa
  lines : List Line
  features : List String
  tables : List (String × List (BitVec 64))
  syms : List String
  lines_eq : lines = T.internalFunction code
  features_eq : features = Code.requiresDedup T.isa code tabled.contains
  tables_eq : tables = T.printer.codeTables code
  syms_eq : syms = dedup (lines.filterMap fun | .sym _ _ n => some n | _ => none)

/-- The module whose file declares the internal function `name`: of the
modules `modules` of its target, the longest whose name `name` starts with,
after `vg_` and before `_` (`sha256` for `vg_sha256_compress`), or else the
first, in order of their names, of the modules `callers` of the artifacts
that call it. It only
decides where the function's module is declared, so that a change to the
internal functions of one algorithm changes the files of that algorithm's
modules rather than a list every algorithm's changes edit; what the function
is does not depend on it. -/
def internalOwner (name : String) (modules callers : List String) : String :=
  let sorted := callers.mergeSort (· ≤ ·)
  let named := modules.filter fun m => name.startsWith s!"vg_{m}_"
  match named.foldl (init := none) fun best m => match best with
    | some b => if m.length > b.length then some m else some b
    | none => some m with
  | some m => m
  | none => sorted.headD ""

/-- The internal function `name` of the code `c`, declared by the module `owner`. -/
def Internal.of {T : EmitTarget.WithUnwind} (name owner : String) (tabled : List String) (c : Prog T.isa) :
    Internal T :=
  ⟨name, owner, tabled, c, _, _, _, _, rfl, rfl, rfl, rfl⟩

/-- The internal function as emitted. -/
def Internal.emitted {T : EmitTarget.WithUnwind} (h : Internal T) : Emitted T.emission :=
  ⟨(h.code, ⟨h.lines, h.tables⟩), by
    simp only [EmitTarget.WithUnwind.emission, emission, h.lines_eq, h.tables_eq]⟩

/-- The target's printer can encode every instruction of the code of the
internal function `h` as the model describes it (`checkEncodable`). -/
def checkEncodableInternal {T : EmitTarget.WithUnwind} (h : Internal T) : Except String Unit :=
  match ownFirstSome? T.printer.unencodable h.code with
  | none => pure ()
  | some e => throw s!"{T.name}: the internal function {h.name}: {e}"

/-- The unwind information of the code `c`, printed as the lines `lines`
(`EmitTarget.WithUnwind.function`), is what `TCB/Unwind.lean` proves, for a target that
has it (`EmitTarget.WithUnwind.unwind`): the code satisfies the rules' conditions
(`Unwind.check`), and the lines are the printer's (`Printer.function`) with
the directives added (`Unwind.isCfi`), none of which the printer writes. Of
the function `what` describes. -/
def checkUnwindOf (T : EmitTarget.WithUnwind) (what : String) (c : Prog T.isa) (lines : List Line) :
    Except String Unit :=
  match T.unwind with
  | none => pure ()
  | some u => do
    if let some e := Unwind.check T.printer u.spec c then
      throw s!"{T.name}: {what}: {e}"
    unless lines.filter (!Unwind.isCfi ·) == T.printer.function c do
      throw s!"{T.name}: {what}: its lines without the unwind directives are not its printer's"

/-- `checkUnwindOf` of an artifact. -/
def checkUnwind {T : EmitTarget.WithUnwind} (p : Prepared T) : Except String Unit :=
  checkUnwindOf T p.own.name p.own.code p.lines

/-- `checkUnwindOf` of an internal function. -/
def checkUnwindInternal {T : EmitTarget.WithUnwind} (h : Internal T) : Except String Unit :=
  checkUnwindOf T s!"the internal function {h.name}" h.code h.lines

/-- How many tasks `files` checks the artifacts on: the CPUs of CI's
runners. The checks, and `render`, are pure functions of the artifacts, so
running them on tasks (`Task.spawn`) changes how long they take, never what
they return. -/
def tasks : Nat := 4

/-- The internal functions of the artifacts `ps` of the target `T` (`Internal`): every
function the code of one of them calls (`Code.calls`, those in the code of the functions
it calls too) that is not one of them, once, with the code of the first call of it, in
order of the artifacts and of their calls (`newCalls`). `checkCalls` checks that every
other call of it is of that code. -/
def internalsOf {T : EmitTarget.WithUnwind} (ps : List (Prepared T)) : List (Internal T) :=
  -- The artifacts, whose code is gone into as theirs.
  let names : ByName (Prog T.isa) := ps.foldl (init := {}) fun m p =>
    m.insertIfNew p.own.name p.own.code
  let found := (ps.foldl (init := (names, [])) fun st p => newCalls p.own.code st).2.reverse
  -- The modules of the artifacts that call each.
  let callers : ByName (List String) := ps.foldl (init := {}) fun m p =>
    p.calls.foldl (init := m) fun m n =>
      if names.contains n then m else
        let ms := (m.find? n).getD []
        if ms.contains p.own.module then m else m.insert n (p.own.module :: ms)
  let modules := Rust.dedup (ps.map (·.own.module))
  let tabled := Rust.dedup (ps.flatMap fun q => FnTable.tablesFns q.own.tables)
  -- Each internal function's printed code on one of `tasks` tasks, as `prepareAll`.
  let size := (found.length + tasks - 1) / tasks
  let parts := (List.range tasks).map fun j =>
    Task.spawn fun _ => ((found.drop (j * size)).take size).map fun (n, c) =>
      Internal.of n (internalOwner n modules ((callers.find? n).getD [])) tabled c
  (parts.map Task.get).flatten

/-- The functions of a target: its artifacts, its internal functions, and both by
name. -/
structure Linked (T : EmitTarget.WithUnwind) where
  ps : List (Prepared T)
  hs : List (Internal T)
  artByName : ByName (Prepared T)
  internalByName : ByName (Internal T)

def Linked.of {T : EmitTarget.WithUnwind} (ps : List (Prepared T)) (hs : List (Internal T)) : Linked T where
  ps := ps
  hs := hs
  artByName := ps.foldl (init := {}) fun m p => m.insertIfNew p.own.name p
  internalByName := hs.foldl (init := {}) fun m h => m.insertIfNew h.name h

/-- The artifact named `n`, if there is one. -/
def Linked.art? {T : EmitTarget.WithUnwind} (l : Linked T) (n : String) : Option (Prepared T) := l.artByName.find? n

/-- The internal function named `n`, if there is one. -/
def Linked.internal? {T : EmitTarget.WithUnwind} (l : Linked T) (n : String) : Option (Internal T) :=
  l.internalByName.find? n

/-- Whether `n` is an artifact or an internal function. -/
def Linked.isFn {T : EmitTarget.WithUnwind} (l : Linked T) (n : String) : Bool :=
  (l.art? n).isSome || (l.internal? n).isSome

/-- The function named `n` as emitted: an artifact, or else an internal function. -/
def Linked.emitted? {T : EmitTarget.WithUnwind} (l : Linked T) (n : String) :
    Option (Emitted T.emission) :=
  match l.art? n with
  | some p => some p.emitted
  | none => (l.internal? n).map (·.emitted)

/-- An internal function's name is a Rust function's starting with `vg_`:
`vg_`, then lowercase ASCII letters, digits and underscores; so it is never
a Rust keyword, and is the name of its module (`<owner>::<name>`) too. Its
code, and so its name, is not reviewed (`Impl/`), and the emitter writes the
name into Rust code: nothing else may be written there. -/
def internalName (n : String) : Bool :=
  match n.toList with
  | 'v' :: 'g' :: '_' :: c :: cs => (c :: cs).all fun c =>
      ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_'
  | _ => false

/-- The internal function `h` is named as
`internalName` requires; the tables of constants its instructions carry are
named as `tableName` requires (`checkTables` checks that every artifact and every other
internal function of its target with a table of one of their names gives the same
words); and its target's code can name a `static` (`Abi.sym`), if it names any. -/
def checkInternal {T : EmitTarget.WithUnwind} (h : Internal T) : Except String Unit := do
  let t := T.name
  unless internalName h.name do
    throw s!"{t}: the internal function {h.name} is not named as a Rust function starting \
      with `vg_` (lowercase letters, digits and underscores)"
  unless h.syms.isEmpty || T.abi.sym.isSome do
    throw s!"{t}: the internal function {h.name} reads tables of constants, which its target's \
      code cannot name"
  for (n, _) in h.tables do
    unless tableName n do
      throw s!"{t}: the internal function {h.name}'s table of constants {n} is not named as a \
        Rust constant starting with `VG_`"

/-- Every table of constants that an internal function the code of `p`'s
artifact calls names is one of the artifact's (`Prepared.tables`: those its
contract gives it, `Artifact.consts`, and those its instructions carry) or
one the internal function's instructions carry: the artifact's contract
says where the memory holds the tables it gives (`Abi.withConsts`), which is
what its proof, which runs the internal function's code, assumes of them,
and every artifact with a table of a name gives the same words
(`checkTables`). Any other name is of a function whose address the
artifact's contract makes public (`Artifact.fns`): its address, not memory,
is all the code takes of it. No artifact's module is `internal`, the
directory of the internal functions' files. -/
def checkInternalTables {T : EmitTarget.WithUnwind} (l : Linked T) (p : Prepared T) : Except String Unit := do
  let a := p.art
  let t := T.name
  if a.module == "internal" then
    throw s!"{t}: {a.name}'s module is `internal`, the directory of the internal functions' files"
  let own := p.tables.map (·.1)
  for n in p.calls do
    let some h := l.internal? n | continue
    for s in h.syms do
      unless own.contains s || (h.tables.map (·.1)).contains s || a.fns.contains s do
        throw s!"{t}: {a.name} calls the internal function {n}, which names the table {s}, \
          which {a.name} does not have (`Artifact.consts`) or carry, nor a function of public \
          address (`Artifact.fns`)"

/-- Every call in the code of each artifact of the target, and in the code of the functions
it calls, is of an artifact of the same target, or of an internal
function (`internalsOf`), that is emitted as the called code is: with its
printed code and the tables of constants its instructions carry (`badCall`). -/
def checkCalls {T : EmitTarget.WithUnwind} (l : Linked T) : Except String Unit :=
  discard <| l.ps.foldlM (init := ({} : ByName (Prog T.isa))) fun seen p =>
    match badCall T.emission l.emitted? p.own.code seen with
    | .ok seen => return seen
    | .error (n, false) =>
      throw s!"{T.name}: {p.own.name} calls {n}, which is neither an artifact nor an internal function"
    | .error (n, true) =>
      throw s!"{T.name}: {p.own.name} calls {n}, whose code is not what the call runs"

/-! ## Tables of functions -/

/-- The tables of functions the artifacts `as` take (`Artifact.tables`),
each once, in the order they first list them: the order a table's
dispatcher tries its implementations in (`tableDispatcher`). -/
def fnTables (as : List EmitArtifact) : List FnTable :=
  let all := as.flatMap fun a => a.tables.flatMap (·.2)
  (dedup (all.map (·.name))).filterMap fun n => all.find? (·.name == n)

/-- An interface's name is a Rust type's: an uppercase ASCII letter, then
ASCII letters and digits; so it is never a keyword, and is not `Table` (the
type of the tables of constants) or `Features`. Its tables' type is the
interface's, which `fnTablesMod` declares. -/
def ifaceName (n : String) : Bool :=
  n != "Table" && n != "Features" &&
  match n.toList with
  | c :: cs => 'A' ≤ c && c ≤ 'Z' && cs.all fun c => c.isAlpha || c.isDigit
  | [] => false

/-- The CPU features the table `tb` needs: those of each of its functions, the
artifacts and internal functions of the target named
by it (`Artifact.features`, which `checkFeatures` checks are what their code
requires, and `Internal.features`), each once. -/
def fnTableFeatures {T : EmitTarget.WithUnwind} (l : Linked T) (tb : FnTable) : List String :=
  dedup (tb.fns.flatMap fun f =>
    match l.art? f with
    | some q => q.own.features
    | none => ((l.internal? f).map (·.features)).getD [])

/-- The words that the data of a table named `n` of the interface `I` starts
with (`TableIface.tables`): those of the table of `I` of that name, or else
of the one of the longest name that `n` is with a suffix (so `VG_T_512_256`
is a table of its own, if `I` has it, and not `VG_T_512` with a suffix). -/
def tableData? (I : TableIface) (n : String) : Option (List (BitVec 64)) :=
  let named := I.tables.filter fun (b, _) => n == b || n.startsWith (b ++ "_")
  ((named.mergeSort fun a b => b.1.length ≤ a.1.length).head?).map (·.2)

/-- `T` is a table of the interface `I` (`TableIface`): of its name, its number
of words and its number of functions, named as one of its tables is or as one
with a suffix, with the data that a table of that name starts with. What a
contract reads of a table (the hash function it names, `hashAt`) is in those
words, at the place the number of functions gives. -/
def checkFnTable (I : TableIface) (T : FnTable) : Except String Unit := do
  unless T.iface == I.name do
    throw s!"the table of functions {T.name} is of the interface {T.iface}, not {I.name}"
  unless T.fns.length == I.fns && T.fns.length + T.data.length == I.words do
    throw s!"the table of functions {T.name} is not of the {I.words} words, the first {I.fns} of \
      them functions', of {I.name}"
  let some d := tableData? I T.name
    | throw s!"{T.name} is not the name of a table of functions of {I.name}"
  unless T.data.take d.length == d do
    throw s!"the data of the table of functions {T.name} does not start with that of a table of \
      {I.name} of its name"

/-- The distinct tables of functions that artifacts of the target take, with whether two
of them are of one name, so that they are not the same table, or of one interface and
differ in shape: every table of a name is the same table, and every table of an interface
has as many functions and as many words of data. -/
def checkAllFnTables (t : String) (as : List EmitArtifact) : Except String (List FnTable) :=
  as.foldlM (init := []) fun acc a => (a.tables.flatMap (·.2)).foldlM (init := acc) fun acc tb => do
    if acc.any fun u => withPtrEq u tb (fun _ => u == tb) (fun h => by simp [h]) then return acc
    for u in acc do
      if u.name == tb.name then throw s!"{t}: two tables of functions named {tb.name} differ"
      if u.iface == tb.iface && (u.fns.length != tb.fns.length || u.data.length != tb.data.length) then
        throw s!"{t}: the tables of functions {tb.name} and {u.name} of {tb.iface} differ in shape"
    return acc ++ [tb]

/-- The tables of functions `p`'s artifact takes (`Artifact.tables`), checked
against the functions of the target and `all`, the tables of functions that its
artifacts take (`checkAllFnTables`, which checks them against each other):
its target's code can name a `static`, and has pointers of 32 or 64 bits,
the width of each table's words (`Abi.withTables`, `fnTableFile`), every
word of data of each table fitting in it; each names a distinct table
parameter (`Param.table`, a `*const [usize; k]`), and every table parameter
is one of them; its tables are of the parameter's interface (`checkFnTable`),
named as `tableName` and `ifaceName`
require, distinct, at least one, and every table of that interface that any artifact of
the target takes: the Rust caller may pass the words of any static of the
interface's type, which the emitter writes for every one of them; and every
function a table names is an artifact or an internal function of the
target, emitted with the code the model runs for each call of it
(`checkCalls`): `Abi.withTables` says the functions of distinct names are
at distinct addresses, as distinct naked functions are. -/
def checkFnTables {T : EmitTarget.WithUnwind} (l : Linked T) (all : List FnTable) (p : Prepared T) :
    Except String Unit := do
  let a := p.art
  let t := T.name
  let params := a.tables.map (·.1)
  for (x, q) in a.sig.params do
    if q matches .table _ then
      unless params.contains x do
        throw s!"{t}: {a.name} lists no tables of functions for its parameter `{x}`"
  if a.tables.isEmpty then return
  let w := T.abi.ptrBits
  unless T.abi.sym.isSome && (w == 32 || w == 64) do
    throw s!"{t}: {a.name} takes tables of functions, which its target's code cannot name or \
      whose pointers are neither 32 nor 64 bits"
  unless (dedup params).length == params.length do
    throw s!"{t}: {a.name} gives a parameter two lists of tables of functions"
  for (x, ts) in a.tables do
    let some (.table I) := a.sig.params.lookup x
      | throw s!"{t}: {a.name}'s table of functions `{x}` is not a table parameter (`Param.table`)"
    if ts.isEmpty then
      throw s!"{t}: {a.name}'s parameter `{x}` has no tables of functions"
    let names := ts.map (·.name)
    unless (dedup names).length == names.length do
      throw s!"{t}: {a.name} lists a table of functions twice for `{x}`"
    for tb in ts do
      unless tableName tb.name && ifaceName tb.iface do
        throw s!"{t}: {a.name}'s table of functions {tb.name} of {tb.iface} is not named as a Rust \
          constant starting with `VG_` of a Rust type"
      (checkFnTable I tb).mapError (s!"{t}: {a.name}'s parameter `{x}`: " ++ ·)
      unless tb.data.all (·.toNat < 2 ^ w) do
        throw s!"{t}: {a.name}'s table of functions {tb.name} has a word of data wider than \
          its target's {w}-bit pointers"
      for f in tb.fns do
        unless l.isFn f do
          throw s!"{t}: the table of functions {tb.name} names {f}, which is neither an \
            artifact nor an internal function"
    for u in all do
      if u.iface == I.name && !names.contains u.name then
        throw s!"{t}: {a.name}'s parameter `{x}` does not list the table of functions {u.name} \
          of {u.iface}, which its caller may pass"

/-- Each function of `p`'s artifact's `fns`, listed once, is an artifact or an
internal function of its target. -/
def checkFns {T : EmitTarget.WithUnwind} (l : Linked T) (p : Prepared T) : Except String Unit := do
  let a := p.art
  let t := T.name
  unless (dedup a.fns).length == a.fns.length do
    throw s!"{t}: {a.name} lists a function of public address twice (`Artifact.fns`)"
  for f in a.fns do
    unless l.isFn f do
      throw s!"{t}: {a.name} makes public the address of {f} (`Artifact.fns`), which is \
        neither an artifact nor an internal function"

/-- The module of a table of functions, its name in lowercase. -/
def fnTableModule (n : String) : String := n.toLower

/-- The module of a target's tables of functions, `fn_tables/mod.rs`: the
type of each interface of `ts`, holding the addresses of its functions (as
the pointer-sized words `*const ()`) then its words of data (`usize`),
`repr(C)` so that word `i`, of the target's pointer width, is at offset
`i * size_of::<usize>()`, as `Abi.tableHeld` says, with fields private
to this module, so that only the statics the emitter writes, in its
submodules, are of the type; and each table's module, whose items it
re-exports by name: its static, and the constant of its CPU features
(`fnTableFile`) if `features` gives the table any. -/
def fnTablesMod (t : String) (ts : List FnTable) (features : FnTable → List String) : String :=
  let ifaces := dedup (ts.map (·.iface))
  header ++ s!"//! The tables of functions of the verified functions for `{t}` (`Artifact.tables`).\n" ++
  "#![allow(dead_code, unused_imports)]\n" ++
  String.join (ifaces.filterMap fun i => (ts.find? (·.iface == i)).map fun T =>
    let k := T.fns.length + T.data.length
    s!"\n/// A table of functions of the interface `{i}` (`VG.FnTable`): the addresses of its \
      {T.fns.length} functions, then its {T.data.length} words of data. Only the statics of \
      this module are of this type.\n" ++
    s!"#[repr(C)]\npub struct {i} \{\n    fns: [*const (); {T.fns.length}],\n    \
      data: [usize; {T.data.length}],\n}\n" ++
    s!"\n// SAFETY: a `{i}` is immutable, and the functions it holds the addresses of may be \
      called from any thread.\nunsafe impl Sync for {i} \{}\n" ++
    s!"\nimpl {i} \{\n    /// A pointer to the table's words, as the verified functions that take it read \
      them.\n    \
      pub const fn as_ptr(&'static self) -> *const [usize; {k}] \{\n        \
      core::ptr::from_ref(self).cast()\n    }\n}\n") ++
  String.join (ts.map fun T =>
    let m := fnTableModule T.name
    let items := if (features T).isEmpty then T.name
      else s!"\{{T.name}, {T.name.toUpper}_FEATURES}"
    s!"\n#[rustfmt::skip]\nmod {m};\npub use {m}::{items};\n")

/-- The file of the table of functions `T`, needing the CPU features
`features`: the constant of them (`featuresConst`), and the static, under
the `cfg` attribute of those features (`Printer.featureCfg`), holding the
address of each of its functions (`moduleOf` gives its module, from the
crate's root) and its words of data. -/
def fnTableFile (T : EmitTarget.WithUnwind) (tb : FnTable) (features : List String) (moduleOf : String → String) :
    String :=
  let gate := cfgGate (features.filterMap T.printer.featureCfg)
  header ++ s!"//! The table of functions `{tb.name}` of the verified functions for `{T.name}` \
    (`Artifact.tables`).\n" ++
  "#![allow(dead_code)]\n\n" ++
  featuresConst tb.name gate features "pub" "VG.FnTable" ++
  s!"/// The table of functions `{tb.name}` of the interface `{tb.iface}`: " ++
  ", ".intercalate (tb.fns.map fun f => s!"`{f}`") ++
  (if tb.data.isEmpty then "" else
    ", then the data " ++ ", ".intercalate (tb.data.map fun w => s!"{w.toNat}")) ++ ".\n" ++
  gate ++
  s!"pub static {tb.name}: super::{tb.iface} = super::{tb.iface} \{\n" ++
  "    fns: [" ++ ", ".intercalate (tb.fns.map fun f => s!"crate::{moduleOf f}::{f} as *const ()") ++
  "],\n    data: [" ++ ", ".intercalate (tb.data.map fun w => s!"{w.toNat}") ++ "],\n};\n"

/-- The macros that write the page of a static's address and its offset in
the page in the syntax of the object format (`Line.sym`): Mach-O's on
Apple's platforms, ELF's (which COFF's is too) elsewhere. -/
def symMacros : String :=
  "\n/// The page of a `static`'s address, in the assembler syntax of the object format.\n" ++
  "#[cfg(target_vendor = \"apple\")]\n#[allow(unused_macros)]\n" ++
  "macro_rules! vg_sym_page {\n    ($s:literal) => {\n        concat!($s, \"@PAGE\")\n    };\n}\n" ++
  "#[cfg(not(target_vendor = \"apple\"))]\n#[allow(unused_macros)]\n" ++
  "macro_rules! vg_sym_page {\n    ($s:literal) => {\n        $s\n    };\n}\n" ++
  "\n/// The offset of a `static`'s address in its page, in the assembler syntax of the object format.\n" ++
  "#[cfg(target_vendor = \"apple\")]\n#[allow(unused_macros)]\n" ++
  "macro_rules! vg_sym_pageoff {\n    ($s:literal) => {\n        concat!($s, \"@PAGEOFF\")\n    };\n}\n" ++
  "#[cfg(not(target_vendor = \"apple\"))]\n#[allow(unused_macros)]\n" ++
  "macro_rules! vg_sym_pageoff {\n    ($s:literal) => {\n        concat!(\":lo12:\", $s)\n    };\n}\n" ++
  "\n/// A directive of the unwind information (`.cfi_*`), on targets whose objects carry DWARF's\n" ++
  "/// (`.eh_frame`: ELF and Mach-O); nothing on Windows, whose unwind information (SEH) is not\n" ++
  "/// DWARF's.\n" ++
  "#[cfg(not(windows))]\n#[allow(unused_macros)]\n" ++
  "macro_rules! vg_cfi {\n    ($s:literal) => {\n        $s\n    };\n}\n" ++
  "#[cfg(windows)]\n#[allow(unused_macros)]\n" ++
  "macro_rules! vg_cfi {\n    ($s:literal) => {\n        \"\"\n    };\n}\n"

/-- The tables of constants of the artifacts `arts`, and `carried`, those the
instructions of the internal functions carry (`Internal.tables`), by
name, each once. -/
def tables (arts : List EmitArtifact) (carried : List (String × List (BitVec 64)) := []) :
    List (String × List (BitVec 64)) :=
  let all := arts.flatMap tablesOf ++ carried
  let first : ByName (List (BitVec 64)) :=
    all.foldl (init := {}) fun m (n, ws) => m.insertIfNew n ws
  ((dedup (all.map (·.1))).mergeSort (· ≤ ·)).filterMap fun n => (first.find? n).map (n, ·)

/-- The byte `b < 256` as an escape of a Rust byte string literal, `\xHH`. -/
def byteEscape (b : Nat) : String :=
  let hex (d : Nat) : Char := Nat.digitChar d
  ("\\x".push (hex (b / 16))).push (hex (b % 16))

/-- The word `w` as the escapes of its 8 bytes, least significant first. (As
a `UInt64`, which it fits: its bytes are then shifts of a machine word, not
quotients of a number that may be a big one by powers computed each time.) -/
def wordBytes (w : BitVec 64) : String :=
  let x := w.toNat.toUInt64
  (List.range 8).foldl (init := "") fun s i =>
    s ++ byteEscape ((x >>> (8 * i).toUInt64) % 256).toNat

/-- The module of a table of constants, its name in lowercase. -/
def tableModule (n : String) : String := n.toLower

/-- The file of the table `n`: its words, as the memory holds them
(`Abi.constsHeld`: little-endian), in a byte string literal, one word per
line (each line of the literal ends with `\`, which continues it on the next
line without the newline and the indentation). rustc evaluates a byte string
literal at once, faster than an array of a word per element. -/
def tableFile (t n : String) (ws : List (BitVec 64)) : String :=
  header ++ s!"//! The table of constants `{n}` of the verified functions for `{t}` (`Artifact.consts`).\n" ++
  "#![allow(dead_code)]\n" ++
  "\nuse super::Table;\n" ++
  s!"\n/// The table of constants `{n}` (`Artifact.consts`).\n" ++
  s!"pub static {n}: Table<{8 * ws.length}> = Table(*b\"\\\n" ++
  String.join (ws.map fun w => "    " ++ wordBytes w ++ "\\\n") ++ "\");\n"

/-- The module of a target's tables of constants, `consts/mod.rs`: `Table`,
and each table's module, whose `static` it re-exports. -/
def tablesMod (t : String) (ts : List (String × List (BitVec 64))) : String :=
  header ++ s!"//! The tables of constants of the verified functions for `{t}` (`Artifact.consts`).\n" ++
  "#![allow(dead_code, unused_imports)]\n" ++
  "\n/// A table of constants, aligned to a cache line.\n" ++
  "#[repr(C, align(64))]\npub struct Table<const N: usize>(pub [u8; N]);\n" ++
  String.join (ts.map fun (n, _) =>
    s!"\n#[rustfmt::skip]\nmod {tableModule n};\npub use {tableModule n}::{n};\n")

/-- `mod` declarations for generated child modules (never reformatted by rustfmt). -/
def modDecls (ms : List String) (cfg : String → Option String) : String :=
  String.join (ms.map fun m =>
    let c := match cfg m with
      | some c => s!"#[cfg({c})]\n"
      | none => ""
    s!"\n{c}#[rustfmt::skip]\npub mod {m};\n")

/-- `as.forM check` on `tasks` tasks, each checking every `tasks`-th
artifact: the error of the first artifact of `as` that fails, as `forM`
gives it, or none. -/
def forMPar {α : Type u} (as : List α) (check : α → Except String Unit) : Except String Unit :=
  let indexed := as.zipIdx
  let parts := (List.range tasks).map fun j => Task.spawn fun _ =>
    (indexed.filter (·.2 % tasks == j)).findSome? fun (a, i) =>
      match check a with
      | .error e => some (i, e)
      | .ok _ => none
  let first := (parts.filterMap Task.get).foldl (init := none) fun
    | some m, e => if e.1 < m.1 then some e else some m
    | none, e => some e
  match first with
  | some (_, e) => throw e
  | none => pure ()

/-- `as.map Prepared.of`, on `tasks` tasks, each preparing a run of consecutive
artifacts. -/
def prepareAll {T : EmitTarget.WithUnwind} (as : List (Artifact T.toTarget)) : List (Prepared T) :=
  let size := (as.length + tasks - 1) / tasks
  let parts := (List.range tasks).map fun j =>
    Task.spawn fun _ => ((as.drop (j * size)).take size).map Prepared.of
  (parts.map Task.get).flatten

/-- The targets of `gs`, each with its Rust `cfg` (`Emitter.rustCfg`). -/
def targetsOf (gs : List TargetArtifacts) : List (String × String) :=
  gs.map fun g => (g.target.name, g.target.rustCfg)

/-- The directory of the target `t`'s crate, under `crates/`: its name. -/
def crateDir (t : String) : String := s!"verified-garbage-asm-{t}"

/-- The directory of the target `t`'s generated files, under `crates/`: its
crate's (`crateDir`) `src/`, which the crate compiles. -/
def codeDir (t : String) : String := crateDir t ++ "/src"

/-- The directories of the target `t`'s generated files, under `crates/`: its
code (`codeDir`) and its assembly files (`assemblyFile`). -/
def generatedDirs (t : String) : List String := [codeDir t, crateDir t ++ "/assembly"]

/-- The assembly file of a module `m` (`moduleAssembly`), in its crate: `assembly/<m>.s`. -/
def assemblyFile (m : String) : String := s!"assembly/{m}.s"

/-- The first lines of the assembly file of the module `m` of the target `t`. -/
def assemblyHeader (t m : String) : String :=
  s!"// The functions of `src/{m}.rs` of `{crateDir t}`, as text: generated from\n" ++
  "// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.\n" ++
  "// Each instruction the printer encodes is here as its text, and in\n" ++
  "// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`\n" ++
  "// gives.\n"

/-- The root module of the target `t`'s crate, `lib.rs` (in its `codeDir`): the macros its
modules use (`symMacros`) and a `mod`
declaration of each of its modules `mods`, each compiled only under the
target's Rust `cfg` `cfg` (so that a build for any other target, of every
crate of the workspace, compiles none of them). The `cfg` is on the
declarations, rather than the crate (`#![cfg]`), as `#[rustfmt::skip]`
keeps rustfmt from rewriting their attributes, which the crate's cannot
be. -/
def targetRoot (t cfg : String) (mods : List String) : String :=
  header ++
  s!"//! Verified functions for `{t}`: the crate `{crateDir t}`.\n" ++
  "//!\n" ++
  "//! Every function in these modules is the direct rendering of an `Artifact`\n" ++
  "//! whose machine code has been proven correct, memory safe and constant time\n" ++
  "//! against its contract. See `lean/README.md`.\n" ++
  "\n#![no_std]\n" ++
  symMacros ++
  modDecls mods (fun _ => some cfg)

/-- The module of the internal function `h` (`Internal`), under the crate's
root: `<owner>::<name>`, the file `internal/<name>.rs` of its `codeDir`, which
the file of the module `owner` declares (`internalDecls`). -/
def internalModule {T : EmitTarget.WithUnwind} (h : Internal T) : String := s!"{h.owner}::{h.name}"

/-- The declarations of the modules of the internal functions `hs` in the file
of the module that declares each (`Internal.owner`): each the file
`internal/<name>.rs` (a `path` relative to the directory of that file,
`codeDir`), `pub(crate)`, so that the generated code of the crate can name
them and nothing outside it can. -/
def internalDecls {T : EmitTarget.WithUnwind} (hs : List (Internal T)) : String :=
  String.join (hs.map fun h =>
    s!"\n#[rustfmt::skip]\n#[path = \"internal/{h.name}.rs\"]\npub(crate) mod {h.name};\n")

/-- The documentation of every internal function. -/
def internalDoc : String :=
  "An internal function of the verified functions of this crate (`VG.Rust.Internal`): code \
  that they call, which is not itself an artifact. It has no contract of its own: the proof of \
  each function that calls it covers its code, which the model runs for the call \
  (`Code.call`), and the emitter checks that every call of it is of this code.\n\n\
  # Safety\n\n\
  * Only the verified functions of this crate may call it, as their code does: it is not \
  visible outside the crate."

/-- The file of the internal function `h`, `internal/<name>.rs`: the function, a
naked function of no parameters, `pub(crate)`, with the `cfg` attribute of
the CPU features its code needs (`Printer.featureCfg`); `moduleOf` gives the
module of each function it calls, from the crate's root (`internalModule`
for an internal function). -/
def internalFile {T : EmitTarget.WithUnwind} (h : Internal T) (moduleOf : String → String) : String :=
  let gate := cfgGate (h.features.filterMap T.printer.featureCfg)
  header ++ s!"//! The internal function `{h.name}` for `{T.name}`, whose text is in\n" ++
  s!"//! `{assemblyFile s!"internal/{h.name}"}`.\n" ++
  "#![allow(dead_code)]\n\n" ++
  docComment "" internalDoc ++
  gate ++
  "#[unsafe(naked)]\n" ++
  s!"pub(crate) unsafe extern \"{T.rustAbi}\" fn {h.name}() " ++ "{\n" ++
  asmOf T.toEmitTarget (bodyLines T.toEmitTarget h.lines) moduleOf "crate" ++ "}\n"

/-! ## Dispatchers

A function with several implementations (its baseline and its variants,
each of which may need CPU features) gets a *dispatcher*, an ordinary Rust
function that runs the best of them the CPU supports, so that the Rust code
calling it never names a variant or its features. The implementations of a
function are the artifacts of a module made from the same `Api`
(`Artifact.base`, its name: `groupsOf`), of which the one with that name is
the *base*; each has the `Api`'s signature and documentation
(`checkGroups`). Whichever of them it calls, the
dispatcher keeps the promise of their common documentation, which is
therefore its own, but for what depends on the implementation: the stack
its calls and frames use (it documents the largest, `Sig.layoutDoc`, whose
requirements then hold for each) and how much of its arrays it writes (the
largest bound of each array that every implementation bounds,
`Artifact.written`). It needs no CPU feature: it calls an implementation
that needs features only if the CPU has them, as the generated condition
checks: first, in a `const` block, whether the compilation target enables
them (`verified_garbage_cpu::target_contains`, of `COMPILED`, whose
`target_feature`s every CPU running the code has), and otherwise with
`verified_garbage_cpu::detected()`, which detects the features the CPU and
operating system support (`crates/verified-garbage-cpu/`), of which a
`Features` constant names the bits (`featuresConst`):

It chooses once, on its first call, and calls the implementation it chose
from then on through a pointer to it, without choosing again: a call is a
load and an indirect call, however many implementations the function has.
The pointer, `CHOSEN`, starts out pointing at `first`, a function of the
implementations' type that chooses one (`select`, which tries them in order
as below), records it in `CHOSEN` and runs it. Threads that race to make the
first call choose the same implementation, since `detected()` returns the
same features to all of them, so `CHOSEN` only ever holds `first` or that
implementation, and `Relaxed` is enough:

```rust
/// <the base's documentation, without its CPU features>
#[inline]
pub unsafe fn <base>_auto(_dit: verified_garbage_cpu::Dit<'_>, <the signature>) {
    type Impl = unsafe extern "<abi>" fn<the signature>;
    fn select() -> Impl {
        let cpu = verified_garbage_cpu::detected();
        if const { verified_garbage_cpu::target_contains(crate::<module>::<NAME>_FEATURES) }
            || cpu.contains(crate::<module>::<NAME>_FEATURES)
        {
            return crate::<module>::<name>;
        }
        …
        crate::<module>::<base>
    }
    unsafe extern "<abi>" fn first<the signature> {
        let f = select();
        CHOSEN.store(f as *mut (), Relaxed);
        // SAFETY: …
        unsafe { f(<the arguments>) }
    }
    static CHOSEN: AtomicPtr<()> = AtomicPtr::new(first as Impl as *mut ());
    // SAFETY: …
    unsafe { core::mem::transmute::<*mut (), Impl>(CHOSEN.load(Relaxed))(<the arguments>) }
}
```

Its items are inside it, so that their names are its own and its lines, from
its first to the `}` closing it, are all of its code (as
`ci/merge_rust_coverage.py` reads it).

The dispatchers of a module's functions are in a file of their own,
`dispatch/<module>.rs` of the crate's `codeDir` (`dispatchFile`), declared by
`dispatch/mod.rs` (`dispatchMod`), so that the Rust code calls
`crate::arch::dispatch::<module>::<base>_auto`. The module's own file is as
it would be without them: a change to one implementation changes the
dispatchers' file only where it changes what a dispatcher calls.

Where the compilation target enables every feature an implementation's
condition asks for, its `const` block is `true`, so the compiler sees that
`select` returns it, and nothing refers to the implementations after it,
which are then not linked: built for `x86-64-v3`, a function with an AVX2
implementation links neither its baseline nor anything else tried after
that implementation, but still detects the features of those tried before
it. This is what the dispatcher would choose anyway, as detection reports
every feature of `COMPILED` (`VG_CPU_FEATURES` cannot remove them).

Which implementation is best is a matter of speed, never of correctness or
safety: each is proven against the contract that their common documentation
states, and each is called only on a CPU with its features. So their order
is not trusted: the dispatcher tries the implementations in the order their
registration file lists them (`Emit.checkSources`: one file lists them all;
a generic caller's instances are in the order of the variants of its
callees, `Proof/Variants/<Iface>/<Target>.lean`), each where the CPU also
has the `extra` features
its registration gives it (`Artifact.extra`) and, if its registration names
a `vendor` (`Artifact.vendor`), only where the compilation target's
`target_vendor` is that, or where `VG_CPU_FEATURES`
names every feature the implementation needs
(`verified_garbage_cpu::requested`, for testing it elsewhere); an
implementation whose `cfg` (`Printer.featureCfg`) the build lacks is not
compiled, and its test is not either. An implementation that needs no
feature is chosen only where detection reports some feature (as it does on
every CPU but where `VG_CPU_FEATURES` is `none`), so that the tests run the
base everywhere with `VG_CPU_FEATURES=none` (AArch64's `_neon` code needs
none: AdvSIMD is part of its baseline), or where the compilation target
enables some (`COMPILED`). It falls back on the base, which needs
no feature. An implementation whose registration gives `notWith`
microarchitectures (`Artifact.notWith`: cores it is measured slower on) is
never chosen where detection reports one of them, and the dispatcher tries
the next: this only keeps an implementation from being chosen, so it can
only leave another the CPU can run, the base at last, which needs no
feature; a microarchitecture never chooses an implementation. The emitter
refuses `notWith` on a base, which the dispatcher falls back on. An
implementation that can be chosen only where one before it can would never
run, and fails the emitter (`armsOf`): one before it can be chosen wherever
it can if it needs no feature that one does not, and is kept from being
chosen on no microarchitecture that one is not.

A function whose base is its only implementation gets a dispatcher too, as
another name of it, so that the Rust code calling the dispatcher is the same
on every target, whatever implementations each has:

```rust
pub unsafe fn <base>_auto(_dit: verified_garbage_cpu::Dit<'_>, <the signature>) {
    unsafe { crate::<module>::<base>(<the arguments>) }
}
```

A function whose base needs CPU features gets none (there is nothing to fall
back on), and neither does an implementation that is not a base.

On x86-64, the dispatcher of a function any of whose implementations has, in
its code or the code of a function it calls (`Code.all`: those of the tables
of functions it takes too), an instruction that MXCSR-configuration-dependent
timing (MCDT) affects (`Printer.mcdt`, Intel's list: see "MCDT" in
`TCB/X86_64/Isa.lean`), but for those its code runs only after calling
`vg_mcdt_enter` itself and testing that it returned 1 (`mcdtOpen`,
`needsMcdt`), first runs Intel's mitigation, the verified
`vg_mcdt_enter` (`Spec/Mcdt.lean`), and panics unless it returns 1, MXCSR
then holding `0x1FBF` (`verified_garbage_cpu::mcdt_entered`):

```rust
pub unsafe fn <base>_auto(_dit: verified_garbage_cpu::Dit<'_>, <the signature>) {
    // SAFETY: it takes no argument and writes no memory but its stack.
    verified_garbage_cpu::mcdt_entered(unsafe { crate::mcdt::vg_mcdt_enter() });
    …
}
```

`vg_mcdt_enter` sets MXCSR's status flags, which nothing but a load of MXCSR
clears, and no other verified code loads it (`ci/check_mcdt.py`): so MXCSR
holds `0x1FBF` from there until the implementation returns. The same holds
from a call of `vg_mcdt_enter` in verified code that returned 1 until that
code returns, so a function whose affected instructions all run only after
such a call (`mcdtOpen`; for instance only on the path of large inputs) needs
no line in its dispatcher, and the inputs that never reach them never pay for
it. Every call of an implementation from Rust is through its dispatcher (the
implementations are `pub(crate)`, and only the dispatchers and the tables of
functions name them; a table's functions are run by the verified code that
takes it, whose dispatcher covers them), so every run of an affected
instruction is under the mitigation. The emitter refuses a function that needs
it but has no dispatcher (its base needs CPU features), and code that needs it
on a target without `vg_mcdt_enter` (`checkMcdt`); `ci/check_mcdt.py` checks
the generated crates for the same. A function none of whose implementations
has such an instruction leaves MXCSR as it is.

A table of functions (`FnTable`) is chosen the same way, by
`dispatch/fn_tables.rs` (`tableDispatcher`). Its implementations are the
tables of the same interface and the same words of data whose names are its
own followed by `_<SUFFIX>` (`tableGroupsOf`), tried in the order the
artifacts taking them list them. A function taking tables
is proven for every table of their interface, and what it computes depends
on which only through the table's data (`Abi.withTables`; for instance the
index of the hash function, `Spec/HashTable.lean`), so these tables give the
same results, and the dispatcher, which needs no CPU feature and is safe to
call, returns the best one the CPU supports:

```rust
/// <which table it returns>
#[inline]
pub fn <table, in lowercase>_auto() -> &'static crate::fn_tables::<Iface> {
    let cpu = verified_garbage_cpu::detected();
    if const { verified_garbage_cpu::target_contains(crate::fn_tables::<NAME>_FEATURES) }
        || cpu.contains(crate::fn_tables::<NAME>_FEATURES)
    {
        return &crate::fn_tables::<NAME>;
    }
    …
    &crate::fn_tables::<TABLE>
}
```

A table that needs CPU features gets none (there is nothing to fall back
on), and neither does an implementation that is not a base; a table with no
other implementation gets one, returning it. -/

/-- The implementations of a function of a module: its base and each other. -/
structure Group where
  base : EmitArtifact
  members : List EmitArtifact

/-- The functions of the artifacts `as` of one module and target, with their
implementations: each artifact whose name is its `base` (`Artifact.base`,
its `Api`'s name) is the base of a function, whose other implementations are
the other artifacts of that `base`, in the order of `as`; an artifact whose
base is not among `as` is the base of a function of its own. -/
def groupsOf (as : List EmitArtifact) : List Group :=
  let bases := as.filter fun a => a.name == a.base || !as.any (·.name == a.base)
  bases.map fun b =>
    ⟨b, if b.name == b.base then as.filter fun a => a.base == b.base && a.name != b.name else []⟩

/-- Every implementation of a function of `as` (`groupsOf`) has its base's
signature and documentation, which are what its dispatcher documents and
calls them with: those of their `Api` (`Artifact.api`). -/
def checkGroups (as : List EmitArtifact) : Except String Unit :=
  (groupsOf as).forM fun g => g.members.forM fun a => do
    unless a.sig == g.base.sig && a.doc == g.base.doc do
      throw s!"{a.target.name}: {a.name}, an implementation of {g.base.name}, has another \
        signature or documentation"

/-- The name of the function that runs Intel's mitigation of MCDT
(`Spec/Mcdt.lean`), in the module `mcdt`. -/
def mcdtEnter : String := "vg_mcdt_enter"

/-- Whether `c`, or a function it calls (as `Code.all` goes through them, the
functions of the tables it takes among them), has an instruction that
MXCSR-configuration-dependent timing affects (`Printer.mcdt`) that may run
without a successful call of `vg_mcdt_enter` before it in the same
function: all of them but those of the code `rest` in

```
.seq (.call "vg_mcdt_enter" e) (.seq (.block [i]) (.ite c fb rest))
```

with `i` and `c` testing its result (`Printer.mcdtGuard`: on x86-64,
`test eax, eax` and `je`), and of the functions `rest` calls. The printer
lays that out as the call, `i`, the branch on `c` to `fb`, and `rest` right
after it (`Printer.lower`), so `rest` is entered only there, when the call
returned 1: structured code jumps into `rest` from nowhere outside it. MXCSR
then holds `0x1FBF` (`VG.Proof.Mcdt.X86_64.enter_mxcsr`; the emitter emits
the call only of the function `vg_mcdt_enter` is, `files`), and keeps it
until the function returns (see "Dispatchers"). `fb`, run when it returned
0, counts as any other code. `ci/check_mcdt.py` checks the generated code
for the same (`guarded`). -/
def mcdtOpen {M : ISA} (P : Printer M) : Code M.Instr M.Cond → Bool
  | .block is => is.any P.mcdt
  | .seq (.call n e) (.seq (.block [i]) (.ite c fb rest)) =>
    if n == mcdtEnter && P.mcdtGuard i c then mcdtOpen P e || mcdtOpen P fb
    else mcdtOpen P e || P.mcdt i || mcdtOpen P fb || mcdtOpen P rest
  | .seq a b => mcdtOpen P a || mcdtOpen P b
  | .ite _ t e => mcdtOpen P t || mcdtOpen P e
  | .loop b _ => mcdtOpen P b
  | .call _ b => mcdtOpen P b
  | .frame i b j => P.mcdt i || mcdtOpen P b || P.mcdt j
  | .icall i _ b n => P.mcdt i || mcdtOpen P b || mcdtOpen P n

/-- Whether the code of `a`, or of a function it calls, has an instruction
that MXCSR-configuration-dependent timing affects (`Printer.mcdt`) that may
run without its own code calling `vg_mcdt_enter` first (`mcdtOpen`):
its dispatcher then runs `vg_mcdt_enter` first (see "Dispatchers"). -/
def needsMcdt (a : EmitArtifact) : Bool := mcdtOpen a.target.printer a.code

/-- `mcdtOpen P c`, but for the functions `c` calls: whether its own code has such an
instruction, and the names of the functions it calls where one would count (`mcdtOpen`
of their code). -/
def mcdtOwn {M : ISA} (P : Printer M) : Code M.Instr M.Cond → Bool × List String
  | .block is => (is.any P.mcdt, [])
  | .seq (.call n _) (.seq (.block [i]) (.ite c fb rest)) =>
    let (b, bs) := mcdtOwn P fb
    if n == mcdtEnter && P.mcdtGuard i c then (b, n :: bs)
    else
      let (r, rs) := mcdtOwn P rest
      (P.mcdt i || b || r, n :: bs ++ rs)
  | .seq a b | .ite _ a b =>
    let (x, xs) := mcdtOwn P a
    let (y, ys) := mcdtOwn P b
    (x || y, xs ++ ys)
  | .loop b _ => mcdtOwn P b
  | .call n _ => (false, [n])
  | .frame i b j =>
    let (x, xs) := mcdtOwn P b
    (P.mcdt i || x || P.mcdt j, xs)
  | .icall i n _ next =>
    let (y, ys) := mcdtOwn P next
    (P.mcdt i || y, n :: ys)

/-- Whether the code of one of the functions `ns`, or of a function they call, has an
instruction that counts, given `mcdtOwn` of each function by its name. `seen` has the
answer for each function gone through before, and the result those and the ones gone
through. `fuel` bounds the depth of the calls: no more than there are functions. Past it,
or of a function `own` does not have, the answer is that it has. -/
def mcdtReach (own : ByName (Bool × List String)) : (fuel : Nat) → List String → ByName Bool →
    Bool × ByName Bool
  | 0, _, seen => (true, seen)
  | fuel + 1, ns, seen => ns.foldl (init := (false, seen)) fun (acc, seen) n =>
    match seen.find? n with
    | some a => (acc || a, seen)
    | none =>
      match own.find? n with
      | none => (true, seen)
      | some (x, calls) =>
        let (y, seen) := mcdtReach own fuel calls seen
        (acc || x || y, seen.insert n (x || y))

/-- The calls of functions in `c`, and in the code of the functions it calls, after those
of `acc` (reversed): each call whose code calls functions of other names (`newCalls.same`)
than the code of every call of the same function in `seen`, which has those, and the result
those too. The code of an indirect call is not printed (`Code.icall`), so two calls of a
function, which print alike (`checkCalls`), may reach different functions through it:
`needsMcdtAll` goes through the code of each such call, not only of the first
(`internalsOf`). -/
def mcdtCalls {M : ISA} : Prog M → ByName (List (Prog M)) × List (String × Prog M) →
    ByName (List (Prog M)) × List (String × Prog M)
  | .block _, st => st
  | .seq a b, st | .ite _ a b, st => mcdtCalls b (mcdtCalls a st)
  | .loop b _, st | .frame _ b _, st => mcdtCalls b st
  | .call n b, (seen, acc) =>
    let bs := (seen.find? n).getD []
    if bs.any (newCalls.same b ·) then (seen, acc)
    else mcdtCalls b (seen.insert n (b :: bs), (n, b) :: acc)
  | .icall _ n b next, (seen, acc) =>
    mcdtCalls next <|
      let bs := (seen.find? n).getD []
      if bs.any (newCalls.same b ·) then (seen, acc)
      else mcdtCalls b (seen.insert n (b :: bs), (n, b) :: acc)

/-- `needsMcdt` of each artifact of `l`, by its name, computed
once for each: `targetFiles` asks it of an artifact several times (`checkMcdt`,
and its dispatcher), after `checkCalls`. The code of
each call of a function in the artifacts of a target prints as that function
(`checkCalls`), and whether an instruction is one MCDT affects is a matter of
its text (`Printer.mcdt`), as is where the printer lays out the code a
successful `vg_mcdt_enter` guards: so the answer for the function as emitted is that for
the code of each call of it, and each function's code is
gone through once (`mcdtOwn`, on one of `tasks` tasks), not once for each call of it and of
every function that calls it (`mcdtReach`). What the code of a call of a function may call
indirectly is not printed (`Code.icall`'s callee is called through memory), so two calls of
the same function may call different functions through it: the code of each call of a
function that calls functions of other names than the calls before it is gone through
(`mcdtCalls`), the functions a function calls are those of all of them, and it has an
instruction that counts if one of them does. -/
def needsMcdtAll {T : EmitTarget.WithUnwind} (l : Linked T) : ByName Bool :=
  let arts := l.ps.map fun p => (p.own.name, p.own.code)
  let seen : ByName (List (Prog T.isa)) := arts.foldl (init := {}) fun m (n, c) => m.insertIfNew n [c]
  let fns := arts ++ (l.ps.foldl (init := (seen, [])) fun st p => mcdtCalls p.own.code st).2.reverse
  let indexed := fns.zipIdx
  let parts := (List.range tasks).map fun j => Task.spawn fun _ =>
    (indexed.filter (·.2 % tasks == j)).map fun ((n, c), _) => (n, mcdtOwn T.printer c)
  let own : ByName (Bool × List String) :=
    (parts.flatMap Task.get).foldl (init := {}) fun m (n, (x, calls)) =>
      match m.find? n with
      | some (y, calls') => m.insert n (y || x, calls' ++ calls)
      | none => m.insert n (x, calls)
  -- The answer for each function, as the answer for the list of it alone.
  (fns.foldl (init := ({} : ByName Bool)) fun seen (n, _) =>
    (mcdtReach own (fns.length + 1) [n] seen).2)

/-- `needsMcdt a`, as `known` (`needsMcdtAll`) has it, or computed if `known`
does not list `a`. -/
def needsMcdtIn (known : ByName Bool) (a : EmitArtifact) : Bool :=
  (known.find? a.name).getD (needsMcdt a)

/-- The most stack below the stack pointer that the calls and frames of `c`,
and of the functions it calls or may call indirectly, take at once, in bytes
(`Emitter.callBytes`, `Emitter.frameBytes`: a call is inside the frames around
it, and no other instruction moves the stack pointer, `Artifact.spSafe`). With
that of the code of each function gone through kept by the function's name:
`seen` has those of the functions gone through before, and the result those and
the ones `c` calls. The code of each call of a function in the artifacts of a
target prints as that function (`checkCalls`), and what a push takes is in its
text: so the answer for the code of one call of a function holds for the
function as emitted, and each function's code is gone through once. -/
def stackSeen (T : EmitTarget) : Prog T.isa → List (String × Nat) → Nat × List (String × Nat)
  | .block _, seen => (0, seen)
  | .seq a b, seen | .ite _ a b, seen =>
    let (x, seen) := stackSeen T a seen
    let (y, seen) := stackSeen T b seen
    (max x y, seen)
  | .loop b _, seen => stackSeen T b seen
  | .call n b, seen =>
    match seen.lookup n with
    | some x => (T.callBytes + x, seen)
    | none =>
      let (x, seen) := stackSeen T b seen
      (T.callBytes + x, (n, x) :: seen)
  | .frame i b _, seen =>
    let (x, seen) := stackSeen T b seen
    (T.frameBytes i + x, seen)
  | .icall _ n b next, seen =>
    let (x, seen) := match seen.lookup n with
      | some x => (x, seen)
      | none =>
        let (x, seen) := stackSeen T b seen
        (x, (n, x) :: seen)
    let (y, seen) := stackSeen T next seen
    (max (T.callBytes + x) y, seen)

/-- The artifacts of each target take no more stack than their contracts are for
(`Artifact.stack`): the memory below the stack pointer that their contracts
require no buffer to overlap (`Abi.reserved`), and that their documentation
states (`Sig.layoutDoc`), has every byte their calls and frames may write
(`stackSeen`). After `checkCalls`. -/
def checkStack (as : List EmitArtifact) : Except String Unit :=
  (distinct as (·.target.name)).forM fun t => do
    let mut seen : List (String × Nat) := []
    for a in as do
      unless a.target.name == t do continue
      let (n, s) := stackSeen a.target a.code seen
      seen := s
      unless n ≤ a.stack do
        throw s!"{t}: the calls and frames of {a.name} take {n} bytes of stack, but its contract \
          is for {a.stack}"

/-- The bytes of the guard below a stack that faults when the stack overflows: at
least a page, of 4096 bytes on every target (Linux's default for a thread's
stack, and what Rust's `std` and Windows add, are a page or more). -/
def guardBytes : Nat := 4096

/-- What each push of a frame in `c`, and in the functions it calls or may call
indirectly, takes and accesses of the stack: its bytes (`Emitter.frameBytes`)
and how far above the stack pointer it leaves is each byte it accesses, in
order (`Emitter.frameAccesses`). But those of the functions `seen` names,
which have been gone through before: with the names of those and of the
functions `c` calls. -/
def framesSeen (T : EmitTarget) :
    Prog T.isa → List String → List (Nat × List Nat) × List String
  | .block _, seen => ([], seen)
  | .seq a b, seen | .ite _ a b, seen =>
    let (x, seen) := framesSeen T a seen
    let (y, seen) := framesSeen T b seen
    (x ++ y, seen)
  | .loop b _, seen => framesSeen T b seen
  | .call n b, seen => if seen.contains n then ([], seen) else framesSeen T b (n :: seen)
  | .frame i b _, seen =>
    let (x, seen) := framesSeen T b seen
    ((T.frameBytes i, T.frameAccesses i) :: x, seen)
  | .icall _ n b next, seen =>
    let (x, seen) := if seen.contains n then ([], seen) else framesSeen T b (n :: seen)
    let (y, seen) := framesSeen T next seen
    (x ++ y, seen)

/-- The frames `frames` of a target `t`, each with the function it is in, its
bytes and how far above its bottom is each byte of the stack it accesses as it
takes it, in order, go no further below what has been accessed than the guard
below the stack (`guardBytes`), when each is pushed below another or below a
call. If `K` is the largest offset above the stack pointer a push leaves at
which the lowest of its accesses is, the lowest the stack has been accessed is
at most `K` bytes above the stack pointer when a frame is pushed, so `n + K`
bytes above the bottom of a frame of `n` bytes; each access of the frame is
then within `guardBytes` below the lowest byte accessed before it. -/
def checkFrames (t : String) (frames : List (String × Nat × List Nat)) : Except String Unit := do
  let K := frames.foldl (fun m (_, _, as) => max m (as.min?.getD 0)) 0
  for (f, n, as) in frames do
    if as.isEmpty then
      throw s!"{t}: a frame of {n} bytes in {f} accesses none of the stack it takes \
        (`Emitter.frameAccesses`), so frames that nest could reach past the guard page below \
        the stack"
    let mut low := n + K
    for a in as do
      unless low - a ≤ guardBytes do
        throw s!"{t}: a frame of {n} bytes in {f} accesses the stack {a} bytes above its \
          bottom, {low - a} bytes below what it or another frame (of {K}) accessed before, \
          more than the {guardBytes} bytes of the guard page below the stack"
      low := min low a

/-- No artifact goes past the guard below the stack (`guardBytes`) before an access
faults in it, which could write memory that is not the stack's: each frame it
pushes, in its code or a function it calls, accesses the stack it takes as it
takes it, within `guardBytes` of what was accessed before (`checkFrames`, of
every frame of the target's artifacts and of a call that takes stack, which
stores the return address at the stack pointer it leaves). Only the push of a
frame and a call move the stack pointer down (`Artifact.spSafe`), and the code
accesses no memory below it (no region is there, `Code.frame`), so the lowest
byte accessed stays within `K` bytes above the stack pointer, if it is when
the artifact is entered: on x86 and x86-64 the call stores the return address
at the stack pointer; on the other targets, this is assumed of the code that
calls it, which the emitter does not see. The printers access the stack that
frames that would store nothing take, at every step of a frame of more than
a page (`frameSteps`): each step of `alloc` on RISC-V and AArch64 is followed
by a load of the stack pointer's lowest bytes into the zero register, on Arm
by a load of them into `r12`, which it zeroes after the last, and each step
of `alloc` on x86 and `subRsp` on x86-64 by a `test` of its lowest byte with
0; on PowerPC, each step of `alloc` is a `stdu`, which stores the back chain
at the stack pointer it leaves. The push of a frame whose size is in a
register (`allocDyn`) is a loop that probes in the same way, or stores the
back chain, at every step but the last (`loopSteps`), after which it stores
the back chain at the stack pointer it leaves; its bytes and accesses are
those of the largest frame it may push, whose gaps are the widest. After
`checkCalls`. -/
def checkProbes (as : List EmitArtifact) : Except String Unit :=
  (distinct as (·.target.name)).forM fun t => do
    let mut seen : List String := []
    let mut frames : List (String × Nat × List Nat) := []
    for a in as do
      unless a.target.name == t do continue
      let (x, s) := framesSeen a.target a.code seen
      seen := s
      frames := frames ++ x.map (a.name, ·)
      if 0 < a.target.callBytes then frames := frames ++ [(a.name, a.target.callBytes, [0])]
    checkFrames t frames

/-- The first lines of the dispatcher of a function some of whose
implementations need Intel's mitigation of MCDT (`needsMcdt`), or
nothing. -/
def mcdtLine (needs : Bool) : String :=
  if needs then
    "    // SAFETY: it takes no argument and writes no memory but its stack.\n" ++
    s!"    verified_garbage_cpu::mcdt_entered(unsafe \{ crate::mcdt::{mcdtEnter}() });\n"
  else ""

/-- An implementation a dispatcher may choose: a function (`Impl.ofArtifact`)
or a table of functions (`tableDispatcher`), by its name; the module, from
the crate's root, of its item and of the constant of its CPU features
(`featuresConst`, `<NAME>_FEATURES` with its name in uppercase); the
features it needs; and the `cfg` predicates it is compiled under
(`Printer.featureCfg` of them). -/
structure Impl where
  name : String
  module : String
  features : List String
  gate : List String
  /-- Its registration's `extra` features and `vendor` (`Artifact.extra`,
  `Artifact.vendor`). -/
  extra : List String := []
  vendor : Option String := none
  /-- Its registration's `notWith` microarchitectures (`Artifact.notWith`). -/
  notWith : List String := []

/-- The function `a`, as an implementation a dispatcher may call. -/
def Impl.ofArtifact (a : EmitArtifact) : Impl :=
  { name := a.name, module := a.module, features := a.features
    gate := a.features.filterMap a.target.printer.featureCfg, extra := a.extra
    vendor := a.vendor, notWith := a.notWith }

/-- An implementation a dispatcher may choose, with the `extra` features and
`vendor`s of its registration. -/
structure Arm where
  impl : Impl
  extra : List String
  vendors : List String
  notWith : List String := []

/-- The implementations `members` of a function or table of the target `t`,
but its base, that its dispatcher tries, in their order (see above), or the
first that it would never choose. -/
def armsOf (t : String) (members : List Impl) : Except String (List Arm) := do
  let arms := members.map fun a => (⟨a, a.extra, a.vendor.toList, a.notWith⟩ : Arm)
  -- One that can be chosen only where one before it can would never run.
  let weaker (e l : Arm) : Bool :=
    (e.impl.features ++ e.extra).all (l.impl.features ++ l.extra).contains &&
      e.vendors.all l.vendors.contains && e.impl.gate.all l.impl.gate.contains &&
      e.notWith.all l.notWith.contains
  let _ ← arms.foldlM (init := ([] : List Arm)) fun before l => do
    if let some e := before.find? (weaker · l) then
      throw s!"{t}: {l.impl.name} would never run: its dispatcher tries {e.impl.name} \
        before it, which needs nothing it does not"
    return before ++ [l]
  return arms

/-- The token every dispatcher takes first: proof that the
caller has seen to data independent timing on its thread (see the top of
this file). -/
def ditParam : String := "_dit: verified_garbage_cpu::Dit<'_>"

/-- The signature `sig` of a dispatcher: the token (`ditParam`), then the
implementations' parameters and result. -/
def ditSig (sig : Sig) : String :=
  "(" ++ ", ".intercalate (ditParam :: sig.params.map fun p => p.2.rust p.1) ++ ")" ++
    match sig.ret with
    | none => ""
    | some ty => s!" -> {ty.rust}"

/-- The name of the dispatcher of the function whose base is `base`. -/
def autoName (base : String) : String := base ++ "_auto"

/-- The Rust arguments of the signature `sig`, to pass on what the
dispatcher was given: each parameter's name, and a slice's length or a list
of slices' count after it (`Param.rust`). -/
def argsOf (sig : Sig) : String :=
  ", ".intercalate (sig.params.flatMap fun (n, p) => match p with
    | .slice _ _ len => [n, len]
    | .inOutSlice _ dst len => [n, dst, len]
    | .slices _ count => [n, count]
    | _ => [n])

/-- The condition under which a dispatcher calls `a`, given the variable
`cpu` it holds `verified_garbage_cpu::detected()` in, whose lines after its
first start with `ind` and four spaces, as `rustfmt` would break them. The features it checks are `a`'s (its constant, `featuresConst`) and
its registration's `extra` ones, first, in a `const` block, among those the
compilation target enables (`verified_garbage_cpu::target_contains`), then
among those detected; for one that needs none, that the target enables
some (`COMPILED`) or detection reports some. -/
def condOf (ind : String) (a : Arm) : String :=
  let name := s!"crate::{a.impl.module}::{a.impl.name.toUpper}"
  let bits := a.extra.map fun f => s!"verified_garbage_cpu::feature::{featureConst f}"
  let need : Option String := match a.impl.features.isEmpty, bits with
    | true, [] => none
    | false, [] => some s!"{name}_FEATURES"
    | true, bs => some s!"verified_garbage_cpu::Features({" | ".intercalate bs})"
    | false, bs => some s!"verified_garbage_cpu::Features({name}_FEATURES.0 | {" | ".intercalate bs})"
  let vs := a.vendors.map fun v => match need with
    | none => s!"cfg!(target_vendor = \"{v}\")"
    | some n => s!"(cfg!(target_vendor = \"{v}\") || verified_garbage_cpu::requested({n}))"
  -- One that needs no feature, only where the target enables some or detection reports some
  -- (see above).
  let (target, detected) := match need with
    | none => ("verified_garbage_cpu::COMPILED.0 != 0", "cpu.0 != 0")
    | some n => (s!"verified_garbage_cpu::target_contains({n})", s!"cpu.contains({n})")
  let has := s!"const \{ {target} }\n{ind}    || {detected}"
  let cond := if vs.isEmpty then has else " && ".intercalate vs ++ s!"\n{ind}    && ({has})"
  -- Never on the microarchitectures of its `notWith`, which detection reports
  -- (a microarchitecture is no compilation target's feature).
  match a.notWith with
  | [] => cond
  | ns =>
    let bits := ns.map fun f => s!"verified_garbage_cpu::feature::{featureConst f}"
    let not := s!"!cpu.contains(verified_garbage_cpu::Features({" | ".intercalate bits}))"
    if vs.isEmpty then s!"({cond})\n{ind}    && {not}" else cond ++ s!"\n{ind}    && {not}"

/-- The paragraph of a dispatcher's documentation saying what it runs. -/
def dispatchNote (base : String) (arms : List Arm) : String :=
  let item (a : Arm) : String :=
    let needs := if a.impl.features.isEmpty then
      (if a.extra.isEmpty then ["detection reports some CPU feature"] else [])
      else [s!"the CPU supports its features (`{a.impl.name.toUpper}_FEATURES`)"]
    let extra := if a.extra.isEmpty then [] else
      [s!"it also supports {codeList a.extra}"]
    let vendor := a.vendors.map fun v =>
      s!"the target's vendor is `{v}` (or `VG_CPU_FEATURES` names every feature it needs)"
    let gate := if a.impl.gate.isEmpty then [] else
      [s!"it is compiled (`{", ".intercalate a.impl.gate}`)"]
    let notWith := if a.notWith.isEmpty then [] else
      [s!"detection does not report {codeList a.notWith}"]
    match gate ++ vendor ++ needs ++ extra ++ notWith with
    | [] => s!"`{a.impl.name}`"
    | cs => s!"`{a.impl.name}` if " ++ englishList "and" cs
  s!"It runs the first of these implementations that applies, in the order its registration \
    file lists them: " ++ "; ".intercalate (arms.map item) ++
    s!"; or else `{base}`, which needs no CPU feature. It chooses on its first call, and calls \
    the one it chose from then on without choosing again. Each has this documentation but for its stack (whose requirements here are the largest) \
    and what it writes."

/-- The body of a function returning the implementation, of the function
whose base is `b`, that the first of `arms` that applies names, or else the
base (see above), each line after `ind`. -/
def choice (ind : String) (b : EmitArtifact) (arms : List Arm) : String :=
  (if arms.isEmpty then "" else s!"{ind}let cpu = verified_garbage_cpu::detected();\n") ++
  String.join (arms.map fun a =>
    String.join (a.impl.gate.map fun p => s!"{ind}#[cfg({p})]\n") ++
    s!"{ind}if {condOf ind a}\n{ind}" ++ "{\n" ++
    s!"{ind}    return crate::{a.impl.module}::{a.impl.name};\n" ++
    s!"{ind}" ++ "}\n") ++
  s!"{ind}crate::{b.module}::{b.name}\n"

/-- The dispatcher of the function `g` of the module `m` (see above), given
its implementations' `arms`, and whether each needs Intel's mitigation of
MCDT (`needs`: `needsMcdt`, as `Checked.of` computed it). -/
def dispatcher (needs : EmitArtifact → Bool) (g : Group) (arms : List Arm) : String :=
  let b := g.base
  let auto := autoName b.name
  let all := b :: g.members
  let stack := all.foldl (fun n a => max n a.stack) 0
  let written := b.written.filterMap fun (p, n) =>
    let ns := g.members.map fun a => a.written.lookup p
    if ns.all (·.isSome) then some (p, ns.foldl (fun m o => max m (o.getD 0)) n) else none
  let args := argsOf b.sig
  let abi := b.target.rustAbi
  let doc := fullDoc.fullDocWith b auto stack written [] (dispatchNote b.name arms :: residueDoc all)
  let relaxed := "core::sync::atomic::Ordering::Relaxed"
  writtenConsts auto "" written ++
  docComment "" doc ++
  safetyAllow doc ++
  -- Its signature is the implementations': Clippy allows theirs, as `extern` functions.
  "#[allow(clippy::too_many_arguments)]\n" ++
  "#[inline]\n" ++
  s!"pub unsafe fn {auto}{ditSig b.sig} " ++ "{\n" ++
  mcdtLine (all.any needs) ++
  "    /// The type of the implementations.\n" ++
  s!"    type Impl = unsafe extern \"{abi}\" fn{b.sig.rust};\n" ++
  "    /// The implementation to run on this CPU (`VG.Rust.dispatcher`): one that needs only\n" ++
  "    /// features the CPU has.\n" ++
  "    #[cold]\n" ++
  "    fn select() -> Impl {\n" ++
  choice "        " b arms ++
  "    }\n" ++
  "    /// The first call: chooses the implementation, records it in `CHOSEN` for the calls\n" ++
  "    /// after it, and runs it.\n" ++
  "    #[cold]\n" ++
  s!"    unsafe extern \"{abi}\" fn first{b.sig.rust} " ++ "{\n" ++
  "        let f = select();\n" ++
  s!"        CHOSEN.store(f as *mut (), {relaxed});\n" ++
  "        // SAFETY: the caller's obligations, which are those of every implementation, `f`\n" ++
  "        // among them, and the CPU has the features `f` needs.\n" ++
  s!"        unsafe " ++ "{ " ++ s!"f({args})" ++ " }\n" ++
  "    }\n" ++
  "    /// The function to call: `first`, until it records the implementation it chose.\n" ++
  "    static CHOSEN: core::sync::atomic::AtomicPtr<()> =\n" ++
  "        core::sync::atomic::AtomicPtr::new(first as Impl as *mut ());\n" ++
  "    // SAFETY: `CHOSEN` only ever holds a pointer to a function of the type `Impl`: `first`,\n" ++
  "    // or an implementation `select` returned, which needs only features the CPU has. Calling\n" ++
  "    // either carries the caller's obligations, which are those of every implementation.\n" ++
  s!"    unsafe " ++ "{ " ++ s!"core::mem::transmute::<*mut (), Impl>(CHOSEN.load({relaxed}))({args})" ++ " }\n" ++
  "}\n"

/-- The dispatcher of the function `g` whose base is its only implementation:
a function that takes the token (`ditSig`) and calls it; `needs` as
`dispatcher`'s. -/
def soleDispatcher (needs : EmitArtifact → Bool) (g : Group) : String :=
  let b := g.base
  let auto := autoName b.name
  let note := s!"It runs `{b.name}`, the only implementation of it on this target, which needs \
    no CPU feature (`VG.Rust.Group`), so that the code calling it is the same on every target."
  let doc := fullDoc.fullDocWith b auto b.stack b.written [] (note :: residueDoc [b])
  writtenConsts auto "" b.written ++
  docComment "" doc ++
  safetyAllow doc ++
  "#[allow(clippy::too_many_arguments)]\n" ++
  "#[inline]\n" ++
  s!"pub unsafe fn {auto}{ditSig b.sig} " ++ "{\n" ++
  mcdtLine (needs b) ++
  "    // SAFETY: the caller's obligations, which are the base's; it needs no CPU feature.\n" ++
  "    unsafe { " ++ s!"crate::{b.module}::{b.name}({argsOf b.sig})" ++ " }\n" ++
  "}\n"

/-- Whether `v` is a vendor of lowercase ASCII letters, digits and
underscores (the text the dispatcher puts in `cfg!(target_vendor = "…")`). -/
def vendorOk (v : String) : Bool :=
  !v.isEmpty && v.all fun c => c.isLower || c.isDigit || c == '_'

/-- Whether `f` is a feature's name of letters, digits, `.` and `_`. -/
def featureOk (f : String) : Bool :=
  !f.isEmpty && f.all fun c => c.isAlphanum || c == '.' || c == '_'

/-- A module's name is a Rust module's and a file's: a lowercase ASCII
letter, then lowercase ASCII letters, digits and underscores. -/
def moduleName (n : String) : Bool :=
  match n.toList with
  | c :: cs => 'a' ≤ c && c ≤ 'z' && cs.all fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_'
  | [] => false

/-- The artifact `a`'s name, and its base's, which it extends, are named as an
internal function's (`internalName`), and its module is named as `moduleName`
requires. The emitter writes each into Rust code, in
front of the code that `a`'s proof is of: so a registration's suffix
(`Registration.suffix`), which `Artifact.name` appends to its `Api`'s name, can
only add letters, digits and underscores to the name of the one function. -/
def checkName (a : EmitArtifact) : Except String Unit := do
  let t := a.target.name
  unless internalName a.name && internalName a.base do
    throw s!"{t}: the function {repr a.name} (of {repr a.base}) is not named as a Rust \
      function starting with `vg_` (lowercase letters, digits and underscores)"
  unless moduleName a.module do
    throw s!"{t}: {a.name}'s module {repr a.module} is not named as a Rust module (lowercase \
      letters, digits and underscores)"

/-- The artifact `a`'s vendor, if it names one, and each of its `extra` and
`notWith` features are as `vendorOk` and `featureOk` require. -/
def checkChoice (a : EmitArtifact) : Except String Unit := do
  if let some v := a.vendor then
    unless vendorOk v do
      throw s!"{a.target.name}: {a.name} names the vendor `{v}`"
  for f in a.extra ++ a.notWith do
    unless featureOk f do
      throw s!"{a.target.name}: {a.name} needs the feature `{f}`"

/-- That every function of `as` (a module's artifacts) whose code needs
Intel's mitigation of MCDT (`needsMcdt`) has a dispatcher, which runs
it: its base needs no CPU feature, and the target has `vg_mcdt_enter`, of
the module `mcdt` (`names`: the names of the target's artifacts; `needs`:
`needsMcdt`, as `Checked.of` computed it). -/
def checkMcdt (needs : EmitArtifact → Bool) (names : List String) (as : List EmitArtifact) :
    Except String Unit :=
  (groupsOf as).forM fun g => do
    if let some a := (g.base :: g.members).find? needs then
      unless g.base.features.isEmpty do
        throw s!"{a.target.name}: {a.name} has an instruction that MCDT affects, but no \
          dispatcher to run vg_mcdt_enter first: its base {g.base.name} needs CPU features"
      unless names.contains mcdtEnter do
        throw s!"{a.target.name}: {a.name} has an instruction that MCDT affects, and the target \
          has no {mcdtEnter}"

/-- The functions of the artifacts `as` of a module of a target (`groupsOf`)
that have a dispatcher: those whose base needs no CPU feature (see above). -/
def dispatched (as : List EmitArtifact) : List Group :=
  (groupsOf as).filter (·.base.features.isEmpty)

/-- The implementations of `g`, but its base, that its dispatcher tries, in
their order (see above; `checkDispatched` checks that it may choose each). -/
def Group.arms (g : Group) : List Arm :=
  g.members.map fun a => let i := Impl.ofArtifact a; ⟨i, i.extra, i.vendor.toList, i.notWith⟩

/-- That the dispatchers of the artifacts `as` of a module of a target are as
above: no base is kept from a CPU (`notWith`), the functions that need
Intel's mitigation of MCDT have a dispatcher (`checkMcdt`), no dispatcher is
named as an artifact (`names`, the names of every artifact of the target),
and each may choose each of its implementations (`armsOf`); `needs` is
`needsMcdt`, as `Checked.of` computed it. -/
def checkDispatched (needs : EmitArtifact → Bool) (names : List String) (as : List EmitArtifact) :
    Except String Unit := do
  if let some g := (groupsOf as).find? (!·.base.notWith.isEmpty) then
    throw s!"{g.base.target.name}: {g.base.name} is a base, which its dispatcher falls back on: \
      `notWith` means nothing for it"
  checkMcdt needs names as
  for g in dispatched as do
    let auto := autoName g.base.name
    if names.contains auto then
      throw s!"{g.base.target.name}: {auto} is both an artifact and the dispatcher of {g.base.name}"
    let _ ← armsOf g.base.target.name (g.members.map Impl.ofArtifact)

/-- The Rust dispatchers of the artifacts `as` of a module (`dispatched`,
after `checkDispatched`), as the text that follows its functions in its
file. -/
def dispatchers (needs : EmitArtifact → Bool) (as : List EmitArtifact) : String :=
  String.join ((dispatched as).map fun g =>
    "\n" ++ if g.members.isEmpty then soleDispatcher needs g else dispatcher needs g g.arms)

/-- The tables of functions `ts` of a target, with their implementations: a
table is an implementation of the shortest other table of its interface and
data whose name, followed by `_`, starts its own, and is otherwise the base
of a group of its own, whose implementations are in the order of `ts`. -/
def tableGroupsOf (ts : List FnTable) : List (FnTable × List FnTable) :=
  let baseOf (T : FnTable) : Option FnTable :=
    ((ts.filter fun b => T.name.startsWith (b.name ++ "_") && T.iface == b.iface &&
      T.data == b.data).mergeSort fun a b => a.name.length ≤ b.name.length).head?
  (ts.filter (baseOf · |>.isNone)).map fun b =>
    (b, ts.filter fun T => (baseOf T).map (·.name) == some b.name)

/-- The name of the dispatcher of the table of functions `name`: its name in
lowercase, followed by `_auto`. -/
def tableAutoName (name : String) : String := name.toLower ++ "_auto"

/-- The dispatcher of the table of functions `b` of the target `t` (see
above), whose implementations are `members`, given the CPU features each
table needs (`features`), its `cfg` predicates (`gate`); or the first it
would never choose. -/
def tableDispatcher (t : String) (features : FnTable → List String)
    (gate : List String → List String) (b : FnTable)
    (members : List FnTable) : Except String String := do
  let impl (T : FnTable) : Impl :=
    { name := T.name, module := "fn_tables", features := features T, gate := gate (features T) }
  let arms ← armsOf t (members.map impl)
  let item (a : Arm) : String :=
    let needs := if a.impl.features.isEmpty then
      (if a.extra.isEmpty then ["detection reports some CPU feature"] else [])
      else [s!"the CPU supports its features (`{a.impl.name}_FEATURES`)"]
    let extra := if a.extra.isEmpty then [] else [s!"it also supports {codeList a.extra}"]
    let vendor := a.vendors.map fun v =>
      s!"the target's vendor is `{v}` (or `VG_CPU_FEATURES` names every feature it needs)"
    let gated := if a.impl.gate.isEmpty then [] else
      [s!"it is compiled (`{", ".intercalate a.impl.gate}`)"]
    match gated ++ vendor ++ needs ++ extra with
    | [] => s!"`{a.impl.name}`"
    | cs => s!"`{a.impl.name}` if " ++ englishList "and" cs
  let doc := if arms.isEmpty then
      s!"The table of functions `{b.name}` of the interface `{b.iface}`, the only one with its \
        data on this target, which needs no CPU feature (`VG.Rust.tableDispatcher`)."
    else
      s!"A table of functions of the interface `{b.iface}` with the data of `{b.name}`, which \
        every function taking one computes the same with (`VG.Rust.tableDispatcher`): the \
        first of these that applies, in the order its registration file lists them: " ++
        "; ".intercalate (arms.map item) ++ s!"; or else `{b.name}`, which needs no CPU feature. \
        Its CPU features, if any, are those of the table returned, which the CPU has."
  return docComment "" doc ++
    "#[inline]\n" ++
    s!"pub fn {tableAutoName b.name}() -> &'static crate::fn_tables::{b.iface} " ++ "{\n" ++
    (if arms.isEmpty then "" else "    let cpu = verified_garbage_cpu::detected();\n") ++
    String.join (arms.map fun a =>
      String.join (a.impl.gate.map fun p => s!"    #[cfg({p})]\n") ++
      s!"    if {condOf "    " a}\n    " ++ "{\n" ++
      s!"        return &crate::fn_tables::{a.impl.name};\n" ++
      "    }\n") ++
    s!"    &crate::fn_tables::{b.name}\n" ++
    "}\n"

/-- The dispatchers of the tables of functions `ts` of the target `t` (see
above), as the text of `dispatch/fn_tables.rs` after its header; `names` are
the names of every artifact of the target, none of which may be a
dispatcher's. -/
def tableDispatchers (t : String) (names : List String) (ts : List FnTable)
    (features : FnTable → List String) (gate : List String → List String) :
    Except String String := do
  let gs := (tableGroupsOf ts).filter fun (b, _) => (features b).isEmpty
  let texts ← gs.mapM fun (b, ms) => do
    if names.contains (tableAutoName b.name) then
      throw s!"{t}: {tableAutoName b.name} is both an artifact and the dispatcher of {b.name}"
    tableDispatcher t features gate b ms
  return String.join (texts.map ("\n" ++ ·))

/-- The module of the dispatchers of the target `t` (`dispatch/mod.rs` of its
`codeDir`), declaring the file of each module `ms` with any. -/
def dispatchMod (t : String) (ms : List String) : String :=
  header ++ s!"//! The dispatchers of the verified functions for `{t}` (`VG.Rust.dispatcher`):\n" ++
  "//! for each function, `<name>_auto`, in the module of its module's name.\n" ++
  modDecls ms (fun _ => none)

/-- The file of the dispatchers `text` of the functions of the module `m` of
the target `t` (`dispatch/<m>.rs`), which name the functions they call by
their paths from the crate's root. -/
def dispatchFile (t m text : String) : String :=
  header ++ (if m == "fn_tables" then
    s!"//! The dispatchers of the tables of functions for `{t}`\n" ++
    "//! (`crate::fn_tables`, `VG.Rust.tableDispatcher`).\n"
  else
    s!"//! The dispatchers of the verified `{m}` functions for `{t}`\n" ++
    s!"//! (`crate::{m}`, `VG.Rust.dispatcher`).\n") ++ text

/-- The visibility of each function of a module (`moduleItems`), by its
name: `pub(crate)` if it is an implementation of a function with a
dispatcher (whose base needs no CPU feature, `dispatchers`), so that the
library calls it only through the dispatcher, which takes the token (see the
top of this file); else `pub`. -/
def visibilities {T : EmitTarget.WithUnwind} (items : List (Prepared T × String)) : String → String :=
  let dispatched := ((groupsOf (items.map (·.1.art))).filter (·.base.features.isEmpty)).flatMap
    fun g => g.base.name :: g.members.map (·.name)
  fun n => if dispatched.contains n then "pub(crate)" else "pub"

/-- The generated files of the target `T`, given the module of each
function and the dispatchers of each module; each artifact's code as `l` printed it
(`Prepared.lines`). -/
def render {T : EmitTarget.WithUnwind} (l : Linked T) (moduleOf : String → String) (disp : String → String) :
    List (String × String) :=
  let t := T.name
  let as := l.ps.map (·.art)
  -- In order of their names, wherever their artifacts or calls come in the lists.
  let hs := l.hs.mergeSort (·.name ≤ ·.name)
  let modules := (distinct as (·.module)).mergeSort (· ≤ ·)
  let ts := tables as (hs.flatMap (·.tables))
  let fts := fnTables as
  let dmods := ((modules ++ (if fts.isEmpty then [] else ["fn_tables"])).filter fun m =>
    !(disp m).isEmpty).mergeSort (· ≤ ·)
  let mods := (modules ++ (if ts.isEmpty then [] else ["consts"]) ++
    (if fts.isEmpty then [] else ["fn_tables"]) ++
    (if dmods.isEmpty then [] else ["dispatch"])).mergeSort (· ≤ ·)
  let src := codeDir t
  (s!"{src}/lib.rs", targetRoot t T.rustCfg mods) ::
  (if ts.isEmpty then [] else
    (s!"{src}/consts/mod.rs", tablesMod t ts) ::
      -- Each table's file on a task of its own.
      (ts.map fun (n, ws) => Task.spawn fun _ =>
        (s!"{src}/consts/{tableModule n}.rs", tableFile t n ws)).map Task.get) ++
  (if fts.isEmpty then [] else
    (s!"{src}/fn_tables/mod.rs", fnTablesMod t fts (fnTableFeatures l)) ::
      fts.map fun tb => (s!"{src}/fn_tables/{fnTableModule tb.name}.rs",
        fnTableFile T tb (fnTableFeatures l tb) moduleOf)) ++
  (if dmods.isEmpty then [] else
    (s!"{src}/dispatch/mod.rs", dispatchMod t dmods) ::
      dmods.map fun m => (s!"{src}/dispatch/{m}.rs", dispatchFile t m (disp m))) ++
  (hs.map fun h => Task.spawn fun _ =>
    let m := s!"internal/{h.name}"
    [(s!"{src}/{m}.rs", internalFile h moduleOf),
     (s!"{crateDir t}/{assemblyFile m}", assemblyHeader t m ++
       moduleAssembly.functionAssembly T h.name (bodyLines T.toEmitTarget h.lines))]).flatMap
    Task.get ++
  -- Each module's files on a task of their own: a part (`Emit.run`) has one target.
  ((modules.map fun m => Task.spawn fun _ =>
    let items := moduleItems moduleOf (l.ps.filter (·.own.module == m))
    let vis := visibilities items
    [(s!"{src}/{m}.rs",
      header ++ s!"//! Verified `{m}` functions for `{t}`, whose text is in\n" ++
      s!"//! `{assemblyFile m}`.\n" ++
      "#![allow(dead_code)]\n" ++
      moduleText items vis ++ internalDecls (hs.filter (·.owner == m))),
     (s!"{crateDir t}/{assemblyFile m}", assemblyHeader t m ++ moduleAssembly items)]).map
    Task.get).flatten

/-- Who sets the mode the timing of a target's code rests on (`Abi.mode`: on
x86-64, MXCSR, for Intel's mitigation of MCDT; on AArch64, PSTATE.DIT), in the
environment the code is emitted for: what its calling convention says of the
mode, beyond what `Target.abiPreserved` requires of the code. The verified
functions that change it are those whose `Api` has a `mode` (`vg_mcdt_enter`,
`vg_dit_enter`, `vg_dit_clear`): whether an emitter writes them, and for whom,
follows from this, and from nothing else.

Each emitter states its environment's (`Checked.of`), citing the convention. -/
inductive ModeOwner
  /-- The library that calls the code: those functions are emitted for it as
  any other, and it runs them, or the dispatchers do, before the code that
  needs the mode, which stays as they leave it. The Rust crates', on every
  target: the System V and AAPCS64 conventions leave what those functions
  change to the caller (MXCSR's status flags are caller-saved; nothing
  preserves PSTATE.DIT). -/
  | library
  /-- The generated code that calls each function (its stub): the convention
  makes the mode callee-saved, so the stub saves it, runs those functions
  before the code that needs the mode, and restores it. They are emitted, but
  only the stubs call them: the environment's own code has none to call
  (`Checked.callable`). Go's ABI0 on amd64. -/
  | stub
  /-- The environment's runtime, which sets the mode for the code and keeps
  track of it: none of those functions is emitted (`Checked.of`), and no code
  that needs one of them to have run (`checkMcdt`). Go's ABI0 on arm64. -/
  | runtime
  deriving DecidableEq, Repr

/-- A target's artifacts, with what their emitters read of them: of each
artifact (`Prepared`), the functions they call (`Linked`), which of them
need Intel's mitigation of MCDT (`needsMcdt`), and who sets the mode in the
environment they are emitted for (`ModeOwner`). What every emitter checks of
them is `Checked.check`. -/
structure Checked (T : EmitTarget.WithUnwind) where
  ps : List (Prepared T)
  l : Linked T
  needs : EmitArtifact → Bool
  mode : ModeOwner

/-- The artifacts `as` of the target `T`, prepared, for an environment where
`mode` sets the mode: but the functions that change it (`Api.mode`), where
its runtime does (`ModeOwner.runtime`). -/
def Checked.of (T : EmitTarget.WithUnwind) (as : List (Artifact T.toTarget)) (mode : ModeOwner := .library) :
    Checked T :=
  let ps := prepareAll (if mode = .runtime then as.filter (·.api.mode.isNone) else as)
  let l := Linked.of ps (internalsOf ps)
  { ps, l, needs := needsMcdtIn (needsMcdtAll l), mode }

/-- The artifacts of `c`, in order. -/
def Checked.arts {T : EmitTarget.WithUnwind} (c : Checked T) : List EmitArtifact := c.ps.map (·.art)

/-- The artifacts of `c` that the environment's own code may call: all of
them, but the functions that change the mode (`Api.mode`) where only the
generated stubs run them (`ModeOwner.stub`). -/
def Checked.callable {T : EmitTarget.WithUnwind} (c : Checked T) : List EmitArtifact :=
  if c.mode = .stub then c.arts.filter (·.api.mode.isNone) else c.arts

/-- The modules of `c`'s artifacts, in order. -/
def Checked.modules {T : EmitTarget.WithUnwind} (c : Checked T) : List String := distinct c.arts (·.module)

/-- The artifacts of `c` of the module `m`. -/
def Checked.inModule {T : EmitTarget.WithUnwind} (c : Checked T) (m : String) : List EmitArtifact :=
  c.arts.filter (·.module == m)

/-- What every emitter of a target's code checks of its artifacts, as
`files` says, but its tables of functions' dispatchers (`tableDispatchers`),
which only the Rust crate has, and how far apart its frames access the stack
(`checkProbes`), which only a stack that ends in a guard page asks for. -/
def Checked.check {T : EmitTarget.WithUnwind} (c : Checked T) : Except String Unit := do
  let t := T.name
  let ps := c.ps
  let l := c.l
  let as := c.arts
  forMPar as checkApi
  forMPar as checkName
  checkUnique as
  checkCalls l
  checkTables t (ps.map (fun p => (p.own.name, p.tables)) ++
    l.hs.map fun h => (s!"the internal function {h.name}", h.tables))
  forMPar ps checkConsts
  forMPar l.hs checkInternal
  forMPar ps (checkInternalTables l)
  let fnTabs ← checkAllFnTables t as
  forMPar ps (checkFnTables l fnTabs)
  forMPar ps (checkFns l)
  forMPar ps checkFeatures
  forMPar ps checkEncodable
  forMPar l.hs checkEncodableInternal
  forMPar ps checkUnwind
  forMPar l.hs checkUnwindInternal
  checkStack as
  forMPar as checkLayout
  forMPar as checkWritten
  forMPar as checkChoice
  let names := as.map (·.name)
  for m in c.modules do
    let ms := c.inModule m
    checkGroups ms
    checkDispatched c.needs names ms

/-- The generated files of the target `T`, whose artifacts are `as`, as `files` says. -/
def targetFiles (T : EmitTarget.WithUnwind) (as : List (Artifact T.toTarget)) :
    Except String (List (String × String)) := do
  let c := Checked.of T as
  c.check
  checkProbes c.arts
  let l := c.l
  let fns := c.modules.map fun m => (m, dispatchers c.needs (c.inModule m))
  let tabs ← tableDispatchers T.name (c.arts.map (·.name)) (fnTables c.arts) (fnTableFeatures l)
    (·.filterMap T.printer.featureCfg)
  let disp := fns ++ (if tabs.isEmpty then [] else [("fn_tables", tabs)])
  return render l (fun n =>
    match l.art? n with
    | some p => p.own.module
    | none => ((l.internal? n).map internalModule).getD "")
    (fun m => (disp.lookup m).getD "")

/-- The generated files, as paths relative to `crates/` and their contents:
for each target, its crate's `lib.rs`, one `<module>.rs` per module and one
`internal/<name>.rs` per internal function (`internalsOf`), in its `codeDir`;
an error if two of `gs` are of targets of one name, an artifact's `Api` has no
contract (`checkApi`), an artifact's name or module is not a Rust
identifier (`checkName`), two artifacts of a target have the same name
(`checkUnique`), a call is not of the code it runs (`checkCalls`), its
tables of constants, or an internal function's name or tables, are not as
`checkTables`, `checkConsts`, `checkInternal` and `checkInternalTables` require, its tables
of functions or functions of public address are not as `checkAllFnTables`, `checkFnTables` and
`checkFns` require, an
artifact's features are not those its code requires (`checkFeatures`), its
code has an instruction its target's printer cannot encode
(`checkEncodable`), its calls and frames take more stack than its contract is
for (`checkStack`), its doc has no `# Safety` section at its end for what
`fullDoc` adds to it (`checkLayout`), a bound on what it writes is not of a
writable array parameter, at most its size (`checkWritten`), or its vendor
or `extra` features are not names (`checkChoice`), an implementation of a
function has another signature or documentation than its base's
(`checkGroups`), or a dispatcher would never choose one of its
implementations (`armsOf`): `Checked.check`, which every emitter runs; with each module's dispatchers after its
functions. Most checks of
every artifact run on `tasks` tasks (`forMPar`), one check after the other,
so the error is the
one checking them in order would give; what they read of an artifact more
than once is computed once, on `tasks` tasks (`Prepared`, `prepareAll`). -/
def files (gs : List TargetArtifacts) : Except String (List (String × String)) := do
  let names := gs.map (·.target.name)
  unless (dedup names).length == names.length do
    throw s!"the artifacts of a target are in two lists: {names}"
  -- The same artifacts, with equal parts the same value in memory
  -- (`ShareCommon.shareCommon'` returns its argument): the code of every call
  -- of a function is then the same value as its first call's,
  -- which `badCall` and `Code.distinctCalls` skip at once. Most calls' code was
  -- an equal value made again, not the same one. First, as sharing values
  -- that tasks have read takes several times longer.
  let gs := ShareCommon.shareCommon' gs
  -- Each target's files on a task of their own.
  let parts := gs.map fun g => Task.spawn fun _ => targetFiles g.target (g.arts.flatMap (·.2))
  return (← parts.mapM Task.get).flatten

end VG.Rust
