module

public import VerifiedGarbage.TCB.Go

/-!
# The emitter

**Trusted.** What `Emit.lean` runs: which artifacts are emitted, and how the
generated files are written or checked.

The artifacts emitted are those of every *registration file*: each `.lean` file under `VerifiedGarbage/Artifacts/`,
say `VerifiedGarbage/Artifacts/Sha3/X86_64.lean`, must define the list
`VG.Artifacts.Sha3.X86_64.artifacts : List (Artifact X86_64.target)`. Adding
functions for an algorithm or a target adds such a file, so that parallel
changes don't all edit one list.

The directory's target decides what its artifacts are proven on and how they
are printed, not the file: the driver takes the list at the type
`List (Artifact VG.X86_64.target)`, the target `TCB/X86_64/Target.lean` defines,
so that it fails to elaborate unless every artifact is of exactly that ISA model,
calling convention, preserved state and `noResidue`, and pairs them with
`VG.X86_64.emitter` (`TCB/X86_64/Print.lean`), the printer, Rust `cfg` and Rust ABI
string they are emitted with (`TargetArtifacts.of`).

## Variants

Some functions have several implementations with the same contract (e.g. a
compression function in scalar code and with the SHA extensions), and other
functions call them. A caller whose proof holds for any implementation is
*generic*: it is emitted once for each implementation, each a direct call
of that implementation. Its registration file says so in plain Lean, by
applying it to each element of the list of the implementations (the
*variants*, `Proof/Variants/<Iface>/<Target>.lean`), which is not trusted:
every artifact carries its own proof, and the emitter checks its calls and
features (`Rust.files`) as for any other. So adding an implementation adds
an element to that list, and edits none of its callers.

Each function's dispatcher tries its implementations in the order their
registration file lists them (`Rust.dispatcher`): a function's
implementations are those of its `Api` (`Artifact.base`), which must all be
in one registration file (`checkSources`). Which comes first is a matter of
speed, not of correctness or safety, so the order is not trusted either.

## Go targets

A target directory of `goTargets` is a *Go target*: its artifacts are
emitted as the assembly of a Go package (`TCB/Go.lean`), under the Go
module's directory, not as a Rust crate. Its registration files are found,
bound to their target (`Go.Artifacts.of`, with the target's `Go.Arch`),
audited and run as every other's.

`Emit.lean` finds the registration files (`registrations`), writes a
program that imports them all, checks that the whole list depends only on
the standard axioms, that what it runs is what the kernel checked, that the
`Spec/` names it uses come from `Spec/` and that every artifact's `Api` is one
`Spec/` declares (`TCB/Audit.lean`), and emits it
(`driver`), and runs that program, whose `main` is `run`.
-/

@[expose] public section

namespace VG.Emit

open System

/-- The directory of the registration files, relative to `lean/`. -/
def registrationDir : FilePath := "VerifiedGarbage" / "Artifacts"

/-- The module of the Lean file `path` (relative to `lean/`), e.g.
`VerifiedGarbage.Artifacts.Sha3.X86_64`. -/
def moduleOf (path : FilePath) : String :=
  ".".intercalate ((path.withExtension "").components.filter (· != "."))

/-- The modules of the `.lean` files under `dir`, in order of their names. -/
def modulesUnder (dir : FilePath) : IO (List String) := do
  unless ← dir.pathExists do return []
  let files ← dir.walkDir
  let mods := files.toList.filter (·.extension == some "lean") |>.map moduleOf
  return mods.mergeSort (· ≤ ·)

/-- The registration modules: the `.lean` files under `registrationDir`, in
order of their module names. -/
def registrations : IO (List String) := modulesUnder registrationDir

/-- The name of the list a registration module defines:
`VerifiedGarbage.Artifacts.Sha3.X86_64` defines
`VG.Artifacts.Sha3.X86_64.artifacts`. -/
def listOf (mod : String) : String :=
  "VG." ++ (mod.dropPrefix "VerifiedGarbage.").toString ++ ".artifacts"

/-- The target directory a registration module's path names: `X86_64` for
`VerifiedGarbage.Artifacts.Sha3.X86_64`. -/
def targetDirOf (mod : String) : Option String :=
  match mod.splitOn "." with
  | ["VerifiedGarbage", "Artifacts", _, t] => some t
  | _ => none

/-- `targetDirOf`, failing on a module that names none. -/
def targetDir (mod : String) : Except String String :=
  match targetDirOf mod with
  | some t => pure t
  | none => throw s!"{mod} names no target directory"

/-- The Go targets: each target directory of registration files whose
artifacts are emitted as Go assembly (`TCB/Go.lean`), with the module of its
`Go.Arch`, `VG.<directory>.arch`. -/
def goTargets : List (String × String) := [
  ("X86_64Go", "VerifiedGarbage.TCB.X86_64.Go.Emit"),
  ("AArch64Go", "VerifiedGarbage.TCB.AArch64.Go.Emit")]

/-- The module of what the driver binds the artifacts of the target directory
`t` to: a Go target's `Go.Arch` (`goTargets`), or the target and printer
(`VG.<t>.target`, `VG.<t>.emitter`) of any other. -/
def targetModule (t : String) : String :=
  (goTargets.lookup t).getD s!"VerifiedGarbage.TCB.{t}.Print"

/-- The modules the driver of `mods` imports besides them: the audits, the
emitter, and what each target directory of `mods` is bound to (`targetModule`). -/
def driverImports (mods : List String) : Except String (List String) :=
  return ["VerifiedGarbage.TCB.Audit", "VerifiedGarbage.TCB.Axioms", "VerifiedGarbage.TCB.Emit"] ++
    (Rust.dedup (← mods.mapM targetDir)).map targetModule

/-- The commands of the driver of `mods` (`driver`), after its imports. It names
what it binds the artifacts to from the root (`_root_.VG.X86_64.target`), so that
no declaration of a module it imports is taken for it, however it is named; and a
module it imports declares it (`driverImports`), so no other can. The artifacts
of the Go targets (`goTargets`) are `go`, the others' `all`. -/
def driverBody (mods : List String) : Except String String := do
  let dirs := Rust.dedup (← mods.mapM targetDir)
  let lists (t : String) : Except String String := do
    let ms ← mods.filterM fun m => return (← targetDir m) == t
    return " [" ++ ",".intercalate (ms.map fun m => s!"\n    (\"{m}\", _root_.{listOf m})") ++ "]"
  let entries ← (dirs.filter fun t => (goTargets.lookup t).isNone).mapM fun t => do
    return s!"\n  _root_.VG.TargetArtifacts.of _root_.VG.{t}.target _root_.VG.{t}.emitter" ++
      (← lists t)
  let goEntries ← (dirs.filter fun t => (goTargets.lookup t).isSome).mapM fun t => do
    return s!"\n  _root_.VG.Go.Artifacts.of _root_.VG.{t}.arch" ++ (← lists t)
  return "public section\n\nnamespace VG.Emit\n\n" ++
    "def all : List _root_.VG.TargetArtifacts := [" ++ ",".intercalate entries ++ "]\n\n" ++
    "def go : List _root_.VG.Go.Artifacts := [" ++ ",".intercalate goEntries ++ "]\n\n" ++
    "#assert_standard_axioms all\n" ++
    "#assert_standard_axioms go\n" ++
    "#assert_no_compiler_overrides all go run\n" ++
    "#assert_spec_origin\n" ++
    "#assert_spec_apis" ++
    String.join (mods.map fun m => s!"\n  _root_.{listOf m}") ++ "\n\n" ++
    "end VG.Emit\n\n" ++
    "def main (args : List String) : IO UInt32 :=\n  VG.Emit.run VG.Emit.all VG.Emit.go args\n\nend\n"

/-- The program that emits every artifact: those of each registration
module `mods`, in order, each with the name of its module. It fails to
elaborate unless each module defines its list, unless every artifact of it is of
the target its directory names (`Artifact`'s parameter), unless everything emitted
depends only on the standard axioms (`#assert_standard_axioms`), unless the
compiled code of everything emitted and of `run` is what the kernel checked
(`#assert_no_compiler_overrides`), unless every `VG.Spec` definition is
declared in `Spec/` (`#assert_spec_origin`) and unless every artifact's `Api` is
one `Spec/` declares (`#assert_spec_apis`). It is a module, which does not load
the private data (`.olean.private`) of what it imports: run with Lake's setup for it
(`lake setup-file`), Lean reads only their `.olean`, `.olean.server` and IR, and the
audits take the rest from the audit records (`TCB/AuditRecords.lean`). -/
def driver (mods : List String) : Except String String := do
  -- Each module both ways: `public import` for its declarations, `public meta import`
  -- for its compiled code, which `main` runs.
  let imp (m : String) := s!"public import {m}\npublic meta import {m}\n"
  return "-- Generated by Emit.lean, which runs it. DO NOT EDIT.\nmodule\n\n" ++
    String.join (((← driverImports mods) ++ mods).map imp) ++ "\n" ++ (← driverBody mods)

/-- The registration modules `mods` of each target directory (`targetDirOf`),
in order of its name; fails on a module without one. `Emit.lean` runs a
driver for each (a *part*): where they are split only decides how much each
process does, as `finish` checks that no target's artifacts are in two
parts. -/
def parts (mods : List String) : Except String (List (String × List String)) := do
  (Rust.dedup (← mods.mapM targetDir)).mergeSort (· ≤ ·) |>.mapM fun t => do
    return (t, ← mods.filterM fun m => return (← targetDir m) == t)

/-- Every implementation of a function on a target (every artifact of its
`Api`, `Artifact.base`) is in the list of one registration module of `all`,
so that the order that list gives them is the one its dispatcher tries
them in (`Rust.dispatcher`, `Go.Arch.dispatcher`). -/
def checkSources (all : List TargetArtifacts) : Except String Unit := do
  for g in all do
    let mut seen : Rust.ByName String := {}
    for (m, as) in g.arts do
      for a in as do
        match seen.find? a.base with
        | some m' =>
          unless m' == m do
            throw s!"{g.target.name}: the implementations of {a.base} are in two registration \
              files, {m'} and {m}: its dispatcher tries them in the order one lists them"
        | none => seen := seen.insert a.base m

def usage : String :=
  "usage: lake lean Emit.lean -- --run Emit.lean [--check] [--go-bytes NOTES] [DIR [GODIR]]"

/-- What `run` and `finish` are asked: whether to check rather than write, the
directory to write the noted copies of the Go `.s` files to (`Go.files`: "The
bytes of each line" in `TCB/Go.lean`), the file a part writes what it emitted
to, the directory of the crates, and the Go module's directory. -/
structure Args where
  check : Bool
  goBytes : Option String
  part : Option String
  dir : FilePath
  goDir : FilePath

/-- `[--check] [--go-bytes NOTES] [--part FILE] [DIR [GODIR]]`: the directory
of the crates is by default `../crates`, and the Go module's `go` next to it
(`DIR/../go`). -/
def parseArgs (args : List String) : Option Args :=
  let (check, rest) := match args with
    | "--check" :: rest => (true, rest)
    | rest => (false, rest)
  let (goBytes, rest) := match rest with
    | "--go-bytes" :: d :: rest => (some d, rest)
    | rest => (none, rest)
  let (part, rest) := match rest with
    | "--part" :: f :: rest => (some f, rest)
    | rest => (none, rest)
  match rest with
  | [] => some ⟨check, goBytes, part, "../crates", "../go"⟩
  | [d] => some ⟨check, goBytes, part, d, (d : FilePath) / ".." / "go"⟩
  | [d, g] => some ⟨check, goBytes, part, d, g⟩
  | _ => none

/-- Writes `files` (paths relative to `dir` and their contents) under `dir`,
deleting any other `.rs` or `.s` file under the directories `under` (relative to
`dir`, `""` for all of it) but those of `others`; or, if `check`, writes
nothing and fails if the files on disk differ from `files`. -/
def sync (dir : FilePath) (check : Bool) (files : List (String × String))
    (under others : List String) : IO Bool := do
  let mut ok := true
  unless check do IO.FS.createDirAll dir
  for (name, text) in files do
    let path := dir / name
    if let some parent := path.parent then
      unless check do IO.FS.createDirAll parent
    if check then
      let current ← if ← path.pathExists then IO.FS.readFile path else pure ""
      if current != text then
        IO.eprintln s!"{path} is out of date"
        ok := false
    else
      IO.FS.writeFile path text
      IO.println s!"wrote {path}"
  -- Any other `.rs` file there would be unverified code, and another `.s` a
  -- assembly file of none.
  let expectedPaths := files.map fun (n, _) => (dir / n).normalize
  let otherDirs := others.map fun (o : String) => (dir / o).normalize.toString ++ "/"
  for u in under do
    let d := if u.isEmpty then dir else dir / u
    unless ← d.pathExists do continue
    for path in ← d.walkDir do
      if (path.extension == some "rs" || path.extension == some "s") &&
          !expectedPaths.contains path.normalize &&
          !otherDirs.any (path.normalize.toString.startsWith ·) then
        if check then
          IO.eprintln s!"{path} is not generated from any artifact"
          ok := false
        else
          IO.FS.removeFile path
          IO.println s!"removed stale {path}"
  return ok

/-- The directories of generated files (`Rust.generatedDirs`) of the crates
of generated code under `dir` (`Rust.crateDir`): those it deletes stale
files in, and checks. -/
def codeDirs (dir : FilePath) : IO (List String) := do
  unless ← dir.pathExists do return []
  let mut ds := #[]
  for e in ← dir.readDir do
    if (← e.path.isDir) && e.fileName.startsWith (Rust.crateDir "") then
      ds := ds ++ (Rust.generatedDirs (e.fileName.drop (Rust.crateDir "").length).toString).toArray
  return (ds.qsort (· < ·)).toList

/-- Writes the Go files `files` (paths relative to `dir`, the Go module's
directory, and their contents); if `stale`, also deletes every other file
under its directory of generated packages (`Go.generatedDir`), all of which
the emitter owns, but those of `others`. Or, if
`check`, writes nothing and fails if the files on disk differ, or (if `stale`)
another such file is there. -/
def syncGo (dir : FilePath) (check : Bool) (files : List (String × String)) (stale : Bool)
    (others : List String) : IO Bool := do
  let mut ok := true
  for (name, text) in files do
    let path := dir / name
    if check then
      let current ← if ← path.pathExists then IO.FS.readFile path else pure ""
      if current != text then
        IO.eprintln s!"{path} is out of date"
        ok := false
    else
      if let some parent := path.parent then IO.FS.createDirAll parent
      IO.FS.writeFile path text
      IO.println s!"wrote {path}"
  -- Any other file there would be unverified code.
  if stale && (← dir.pathExists) then
    let expected := (files.map (·.1) ++ others).map fun (n : String) => (dir / n).normalize
    let root := dir / Go.generatedDir
    for path in ← (if ← root.pathExists then root.walkDir else pure #[]) do
      if (← path.isDir) || expected.contains path.normalize then continue
      if check then
        IO.eprintln s!"{path} is not generated from any artifact"
        ok := false
      else
        IO.FS.removeFile path
        IO.println s!"removed stale {path}"
  return ok

/-- What a part emitted, as the lines of the file it leaves for `finish`: each
target with its crate, and each Go file. -/
def partLines (targets : List (String × String)) (goFiles : List String) : String :=
  String.join (targets.map fun (t, c) => s!"crate\t{t}\t{c}\n") ++
    String.join (goFiles.map fun f => s!"go\t{f}\n")

/-- What the parts whose files' texts are `texts` (`partLines`) emitted: each
part's targets with their crates, and the Go files of all. -/
def readParts (texts : List String) : Except String (List (List (String × String)) × List String) := do
  let mut targets := []
  let mut goFiles := []
  for text in texts do
    let mut ts := []
    for l in (text.splitOn "\n").filter (!·.isEmpty) do
      match l.splitOn "\t" with
      | ["crate", t, c] => ts := ts ++ [(t, c)]
      | ["go", f] => goFiles := goFiles ++ [f]
      | _ => throw s!"a part's line is not one of `partLines`: {l}"
    targets := targets ++ [ts]
  return (targets, goFiles)

/-- Writes the files generated from the artifacts of `all` (those of each
registration module, `checkSources`) under the directory of the crates in `args` (by
default `../crates`), deleting any other generated file in the directories of
generated files of a crate of generated code there (`codeDirs`, and nothing
else: the rest of those crates, and the other crates, are not the emitter's);
and those of the Go targets' artifacts `go` (`Go.files`) under the Go module's
directory, deleting any other file of its generated packages (`Go.generatedDir`);
or, if `args` starts with `--check`, writes nothing and
fails if the files on disk differ from what would be generated.

With `--part FILE`, `all` and `go` are the registration modules of a part (`parts`): only the
files of their targets' crates are written or checked, and the other generated
files in those crates' directories of generated files, and their Go files; then `FILE`
gets what was emitted (`partLines`), for `finish`, which checks the rest. -/
def run (all : List TargetArtifacts) (go : List Go.Artifacts) (args : List String) :
    IO UInt32 := do
  let some a := parseArgs args | do IO.eprintln usage; return 2
  if let .error e := checkSources (all ++ go.map (·.toTarget)) then
    IO.eprintln e
    return 1
  let files ← match Rust.files all with
    | .ok files => pure files
    | .error e => do IO.eprintln e; return 1
  let (goFiles, noted) ← match Go.files go with
    | .ok files => pure files
    | .error e => do IO.eprintln e; return 1
  -- The noted copies, outside the module, whether or not it checks.
  if let some d := a.goBytes then
    for (name, text) in noted do
      let path := (d : FilePath) / name
      if let some parent := path.parent then IO.FS.createDirAll parent
      IO.FS.writeFile path text
  let targets := Rust.targetsOf all
  let own := targets.flatMap (Rust.generatedDirs ·.1)
  let ok ← match a.part with
    | none => sync a.dir a.check files (Rust.dedup (own ++ (← codeDirs a.dir))) []
    | some _ =>
      sync a.dir a.check (files.filter fun (n, _) => own.any (n.startsWith <| · ++ "/")) own []
  let okGo ← syncGo a.goDir a.check goFiles a.part.isNone []
  if !(ok && okGo) then
    IO.eprintln "run `lake build && lake lean Emit.lean -- --run Emit.lean` in lean/ and commit the result"
    return 1
  if let some f := a.part then
    IO.FS.writeFile f (partLines targets (goFiles.map (·.1)))
  return 0

/-- A target of two of the parts whose targets are `targets`, if any. -/
def inTwoParts (targets : List (List (String × String))) : Option String :=
  let names := targets.flatMap (·.map (·.1))
  names.find? fun t => (names.filter (· == t)).length > 1

/-- After `run` succeeded on every part, given the texts of the files they left
(`partLines`): no target is in two parts (so each part generated all of its targets'
files, from all of their artifacts) and no Go file is of two, no other crate of
generated code has a `.rs` file in its directory of generated files (a target's that
no longer has artifacts), and the Go module has no other file the emitter owns.
Writes (deleting those files) or checks, as `run`. -/
def finish (parts : List String) (args : List String) : IO UInt32 := do
  let some a := parseArgs args | do IO.eprintln usage; return 2
  let (targets, goFiles) ← match readParts parts with
    | .ok r => pure r
    | .error e => do IO.eprintln e; return 1
  if let some t := inTwoParts targets then
    IO.eprintln s!"the artifacts of the target {t} are in two parts"
    return 1
  if let some f := goFiles.find? fun f => (goFiles.filter (· == f)).length > 1 then
    IO.eprintln s!"the Go file {f} is written by two parts"
    return 1
  let own := targets.flatten.flatMap (Rust.generatedDirs ·.1)
  let stale := (← codeDirs a.dir).filter (!own.contains ·)
  let ok ← sync a.dir a.check [] stale []
  let okGo ← syncGo a.goDir a.check [] true goFiles
  unless ok && okGo do
    IO.eprintln "run `lake build && lake lean Emit.lean -- --run Emit.lean` in lean/ and commit the result"
    return 1
  return 0

end VG.Emit
