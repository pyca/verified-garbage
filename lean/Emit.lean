module

public import VerifiedGarbage.TCB.Emit
public meta import VerifiedGarbage.TCB.Emit

public section

/-!
# The emitter

Renders every artifact (those of each registration file under `VerifiedGarbage/Artifacts/`,
see `VerifiedGarbage/TCB/Emit.lean`): each target's
functions into Rust, a crate of its own, `crates/verified-garbage-asm-<target>/src/` (DIR, by
default `../crates`, relative to `lean/`), and each Go target's (`VG.Emit.goTargets`) into the
generated packages of the Go module (GODIR, by default `go` next to DIR;
`internal/generated/` there). Run it
from `lean/` after `lake build` (which checks every proof):

* `lake lean Emit.lean -- --run Emit.lean [DIR [GODIR]]` writes the files (and deletes stale
  `.rs` files, and stale files of the Go module's generated packages).
* `lake lean Emit.lean -- --run Emit.lean --check [DIR [GODIR]]` writes nothing and fails if
  the files on disk differ from what would be generated; CI runs this.
* With `--go-bytes NOTES` after `--check` (if any), it also writes under `NOTES` a noted
  copy of each Go `.s` file, which has the model's bytes of each instruction
  (`TCB/Go.lean`, "The bytes of each line"), for `ci/check_go_bytes.py`; CI runs this
  with `--check`.

It writes a program for each part, the target directories of `VG.Emit.parts` in four
groups (`groups`), that imports their
registration files (`.lake/emit/Driver<Targets>.lean`) and
runs them at once, as processes with the same arguments, each auditing and
emitting the artifacts of its targets (`VG.Emit.run`'s `--part`); and then,
if they all pass, checks that no target is in two of them and writes or
checks the root module (`VG.Emit.finish`). It prints when the setup
was written and when each part ended, from the start. (They are run by the
interpreter rather than as a `lean_exe` so that CI does not have to compile
Mathlib to native code.) Each program is a module, run with a setup file
(`lean --setup`, `setupJson`) that names, for every module, its built `.olean`,
`.olean.server` and IR, so Lean reads only those of what a program imports, not
their private data (`.olean.private`), which CI does not restore: the audits read
the audit records instead (`TCB/AuditRecords.lean`). The setup is written here,
by the project's sources and the dependencies' built files, not asked of Lake (`lake setup-file`, which
checks again, for each program, that everything it imports is built, as long as
the programs then run): so this reads the build as it is, and is run after
`lake build`, as CI runs it; nothing here checks that the build is current.
Lake supplies this module's setup through `lake lean`, so it too reads
the trusted base without its private data. The interpreter runs the trusted base, which
does the printing and checking, as the compiled code of the `NativeTCB`
libraries (`lakefile.toml`: one of what no target owns, and one per target),
which `lake build` builds, and so an order of magnitude faster.
-/

/-- A shared library of compiled modules, as the lakefile names it
(`libName`). -/
def sharedLib (name : String) : System.FilePath :=
  ".lake" / "build" / "lib" /
    if System.Platform.isWindows then s!"{name}.dll"
    else s!"lib{name}.{if System.Platform.isOSX then "dylib" else "so"}"

/-- The shared libraries of the modules the lakefile compiles
(`precompileModules`), in an order in which each comes after those whose code
it calls, the order a program loads them in: the audit records' module, the
trusted base's (`NativeTCB`, then each target's, `NativeTCB<Target>`, a target
being a directory of `TCB/`), and the others, the cleanups' after
`NativeCodeOnce`. -/
def nativeLibs : IO (List System.FilePath) := do
  let dirs ← ("VerifiedGarbage" / "TCB" : System.FilePath).readDir
  let mut targets := #[]
  for e in dirs do
    if ← e.path.isDir then targets := targets.push e.fileName
  return (["VerifiedGarbage_VerifiedGarbage_TCB_AuditRecords", "VerifiedGarbage_NativeTCB"] ++
    (targets.qsort (· < ·)).toList.map (s!"VerifiedGarbage_NativeTCB{·}") ++
    ["VerifiedGarbage_NativeSpec", "VerifiedGarbage_NativeTactics", "VerifiedGarbage_NativeHintSearch",
      "VerifiedGarbage_NativeForward", "VerifiedGarbage_NativeCodeOnce",
      "VerifiedGarbage_NativeScrubX86__64", "VerifiedGarbage_NativeScrubAArch64"]).map sharedLib

/-- Fails on a name that a JSON string would have to escape. -/
def plain (n : String) : IO String := do
  if n.any fun c => c == '"' || c == '\\' || c < ' ' then
    throw <| IO.userError s!"{n}: a path the setup file would have to escape"
  return n

/-- The files of the module `module`, `base` without its extensions, as a setup file names
them (`importArts`): the module's name, then its `.olean` and `.olean.server`, and its IR's
signatures and its IR. Not its `.olean.private`. -/
def moduleFiles (module base : String) : String :=
  "\"" ++ module ++ "\":[[\"" ++ base ++ ".olean\",\"" ++ base ++ ".olean.server\"],[\"" ++
    base ++ ".ir.sig\",\"" ++ base ++ ".ir\"]]"

/-- The files (`moduleFiles`) of each module that a file of extension `ext` (`.olean` or
`.lean`) under `dir` is of, after `acc`: `dir` is the directory of the modules `module.*`
(`module` is empty for the directory itself), and `out` that of their built files. A
directory of modules has no `.` in its name, and every file has one; `depth` bounds how
deep the directories are followed. -/
def modulesUnder (ext : String) (dir : System.FilePath) (out module : String) (acc : Array String) :
    (depth : Nat) → IO (Array String)
  | 0 => return acc
  | depth + 1 => do
    let mut acc := acc
    let pre := if module.isEmpty then "" else module ++ "."
    let outPre := (← plain out) ++ "/"
    for e in ← dir.readDir do
      let n := e.fileName
      if n.endsWith ext then
        let m ← plain (n.dropEnd ext.length).toString
        acc := acc.push (moduleFiles (pre ++ m) (outPre ++ m))
      else if !n.contains '.' then
        acc ← modulesUnder ext e.path (outPre ++ n) (pre ++ n) acc depth
    return acc

/-- The setup file of every program (`lean --setup`): a module, which may
import any module of this project's library, and any built module of the other
directories of `LEAN_PATH` (as `lake env` sets it: the dependencies' and Lean's; one
that it lists twice, as a `lake env` inside another makes it, once), by
the files `moduleFiles` names, and which loads the shared libraries `libs`. This
project's are listed by its sources: its build directory holds a dozen files of each
module, which take ten times longer to list. -/
def setupJson (libs : List System.FilePath) : IO String := do
  let real (p : System.FilePath) : IO String := return (← IO.FS.realPath p).toString
  let own ← real (".lake" / "build" / "lib" / "lean")
  let mut files ← modulesUnder ".lean" "VerifiedGarbage" (own ++ "/VerifiedGarbage") "VerifiedGarbage" #[] 64
  let mut seen := [own]
  for root in System.SearchPath.parse ((← IO.getEnv "LEAN_PATH").getD "") do
    unless ← root.isDir do continue
    let root ← real root
    if seen.contains root then continue
    seen := root :: seen
    files ← modulesUnder ".olean" root root "" files 64
  let libs ← libs.mapM fun l => return "\"" ++ (← plain (← real l)) ++ "\""
  return "{\"name\":\"_unknown\",\"isModule\":true,\"importArts\":{" ++
    ",".intercalate files.toList ++ "},\"dynlibs\":[" ++ ",".intercalate libs ++
    "],\"plugins\":[],\"options\":{}}\n"

/-- The parts `parts` (`VG.Emit.parts`: each target directory and its registration
modules) in `n` groups or fewer: the largest first, by the size of its registration files, each into the
group with the least so far. Each program loads the proofs that every target's share, over a
second's work, and the run takes as long as the largest target's program in any case: so a
program for each CPU takes less time than one for each target. How they are grouped only
decides how long the run takes: the programs
audit and emit the same artifacts. -/
def groups (n : Nat) (parts : List (String × List String)) : IO (List (String × List String)) := do
  let sized ← parts.mapM fun (t, mods) => do
    let mut size := 0
    for m in mods do
      size := size + (← (System.FilePath.mk (m.replace "." "/" ++ ".lean")).metadata).byteSize.toNat
    return (size, t, mods)
  let mut out : Array (Nat × String × List String) := #[]
  for (size, t, mods) in sized.mergeSort fun a b => b.1 ≤ a.1 do
    if out.size < n then out := out.push (size, t, mods)
    else
      let mut least := 0
      for i in [:out.size] do
        if out[i]!.1 < out[least]!.1 then least := i
      let (k, u, ms) := out[least]!
      out := out.set! least (k + size, u ++ "-" ++ t, ms ++ mods)
  return out.toList.map (·.2)

/-- Milliseconds as seconds, to a tenth: `12.3 s`. -/
def seconds (ms : Nat) : String :=
  s!"{ms / 1000}.{ms % 1000 / 100} s"

def main (args : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let libs ← nativeLibs
  for lib in libs do
    unless ← lib.pathExists do
      IO.eprintln s!"{lib} is missing: run `lake build` first"
      return 1
  -- A compiled library this does not know would not be loaded, and its modules
  -- then run in the interpreter.
  for e in ← (".lake" / "build" / "lib" : System.FilePath).readDir do
    if e.fileName.startsWith "libVerifiedGarbage_Native" && e.path.extension == (sharedLib "x").extension &&
        !libs.contains e.path then
      IO.eprintln s!"{e.path} is not one of `nativeLibs` (Emit.lean): add it, after the libraries it needs"
      return 1
  let some { check, goBytes, part := none, dir, goDir } := VG.Emit.parseArgs args
    | IO.eprintln VG.Emit.usage; return 2
  let parts ← match VG.Emit.parts (← VG.Emit.registrations) with
    | .ok parts => groups 4 parts
    | .error e => do IO.eprintln e; return 1
  let emitDir : System.FilePath := ".lake" / "emit"
  IO.FS.createDirAll emitDir
  let lean ← IO.appPath
  let setup := emitDir / "Setup.json"
  IO.FS.writeFile setup (← setupJson libs)
  let setUp := (← IO.monoMsNow) - start
  -- Each part's driver, and the arguments of its run.
  let jobs ← parts.mapM fun (t, mods) => do
    let driver := emitDir / s!"Driver{t}.lean"
    let targets := emitDir / s!"{t}.targets"
    IO.FS.writeFile driver (← IO.ofExcept (VG.Emit.driver mods))
    if ← targets.pathExists then IO.FS.removeFile targets
    let partArgs := (if check then ["--check"] else []) ++
      (match goBytes with | some d => ["--go-bytes", d] | none => []) ++
      ["--part", targets.toString, dir.toString, goDir.toString]
    return (driver, targets, partArgs)
  -- Each part's driver on a task of its own, all at once: its exit code, and when it
  -- ended.
  let tasks ← jobs.mapM fun (driver, targets, partArgs) => do
    let task ← IO.asTask (prio := .dedicated) do
      let child ← IO.Process.spawn { cmd := lean.toString, args :=
        #["--setup", setup.toString, "--run", driver.toString] ++ partArgs.toArray }
      let code ← child.wait
      return (code, (← IO.monoMsNow) - start)
    return (driver, targets, task)
  let mut results := []
  for (driver, targets, task) in tasks do
    match task.get with
    | .ok r => results := (driver, targets, r) :: results
    | .error e => throw e
  -- When the setup was written and when each part's run ended, from the start: the run
  -- takes as long as the part that ends last.
  let mut code := 0
  IO.println s!"set up at {seconds setUp}"
  for (driver, _, c, ended) in results.reverse do
    IO.println s!"{driver.fileStem.getD ""}: ended at {seconds ended}"
    if code == 0 then code := c
  IO.println s!"all parts: {seconds ((← IO.monoMsNow) - start)}"
  unless code == 0 do return code
  VG.Emit.finish (← results.reverse.mapM fun (_, f, _) => IO.FS.readFile f) args
