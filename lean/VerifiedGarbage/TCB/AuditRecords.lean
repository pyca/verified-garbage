module

public meta import Lean
public meta import VerifiedGarbage.TCB.AuditBase

/-!
# Audit records

**Trusted. Prototype.** The emitter's audits (`TCB/Axioms.lean`, `TCB/Audit.lean`)
walk the proofs and definitions of everything the artifacts depend on, so they run
in a file that is not a module, which loads every imported module's private data
(`.olean.private`). This module lets the same audits run in a module, which loads
none: when Lean writes a module's `.olean`, it records, for each constant the module
declares, what the audits need to know of it, computed from the module's own
kernel-checked declarations (proofs included, which the module has in memory then)
and the records of the modules it imports. The audit of the artifacts then combines
the records of what it imports (`problems`), without walking any imported proof.

* `constExt`: for each constant, the axioms its type and value depend on
  (transitively, as `collectAxioms`), and the constants of this project its compiled
  code may run (`overridesOf`) that carry `implemented_by`, `extern` or `export`.
  The part of the `.olean` that importers read has the records of the constants they
  see alone (`visibleRecords`), each with all it depends on, those they do not see too:
  so a change to a proof, which may add or remove such constants (a private lemma, or
  the `_proof_1_2` that `omega` makes), does not rebuild the modules that import it.
* `moduleExt`: for each module, its constants named `VG.Spec.…` that are not
  theorems, and what it does that can change the compiled code of other
  constants, whether or not the emitter runs it (`ModuleRec`): its `@[init]` and
  `@[export]` declarations, the declarations whose names are the compiler's own
  (`reservedName`), and the equations it has the compiler or the elaborator
  rewrite by (`rewriteAttrs`), in whatever scope. Every
  module that imports this one writes it, even empty: a module of this project
  without it was not built with the records, which `problems` reports.

Why these are all: the compiler compiles a constant from its value, or for a
recursive definition from its body as written, which Lean keeps as
`f._unsafe_rec` (what the kernel checks then is made from it); both are walked.
In them it replaces a constant that carries `implemented_by`, `extern` or
`export`, or that a `csimp` theorem in scope rewrites; `wf_preprocess` rewrites
only what the kernel checks. And it finds the code of a constant, and of those it
makes from it (`f._boxed`, `f._lam_1`), by name, and the code of a precompiled
module by symbol.

Records are read from the entries of the imported `.olean` files, as Lean's own
`collectAxioms` reads its data: code running in a module that changed the
extension's state could forge them, as it could overwrite `.olean` files. A
module's records are read whatever its name: a module that wrote any is audited by
them (`Ctx.origin`, `importedModuleRecord`), as a module of this project
(`isProjectModule`) is, which fails the audit without them. Only a module that
neither wrote records nor is named as one of this project's is taken for one of
Lean or a dependency (`ci/check_lean_imports.py` checks that every library of
this project loads the plugin that writes them): a constant of one contributes
the axioms `TCB/AuditBase.lean` lists for it, or none but itself if it is one of
the three standard axioms: that list is checked against their private data
(`lean/VerifiedGarbageAuditBase.lean`) whenever they change.
-/

public meta section

namespace VG.AuditRecords

open Lean Elab Command

/-- Whether `m` is a module of this project's libraries (`lakefile.toml`), which must
have records: `VerifiedGarbage` and the tests. A module that wrote records is
audited by them whatever its name (`Ctx.origin`, `importedModuleRecord`). -/
def isProjectModule (m : Name) : Bool :=
  (`VerifiedGarbage).isPrefixOf m || (`VerifiedGarbageTest).isPrefixOf m

/-- A constant's record: its name, the axioms it depends on, and the constants of this
project its compiled code may run that carry `implemented_by`, `extern` or
`export`. -/
abbrev ConstRec := Name × Array Name × Array Name

/-- A module's record, of it and everything it imports (transitively, privately too,
as the code compiled in it may depend on any of them). -/
structure ModuleRec where
  /-- The non-theorem `VG.Spec.…` constants declared outside `Spec/`. -/
  specs : Array Name := #[]
  /-- The `@[init]` declarations. -/
  inits : Array Name := #[]
  /-- The `@[export]` declarations. -/
  exports : Array Name := #[]
  /-- The declarations written in source under a name of the compiler's
  (`reservedName`). -/
  reserved : Array Name := #[]
  /-- The equations that an attribute of `rewriteAttrs` was given to, each with the
  attribute. -/
  rewrites : Array (Name × Name) := #[]
  /-- The modules of this project written without records. -/
  unrecorded : Array Name := #[]

/-- The module that declares the records: its `initialize` is the one this project may
declare. -/
def recordsModule : Name := `VerifiedGarbage.TCB.AuditRecords

/-- The modules built without the records, as they are what registers them (the
plugin every other library of this project loads, `lakefile.toml`): this one, and the
list it reads (data). -/
def unrecorded : List Name := [recordsModule, `VerifiedGarbage.TCB.AuditBase]

/-- The axioms the audit allows: Lean's `#print axioms` of most proofs. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `TCB/AuditBase.lean`'s list, by name. -/
def baseAxioms : NameMap (Array Name) :=
  AuditBase.nonStandard.foldl (init := {}) fun m (c, axs) =>
    m.insert (AuditBase.parseName c) (axs.map AuditBase.parseName)

/-- The axioms a constant of Lean or a dependency depends on, as far as the audit is
concerned: the non-standard ones `TCB/AuditBase.lean` lists, or itself if it is a
standard axiom. -/
def axiomsOfBase (c : Name) : Array Name :=
  match baseAxioms.find? c with
  | some axs => axs
  | none => if standardAxioms.contains c then #[c] else #[]

/-- What `walk` needs of the environment it walks. -/
structure Ctx where
  env : Environment
  names : Array Name
  /-- The records of each imported module of this project, by module index. -/
  records : ModuleIdx → Array ConstRec
  /-- The module whose constants are walked rather than looked up: the one being
  elaborated (`none`), or, to write the records of an already built module
  from its private data, that module. -/
  ownModule : Option ModuleIdx := none
  /-- With `ownModule`: that module's constants, walked even where another module
  declares the same name (Lean realizes some declarations, e.g. equation lemmas, in
  each module that needs them), and every record computed so far, by name. -/
  ownNames : NameSet := {}
  lookup? : Option (Name → Option ConstRec) := none

/-- The record of the imported constant `c` of module `i`, if it has one. -/
def Ctx.find? (ctx : Ctx) (i : ModuleIdx) (c : Name) : Option ConstRec :=
  if let some f := ctx.lookup? then f c else
  (ctx.records i).binSearch (c, #[], #[]) (fun a b => Name.quickLt a.1 b.1)

/-- Where a constant comes from, as the walk sees it. -/
inductive Origin where
  /-- Declared in the environment being elaborated or written: walk its value. -/
  | own
  /-- Declared in an imported module that wrote records, or of this project: use its
  record. -/
  | project (i : ModuleIdx)
  /-- Declared in a module that wrote no records and is not of this project, Lean's or
  a dependency's: its compiled code is trusted, and its axioms are
  `TCB/AuditBase.lean`'s (`axiomsOfBase`). -/
  | other

def Ctx.origin (ctx : Ctx) (c : Name) : Origin :=
  if ctx.ownNames.contains c then .own else
  match ctx.env.getModuleIdxFor? c with
  | none => if ctx.ownModule.isNone then .own else .other
  | some i =>
    if ctx.ownModule == some i then .own
    -- A module that declares `c` and wrote records has `c`'s among them.
    else if !(ctx.records i).isEmpty || isProjectModule ctx.names[i.toNat]! then .project i
    else .other

/-- The declaration of `c` in the environment being walked. `Environment.find?` misses
some constants the kernel checked: a declaration realized on another environment
branch under a name that is not reserved, such as the `_sparseCasesOn` helper of a
`match` splitter, which `Environment.find?` looks up only in the realizations of
reserved names. The kernel environment has every one, as `Lean.mkModuleData` relies
on when it writes the module's constants from it. -/
def Ctx.findConst? (ctx : Ctx) (c : Name) : Option ConstantInfo :=
  ctx.env.find? c <|> ctx.env.toKernelEnv.find? c

/-- Whether `c` carries `implemented_by`, `extern` or `export`. -/
def carriesOverride (env : Environment) (c : Name) : Bool :=
  (Compiler.getImplementedBy? env c).isSome || isExtern env c || (getExportNameFor? env c).isSome

/-- The body of `e` under its first `n` lambdas, if it has as many. -/
def lambdaBody? : Nat → Expr → Option Expr
  | 0, e => some e
  | n + 1, .lam _ _ b _ => lambdaBody? n b
  | _, _ => none

/-- Whether `c` is the `ctorIdx` of an inductive `I` of several constructors, as Lean
defines and compiles it (since 4.36, `Lean.Meta.Constructions.CtorIdx`): what the
kernel checked is the index of each constructor, in order, by `I.casesOn`; and it
is `implemented_by` the `I.ctorIdx._impl` that reads the index from the value's
constructor tag (`getObjTagNat`) and carries no override of its own. Lean's
compiler is trusted to give each constructor its index as its tag, as it is
trusted to compile `I.casesOn` by it. (Not for one constructor, whose value
may be represented by its field's.) -/
def isCoreCtorIdx (env : Environment) (c : Name) : Bool := Option.isSome <| do
  let .str ind "ctorIdx" := c | none
  let .inductInfo info ← env.find? ind | none
  guard (info.numCtors > 1)
  -- `fun params indices x => I.casesOn params motive indices x (fun fields => 0) (fun fields => 1) …`
  let .defnInfo v ← env.find? c | none
  let body ← lambdaBody? (info.numParams + info.numIndices + 1) v.value
  let args := body.getAppArgs
  let major := info.numParams + 1 + info.numIndices
  guard (body.getAppFn.isConstOf (mkCasesOnName ind) && args.size == major + 1 + info.numCtors &&
    args[major]? == some (.bvar 0))
  for ctor in info.ctors, i in [0:info.numCtors] do
    let .ctorInfo k ← env.find? ctor | none
    guard ((← lambdaBody? k.numFields (← args[major + 1 + i]?)) == .lit (.natVal i))
  -- `fun params indices x => getObjTagNat x`
  let impl := Name.str c "_impl"
  guard (Compiler.getImplementedBy? env c == some impl && !isExtern env c &&
    (getExportNameFor? env c).isNone && !carriesOverride env impl)
  let .defnInfo v ← env.find? impl | none
  let .app (.app (.const ``getObjTagNat _) _) (.bvar 0) ←
    lambdaBody? (info.numParams + info.numIndices + 1) v.value | none

/-- Whether `n` is a name of the kind Lean's compiler makes from that of a
constant `f` for what it makes of it, and finds again by that name: a component
that starts with `_` after another, as of `f._boxed` (what runs where `f` is
passed as a value), `f._unsafe_rec` (compiled in place of `f`), `f._redArg` or
`f._lam_1`. The `_aux_…` that name what macros and notations expand to are none of
these, nor are the components of a name's macro scopes. -/
def reservedName (n : Name) : Bool :=
  ((privateToUserName n.eraseMacroScopes).components.drop 1).any fun
    | .str _ c => c.startsWith "_" && !c.startsWith "_aux_"
    | _ => false

/-- Whether code may run something other than what the kernel checked for `c`: it
carries `implemented_by`, `extern` or `export`, but for Lean's own compiled code of
an inductive's `ctorIdx` (`isCoreCtorIdx`). -/
def overridden (env : Environment) (c : Name) : Bool :=
  carriesOverride env c && !isCoreCtorIdx env c

/-- The sentinel axiom a constant depends on when its record is missing: no standard
axiom, so the audit fails, naming it. -/
def missing (c : Name) : Name := `_missing_audit_record ++ c

def sortDedup (xs : Array Name) : Array Name :=
  (xs.foldl (init := ({} : NameSet)) fun s x => s.insert x).toArray.qsort Name.lt

/-- A walk of a graph of constants that gives each what it reaches (`reach`).
Constants that depend on each other (an inductive and its constructors, the bodies
as written of mutual definitions) form a component, all of which reach the same:
Tarjan's algorithm finds each once all it reaches is known. -/
structure Walk where
  /-- What each constant of a finished component reaches. -/
  done : NameMap (Array Name) := {}
  /-- The constants of the components not finished, in the order of their visits. -/
  stack : Array Name := #[]
  /-- The index in `stack` of each. -/
  index : NameMap Nat := {}
  /-- What each reaches in the finished components and itself. -/
  found : NameMap (Array Name) := {}

/-- Visits `c`, of which `step` gives what it is itself to contribute and the
constants it depends on. Gives the least index in the stack of a constant
that `c` reaches and that is not finished, if there is one. -/
partial def reach (step : Name → Array Name × Array Name) (c : Name) : StateM Walk (Option Nat) := do
  let w ← get
  if w.done.contains c then return none
  if let some i := w.index.find? c then return some i
  let i := w.stack.size
  set { w with stack := w.stack.push c, index := w.index.insert c i }
  let (own, deps) := step c
  let mut acc := own
  let mut low := i
  for d in deps do
    match ← reach step d with
    | some j => low := min low j
    | none => acc := acc ++ ((← get).done.find? d).getD #[]
  -- The first visited of its component: what the rest reach, it does.
  if low < i then
    modify fun w => { w with found := w.found.insert c (sortDedup acc) }
    return some low
  let w ← get
  let comp := w.stack.extract i
  let all := sortDedup <| comp.foldl (init := acc) fun acc d => acc ++ (w.found.find? d).getD #[]
  set { w with
    done := comp.foldl (fun m d => m.insert d all) w.done
    stack := w.stack.take i
    index := comp.foldl (fun m d => m.erase d) w.index
    found := comp.foldl (fun m d => m.erase d) w.found }
  return none

structure State where
  axioms : Walk := {}
  overrides : Walk := {}

abbrev M := ReaderT Ctx (StateM State)

def ModuleRec.union (a b : ModuleRec) : ModuleRec where
  specs := sortDedup (a.specs ++ b.specs)
  inits := sortDedup (a.inits ++ b.inits)
  exports := sortDedup (a.exports ++ b.exports)
  reserved := sortDedup (a.reserved ++ b.reserved)
  rewrites := a.rewrites ++ b.rewrites.filter (!a.rewrites.contains ·)
  unrecorded := sortDedup (a.unrecorded ++ b.unrecorded)

/-- What `axiomsOf` finds at `c` itself, and the constants it goes on to. -/
def axiomsStep (ctx : Ctx) (c : Name) : Array Name × Array Name :=
  match ctx.origin c with
  | .project i => match ctx.find? i c with
    | some (_, axs, _) => (axs, #[])
    | none => (#[missing c], #[])
  | .other => (axiomsOfBase c, #[])
  | .own => match ctx.findConst? c with
    | none => (#[missing c], #[])
    | some ci =>
      let refs := ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      (if ci matches .axiomInfo _ then #[c] else #[],
        if let .inductInfo v := ci then refs ++ v.ctors.toArray else refs)

/-- The axioms `c` depends on: those of its type and value, and, for an inductive, of
its constructors, as `collectAxioms`. -/
def axiomsOf (c : Name) : M (Array Name) := do
  let ctx ← read
  modifyGet fun s =>
    let w := ((reach (axiomsStep ctx) c).run s.axioms).2
    ((w.done.find? c).getD #[missing c], { s with axioms := w })

/-- What `overridesOf` finds at `c` itself, and the constants it goes on to. -/
def overridesStep (ctx : Ctx) (c : Name) : Array Name × Array Name :=
  match ctx.origin c with
  | .other => (#[], #[])
  | .project i => match ctx.find? i c with
    | some (_, _, ovs) => (ovs, #[])
    | none => (#[missing c], #[])
  | .own => match ctx.findConst? c with
    | none => (#[missing c], #[])
    | some ci => Id.run do
      let own := if overridden ctx.env c then #[c] else #[]
      if ci matches .thmInfo _ then return (own, #[])
      let refs := ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      -- The body as written, which is what is compiled, where Lean keeps it.
      let written := Compiler.mkUnsafeRecName c
      return (own, if (ctx.findConst? written).isSome then refs.push written else refs)

/-- The constants of this project the compiled code of `c` may run that carry
`implemented_by`, `extern` or `export`: it follows the values of everything but
theorems, and their bodies as written (`f._unsafe_rec`), and only into this project. -/
def overridesOf (c : Name) : M (Array Name) := do
  let ctx ← read
  modifyGet fun s =>
    let w := ((reach (overridesStep ctx) c).run s.overrides).2
    ((w.done.find? c).getD #[missing c], { s with overrides := w })

/-- The records of the constants `own`, which `ctx` walks (`Ctx.ownModule`). -/
def recordsOf (ctx : Ctx) (own : Array Name) : Array ConstRec :=
  let go : M (Array ConstRec) := own.mapM fun c => return (c, ← axiomsOf c, ← overridesOf c)
  let recs := Id.run ((go.run ctx).run' ({} : State))
  recs.qsort fun a b => Name.quickLt a.1 b.1

/-- The records of the constants this environment declares itself. -/
def ownRecords (ctx : Ctx) : Array ConstRec :=
  recordsOf ctx (ctx.env.constants.foldStage2 (fun ns n _ => ns.push n) #[])

/-- The attributes by which Lean rewrites definitions with an equation: `csimp` in what
it compiles and not in what the kernel checks, and `wf_preprocess` in what the
kernel checks, for a definition by well-founded recursion, and not in what it
compiles. Nothing checks that the two then agree: the equation may be an axiom,
or lead to code that carries an override. -/
def rewriteAttrs : List Name := [`csimp, `wf_preprocess]

/-- Each application of an attribute of `rewriteAttrs` in this module, with what it
was given to. The attributes' own extensions forget a `local` one at the end of its
scope, and do not show a `scoped` one outside its namespace, though the
definitions in between were compiled with it. -/
initialize rewriteExt : EnvExtension (Array (Name × Name)) ← registerEnvExtension (pure #[])

/-- Makes each attribute of `rewriteAttrs` also record its applications in `rewriteExt`. -/
initialize
  for attr in rewriteAttrs do
    let some impl := (← attributeMapRef.get)[attr]?
      | throw <| .userError s!"{recordsModule}: Lean has no attribute {attr}"
    attributeMapRef.modify (·.insert attr { impl with
      add := fun decl stx kind => do
        modifyEnv (rewriteExt.modifyState · (·.push (attr, decl)))
        impl.add decl stx kind })

/-- The module record (`ModuleRec`) of the constants `own` of `env`, declared in the
module `m`, without its imports'. -/
def moduleRecordOf (env : Environment) (m : Name) (own : Array (Name × ConstantInfo)) : ModuleRec :=
  let names (p : Name → Bool) := sortDedup (own.filterMap fun (n, _) => if p n then some n else none)
  { specs := if (`VerifiedGarbage.Spec).isPrefixOf m then #[] else
      sortDedup <| own.filterMap fun (n, c) =>
        if (`VG.Spec).isPrefixOf n && !(c matches .thmInfo _) then some n else none
    inits := names fun n => (regularInitAttr.getParam? env n).isSome ||
      (builtinInitAttr.getParam? env n).isSome || isIOUnitInitFn env n || isIOUnitBuiltinInitFn env n
    exports := names fun n => (getExportNameFor? env n).isSome
    -- Lean gives a range to what is written in source, and none to what it generates.
    reserved := names fun n => reservedName n && declRangeExt.contains env n
    rewrites :=
      -- A `csimp` equation may also be added without the attribute (Mathlib's
      -- `compile_inductive`), of a theorem made for it.
      let csimps := (names (Compiler.hasCSimpAttribute env)).map (`csimp, ·)
      let applied := rewriteExt.getState env
      applied ++ csimps.filter (!applied.contains ·) }

/-- The union of the records of the modules `env` loaded the data of that wrote any,
given their entries (`entries i`): with the modules of this project among them that
have none. -/
def importedModuleRecord (env : Environment) (entries : ModuleIdx → Array ModuleRec) : ModuleRec := Id.run do
  let names := env.header.moduleNames
  let mut acc : ModuleRec := {}
  for h : i in [:names.size] do
    let m := names[i]
    unless env.header.modules[i]!.hasData do continue
    match (entries i)[0]? with
    | some r => acc := acc.union r
    | none =>
      if isProjectModule m && !unrecorded.contains m then acc := acc.union { unrecorded := #[m] }
  return acc

/-- This environment's module record: its own, and its imports'. -/
def ownModuleRecord (env : Environment) (entries : ModuleIdx → Array ModuleRec) : ModuleRec :=
  (moduleRecordOf env env.mainModule (env.constants.foldStage2 (fun ns n c => ns.push (n, c)) #[])).union
    (importedModuleRecord env entries)

/-- The imported records, by module index: as `Lean.collectAxioms`'s own extension,
the state holds them because the export cannot name the extension it belongs to. -/
abbrev Imported := Array (Array ConstRec)

/-- The records `constExt` writes for `env`, given the imported ones. -/
def exportRecords (env : Environment) (imported : Imported) : Array ConstRec :=
  ownRecords { env, names := env.header.moduleNames, records := fun i => imported[i.toNat]?.getD #[] }

/-- The records of `recs` that a module importing `env`'s gets: those of the constants it
sees, by the test that `Lean.mkModuleData` chooses them by, so that no constant in
that part of the `.olean` is without its record. Leaving one out could not make an
audit pass: it reports a constant of this project that has no record (`missing`). What
matters of a constant left out, such as an axiom, is in the records of those that depend
on it, which were computed from all of the module's constants. -/
def visibleRecords (env : Environment) (recs : Array ConstRec) : Array ConstRec :=
  let env := env.setExporting true
  recs.filter fun (c, _) => (env.find? c).isSome

initialize constExt : PersistentEnvExtension ConstRec ConstRec Imported ←
  registerPersistentEnvExtension {
    name := `VG.AuditRecords.constExt
    mkInitial := pure #[]
    addImportedFn := fun mods => pure mods
    addEntryFn := fun s _ => s
    exportEntriesFnEx := fun env imported =>
      let all := exportRecords env imported
      let visible := visibleRecords env all
      { exported := visible, server := visible, «private» := all }
  }

initialize moduleExt : PersistentEnvExtension ModuleRec ModuleRec (Array (Array ModuleRec)) ←
  registerPersistentEnvExtension {
    name := `VG.AuditRecords.moduleExt
    mkInitial := pure #[]
    addImportedFn := fun mods => pure mods
    addEntryFn := fun s _ => s
    exportEntriesFnEx := fun env imported =>
      .uniform #[ownModuleRecord env fun i => imported[i.toNat]?.getD #[]]
  }

/-- The walk's view of `env`: imported records from the entries of the imported
`.olean` files. -/
def ctxOf (env : Environment) : Ctx :=
  { env, names := env.header.moduleNames,
    records := fun i => constExt.getModuleEntries env i }

/-- The axioms `c` depends on in `env`, from the records of what it imports (with the
sentinel `missing` for a constant whose record is missing). -/
def axiomsIn (env : Environment) (c : Name) : Array Name :=
  Id.run (((axiomsOf c).run (ctxOf env)).run' ({} : State))

/-- The constants of this project that the compiled code of `roots` may run in `env`
and that carry `implemented_by`, `extern` or `export` (`missing` for a record that
is), with the root that reaches each. -/
def overridesIn (env : Environment) (roots : List Name) : List (Name × Name) :=
  let go : M (List (Name × Name)) := roots.flatMapM fun r => return (← overridesOf r).toList.map (r, ·)
  Id.run ((go.run (ctxOf env)).run' ({} : State))

/-- The module record of `env`: of the constants it declares itself, and of the modules
of this project it loaded, with what they import. -/
def moduleRecordIn (env : Environment) : ModuleRec :=
  ownModuleRecord env fun i => moduleExt.getModuleEntries env i

/-- Lines of `moduleRecordIn`'s modules built without the records (`recordsModule`
aside, which cannot record itself). -/
def unrecordedIn (env : Environment) : List String :=
  (moduleRecordIn env).unrecorded.toList.map fun m => s!"{m}: no audit record (not built with {recordsModule})"

end VG.AuditRecords
