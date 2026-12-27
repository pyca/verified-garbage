---
name: lean-modules
description: "Use before adding a Lean file or module, or changing imports; when running or acting on ci/check_lean_public_imports.py, ci/check_lean_single_importer.py or ci/trim_lean_imports.py, or adding `-- shake: keep`; or when writing a Lean file that is not a module, or about the audit records: the rules for modules and imports, and the tools that check them."
---

# Lean modules

Every file under `lean/VerifiedGarbage/` is a module of Lean's module system.
Its header:

```lean
/- Copyright notice, if any. -/
module

public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Spec.Md5

/-! # What the file is -/

@[expose] public section

namespace VG.Proof.Md5.X86_64
…
```

`@[expose] public section` keeps every definition unfoldable by importers, as
the proofs need.

## Whether to add a module

Add a proof to the module that uses it, not to a new module of its own. Every
module is a `lean` process that first imports its whole closure, often more
work than the module's own, and the per-declaration limits apply to
declarations, not files. A new proof module is for code that several modules
import, or for proofs that cost more than their imports, which it spares from
re-checking when the importer changes. One that only one other proof module
imports says why in a line `-- separate module: <why>`.

## Imports

* `public import` only what the file's statements and exposed definitions
  mention, and import privately what only its proofs use. This is what keeps
  builds short: a change to a lemma's statement rebuilds everything that sees
  it through `public import`s, but stops at a module that imports it privately.
* Import what a file uses directly, not through another module that happens to
  pass it on.
* A module of one target never imports another target's, and nothing in the
  library imports the project's other libraries.
* A file that only defines tactics, elaborators or commands is a `public meta
  section`, and imports each module both ways (`public import X` and
  `public meta import X`; `Lean` only as `public meta import Lean`). If it
  imports only Lean core and precompiled modules, it goes in `NativeTactics`
  in the lakefile, so that it runs compiled.
* A file that evaluates code while it is elaborated (`#guard`, `#eval`,
  `run_cmd`, `materialize_*`, `taint_decide`, `taint_summary`) also has a
  `meta import` of each of its imports.
* Don't `import all` a core module, which makes a module much slower to build.
  The exceptions are `Init.Data.Nat.Bitwise.Basic`, when the kernel evaluates
  `Nat`'s bitwise operations and fails with an "application type mismatch" or a
  failed `rfl`, and `Init.Data.Nat.Power2.Basic`, to unfold `Nat.isPowerOfTwo`.
* A new file directly in `TCB/` is listed in the lakefile's `NativeTCB`, and a
  new target gets a library of its own.

## Declarations

* No two modules declare the same name, unless as the same theorem: a target's
  declaration in a namespace that every target shares ends in the target's
  name, and one only its own file uses is `private`.
* An exposed definition may not refer to a private declaration of its file, and
  the auxiliary declarations of a theorem's proof are private to it: a lemma
  another file uses is a top-level theorem, not a `where` lemma.
* In a structure instance, a field proven by a tactic inside a term
  (`ofSig := ⟨_, _, _, by …⟩`) is elaborated after the other fields, and a
  tactic run before its goal is known is stuck: write the field
  `by exact (…)`.

## Checking and narrowing imports

After building the modules you edited, run `ci/check_lean_public_imports.py` on
them ("Checks to run before pushing" in `AGENTS.md`), with `--fix` to apply what
it finds; then build and run it again. It doesn't see uses that leave nothing
in the `.olean` (an `open`, what `#guard` or `materialize_*` evaluate): import
what those need directly, and mark an import that must stay as it is for
another reason `-- shake: keep`, saying why.

For a sweep of many modules, use `ci/trim_lean_imports.py`: see
[Iterating on import narrowing](../../../lean/README.md#iterating-on-import-narrowing)
and [the evidence and verification guide](../../../ci/IMPORT_NARROWING.md).

## Files that are not modules, and the audit records

A module sees the theorems it imports as axioms, without their proofs, so the
emitter's audits read records that each module writes into its `.olean` when it
is built (`TCB/AuditRecords.lean`, a plugin every library loads). A module built
without the plugin has none, and the audits reject what depends on it. For
Lean's and Mathlib's constants they read `TCB/AuditBase.lean`, which
`ci/audit_base.py generate` writes after a toolchain or Mathlib update; never
edit it by hand.

A file that is not a module reads the private parts of what it imports, which a
cache restored with `--empty-private` lacks: see
[Without the private parts](../../../lean/README.md#without-the-private-parts).
Run the emitters with `lake lean`, as `AGENTS.md` shows, for the same reason.
