module

/-!
# A helper of the test library that the audits must see

`VerifiedGarbageTest/AuditImported.lean` imports it and checks that the
emitter's audits report what it declares: an axiom, an `implemented_by`, an
`initialize`, `csimp` theorems, an `export`, a name of the compiler's own and a `VG.Spec` definition outside `Spec/`. The
audits read what an imported module holds from its audit records
(`TCB/AuditRecords.lean`), and once trusted every module not named
`VerifiedGarbage.…` as one of Lean or a dependency, whose records they ignored
(https://github.com/pyca/verified-garbage/issues/6304).
-/

-- separate module: what it declares must reach `AuditImported` through an import

@[expose] public section

namespace VG.Test.AuditHelper

/-- Not one of the three standard axioms. -/
axiom unsupported : True

theorem usesUnsupported : True := unsupported

/-- An axiom that importers do not see, and have no record of. -/
private axiom hidden : True

private theorem usesHidden : True := hidden

/-- What it depends on must reach them all the same. -/
theorem throughHidden : True := usesHidden

/-- An auxiliary lemma of a proof (`throughOmega._proof_1_1`), which they do not see either. -/
theorem throughOmega (x y : Nat) (h : x < y) : x + 3 < y + 4 := by omega

def plusOne (x : Nat) : Nat := x + 1

/-- The kernel sees the identity; compiled code adds one. -/
@[implemented_by plusOne] def ident (x : Nat) : Nat := x

/-- An override that importers do not see. -/
@[implemented_by plusOne] private def hiddenIdent (x : Nat) : Nat := x

/-- They see that it is the identity, but not what it runs. -/
@[no_expose] def callsHidden (x : Nat) : Nat := hiddenIdent x

def same (x : Nat) : Nat := x

def same' (x : Nat) : Nat := x

/-- The compiler rewrites `same` to `same'` in whatever it compiles later. -/
@[csimp] theorem same_eq : @same = @same' := rfl

def also (x : Nat) : Nat := x

theorem also_eq : @also = @same' := rfl

-- As above, though only in what follows here.
attribute [local csimp] also_eq in
def alsoOfZero : Nat := also 0

/-- A symbol that another function's code could have. -/
@[export vg_test_audit_helper] def exported : Nat := 0

def small (_ : UInt8) : Nat := 0

/-- What the compiler would run where `small` is passed as a value.
(`noncomputable`: generating C code from it and Lean's own can hang Lean.) -/
noncomputable def small._boxed (_ : Nat) : Nat := 1

/-- Runs when a module importing this one is loaded. -/
initialize counter : Nat ← pure 0

end VG.Test.AuditHelper

/-- A contract that `Spec/` never declared. -/
def VG.Spec.Fake.helperContract : Nat := 0
