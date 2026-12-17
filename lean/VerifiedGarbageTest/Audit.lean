module

import VerifiedGarbage.TCB.Audit
meta import VerifiedGarbage.TCB.Audit

/-!
# Tests for the environment audit

`#assert_no_compiler_overrides` rejects code that the compiler would run in
place of what the kernel checked, wherever it is among what its roots use
(here, in this module), and whatever in a module could change the compiled code
of constants that do not use it; and `#assert_spec_origin` rejects a `VG.Spec`
definition declared outside `Spec/` (here, in this module).
-/

-- `#guard_msgs` compares every message of its command, which would include
-- the lakefile's profile of it (`ci/lean_profile.py`), different on every
-- machine.
set_option profiler false

-- Public: `#assert_spec_origin` concerns the names other modules can use.
@[expose] public section

namespace VG.Test.Audit

def two : Nat := 2

def three : Nat := 3

/-- The kernel sees `2`; compiled code returns `3`. -/
@[implemented_by three] def swapped : Nat := 2

def usesSwapped : Nat := swapped + two

/- Types and proofs are erased from compiled code: what a theorem states or
its proof uses is not what compiled code runs. -/
theorem swapped_eq : swapped = 2 := rfl

-- `swapped`'s override is found through `usesSwapped`.
/-- error: the compiled code of [VG.Test.Audit.usesSwapped] is not what the kernel checked:
@[implemented_by] on VG.Test.Audit.swapped -/
#guard_msgs in
#assert_no_compiler_overrides usesSwapped

-- Neither `two` nor `swapped_eq` runs `swapped`.
/-- info: the compiled code of [VG.Test.Audit.two, VG.Test.Audit.swapped_eq] is what the kernel checked -/
#guard_msgs in
#assert_no_compiler_overrides two swapped_eq

/- The kernel sees of a `partial def` only that its type is inhabited, and what is
compiled is its body as written. -/
mutual

partial def evenSteps (n : Nat) : Nat := if n = 0 then 0 else oddSteps (n - 1)

partial def oddSteps (n : Nat) : Nat := if n = 0 then swapped else evenSteps (n - 1)

end

-- Each runs what the other does.
/-- error: the compiled code of [VG.Test.Audit.evenSteps] is not what the kernel checked:
@[implemented_by] on VG.Test.Audit.swapped -/
#guard_msgs in
#assert_no_compiler_overrides evenSteps

/-- error: the compiled code of [VG.Test.Audit.oddSteps] is not what the kernel checked:
@[implemented_by] on VG.Test.Audit.swapped -/
#guard_msgs in
#assert_no_compiler_overrides oddSteps

mutual

partial def evenTwos (n : Nat) : Nat := if n = 0 then 0 else oddTwos (n - 1)

partial def oddTwos (n : Nat) : Nat := if n = 0 then two else evenTwos (n - 1)

end

/-- info: the compiled code of [VG.Test.Audit.evenTwos, VG.Test.Audit.oddTwos] is what the kernel checked -/
#guard_msgs in
#assert_no_compiler_overrides evenTwos oddTwos

/-- An inductive of several constructors: Lean compiles its `ctorIdx` by its own
`ctorIdx._impl`, which reads the constructor's tag (`AuditRecords.isCoreCtorIdx`). -/
inductive Color where
  | red | green | blue (n : Nat)

def colorIdx (c : Color) : Nat := c.ctorIdx

/-- info: the compiled code of [VG.Test.Audit.colorIdx] is what the kernel checked -/
#guard_msgs in
#assert_no_compiler_overrides colorIdx

inductive Shade where
  | light | dark

/-- The kernel sees `Shade.ctorIdx`; compiled code always returns `0`. -/
def zeroIdx (_ : Shade) : Nat := 0

attribute [implemented_by zeroIdx] Shade.ctorIdx

def shadeIdx (s : Shade) : Nat := s.ctorIdx

-- Any other code for a `ctorIdx` is an override.
/-- error: the compiled code of [VG.Test.Audit.shadeIdx] is not what the kernel checked:
@[implemented_by] on VG.Test.Audit.Shade.ctorIdx -/
#guard_msgs in
#assert_no_compiler_overrides shadeIdx

-- Lean generates no `ctorIdx` for this one.
set_option genCtorIdx false in
inductive Tint where
  | pale | deep

unsafe def Tint.ctorIdx._impl (x : Tint) : Nat := getObjTagNat x

/-- The kernel sees the same index for both; compiled code reads the tag. -/
@[implemented_by Tint.ctorIdx._impl] def Tint.ctorIdx (x : Tint) : Nat :=
  Tint.casesOn (motive := fun _ => Nat) x 0 0

def tintIdx (t : Tint) : Nat := t.ctorIdx

-- A `ctorIdx` is Lean's only if the kernel's value is Lean's too. (And its `_impl`
-- has a name that only Lean gives.)
/-- error: the compiled code of [VG.Test.Audit.tintIdx] is not what the kernel checked:
@[implemented_by] on VG.Test.Audit.Tint.ctorIdx
VG.Test.Audit.Tint.ctorIdx._impl: a name of the compiler's own -/
#guard_msgs in
#assert_no_compiler_overrides tintIdx

/- What follows changes the compiled code of constants that do not mention it, so the
audit rejects it whatever its roots are. -/

/- Declarations under the names the compiler gives what it makes of `f`, which it
would run in place of it, however they are declared. (`noncomputable` where it makes
one itself: generating this file's C code from both can hang Lean.) -/
def f (_ : UInt8) : Nat := 0

noncomputable def f._boxed (_ : Nat) : Nat := 1

noncomputable def f._unsafe_rec (_ : UInt8) : Nat := 1

def outer (n : Nat) : Nat := _elam n where _elam (n : Nat) : Nat := n

inductive Ctor where
  | _redArg | other

private def f._impl : Nat := 1

/-- The symbol of another function of a precompiled module, for instance. -/
@[export vg_test_audit_exported] def exported : Nat := 0

/-- Not true. -/
axiom two_eq_three : @two = @three

theorem swapped_eq_two : swapped = two := rfl

/- Equations that the compiler, or only the kernel, sees applied, and that are no
longer in effect when the audit runs. -/
section

attribute [local csimp] two_eq_three

def compiledAsThree : Nat := two

attribute [local wf_preprocess] swapped_eq_two

def wf (n : Nat) : Nat := if n = 0 then swapped else wf (n / 2)
termination_by n

end

/-- error: the compiled code of [VG.Test.Audit.wf] is not what the kernel checked:
@[implemented_by] on VG.Test.Audit.swapped
@[export] on VG.Test.Audit.exported
VG.Test.Audit.Ctor._redArg: a name of the compiler's own
VG.Test.Audit.f._boxed: a name of the compiler's own
VG.Test.Audit.f._unsafe_rec: a name of the compiler's own
VG.Test.Audit.outer._elam: a name of the compiler's own
_private.VerifiedGarbageTest.Audit.0.VG.Test.Audit.f._impl: a name of the compiler's own
VG.Test.Audit.Tint.ctorIdx._impl: a name of the compiler's own
@[csimp] VG.Test.Audit.two_eq_three
@[wf_preprocess] VG.Test.Audit.swapped_eq_two -/
#guard_msgs in
#assert_no_compiler_overrides wf

end VG.Test.Audit

/-- A contract that `Spec/` never declared. -/
def VG.Spec.Fake.fooContract : Nat := 0

/-- A theorem in the namespace is not a definition anything could use as a
specification. -/
theorem VG.Spec.Fake.foo_eq : VG.Spec.Fake.fooContract = 0 := rfl

/-- error: these `VG.Spec` names are not declared in `Spec/`:
VG.Spec.Fake.fooContract (in VerifiedGarbageTest.Audit) -/
#guard_msgs in
#assert_spec_origin
