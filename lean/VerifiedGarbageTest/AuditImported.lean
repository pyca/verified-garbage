module

import VerifiedGarbage.TCB.Audit
import VerifiedGarbage.TCB.Axioms
import VerifiedGarbageTest.AuditHelper
meta import VerifiedGarbage.TCB.Audit
meta import VerifiedGarbage.TCB.Axioms

/-!
# The audits see what the test library declares

What `VerifiedGarbageTest/AuditHelper.lean` declares reaches the axiom audit
(`#assert_standard_axioms`), the override audit
(`#assert_no_compiler_overrides`) and the spec-origin audit
(`#assert_spec_origin`) through an import, from the helper's audit records:
a module's records are read whatever its name
(https://github.com/pyca/verified-garbage/issues/6304).
-/

-- `#guard_msgs` compares every message of its command, which would include
-- the lakefile's profile of it (`ci/lean_profile.py`), different on every
-- machine.
set_option profiler false

public section

namespace VG.Test.AuditImported

theorem throughImport : True := AuditHelper.usesUnsupported

theorem throughHidden : True := AuditHelper.throughHidden

def usesHiddenIdent : Nat := AuditHelper.callsHidden 0

def usesIdent : Nat := AuditHelper.ident 0

/-- error: VG.Test.AuditImported.throughImport depends on non-standard axioms: [VG.Test.AuditHelper.unsupported] -/
#guard_msgs in
#assert_standard_axioms throughImport

-- Through a constant of the helper that this module does not see, and has no record of.
/-- error: VG.Test.AuditImported.throughHidden depends on non-standard axioms: [_private.VerifiedGarbageTest.AuditHelper.0.VG.Test.AuditHelper.hidden] -/
#guard_msgs in
#assert_standard_axioms throughHidden

/- The records of each imported module of this project are those of the constants this
module sees: one for each, or the audits would report it, and no other, or a change to
a proof would rebuild what imports its module. -/
run_cmd
  let env ← Lean.getEnv
  let mut checked := 0
  for h : i in [0:env.header.moduleData.size] do
    let recs := AuditRecords.constExt.getModuleEntries env i
    unless recs.isEmpty do
      checked := checked + 1
      let sorted (ns : Array Lean.Name) := ns.qsort Lean.Name.lt
      unless sorted (recs.map (·.1)) == sorted env.header.moduleData[i].constNames do
        throwError "{env.header.moduleNames[i]!}: its records are not those of its constants"
  if checked == 0 then throwError "no imported module has records"

/-- error: the compiled code of [VG.Test.AuditImported.usesHiddenIdent] is not what the kernel checked:
@[implemented_by], @[extern] or @[export] on _private.VerifiedGarbageTest.AuditHelper.0.VG.Test.AuditHelper.hiddenIdent
@[init] on VG.Test.AuditHelper.counter
@[export] on VG.Test.AuditHelper.exported
VG.Test.AuditHelper.small._boxed: a name of the compiler's own
@[csimp] VG.Test.AuditHelper.same_eq
@[csimp] VG.Test.AuditHelper.also_eq -/
#guard_msgs in
#assert_no_compiler_overrides usesHiddenIdent

/-- error: the compiled code of [VG.Test.AuditImported.usesIdent] is not what the kernel checked:
@[implemented_by] on VG.Test.AuditHelper.ident
@[init] on VG.Test.AuditHelper.counter
@[export] on VG.Test.AuditHelper.exported
VG.Test.AuditHelper.small._boxed: a name of the compiler's own
@[csimp] VG.Test.AuditHelper.same_eq
@[csimp] VG.Test.AuditHelper.also_eq -/
#guard_msgs in
#assert_no_compiler_overrides usesIdent

end VG.Test.AuditImported

/-- error: these `VG.Spec` names are not declared in `Spec/`:
VG.Spec.Fake.helperContract (in VerifiedGarbageTest.AuditHelper) -/
#guard_msgs in
#assert_spec_origin
