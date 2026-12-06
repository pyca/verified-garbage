module

public import VerifiedGarbage.Impl.P521.GTable9
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: a fact of no target, for every target's verifier, which no module of one target may hold

/-!
# P-521: the shape of the verifier's table of generator multiples

`p521G9` has one table of 256 points: what `tcombWords_length` needs to count
its words in memory.
-/

@[expose] public section

namespace VG.Proof.P521

theorem p521G9_length : Impl.P521.p521G9.length = 1 := rfl

/-- Its one table has 256 points. -/
theorem p521G9_rows : ∀ j < 1, (Impl.P521.p521G9.getD j []).length = 256 := by
  intro j hj
  rw [show j = 0 by omega_using [hj]]
  decide +kernel

end VG.Proof.P521
