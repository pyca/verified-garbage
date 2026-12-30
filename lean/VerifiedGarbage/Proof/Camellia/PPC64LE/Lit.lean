module

public import VerifiedGarbage.Impl.Camellia.PPC64LE.ExpandKey
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Camellia.PPC64LE.ExpandKey
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit

/-!
# Camellia's key schedule on PPC64LE as a literal

`materialize_code` (`Proof/Framework/Lit.lean`): the checks of the whole
function (`taint_decide`, `lit_decide`) read the literal rather than build
the code again.
-/

@[expose] public section

namespace VG.Proof.Camellia.PPC64LE

materialize_code expandKeyCode := Impl.Camellia.PPC64LE.expandKey

end VG.Proof.Camellia.PPC64LE
