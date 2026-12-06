module

public import VerifiedGarbage.Impl.Sha3.PPC64LE.X2
import VerifiedGarbage.Proof.Sha3.RcLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Sha3.PPC64LE.X2
meta import VerifiedGarbage.Proof.Sha3.RcLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit

/-! # Keccak-f[1600] on two states on PPC64LE: the code as a literal -/

@[expose] public section

namespace VG.Impl.Sha3.PPC64LE.X2

materialize_value core
materialize_code code

end VG.Impl.Sha3.PPC64LE.X2
