module

-- separate module: the literals of SHA2's `thash4` and `thash1`, which its constant-time check evaluates, built beside its correctness proof

public import VerifiedGarbage.Proof.Sha256.PPC64LE.Lit
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Thash4Sha2
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Sha256.PPC64LE.Lit
meta import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Thash4Sha2
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit

/-!
# SLH-DSA on PPC64LE: the code of SHA2's `thash4`, as a literal

`Thash4Sha2.thash4` and `Thash4Sha2.thash1` as literals (`materialize_code`,
`Proof/Framework/Lit.lean`), whose calls refer to the literal of the
compression function (`Proof/Sha256/PPC64LE/Lit.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Thash4Sha2Lit

materialize_code thash4 := Impl.SlhDsa.PPC64LE.Thash4Sha2.thash4
materialize_code thash1 := Impl.SlhDsa.PPC64LE.Thash4Sha2.thash1

end VG.Proof.SlhDsa.PPC64LE.Thash4Sha2Lit
