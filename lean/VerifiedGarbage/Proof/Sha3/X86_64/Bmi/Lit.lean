module

public import VerifiedGarbage.Impl.Sha3.X86_64.Bmi
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.Sha3.X86_64.Bmi
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-! # Keccak-f[1600] on x86-64 with BMI1 and BMI2, as a literal -/

@[expose] public section

namespace VG

materialize_code Impl.Sha3.X86_64.Bmi.permute

end VG
