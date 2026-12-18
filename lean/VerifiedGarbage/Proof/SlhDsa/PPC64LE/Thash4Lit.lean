module

-- separate module: the literals of every `thash4`, which its checks and its callers' evaluate

public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Thash4
public import VerifiedGarbage.Proof.Sha3.PPC64LE.X2Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Thash4
meta import VerifiedGarbage.Proof.Sha3.PPC64LE.X2Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit

/-! # SLH-DSA on PPC64LE: the code of each `thash4` and `thash2`, as literals -/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Thash4Lit

open VG.PPC64LE

materialize_code shake16 := Impl.SlhDsa.PPC64LE.Thash4.thash4 16
materialize_code shake24 := Impl.SlhDsa.PPC64LE.Thash4.thash4 24
materialize_code shake32 := Impl.SlhDsa.PPC64LE.Thash4.thash4 32
materialize_code shake2_16 := Impl.SlhDsa.PPC64LE.Thash4.thash2 16
materialize_code shake2_24 := Impl.SlhDsa.PPC64LE.Thash4.thash2 24
materialize_code shake2_32 := Impl.SlhDsa.PPC64LE.Thash4.thash2 32

end VG.Proof.SlhDsa.PPC64LE.Thash4Lit
