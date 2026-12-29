module

-- separate module: the literals of every `thash4`, which its checks and its callers' evaluate

public import VerifiedGarbage.Impl.SlhDsa.AArch64.Thash4
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
public import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.HalfLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.SlhDsa.AArch64.Thash4
meta import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
meta import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.HalfLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-! # SLH-DSA on AArch64: the code of each `thash4`, as literals -/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Thash4Lit

open VG.AArch64

materialize_code scalar16 := Impl.SlhDsa.AArch64.Thash4.general 16 false false
materialize_code scalar24 := Impl.SlhDsa.AArch64.Thash4.general 24 false false
materialize_code scalar32 := Impl.SlhDsa.AArch64.Thash4.general 32 false false
materialize_code sha3_16 := Impl.SlhDsa.AArch64.Thash4.general 16 true false
materialize_code apple16 := Impl.SlhDsa.AArch64.Thash4.general 16 true true
materialize_code sha3_24 := Impl.SlhDsa.AArch64.Thash4.general 24 true false
materialize_code apple24 := Impl.SlhDsa.AArch64.Thash4.general 24 true true
materialize_code sha3_32 := Impl.SlhDsa.AArch64.Thash4.general 32 true false
materialize_code apple32 := Impl.SlhDsa.AArch64.Thash4.general 32 true true
materialize_code block16 := Impl.SlhDsa.AArch64.Thash4Block.code 16
materialize_code block32 := Impl.SlhDsa.AArch64.Thash4Block.code 32

end VG.Proof.SlhDsa.AArch64.Thash4Lit
