module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejThree
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejTwo
public import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejThree
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejTwo
meta import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
materialize_code threeNeon := Impl.MlDsa.AArch64.Optimized.ResidentRej.rejNTT3Main false
materialize_code threeSha3 := Impl.MlDsa.AArch64.Optimized.ResidentRej.rejNTT3Main true
materialize_code twoNeon := Impl.MlDsa.AArch64.Optimized.ResidentRej.Two.main false
materialize_code twoSha3 := Impl.MlDsa.AArch64.Optimized.ResidentRej.Two.main true
end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
