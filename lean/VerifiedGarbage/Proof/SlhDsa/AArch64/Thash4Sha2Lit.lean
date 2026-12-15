module

public import VerifiedGarbage.Impl.SlhDsa.AArch64.Sha2Neon
meta import VerifiedGarbage.Impl.SlhDsa.AArch64.Sha2Neon
-- separate module: the literals of SHA2's `thash4`, which its checks and its callers' evaluate

public import VerifiedGarbage.Impl.SlhDsa.AArch64.Thash4Sha2
public import VerifiedGarbage.Impl.Sha256.AArch64
public import VerifiedGarbage.Impl.Sha256.AArch64.Sha2
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.SlhDsa.AArch64.Thash4Sha2
meta import VerifiedGarbage.Impl.Sha256.AArch64
meta import VerifiedGarbage.Impl.Sha256.AArch64.Sha2
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-! # SLH-DSA on AArch64: the code of SHA2's `thash4`, as literals, over each SHA-256 compression function -/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Thash4Sha2Lit

open VG.AArch64

materialize_code scalar := Impl.SlhDsa.AArch64.Sha2Neon.dispatch (Impl.SlhDsa.AArch64.Thash4Sha2.thash4 "vg_sha256_compress" Impl.Sha256.AArch64.compress)
materialize_code sha2 := Impl.SlhDsa.AArch64.Sha2Pair.dispatch (Impl.SlhDsa.AArch64.Thash4Sha2.thash4 "vg_sha256_compress_sha2" Impl.Sha256.AArch64.Sha2.compress)
materialize_code scalar1 := Impl.SlhDsa.AArch64.Thash4Sha2.narrow "vg_sha256_compress" Impl.Sha256.AArch64.compress
materialize_code sha2_1 := Impl.SlhDsa.AArch64.Sha2Pair.narrow (Impl.SlhDsa.AArch64.Thash4Sha2.thash1 "vg_sha256_compress_sha2" Impl.Sha256.AArch64.Sha2.compress)

end VG.Proof.SlhDsa.AArch64.Thash4Sha2Lit
