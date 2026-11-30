module

public import VerifiedGarbage.Impl.EcKey.Compressed.BrainpoolP224r1.PPC64LE
public import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.EcKey.Compressed.BrainpoolP224r1.PPC64LE
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# SEC 1 point conversion over brainpoolP224r1 on PPC64LE: the code as literals

`vg_ec_brainpoolp224r1_compress_public_key` and `_decompress_public_key` as literals (`materialize_code`,
`Proof/Framework/Lit.lean`), which their constant time and `spSafe` evaluate.
-/

@[expose] public section

namespace VG

materialize_code Impl.EcKey.Compressed.PPC64LE.compressBrainpoolP224r1
materialize_code Impl.EcKey.Compressed.PPC64LE.decompressBrainpoolP224r1

end VG
