module

import VerifiedGarbage.Proof.Ed25519.X86.PointCTLit
public import VerifiedGarbage.Impl.Ed25519.X86.PointDecode
import VerifiedGarbage.Proof.X25519.X86.Lit
public import VerifiedGarbage.Proof.X25519.X86.Field32.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Ed25519.X86.PointCTLit
meta import VerifiedGarbage.Impl.Ed25519.X86.PointDecode
meta import VerifiedGarbage.Proof.X25519.X86.Lit
meta import VerifiedGarbage.Proof.X25519.X86.Field32.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Lit

@[expose] public section

namespace VG.Proof.Ed25519.X86
open VG VG.X86 VG.Impl.Ed25519.X86
materialize_code recoverCandidate
materialize_code parityBlock := (.block (Impl.X25519.X86.freeze 64 .esi ++ recoverParity) : Prog isa)
materialize_code zeroBlock := (.block (fieldZero 0 .esi) : Prog isa)
materialize_code rootCheckBlock := (.block (fieldEqual 11 6 .esi) : Prog isa)
materialize_code rootCheckMinusBlock := (.block (fieldEqual 11 12 .esi) : Prog isa)
materialize_code negateBlock := (.block (fieldCode [.const 5 0, .sub 0 5 0]) : Prog isa)
materialize_code rootAdjustBlock := (.block (fieldCodeS [.const 18 Spec.Ed25519.sqrtM1, .mul 0 0 18]) : Prog isa)
materialize_code successBlock := (.block recoverSuccess : Prog isa)
materialize_code decodeHeadBlock := (.block (decodeY ++ canonicalY) : Prog isa)
end VG.Proof.Ed25519.X86
