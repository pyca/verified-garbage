module

public import VerifiedGarbage.Proof.P521.X86_64.TaintSumsBase
public import VerifiedGarbage.Proof.Framework.X86_64.TaintSym
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.P521.X86_64.TaintSumsBase
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintSym
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# P-521 on x86-64 with BMI2 and ADX: summaries of the shared loops

As `TaintSums.lean`, for `p521x` (P-521 multiplying modulo `p` with BMI2 and
ADX), whose loops are the same but for their multiplications.
-/

@[expose] public section

namespace VG.Proof.P521.X86_64

open VG VG.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Weierstrass.X86_64

/-- The comb's loop. -/
def combGX : Prog isa := .loop (p521x.combCfg p521d).stepJ .ne

/-- The inversion's batches mod `p`. -/
def invPX : Prog isa := .loop p521x.invP.batch .ne

materialize_code combGX
materialize_code invPX

taint_summary combGXSum : (taintSym ["VG_P521_COMB"]) τL combGX
taint_summary invPXSum : (taintSym ["VG_P521_COMB"]) τI invPX
taint_summary invPXSumS : (taintSym ["VG_P521_HCOMB64"]) τI invPX

end VG.Proof.P521.X86_64
