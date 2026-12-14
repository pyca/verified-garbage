module

public import VerifiedGarbage.Impl.Rsa.AArch64.WindowDispatch
public import VerifiedGarbage.Impl.Rsa.AArch64.WindowCall
public import VerifiedGarbage.Impl.Rsa.AArch64.WindowShared
public import VerifiedGarbage.Impl.Bignum.AArch64.ProductDispatch
public import VerifiedGarbage.Impl.Bignum.AArch64.MulFixedCall
public import VerifiedGarbage.Impl.Bignum.AArch64.SquareEightCall
public import VerifiedGarbage.Impl.Rsa.AArch64.Folded
meta import VerifiedGarbage.Impl.Rsa.AArch64.WindowDispatch
meta import VerifiedGarbage.Impl.Rsa.AArch64.WindowCall
meta import VerifiedGarbage.Impl.Rsa.AArch64.WindowShared
meta import VerifiedGarbage.Impl.Bignum.AArch64.ProductDispatch
meta import VerifiedGarbage.Impl.Bignum.AArch64.MulFixedCall
meta import VerifiedGarbage.Impl.Bignum.AArch64.SquareEightCall
meta import VerifiedGarbage.Impl.Rsa.AArch64.Folded
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# `vg_rsa_crt_exp` on AArch64 as a literal

The code of `vg_rsa_crt_exp` that `vg_rsa_private_crt_precomputed` calls (`crtExp`, the code of the
proofs' window, selection and multiplication), as a literal (`materialize_code`,
`Proof/Framework/Lit.lean`), so that the check that it keeps the link's half of `v26` (`lit_decide`)
does not build its instructions again.

So are the four functions of the baseline variant (`Proof/Variants/RsaPrivateCrt/AArch64/Base.lean`),
`vg_rsa_private_crt`, `vg_rsa_private_crt_precomputed`, `vg_rsa_public_precompute` and
`vg_rsa_public_precomputed_checked`, for the checks of their instructions (`lit_decide`).
-/

@[expose] public section

namespace VG.Impl.Rsa.AArch64.WindowFive

open VG VG.AArch64 VG.Impl.Bignum.AArch64

/-- The 5-bit windows' selection of a table entry. -/
def crtSelect : Prog isa := WindowSelectVector.select 32 (seqs tabSelect32)

/-- The window of the proofs, `vg_rsa_square_window5`. -/
def crtWindow : Prog isa :=
  WindowCall.call "vg_rsa_square_window5"
    (WindowShared.code (windowBody VG.Impl.Bignum.AArch64.ProductDispatch.mm crtSelect))

/-- `vg_rsa_crt_exp`, as `vg_rsa_private_crt_precomputed` calls it. -/
def crtExp : Prog isa :=
  expBody crtWindow crtSelect VG.Impl.Bignum.AArch64.MulFixedCall.mm

materialize_code crtExp

materialize_code privLit := code crtWindow crtSelect VG.Impl.Bignum.AArch64.MulFixedCall.mm
materialize_code givenLit := codeGiven crtWindow crtSelect VG.Impl.Bignum.AArch64.MulFixedCall.mm
materialize_code precomputeLit :=
  VG.Impl.Rsa.AArch64.Precompute.code VG.Impl.Bignum.AArch64.SquareEightCall.mm
materialize_code checkedLit := VG.Impl.Rsa.AArch64.Folded.checked VG.Impl.Bignum.AArch64.MulFixedCall.mm

end VG.Impl.Rsa.AArch64.WindowFive
