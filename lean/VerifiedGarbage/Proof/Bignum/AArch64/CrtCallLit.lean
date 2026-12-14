module

public import VerifiedGarbage.Impl.Rsa.AArch64.WindowDispatch
public import VerifiedGarbage.Impl.Rsa.AArch64.WindowCall
public import VerifiedGarbage.Impl.Rsa.AArch64.WindowShared
public import VerifiedGarbage.Impl.Bignum.AArch64.ProductDispatch
public import VerifiedGarbage.Impl.Bignum.AArch64.MulFixedCall
public import VerifiedGarbage.Impl.Bignum.AArch64.SquareEightCall
public import VerifiedGarbage.Impl.Rsa.AArch64.Folded
public import VerifiedGarbage.Proof.Framework.Semantics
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
proofs' window, selection and multiplication), without its calls' names (`crtExpAnon`, whose
instructions are the same: `instrs_eraseNames`), as a literal (`materialize_code`,
`Proof/Framework/Lit.lean`), so that the check that it keeps the link's half of `v26` (`lit_decide`)
does not build its instructions again.

So are the four functions of the baseline variant (`Proof/Variants/RsaPrivateCrt/AArch64/Base.lean`),
`vg_rsa_private_crt`, `vg_rsa_private_crt_precomputed`, `vg_rsa_public_precompute` and
`vg_rsa_public_precomputed_checked`, without their calls' names, which neither `Code.noFrames` nor
`Code.all` reads (`noFrames_eraseNames`, `all_eraseNames`), for the checks of their instructions
(`lit_decide`).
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

/-- `c` with its calls' names left out: `instrs` does not read them (`instrs_eraseNames`). -/
def eraseNames {I C : Type} : Code I C → Code I C
  | .block l => .block l
  | .seq a b => .seq (eraseNames a) (eraseNames b)
  | .ite c t e => .ite c (eraseNames t) (eraseNames e)
  | .loop b c => .loop (eraseNames b) c
  | .call _ b => .call "" (eraseNames b)
  | .frame i b j => .frame i (eraseNames b) j
  | .icall i n b nx => .icall i n (eraseNames b) (eraseNames nx)

theorem instrs_eraseNames {I C : Type} : ∀ c : Code I C, instrs (eraseNames c) = instrs c
  | .block _ => rfl
  | .seq a b => by simp only [eraseNames, instrs, instrs_eraseNames a, instrs_eraseNames b]
  | .ite _ t e => by simp only [eraseNames, instrs, instrs_eraseNames t, instrs_eraseNames e]
  | .loop b _ => by simp only [eraseNames, instrs, instrs_eraseNames b]
  | .call _ b => by simp only [eraseNames, instrs, instrs_eraseNames b]
  | .frame _ b _ => by simp only [eraseNames, instrs, instrs_eraseNames b]
  | .icall _ _ b nx => by simp only [eraseNames, instrs, instrs_eraseNames b, instrs_eraseNames nx]

/-- `crtExp` without its calls' names, whose helpers' names (`MulFixedCall.mm`'s) the kernel does not
build from their parts. -/
def crtExpAnon : Prog isa := eraseNames crtExp

materialize_code crtExpAnon

theorem noFrames_eraseNames {I C : Type} : ∀ c : Code I C, (eraseNames c).noFrames = c.noFrames
  | .block _ => rfl
  | .seq a b => by simp only [eraseNames, Code.noFrames, noFrames_eraseNames a, noFrames_eraseNames b]
  | .ite _ t e => by simp only [eraseNames, Code.noFrames, noFrames_eraseNames t, noFrames_eraseNames e]
  | .loop b _ => by simp only [eraseNames, Code.noFrames, noFrames_eraseNames b]
  | .call _ b => by simp only [eraseNames, Code.noFrames, noFrames_eraseNames b]
  | .frame _ _ _ => rfl
  | .icall _ _ b nx => by simp only [eraseNames, Code.noFrames, noFrames_eraseNames b, noFrames_eraseNames nx]

theorem all_eraseNames {I C : Type} (p : I → Bool) : ∀ c : Code I C, (eraseNames c).all p = c.all p
  | .block _ => rfl
  | .seq a b => by simp only [eraseNames, Code.all, all_eraseNames p a, all_eraseNames p b]
  | .ite _ t e => by simp only [eraseNames, Code.all, all_eraseNames p t, all_eraseNames p e]
  | .loop b _ => by simp only [eraseNames, Code.all, all_eraseNames p b]
  | .call _ b => by simp only [eraseNames, Code.all, all_eraseNames p b]
  | .frame _ b _ => by simp only [eraseNames, Code.all, all_eraseNames p b]
  | .icall _ _ b nx => by simp only [eraseNames, Code.all, all_eraseNames p b, all_eraseNames p nx]

/-- `vg_rsa_private_crt` without its calls' names. -/
def privAnon : Prog isa := eraseNames (code crtWindow crtSelect VG.Impl.Bignum.AArch64.MulFixedCall.mm)

/-- `vg_rsa_private_crt_precomputed` without its calls' names. -/
def givenAnon : Prog isa :=
  eraseNames (codeGiven crtWindow crtSelect VG.Impl.Bignum.AArch64.MulFixedCall.mm)

/-- `vg_rsa_public_precompute` without its calls' names. -/
def precomputeAnon : Prog isa :=
  eraseNames (VG.Impl.Rsa.AArch64.Precompute.code VG.Impl.Bignum.AArch64.SquareEightCall.mm)

/-- `vg_rsa_public_precomputed_checked` without its calls' names. -/
def checkedAnon : Prog isa :=
  eraseNames (VG.Impl.Rsa.AArch64.Folded.checked VG.Impl.Bignum.AArch64.MulFixedCall.mm)

materialize_code privAnon
materialize_code givenAnon
materialize_code precomputeAnon
materialize_code checkedAnon

end VG.Impl.Rsa.AArch64.WindowFive
