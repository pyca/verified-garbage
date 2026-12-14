module

public import VerifiedGarbage.Impl.Rsa.AArch64.WindowDispatch
public import VerifiedGarbage.Impl.Rsa.AArch64.WindowCall
public import VerifiedGarbage.Impl.Rsa.AArch64.WindowShared
public import VerifiedGarbage.Impl.Bignum.AArch64.ProductDispatch
public import VerifiedGarbage.Impl.Bignum.AArch64.MulFixedCall
public import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Impl.Rsa.AArch64.WindowDispatch
meta import VerifiedGarbage.Impl.Rsa.AArch64.WindowCall
meta import VerifiedGarbage.Impl.Rsa.AArch64.WindowShared
meta import VerifiedGarbage.Impl.Bignum.AArch64.ProductDispatch
meta import VerifiedGarbage.Impl.Bignum.AArch64.MulFixedCall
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
-/

@[expose] public section

namespace VG.Impl.Rsa.AArch64.WindowFive

open VG VG.AArch64 VG.Impl.Bignum.AArch64

/-- The 5-bit windows' selection of a table entry. -/
def crtSelect : Prog isa := WindowSelectVector.select 32 (seqs tabSelect32)

/-- `vg_rsa_crt_exp`, as `vg_rsa_private_crt_precomputed` calls it. -/
def crtExp : Prog isa :=
  expBody (WindowCall.call "vg_rsa_square_window5"
      (WindowShared.code (windowBody VG.Impl.Bignum.AArch64.ProductDispatch.mm crtSelect)))
    crtSelect VG.Impl.Bignum.AArch64.MulFixedCall.mm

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

end VG.Impl.Rsa.AArch64.WindowFive
