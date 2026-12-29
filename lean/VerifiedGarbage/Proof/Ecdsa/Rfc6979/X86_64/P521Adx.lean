module

import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Scrub
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.TableSat
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitAdx
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Lit
import VerifiedGarbage.Proof.Framework.OmegaLit
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.TableSat
meta import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitAdx
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Lit
meta import VerifiedGarbage.Proof.Framework.OmegaLit
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Shared
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Shared

/-! ### `Ecdsa.Rfc6979.X86_64.P521`, which only this module used -/

section

/-!
# Deterministic ECDSA on x86-64: P-521

P-521 as the proof's curve (`p521`): scalars of 9 words and 66 bytes, longer
than any hash function's output (`big`), the order `n` of 521 bits, so that
the signature drops 7 bits of a 66-byte digest, and `vg_ecdsa_p521_sign`,
proven correct (given the group law and the comb's tables) and constant time
against its contract (`coreK` at P-521's sizes, which is
`Proof.Ecdsa.X86_64.P521.signX86_64`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64

/-- `coreK` of `p521s`, whose `[k]G` is by the signed comb, is
`Proof.Ecdsa.X86_64.P521.signX86_64S`. -/
theorem coreK_p521s : coreK Impl.Ecdsa.X86_64.p521s = Proof.Ecdsa.X86_64.P521.signX86_64S := by
  simp only [coreK, TblsOk, Proof.Ecdsa.X86_64.P521.p521s_combConsts, Proof.Ecdsa.X86_64.P521.p521s_constRegions,
    Abi.constsHeld, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, Proof.Ecdsa.X86_64.P521.signX86_64S, Proof.Ecdsa.X86_64.P521.TblHeldS]
  rfl

/-! ## The curve's blocks -/

/-- The tests of the instructions of `signP521S`: one walk of it, and one
match for each instruction (`Proof/Framework/X86_64/InstrBits.lean`). -/
theorem p521_bits : Impl.Ecdsa.X86_64.signP521S.allInstrs (hasBits (bMx + bSp + bNs)) = true := by
  lit_decide

theorem p521s_blk : RfcT (cfgC Impl.Ecdsa.X86_64.p521s true 7) := by rfcT_decide

/-- P-521 with the signed comb (`p521s`), with the group law `hL`, its prime
order `hO` and the inversions' soundness `hI`. -/
def p521 (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) : RfcCurve where
  E := Impl.Ecdsa.X86_64.p521s
  inst := Spec.Ecdsa.P521.inst
  curve := rfl
  big := true
  sizes := ⟨rfl, rfl, Proof.Ecdsa.X86_64.P521.p521_nBits⟩
  n_lt := by decide +kernel
  sh := 7
  sh_eq := Proof.Ecdsa.X86_64.P521.p521s_sh
  coreN := "vg_ecdsa_p521_sign_k"
  coreC := Impl.Ecdsa.X86_64.signP521S
  coreX := by rw [coreK_p521s]; exact Proof.Ecdsa.X86_64.P521.sign_call_x86 hL hO hI
  coreCT := by rw [coreK_p521s]; exact Proof.Ecdsa.X86_64.P521.signS_ct hL hO hI
  coreNs := Code.noRsp_of_bits rfl p521_bits
  coreSp := Code.sp_of_bits rfl p521_bits
  coreMx := Code.noMx_of_bits rfl p521_bits
  coreD := by lit_decide
  blk := p521s_blk

end VG.Proof.Ecdsa.Rfc6979.X86_64

end

end

/-!
# Deterministic ECDSA on x86-64: P-521 with BMI2 and ADX

As `P521.lean`, with `vg_ecdsa_p521_sign_adx` (`p521x`, P-521 multiplying
modulo `p` with BMI2 and ADX), proven correct and constant time against the
same contract; `p521Of` is either.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64

/-! ## The function as emitted -/

theorem p521_stub (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    Shared.Scrub.WrapStub (p521 hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries := by
  dsimp only [Shared.Scrub.WrapStub, cfgS, cfgT, p521]
  exact ⟨by lit_decide, by decide, by decide, by lit_decide⟩

/-- `vg_ecdsa_p521_sign`, with the tables of `vs`, as emitted (`Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign`), its
cleanup included, meets its contract in constant time and returns without secret residue. -/
theorem p521T_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash)
    (h : OK vs ∧ "VG_P521_HCOMB64" ∉ Proof.HmacTable.X86_64.names vs)
    (hu : ∀ w ∈ vs, Proof.HmacTable.X86_64.HmacUp w) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign (cfgT (p521 hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries vs))
      (Shared.specKW (Spec.Ecdsa.Rfc6979.Curves.p521 Spec.EcKey.P521.wideScratchWords) Impl.Ecdsa.X86_64.p521s.combConsts vs (p521 hL hO hI).coreN
        (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgT (p521 hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries vs) + 16)) 32 :=
  Shared.Scrub.wrapT_scrubbed (R := (p521 hL hO hI)) (T := Spec.Ecdsa.Rfc6979.Curves.p521 Spec.EcKey.P521.wideScratchWords) ⟨rfl, by decide, by decide⟩ rfl h.1 (by decide)
    (fun k hk => Shared.sat_oneW (T := Spec.Ecdsa.Rfc6979.Curves.p521 Spec.EcKey.P521.wideScratchWords) h.1 Proof.Ecdsa.X86_64.P521.satMemS h.2 (by rw [Proof.Ecdsa.X86_64.P521.p521sW_length]; decide) Proof.Ecdsa.X86_64.P521.satMemS_held (by decide) rfl _ k hk) hu (p521_stub hL hO hI)

theorem p521T_spSafe (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) :
    (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign (cfgT (p521 hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries vs)).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Shared.Scrub.wrapT_spSafe _ _ _ (by decide) .sse

end VG.Proof.Ecdsa.Rfc6979.X86_64
