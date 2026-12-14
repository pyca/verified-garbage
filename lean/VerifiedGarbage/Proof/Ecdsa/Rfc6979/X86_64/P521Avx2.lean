module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedFns
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.P521Adx
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAvx2
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitAvx2
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.P521Adx
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAvx2
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitAvx2
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# Deterministic ECDSA on x86-64: P-521 with AVX2

As `P521Adx.lean`, with `vg_ecdsa_p521_sign_k_avx2_noadx`, the same signature with
`[k]G` in vectors.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64

/-- The tests of the instructions of `signP521Avx2NoAdx`. -/
theorem p521aN_bits : Impl.Ecdsa.X86_64.signP521Avx2NoAdx.allInstrs (hasBits (bMx + bSp + bNs)) = true := by
  lit_decide

/-- P-521 with AVX2 but without ADX and the signed comb (`p521s`), with the
group law `hL`, its prime order `hO` and the inversions' soundness `hI`. -/
def p521aN (hL : Weierstrass.Law Spec.P521.curve)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) : RfcCurve where
  E := Impl.Ecdsa.X86_64.p521s
  inst := Spec.Ecdsa.P521.inst
  curve := rfl
  big := true
  sizes := ⟨rfl, rfl, Proof.Ecdsa.X86_64.P521.p521_nBits⟩
  n_lt := by decide +kernel
  sh := 7
  sh_eq := Proof.Ecdsa.X86_64.P521.p521s_sh
  coreN := "vg_ecdsa_p521_sign_k" ++ "_avx2_noadx"
  coreC := Impl.Ecdsa.X86_64.signP521Avx2NoAdx
  coreX := by rw [coreK_p521s]; exact coreX_of2 (Proof.Ecdsa.X86_64.P521.NoAdx.sign_call_x86_avx2 hL hO hI)
  coreCT := by rw [coreK_p521s]; exact coreCT_of Proof.Ecdsa.X86_64.P521.NoAdx.sign_ct_avx2
  coreNs := Code.noRsp_of_bits rfl p521aN_bits
  coreSp := Code.sp_of_bits rfl p521aN_bits
  coreMx := Code.noMx_of_bits rfl p521aN_bits
  coreD := by lit_decide
  blk := p521s_blk

/-- `vg_ecdsa_p521_sign_avx2` without ADX, with the tables of `vs`. -/
theorem p521TaN_verified (hL : Weierstrass.Law Spec.P521.curve)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds)
    (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_P521_HCOMB6" ∉ Proof.HmacTable.X86_64.names vs) :
    Verified X86_64.target (signCodeT (p521aN hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries vs)
      (specK Spec.Ecdsa.Rfc6979.Curves.p521 Impl.Ecdsa.X86_64.p521s.combConsts vs) := by
  have hsat := sat_one (T := Spec.Ecdsa.Rfc6979.Curves.p521) h.1 Proof.Ecdsa.X86_64.P521.satMemS h.2
    (by rw [Proof.Ecdsa.X86_64.P521.p521sW_length]; decide) Proof.Ecdsa.X86_64.P521.satMemS_held (by decide) rfl
  exact signT_verified ⟨rfl, by decide, by decide⟩ rfl h.1 hsat

theorem p521aN_stub (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) : SignStubA (p521aN hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries := by
  dsimp only [SignStubA, SignStubV, cfgS, cfgT, p521aN]; exact ⟨by lit_decide, by lit_decide⟩

/-- `vg_ecdsa_p521_sign_avx2` without ADX, with the tables of `vs`, as emitted (`Impl.Ecdsa.Rfc6979.X86_64.Fn.signAvx`), its
cleanup included, meets its contract in constant time and returns without secret residue. -/
theorem p521TaN_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_P521_HCOMB6" ∉ Proof.HmacTable.X86_64.names vs)
    (hu : ∀ w ∈ vs, Proof.HmacTable.X86_64.HmacUp w) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.Rfc6979.X86_64.Fn.signAvx (cfgT (p521aN hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries vs))
      (specK Spec.Ecdsa.Rfc6979.Curves.p521 Impl.Ecdsa.X86_64.p521s.combConsts vs 8) 32 :=
  signAvx_scrubbed (api := Spec.Ecdsa.Rfc6979.Curves.p521SignApi)
    { tables := [("hmac", Proof.HmacTable.X86_64.tables vs)]
      code := signCodeT (p521aN hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries vs
      verified := p521TaN_verified hL hO hI vs h
      spSafe := signCode_sp _ _ _ }
    (signOut _ Impl.Ecdsa.X86_64.p521s.combConsts _ _) rfl rfl hu (p521aN_stub hL hO hI)
    (hsf := by exact (VG.X86_64.Scrub.SaveFacts.of_sat rfl (by rw [VG.X86_64.Scrub.artAbi_ptrBits]; decide) (by dsimp only; decide)
      (sat_one (T := Spec.Ecdsa.Rfc6979.Curves.p521) h.1 Proof.Ecdsa.X86_64.P521.satMemS h.2 (by rw [Proof.Ecdsa.X86_64.P521.p521sW_length]; decide) Proof.Ecdsa.X86_64.P521.satMemS_held (by decide) rfl (xs := 8))))

theorem p521TaN_spSafe (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) :
    (Impl.Ecdsa.Rfc6979.X86_64.Fn.signAvx (cfgT (p521aN hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries vs)).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.withSave_spSafe _ (X86_64.Scrub.scrubKs_spSafe (signCode_sp _ _ _))

end VG.Proof.Ecdsa.Rfc6979.X86_64
