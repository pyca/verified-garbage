module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedFns
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.P384Adx
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAvx2
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitAvx2
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.P384Adx
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAvx2
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitAvx2
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# Deterministic ECDSA on x86-64: P-384 with AVX2

As `P384Adx.lean`, with `vg_ecdsa_p384_sign_k_avx2_noadx`, the same signature with
`[k]G` in vectors.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64

/-- The tests of the instructions of `signP384Avx2NoAdx`. -/
theorem p384aN_bits : Impl.Ecdsa.X86_64.signP384Avx2NoAdx.allInstrs (hasBits (bMx + bSp + bNs)) = true := by
  lit_decide

/-- P-384 with AVX2 but without ADX, with the signed comb (`p384s`), the group law `hL`,
its prime order `hO` and the inversions' soundness `hI`. -/
def p384aN (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) : RfcCurve where
  E := Impl.Ecdsa.X86_64.p384s
  inst := Spec.Ecdsa.P384.inst
  curve := rfl
  big := false
  sizes := ⟨.inr (.inl rfl), .inl rfl, p384_nBits, by decide +kernel⟩
  n_lt := by decide +kernel
  sh := 0
  sh_eq := Proof.Ecdsa.X86_64.P384.p384_sh
  xs := 8
  coreN := "vg_ecdsa_p384_sign_k" ++ "_avx2_noadx"
  coreC := Impl.Ecdsa.X86_64.signP384Avx2NoAdx
  coreX := by rw [coreK_p384s]; exact Proof.Ecdsa.X86_64.P384.NoAdx.sign_call_x86_avx2 hL hO hI
  coreCT := by rw [coreK_p384s]; exact coreCT_of Proof.Ecdsa.X86_64.P384.NoAdx.sign_ct_avx2
  coreNs := Code.noRsp_of_bits rfl p384aN_bits
  coreSp := Code.sp_of_bits rfl p384aN_bits
  coreMx := Code.noMx_of_bits rfl p384aN_bits
  coreD := by lit_decide
  blk := by exact p384_blk

/-- `vg_ecdsa_p384_sign_avx2` without ADX, with the tables of `vs`. -/
theorem p384TaN_verified (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds)
    (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_P384_HCOMB64" ∉ Proof.HmacTable.X86_64.names vs) :
    Verified X86_64.target (signCodeT (p384aN hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries vs)
      (specK Spec.Ecdsa.Rfc6979.Curves.p384 Impl.Ecdsa.X86_64.p384s.combConsts vs 8) := by
  have hsat := sat_one (T := Spec.Ecdsa.Rfc6979.Curves.p384) h.1 Proof.Ecdsa.X86_64.P384.satMemS h.2
    (by rw [Proof.Ecdsa.X86_64.P384.p384sW_length]; decide) Proof.Ecdsa.X86_64.P384.satMemS_held (by decide) rfl 8
  exact signT_verified ⟨rfl, by decide, by decide⟩ rfl h.1 hsat

theorem p384aN_stub (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) : SignStubA (p384aN hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries := by
  dsimp only [SignStubA, SignStubV, cfgS, cfgT, p384aN]; exact ⟨by lit_decide, by lit_decide⟩

/-- `vg_ecdsa_p384_sign_avx2` without ADX, with the tables of `vs`, as emitted (`Impl.Ecdsa.Rfc6979.X86_64.Fn.signAvx`), its
cleanup included, meets its contract in constant time and returns without secret residue. -/
theorem p384TaN_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_P384_HCOMB64" ∉ Proof.HmacTable.X86_64.names vs)
    (hu : ∀ w ∈ vs, Proof.HmacTable.X86_64.HmacUp w) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.Rfc6979.X86_64.Fn.signAvx (cfgT (p384aN hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries vs))
      (specK Spec.Ecdsa.Rfc6979.Curves.p384 Impl.Ecdsa.X86_64.p384s.combConsts vs 16) 32 :=
  signAvx_scrubbed (api := Spec.Ecdsa.Rfc6979.Curves.p384SignApi)
    { tables := [("hmac", Proof.HmacTable.X86_64.tables vs)]
      code := signCodeT (p384aN hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries vs
      verified := p384TaN_verified hL hO hI vs h
      spSafe := signCode_sp _ _ _ }
    (signOut _ Impl.Ecdsa.X86_64.p384s.combConsts _ _) rfl rfl hu (p384aN_stub hL hO hI)
    (hsf := by exact (VG.X86_64.Scrub.SaveFacts.of_sat rfl (by rw [VG.X86_64.Scrub.artAbi_ptrBits]; decide) (by dsimp only; decide)
      (sat_one (T := Spec.Ecdsa.Rfc6979.Curves.p384) h.1 Proof.Ecdsa.X86_64.P384.satMemS h.2 (by rw [Proof.Ecdsa.X86_64.P384.p384sW_length]; decide) Proof.Ecdsa.X86_64.P384.satMemS_held (by decide) rfl (xs := 16))))

theorem p384TaN_spSafe (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) :
    (Impl.Ecdsa.Rfc6979.X86_64.Fn.signAvx (cfgT (p384aN hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries vs)).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.withSave_spSafe _ (X86_64.Scrub.scrubKs_spSafe (signCode_sp _ _ _))

end VG.Proof.Ecdsa.Rfc6979.X86_64
