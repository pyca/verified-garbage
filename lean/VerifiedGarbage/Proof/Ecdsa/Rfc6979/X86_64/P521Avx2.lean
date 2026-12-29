module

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
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Shared
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Shared

/-!
# Deterministic ECDSA on x86-64: P-521 with AVX2

As `P521Adx.lean`, with `vg_ecdsa_p521_sign_k_avx2_noadx`, the same signature with
`[k]G` in vectors.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64

/-- The tests of the instructions of `signP521Avx2NoAdxS`. -/
theorem p521aN_bits : Impl.Ecdsa.X86_64.signP521Avx2NoAdxS.allInstrs (hasBits (bMx + bSp + bNs)) = true := by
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
  coreC := Impl.Ecdsa.X86_64.signP521Avx2NoAdxS
  coreX := by rw [coreK_p521s]; exact Proof.Ecdsa.X86_64.P521.NoAdx.sign_call_x86_avx2 hL hO hI
  coreCT := by rw [coreK_p521s]; exact Proof.Ecdsa.X86_64.P521.NoAdx.signS_ct_avx2 hL hO hI
  coreNs := Code.noRsp_of_bits rfl p521aN_bits
  coreSp := Code.sp_of_bits rfl p521aN_bits
  coreMx := Code.noMx_of_bits rfl p521aN_bits
  coreD := by lit_decide
  blk := p521s_blk

theorem p521aN_stub (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    Shared.Scrub.WrapStubV .avx (p521aN hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries := by
  dsimp only [Shared.Scrub.WrapStubV, cfgS, cfgT, p521aN]
  exact ⟨by lit_decide, by decide, by decide, by lit_decide⟩

/-- `vg_ecdsa_p521_sign_avx2` without ADX, with the tables of `vs`, as emitted (`Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.signAvx`), its
cleanup included, meets its contract in constant time and returns without secret residue. -/
theorem p521TaN_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_P521_HCOMB64" ∉ Proof.HmacTable.X86_64.names vs)
    (hu : ∀ w ∈ vs, Proof.HmacTable.X86_64.HmacUp w) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.signAvx (cfgT (p521aN hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries vs))
      (Shared.specKW (Spec.Ecdsa.Rfc6979.Curves.p521 Spec.EcKey.P521.wideScratchWords) Impl.Ecdsa.X86_64.p521s.combConsts vs (p521aN hL hO hI).coreN
        (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgT (p521aN hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries vs) + 16)) 32 :=
  Shared.Scrub.wrapTA_scrubbed (R := (p521aN hL hO hI)) (T := Spec.Ecdsa.Rfc6979.Curves.p521 Spec.EcKey.P521.wideScratchWords) ⟨rfl, by decide, by decide⟩ rfl h.1 (by decide)
    (fun k hk => Shared.sat_oneW (T := Spec.Ecdsa.Rfc6979.Curves.p521 Spec.EcKey.P521.wideScratchWords) h.1 Proof.Ecdsa.X86_64.P521.satMemS h.2 (by rw [Proof.Ecdsa.X86_64.P521.p521sW_length]; decide) Proof.Ecdsa.X86_64.P521.satMemS_held (by decide) rfl _ k hk) hu (p521aN_stub hL hO hI)

theorem p521TaN_spSafe (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) :
    (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.signAvx (cfgT (p521aN hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries vs)).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Shared.Scrub.wrapT_spSafe _ _ _ (by decide) .avx

end VG.Proof.Ecdsa.Rfc6979.X86_64
