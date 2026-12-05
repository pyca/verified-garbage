module

public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.P521Adx
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedIfma
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitIfma
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.P521Adx
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedIfma
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitIfma
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# Deterministic ECDSA on x86-64: P-521 with AVX512_IFMA

As `P521Adx.lean`, with `vg_ecdsa_p521_sign_k_ifma`, the same signature with
`[k]G` in vectors.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64

/-- The tests of the instructions of `signP521Ifma`. -/
theorem p521i_bits : Impl.Ecdsa.X86_64.signP521Ifma.allInstrs (hasBits (bMx + bSp + bNs)) = true := by
  lit_decide

/-- P-521 with AVX512_IFMA, with the group law `hL`, the comb's tables `hT`
and the inversions' soundness `hI`. -/
def p521i (hL : Weierstrass.Law Spec.P521.curve)
    (hT : Weierstrass.CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start)
    (hI : Weierstrass.X86_64.InvSounds) : RfcCurve where
  E := Impl.Ecdsa.X86_64.p521x
  inst := Spec.Ecdsa.P521.inst
  curve := rfl
  big := true
  sizes := ⟨rfl, rfl, Proof.Ecdsa.X86_64.P521.p521_nBits⟩
  n_lt := by decide +kernel
  sh := 7
  sh_eq := Proof.Ecdsa.X86_64.P521.p521x_sh
  coreN := "vg_ecdsa_p521_sign_k" ++ "_ifma"
  coreC := Impl.Ecdsa.X86_64.signP521Ifma
  coreX := by rw [coreK_p521x]; exact Proof.Ecdsa.X86_64.P521.sign_call_x86_ifma hL hT hI
  coreCT := by rw [coreK_p521x]; exact Proof.Ecdsa.X86_64.P521.sign_ct_ifma
  coreNs := Code.noRsp_of_bits rfl p521i_bits
  coreSp := Code.sp_of_bits rfl p521i_bits
  coreMx := Code.noMx_of_bits rfl p521i_bits
  coreD := by lit_decide
  blk := by exact p521_blk

/-- `vg_ecdsa_p521_sign_ifma`, with the tables of `vs`. -/
theorem p521Ti_verified (hL : Weierstrass.Law Spec.P521.curve)
    (hT : Weierstrass.CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start)
    (hI : Weierstrass.X86_64.InvSounds)
    (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_P521_COMB" ∉ Proof.HmacTable.X86_64.names vs) :
    Verified X86_64.target (signCodeT (p521i hL hT hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries vs)
      (specK Spec.Ecdsa.Rfc6979.Curves.p521 Impl.Ecdsa.X86_64.p521.combConsts vs) := by
  have hsat := sat_one (T := Spec.Ecdsa.Rfc6979.Curves.p521) h.1 Proof.Ecdsa.X86_64.P521.satMem h.2
    (by rw [Proof.Ecdsa.X86_64.P521.p521W_length]; decide) Proof.Ecdsa.X86_64.P521.satMem_held (by decide) rfl
  exact signT_verified ⟨rfl, by decide, by decide⟩ rfl h.1 hsat

theorem p521i_stub (hL : Weierstrass.Law Spec.P521.curve) (hT : Weierstrass.CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start)
    (hI : Weierstrass.X86_64.InvSounds) : SignStubE (p521i hL hT hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries := by
  dsimp only [SignStubE, SignStubV, cfgS, cfgT, p521i]; exact ⟨by lit_decide, by lit_decide⟩

/-- `vg_ecdsa_p521_sign_ifma`, with the tables of `vs`, as emitted (`Impl.Ecdsa.Rfc6979.X86_64.Fn.signEvex`), its
cleanup included, meets its contract in constant time and returns without secret residue. -/
theorem p521Ti_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hT : Weierstrass.CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start)
    (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_P521_COMB" ∉ Proof.HmacTable.X86_64.names vs)
    (hu : ∀ w ∈ vs, Proof.HmacTable.X86_64.HmacUp w) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.Rfc6979.X86_64.Fn.signEvex (cfgT (p521i hL hT hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries vs))
      (specK Spec.Ecdsa.Rfc6979.Curves.p521 Impl.Ecdsa.X86_64.p521.combConsts vs) 32 :=
  signEvex_scrubbed (api := Spec.Ecdsa.Rfc6979.Curves.p521SignApi)
    { tables := [("hmac", Proof.HmacTable.X86_64.tables vs)]
      code := signCodeT (p521i hL hT hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries vs
      verified := p521Ti_verified hL hT hI vs h
      spSafe := signCode_sp _ _ _ }
    (signOut _ Impl.Ecdsa.X86_64.p521.combConsts _ _) rfl rfl hu (p521i_stub hL hT hI)

theorem p521Ti_spSafe (hL : Weierstrass.Law Spec.P521.curve) (hT : Weierstrass.CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start)
    (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) :
    (Impl.Ecdsa.Rfc6979.X86_64.Fn.signEvex (cfgT (p521i hL hT hI) Spec.Ecdsa.Rfc6979.Curves.p521.tries vs)).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe (signCode_sp _ _ _)

end VG.Proof.Ecdsa.Rfc6979.X86_64
