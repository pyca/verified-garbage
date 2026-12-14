module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedFns
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.P384Adx
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedIfma
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitIfma
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.P384Adx
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedIfma
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitIfma
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# Deterministic ECDSA on x86-64: P-384 with AVX512_IFMA

As `P384Adx.lean`, with `vg_ecdsa_p384_sign_k_ifma`, the same signature with
`[k]G` in vectors.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64

/-- The tests of the instructions of `signP384Ifma`. -/
theorem p384i_bits : Impl.Ecdsa.X86_64.signP384Ifma.allInstrs (hasBits (bMx + bSp + bNs)) = true := by
  lit_decide

/-- `coreK` of `p384xs`, whose `[k]G` is by the signed comb, is
`Proof.Ecdsa.X86_64.P384.signX86_64S`. -/
theorem coreK_p384xs : coreK Impl.Ecdsa.X86_64.p384xs = Proof.Ecdsa.X86_64.P384.signX86_64S := by
  simp only [coreK, TblsOk, Proof.Ecdsa.X86_64.P384.p384xs_combConsts, Proof.Ecdsa.X86_64.P384.p384xs_C,
    Abi.constRegions_cons, Abi.constRegions_nil, Sig.forall_mem_const_single]
  simp only [Abi.constsHeld, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, Proof.Ecdsa.X86_64.P384.signX86_64S, Proof.Ecdsa.X86_64.P384.TblHeldS]
  rfl

/-- P-384 with AVX512_IFMA and the signed comb (`p384xs`), with the group
law `hL`, its prime order `hO` and the inversions' soundness `hI`. -/
def p384i (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) : RfcCurve where
  E := Impl.Ecdsa.X86_64.p384xs
  inst := Spec.Ecdsa.P384.inst
  curve := rfl
  big := false
  sizes := ⟨.inr (.inl rfl), .inl rfl, p384_nBits, by decide +kernel⟩
  n_lt := by decide +kernel
  sh := 0
  sh_eq := by rw [show Impl.Ecdsa.X86_64.p384xs.sh = Impl.Ecdsa.X86_64.p384.sh from rfl]; exact Proof.Ecdsa.X86_64.P384.p384_sh
  coreN := "vg_ecdsa_p384_sign_k" ++ "_ifma"
  coreC := Impl.Ecdsa.X86_64.signP384Ifma
  coreX := by rw [coreK_p384xs]; exact coreX_of2 (Proof.Ecdsa.X86_64.P384.sign_call_x86_ifma hL hO hI)
  coreCT := by rw [coreK_p384xs]; exact coreCT_of Proof.Ecdsa.X86_64.P384.sign_ct_ifma
  coreNs := Code.noRsp_of_bits rfl p384i_bits
  coreSp := Code.sp_of_bits rfl p384i_bits
  coreMx := Code.noMx_of_bits rfl p384i_bits
  coreD := by lit_decide
  blk := by exact p384_blk

/-- `vg_ecdsa_p384_sign_ifma`, with the tables of `vs`. -/
theorem p384Ti_verified (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds)
    (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_P384_HCOMB64" ∉ Proof.HmacTable.X86_64.names vs) :
    Verified X86_64.target (signCodeT (p384i hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries vs)
      (specK Spec.Ecdsa.Rfc6979.Curves.p384 Impl.Ecdsa.X86_64.p384s.combConsts vs) := by
  have hsat := sat_one (T := Spec.Ecdsa.Rfc6979.Curves.p384) h.1 Proof.Ecdsa.X86_64.P384.satMemS h.2
    (by rw [Proof.Ecdsa.X86_64.P384.p384sW_length]; decide) Proof.Ecdsa.X86_64.P384.satMemS_held (by decide) rfl
  exact signT_verified ⟨rfl, by decide, by decide⟩ rfl h.1 hsat

theorem p384i_stub (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) : SignStubE (p384i hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries := by
  dsimp only [SignStubE, SignStubV, cfgS, cfgT, p384i]; exact ⟨by lit_decide, by lit_decide⟩

/-- `vg_ecdsa_p384_sign_ifma`, with the tables of `vs`, as emitted (`Impl.Ecdsa.Rfc6979.X86_64.Fn.signEvex`), its
cleanup included, meets its contract in constant time and returns without secret residue. -/
theorem p384Ti_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_P384_HCOMB64" ∉ Proof.HmacTable.X86_64.names vs)
    (hu : ∀ w ∈ vs, Proof.HmacTable.X86_64.HmacUp w) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.Rfc6979.X86_64.Fn.signEvex (cfgT (p384i hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries vs))
      (specK Spec.Ecdsa.Rfc6979.Curves.p384 Impl.Ecdsa.X86_64.p384s.combConsts vs 8) 32 :=
  signEvex_scrubbed (api := Spec.Ecdsa.Rfc6979.Curves.p384SignApi)
    { tables := [("hmac", Proof.HmacTable.X86_64.tables vs)]
      code := signCodeT (p384i hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries vs
      verified := p384Ti_verified hL hO hI vs h
      spSafe := signCode_sp _ _ _ }
    (signOut _ Impl.Ecdsa.X86_64.p384s.combConsts _ _) rfl rfl hu (p384i_stub hL hO hI)
    (hsf := by exact (VG.X86_64.Scrub.SaveFacts.of_sat rfl (by rw [VG.X86_64.Scrub.artAbi_ptrBits]; decide) (by dsimp only; decide)
      (sat_one (T := Spec.Ecdsa.Rfc6979.Curves.p384) h.1 Proof.Ecdsa.X86_64.P384.satMemS h.2 (by rw [Proof.Ecdsa.X86_64.P384.p384sW_length]; decide) Proof.Ecdsa.X86_64.P384.satMemS_held (by decide) rfl (xs := 8))))

theorem p384Ti_spSafe (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) :
    (Impl.Ecdsa.Rfc6979.X86_64.Fn.signEvex (cfgT (p384i hL hO hI) Spec.Ecdsa.Rfc6979.Curves.p384.tries vs)).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.withSave_spSafe _ (X86_64.Scrub.scrubKs_spSafe (signCode_sp _ _ _))

end VG.Proof.Ecdsa.Rfc6979.X86_64
