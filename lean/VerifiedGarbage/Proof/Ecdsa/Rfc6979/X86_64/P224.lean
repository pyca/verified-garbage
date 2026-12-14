module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedFns
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Scrub
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.TableSat
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P224.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.P224.Lit
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.OmegaLit
import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.TableSat
meta import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P224.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P224.Lit
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.OmegaLit
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb

/-!
# Deterministic ECDSA on x86-64: P-224

P-224 as the proof's curve (`p224`): scalars of 28 bytes in 4 words, the
order `n` of exactly 224 bits with `2^224 < 2 n`, and `vg_ecdsa_p224_sign`,
proven correct (given the group law, the comb's tables and the inversions'
soundness) and constant time against its contract (`coreK` at P-224's sizes,
which is `Proof.Ecdsa.X86_64.P224.signX86_64`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64

/-- `coreK` at P-224's sizes is `Proof.Ecdsa.X86_64.P224.signX86_64`. -/
theorem coreK_p224 : coreK Impl.Ecdsa.X86_64.p224 = Proof.Ecdsa.X86_64.P224.signX86_64 :=
  rfl

/-! ## The curve's blocks -/

theorem p224_blk : RfcT (cfgC Impl.Ecdsa.X86_64.p224 false 0) := by rfcT_decide


/-- The tests of the instructions of `signP224`: one walk of it, and one
match for each instruction (`Proof/Framework/X86_64/InstrBits.lean`). -/
theorem p224_bits : Impl.Ecdsa.X86_64.signP224.allInstrs (hasBits (bMx + bSp + bNs)) = true := by
  lit_decide

/-- P-224, with the group law `hL` (which checks the signed comb's tables) and
the inversions' soundness `hI`. -/
def p224 (hL : Weierstrass.Law Spec.P224.curve)
    (hI : Weierstrass.X86_64.InvSounds) : RfcCurve where
  E := Impl.Ecdsa.X86_64.p224
  inst := Spec.Ecdsa.P224.inst
  curve := rfl
  big := false
  sizes := ⟨.inl rfl, .inr ⟨rfl, .inl rfl⟩, Proof.Ecdsa.X86_64.P224.p224_nBits, by decide +kernel⟩
  n_lt := by decide +kernel
  sh := 0
  sh_eq := Proof.Ecdsa.X86_64.P224.p224_sh
  coreN := "vg_ecdsa_p224_sign_k"
  coreC := Impl.Ecdsa.X86_64.signP224
  coreX := by rw [coreK_p224]; exact coreX_of2 (fun s h hc => Proof.Ecdsa.X86_64.P224.sign_call_x86 hL hI s h hc)
  coreCT := by rw [coreK_p224]; exact coreCT_of Proof.Ecdsa.X86_64.P224.sign_ct
  coreNs := Code.noRsp_of_bits rfl p224_bits
  coreSp := Code.sp_of_bits rfl p224_bits
  coreMx := Code.noMx_of_bits rfl p224_bits
  coreD := by lit_decide
  blk := p224_blk


/-- `vg_ecdsa_p224_sign`, with the tables of `vs`. -/
theorem p224T_verified (hL : Weierstrass.Law Spec.P224.curve)
    (hI : Weierstrass.X86_64.InvSounds)
    (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_P224_HCOMB" ∉ Proof.HmacTable.X86_64.names vs ∧
      "VG_P224_HCOMB_TOP" ∉ Proof.HmacTable.X86_64.names vs) :
    Verified X86_64.target (signCodeT (p224 hL hI) Spec.Ecdsa.Rfc6979.Curves.p224.tries vs)
      (specK Spec.Ecdsa.Rfc6979.Curves.p224 Impl.Ecdsa.X86_64.p224.combConsts vs) := by
  have hsat := sat_two (T := Spec.Ecdsa.Rfc6979.Curves.p224) h.1 Proof.Ecdsa.X86_64.P224.satMem h.2.1 h.2.2 (by decide)
    (by rw [Proof.Ecdsa.X86_64.P224.p224W_length]; decide) (by rw [Proof.Ecdsa.X86_64.P224.p224TW_length]; decide)
    Proof.Ecdsa.X86_64.P224.satMem_held Proof.Ecdsa.X86_64.P224.satMem_heldT (by decide) rfl
  exact signT_verified ⟨rfl, by decide, by decide⟩ rfl h.1 hsat


/-! ## The function as emitted -/

theorem p224_stub (hL : Weierstrass.Law Spec.P224.curve) (hI : Weierstrass.X86_64.InvSounds) : SignStub (p224 hL hI) Spec.Ecdsa.Rfc6979.Curves.p224.tries := by
  dsimp only [SignStub, cfgS, cfgT, p224]; exact ⟨by lit_decide, by lit_decide⟩

/-- `vg_ecdsa_p224_sign`, with the tables of `vs`, as emitted (`Impl.Ecdsa.Rfc6979.X86_64.Fn.sign`), its
cleanup included, meets its contract in constant time and returns without secret residue. -/
theorem p224T_scrubbed (hL : Weierstrass.Law Spec.P224.curve) (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_P224_HCOMB" ∉ Proof.HmacTable.X86_64.names vs ∧
      "VG_P224_HCOMB_TOP" ∉ Proof.HmacTable.X86_64.names vs)
    (hu : ∀ w ∈ vs, Proof.HmacTable.X86_64.HmacUp w) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.Rfc6979.X86_64.Fn.sign (cfgT (p224 hL hI) Spec.Ecdsa.Rfc6979.Curves.p224.tries vs))
      (specK Spec.Ecdsa.Rfc6979.Curves.p224 Impl.Ecdsa.X86_64.p224.combConsts vs 8) 32 :=
  sign_scrubbed (api := Spec.Ecdsa.Rfc6979.Curves.p224SignApi)
    { tables := [("hmac", Proof.HmacTable.X86_64.tables vs)]
      code := signCodeT (p224 hL hI) Spec.Ecdsa.Rfc6979.Curves.p224.tries vs
      verified := p224T_verified hL hI vs h
      spSafe := signCode_sp _ _ _ }
    (signOut _ Impl.Ecdsa.X86_64.p224.combConsts _ _) rfl rfl hu (p224_stub hL hI)
    (hsf := by exact (VG.X86_64.Scrub.SaveFacts.of_sat rfl (by rw [VG.X86_64.Scrub.artAbi_ptrBits]; decide) (by dsimp only; decide)
      (sat_two (T := Spec.Ecdsa.Rfc6979.Curves.p224) h.1 Proof.Ecdsa.X86_64.P224.satMem h.2.1 h.2.2 (by decide) (by rw [Proof.Ecdsa.X86_64.P224.p224W_length]; decide) (by rw [Proof.Ecdsa.X86_64.P224.p224TW_length]; decide) Proof.Ecdsa.X86_64.P224.satMem_held Proof.Ecdsa.X86_64.P224.satMem_heldT (by decide) rfl (xs := 8))))

theorem p224T_spSafe (hL : Weierstrass.Law Spec.P224.curve) (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) :
    (Impl.Ecdsa.Rfc6979.X86_64.Fn.sign (cfgT (p224 hL hI) Spec.Ecdsa.Rfc6979.Curves.p224.tries vs)).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.withSave_spSafe _ (X86_64.Scrub.scrubKs_spSafe (signCode_sp _ _ _))

end VG.Proof.Ecdsa.Rfc6979.X86_64
