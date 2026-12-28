module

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
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Shared
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Shared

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

/-- `coreK` of `p384xs`, whose `[k]G` is by the comb of eight lanes, is
`Proof.Ecdsa.X86_64.P384.signX86_64S8`. -/
theorem coreK_p384xs : coreK Impl.Ecdsa.X86_64.p384xs 6784 = Proof.Ecdsa.X86_64.P384.signX86_64S8 := by
  simp only [coreK, TblsOk, Proof.Ecdsa.X86_64.P384.p384xs_combConsts, Proof.Ecdsa.X86_64.P384.p384xs_C,
    Abi.constRegions_cons, Abi.constRegions_nil]
  simp only [Abi.constsHeld, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, Proof.Ecdsa.X86_64.P384.signX86_64S8, Proof.Ecdsa.X86_64.P384.TblHeld8]
  rfl

/-- P-384 with AVX512_IFMA and the comb of eight lanes (`p384xs`), with the group
law `hL`, its prime order `hO` and the inversions' soundness `hI`. -/
def p384i (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) : RfcCurve where
  E := Impl.Ecdsa.X86_64.p384xs
  inst := Spec.Ecdsa.P384.inst
  curve := rfl
  big := false
  scr := 6784
  scrW := 848
  sizes := ⟨.inr (.inl rfl), .inl rfl, p384_nBits, by decide +kernel⟩
  n_lt := by decide +kernel
  sh := 0
  sh_eq := by rw [show Impl.Ecdsa.X86_64.p384xs.sh = Impl.Ecdsa.X86_64.p384.sh from rfl]; exact Proof.Ecdsa.X86_64.P384.p384_sh
  coreN := "vg_ecdsa_p384_sign_k" ++ "_ifma"
  coreC := Impl.Ecdsa.X86_64.signP384Ifma
  coreX := by rw [coreK_p384xs]; exact Proof.Ecdsa.X86_64.P384.sign_call_x86_ifma hL hO hI hII
  coreCT := by rw [coreK_p384xs]; exact coreCT_of Proof.Ecdsa.X86_64.P384.sign_ct_ifma
  coreNs := Code.noRsp_of_bits rfl p384i_bits
  coreSp := Code.sp_of_bits rfl p384i_bits
  coreMx := Code.noMx_of_bits rfl p384i_bits
  coreD := by lit_decide
  blk := by exact p384_blk

theorem p384i_stub (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) :
    Shared.Scrub.WrapStubV .evex (p384i hL hO hI hII) Spec.Ecdsa.Rfc6979.Curves.p384Mid.tries := by
  dsimp only [Shared.Scrub.WrapStubV, cfgS, cfgT, p384i]
  exact ⟨by lit_decide, by decide, by decide, by lit_decide⟩

/-- `vg_ecdsa_p384_sign_ifma`, with the tables of `vs`, as emitted (`Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.signEvex`), its
cleanup included, meets its contract in constant time and returns without secret residue. -/
theorem p384Ti_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_P384_HCOMB64" ∉ Proof.HmacTable.X86_64.names vs ∧ "VG_P384_COMB_IFMA" ∉ Proof.HmacTable.X86_64.names vs)
    (hu : ∀ w ∈ vs, Proof.HmacTable.X86_64.HmacUp w) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.signEvex (cfgT (p384i hL hO hI hII) Spec.Ecdsa.Rfc6979.Curves.p384Mid.tries vs))
      (Shared.specKW Spec.Ecdsa.Rfc6979.Curves.p384Mid Impl.Ecdsa.X86_64.p384xs.combConsts vs (p384i hL hO hI hII).coreN
        (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgT (p384i hL hO hI hII) Spec.Ecdsa.Rfc6979.Curves.p384Mid.tries vs) + 16)) 32 :=
  Shared.Scrub.wrapTE_scrubbed (R := (p384i hL hO hI hII)) (T := Spec.Ecdsa.Rfc6979.Curves.p384Mid) ⟨rfl, by decide, by decide⟩ rfl h.1 (by decide)
    (fun k hk => Shared.sat_twoW (T := Spec.Ecdsa.Rfc6979.Curves.p384Mid) h.1 Proof.Ecdsa.X86_64.P384.satMem8 h.2.1 h.2.2 (by decide)
      (by rw [Proof.Ecdsa.X86_64.P384.p384x8W_length]; decide) (by rw [Proof.Ecdsa.X86_64.P384.p384cW_length]; decide)
      Proof.Ecdsa.X86_64.P384.satMem8_held Proof.Ecdsa.X86_64.P384.satMem8_heldC (by decide) rfl _ k hk) hu (p384i_stub hL hO hI hII)

theorem p384Ti_spSafe (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) :
    (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.signEvex (cfgT (p384i hL hO hI hII) Spec.Ecdsa.Rfc6979.Curves.p384Mid.tries vs)).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Shared.Scrub.wrapT_spSafe _ _ _ (by decide) .evex

end VG.Proof.Ecdsa.Rfc6979.X86_64
