module

import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Scrub
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.TableSat
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
public import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP256r1.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP256r1.Lit
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.OmegaLit
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.TableSat
meta import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP256r1.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP256r1.Lit
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.OmegaLit
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Shared
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Shared

/-!
# Deterministic ECDSA on x86-64: brainpoolP256r1

brainpoolp256r1 as the proof's curve (`brainpoolp256r1`): scalars of 32 bytes in 4 words, the
order `n` of exactly 256 bits with `2^256 < 2 n`, and `vg_ecdsa_brainpoolp256r1_sign`,
proven correct (given the group law and the inversions'
soundness) and constant time against its contract (`coreK` at brainpoolP256r1's sizes,
which is `Proof.Ecdsa.X86_64.BrainpoolP256r1.signX86_64`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64
open VG.Proof.Ecdsa.X86_64.BrainpoolP256r1 (brainpoolp256r1W brainpoolp256r1W_length brainpoolp256r1TW_length brainpoolp256r1SatMem brainpoolp256r1SatMem_held
  brainpoolp256r1SatMem_heldT)

theorem coreK_brainpoolp256r1 : coreK Impl.Ecdsa.X86_64.brainpoolp256r1S = Proof.Ecdsa.X86_64.BrainpoolP256r1.signX86_64 :=
  rfl

/-! ## The curve's blocks -/

theorem brainpoolp256r1_blk : RfcT (cfgC Impl.Ecdsa.X86_64.brainpoolp256r1S false 0) := by rfcT_decide

/-- The tests of the instructions of `signBrainpoolP256r1`: one walk of it, and one
match for each instruction (`Proof/Framework/X86_64/InstrBits.lean`). -/
theorem brainpoolp256r1_bits : Impl.Ecdsa.X86_64.signBrainpoolP256r1S.allInstrs (hasBits (bMx + bSp + bNs)) = true := by
  lit_decide

/-- brainpoolp256r1, with the group law `hL` and the inversions'
soundness `hI`. -/
def brainpoolp256r1 (hL : Weierstrass.Law Spec.BrainpoolP256r1.curve)
    (hI : Weierstrass.X86_64.InvSounds) : RfcCurve where
  E := Impl.Ecdsa.X86_64.brainpoolp256r1S
  inst := Spec.Ecdsa.BrainpoolP256r1.inst
  curve := rfl
  big := false
  sizes := ⟨.inl rfl, .inl rfl, Proof.Ecdsa.X86_64.BrainpoolP256r1.brainpoolp256r1_nBits, by decide +kernel⟩
  n_lt := by decide +kernel
  sh := 0
  sh_eq := Proof.Ecdsa.X86_64.BrainpoolP256r1.brainpoolp256r1_sh
  coreN := "vg_ecdsa_brainpoolp256r1_sign_k"
  coreC := Impl.Ecdsa.X86_64.signBrainpoolP256r1S
  coreX := by rw [coreK_brainpoolp256r1]; exact coreX_of2 (fun s h hc => Proof.Ecdsa.X86_64.BrainpoolP256r1.sign_call_x86 hL hI s h hc)
  coreCT := by rw [coreK_brainpoolp256r1]; exact coreCT_of2 (Proof.Ecdsa.X86_64.BrainpoolP256r1.signS_ct hL hI)
  coreNs := Code.noRsp_of_bits rfl brainpoolp256r1_bits
  coreSp := Code.sp_of_bits rfl brainpoolp256r1_bits
  coreMx := Code.noMx_of_bits rfl brainpoolp256r1_bits
  coreD := by lit_decide
  blk := brainpoolp256r1_blk

/-! ## The function as emitted -/

theorem brainpoolp256r1_stub (hL : Weierstrass.Law Spec.BrainpoolP256r1.curve) (hI : Weierstrass.X86_64.InvSounds) :
    Shared.Scrub.WrapStub (brainpoolp256r1 hL hI) Spec.Ecdsa.Rfc6979.Curves.brainpoolp256r1.tries := by
  dsimp only [Shared.Scrub.WrapStub, cfgS, cfgT, brainpoolp256r1]
  exact ⟨by lit_decide, by decide, by decide, by lit_decide⟩

/-- `vg_ecdsa_brainpoolp256r1_sign`, with the tables of `vs`, as emitted (`Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign`), its
cleanup included, meets its contract in constant time and returns without secret residue. -/
theorem brainpoolp256r1T_scrubbed (hL : Weierstrass.Law Spec.BrainpoolP256r1.curve) (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_BRAINPOOLP256R1_COMB" ∉ Proof.HmacTable.X86_64.names vs ∧
      "VG_BRAINPOOLP256R1_COMB_TOP" ∉ Proof.HmacTable.X86_64.names vs)
    (hu : ∀ w ∈ vs, Proof.HmacTable.X86_64.HmacUp w) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign (cfgT (brainpoolp256r1 hL hI) Spec.Ecdsa.Rfc6979.Curves.brainpoolp256r1.tries vs))
      (Shared.specKW Spec.Ecdsa.Rfc6979.Curves.brainpoolp256r1 Impl.Ecdsa.X86_64.brainpoolp256r1S.combConsts vs (brainpoolp256r1 hL hI).coreN
        (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgT (brainpoolp256r1 hL hI) Spec.Ecdsa.Rfc6979.Curves.brainpoolp256r1.tries vs) + 16)) 32 :=
  Shared.Scrub.wrapT_scrubbed (R := (brainpoolp256r1 hL hI)) (T := Spec.Ecdsa.Rfc6979.Curves.brainpoolp256r1) ⟨rfl, by decide, by decide⟩ rfl h.1 (by decide)
    (fun k hk => Shared.sat_twoW (T := Spec.Ecdsa.Rfc6979.Curves.brainpoolp256r1) h.1 brainpoolp256r1SatMem h.2.1 h.2.2 (by decide) (by rw [brainpoolp256r1W_length]; decide) (by rw [brainpoolp256r1TW_length]; decide) brainpoolp256r1SatMem_held brainpoolp256r1SatMem_heldT (by decide) rfl _ k hk) hu (brainpoolp256r1_stub hL hI)

theorem brainpoolp256r1T_spSafe (hL : Weierstrass.Law Spec.BrainpoolP256r1.curve) (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) :
    (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign (cfgT (brainpoolp256r1 hL hI) Spec.Ecdsa.Rfc6979.Curves.brainpoolp256r1.tries vs)).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Shared.Scrub.wrapT_spSafe _ _ _ (by decide) .sse

end VG.Proof.Ecdsa.Rfc6979.X86_64
