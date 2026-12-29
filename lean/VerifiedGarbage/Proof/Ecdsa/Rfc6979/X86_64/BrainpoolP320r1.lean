module

import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Scrub
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.TableSat
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
public import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.Lit
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.OmegaLit
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.Weierstrass.TCombWords
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.TableSat
meta import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.BrainpoolP320r1.Lit
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.OmegaLit
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Shared
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Shared

/-!
# Deterministic ECDSA on x86-64: brainpoolP320r1

brainpoolp320r1 as the proof's curve (`brainpoolp320r1`): scalars of 40 bytes in 5 words, the
order `n` of exactly 320 bits with `2^320 < 2 n`, and `vg_ecdsa_brainpoolp320r1_sign`,
proven correct (given the group law and the inversions'
soundness) and constant time against its contract (`coreK` at brainpoolP320r1's sizes,
which is `Proof.Ecdsa.X86_64.BrainpoolP320r1.signX86_64`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64
open VG.Proof.Ecdsa.X86_64.BrainpoolP320r1 (brainpoolp320r1W brainpoolp320r1W_length brainpoolp320r1TW_length brainpoolp320r1SatMem brainpoolp320r1SatMem_held
  brainpoolp320r1SatMem_heldT)

theorem coreK_brainpoolp320r1 : coreK Impl.Ecdsa.X86_64.brainpoolp320r1S = Proof.Ecdsa.X86_64.BrainpoolP320r1.signX86_64 :=
  rfl

/-! ## The curve's blocks -/

theorem brainpoolp320r1_blk : RfcT (cfgC Impl.Ecdsa.X86_64.brainpoolp320r1S false 0) := by rfcT_decide

/-- The tests of the instructions of `sign_k`'s code: one walk of it, and one
match for each instruction (`Proof/Framework/X86_64/InstrBits.lean`). -/
theorem brainpoolp320r1_bits :
    Impl.Ecdsa.X86_64.signBrainpoolP320r1S.allInstrs (hasBits (bMx + bSp + bNs)) = true := by
  lit_decide

/-- brainpoolp320r1, with the group law `hL` and the inversions'
soundness `hI`. -/
def brainpoolp320r1 (hL : Weierstrass.Law Spec.BrainpoolP320r1.curve)
    (hI : Weierstrass.X86_64.InvSounds) : RfcCurve where
  E := Impl.Ecdsa.X86_64.brainpoolp320r1S
  inst := Spec.Ecdsa.BrainpoolP320r1.inst
  curve := rfl
  big := false
  sizes := ⟨.inr (.inr (.inr rfl)), .inl rfl, Proof.Ecdsa.X86_64.BrainpoolP320r1.brainpoolp320r1_nBits, by decide +kernel⟩
  n_lt := by decide +kernel
  sh := 0
  sh_eq := Proof.Ecdsa.X86_64.BrainpoolP320r1.brainpoolp320r1_sh
  coreN := "vg_ecdsa_brainpoolp320r1_sign_k"
  coreC := Impl.Ecdsa.X86_64.signBrainpoolP320r1S
  coreX := by rw [coreK_brainpoolp320r1]; exact coreX_of2 (fun s h hc => Proof.Ecdsa.X86_64.BrainpoolP320r1.sign_call_x86 hL hI s h hc)
  coreCT := by rw [coreK_brainpoolp320r1]; exact coreCT_of2 (Proof.Ecdsa.X86_64.BrainpoolP320r1.signS_ct hL hI)
  coreNs := Code.noRsp_of_bits rfl brainpoolp320r1_bits
  coreSp := Code.sp_of_bits rfl brainpoolp320r1_bits
  coreMx := Code.noMx_of_bits rfl brainpoolp320r1_bits
  coreD := by lit_decide
  blk := brainpoolp320r1_blk

/-! ## The function as emitted -/

theorem brainpoolp320r1_stub (hL : Weierstrass.Law Spec.BrainpoolP320r1.curve) (hI : Weierstrass.X86_64.InvSounds) :
    Shared.Scrub.WrapStub (brainpoolp320r1 hL hI) Spec.Ecdsa.Rfc6979.Curves.brainpoolp320r1.tries := by
  dsimp only [Shared.Scrub.WrapStub, cfgS, cfgT, brainpoolp320r1]
  exact ⟨by lit_decide, by decide, by decide, by lit_decide⟩

/-- `vg_ecdsa_brainpoolp320r1_sign`, with the tables of `vs`, as emitted (`Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign`), its
cleanup included, meets its contract in constant time and returns without secret residue. -/
theorem brainpoolp320r1T_scrubbed (hL : Weierstrass.Law Spec.BrainpoolP320r1.curve) (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs ∧ "VG_BRAINPOOLP320R1_COMB" ∉ Proof.HmacTable.X86_64.names vs ∧
      "VG_BRAINPOOLP320R1_COMB_TOP" ∉ Proof.HmacTable.X86_64.names vs)
    (hu : ∀ w ∈ vs, Proof.HmacTable.X86_64.HmacUp w) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign (cfgT (brainpoolp320r1 hL hI) Spec.Ecdsa.Rfc6979.Curves.brainpoolp320r1.tries vs))
      (Shared.specKW Spec.Ecdsa.Rfc6979.Curves.brainpoolp320r1 Impl.Ecdsa.X86_64.brainpoolp320r1S.combConsts vs (brainpoolp320r1 hL hI).coreN
        (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgT (brainpoolp320r1 hL hI) Spec.Ecdsa.Rfc6979.Curves.brainpoolp320r1.tries vs) + 16)) 32 :=
  Shared.Scrub.wrapT_scrubbed (R := (brainpoolp320r1 hL hI)) (T := Spec.Ecdsa.Rfc6979.Curves.brainpoolp320r1) ⟨rfl, by decide, by decide⟩ rfl h.1 (by decide)
    (fun k hk => Shared.sat_twoW (T := Spec.Ecdsa.Rfc6979.Curves.brainpoolp320r1) h.1 brainpoolp320r1SatMem h.2.1 h.2.2 (by decide) (by rw [brainpoolp320r1W_length]; decide) (by rw [brainpoolp320r1TW_length]; decide) brainpoolp320r1SatMem_held brainpoolp320r1SatMem_heldT (by decide) rfl _ k hk) hu (brainpoolp320r1_stub hL hI)

theorem brainpoolp320r1T_spSafe (hL : Weierstrass.Law Spec.BrainpoolP320r1.curve) (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) :
    (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign (cfgT (brainpoolp320r1 hL hI) Spec.Ecdsa.Rfc6979.Curves.brainpoolp320r1.tries vs)).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Shared.Scrub.wrapT_spSafe _ _ _ (by decide) .sse

end VG.Proof.Ecdsa.Rfc6979.X86_64
