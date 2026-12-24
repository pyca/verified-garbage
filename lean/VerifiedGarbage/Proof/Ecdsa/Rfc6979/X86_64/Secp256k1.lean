module

import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Scrub
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.TableSat
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Secp256k1.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.Secp256k1.Lit
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.OmegaLit
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.TableSat
meta import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Secp256k1.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Secp256k1.Lit
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.OmegaLit
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Shared
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Shared

/-!
# Deterministic ECDSA on x86-64: secp256k1

secp256k1 as the proof's curve (`secp256k1`): scalars of 32 bytes in 4 words, the
order `n` of exactly 256 bits with `2^256 < 2 n`, and `vg_ecdsa_secp256k1_sign`,
proven correct (given the group law and the inversions'
soundness) and constant time against its contract (`coreK` at secp256k1's sizes,
which is `Proof.Ecdsa.X86_64.Secp256k1.signX86_64`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64

theorem coreK_secp256k1 : coreK Impl.Ecdsa.X86_64.secp256k1 = Proof.Ecdsa.X86_64.Secp256k1.signX86_64 := by
  simp only [coreK, TblsOk, Impl.Ecdsa.X86_64.Cfg.combConsts, Impl.Ecdsa.X86_64.secp256k1,
    Abi.constRegions, Abi.constsHeld, List.map_nil, List.append_nil, List.not_mem_nil, false_implies,
    implies_true, and_true, Proof.Ecdsa.X86_64.Secp256k1.signX86_64]
  rfl

/-! ## The curve's blocks -/

theorem secp256k1_blk : RfcT (cfgC Impl.Ecdsa.X86_64.secp256k1 false 0) := by rfcT_decide

/-- The tests of the instructions of `signSecp256k1`: one walk of it, and one
match for each instruction (`Proof/Framework/X86_64/InstrBits.lean`). -/
theorem secp256k1_bits : Impl.Ecdsa.X86_64.signSecp256k1.allInstrs (hasBits (bMx + bSp + bNs)) = true := by
  lit_decide

/-- secp256k1, with the group law `hL` and the inversions'
soundness `hI`. -/
def secp256k1 (hL : Weierstrass.Law Spec.Secp256k1.curve)
    (hI : Weierstrass.X86_64.InvSounds) : RfcCurve where
  E := Impl.Ecdsa.X86_64.secp256k1
  inst := Spec.Ecdsa.Secp256k1.inst
  curve := rfl
  big := false
  sizes := ⟨.inl rfl, .inl rfl, Proof.Ecdsa.X86_64.Secp256k1.secp256k1_nBits, by decide +kernel⟩
  n_lt := by decide +kernel
  sh := 0
  sh_eq := Proof.Ecdsa.X86_64.Secp256k1.secp256k1_sh
  coreN := "vg_ecdsa_secp256k1_sign_k"
  coreC := Impl.Ecdsa.X86_64.signSecp256k1
  coreX := by rw [coreK_secp256k1]; exact fun s h hc => Proof.Ecdsa.X86_64.Secp256k1.sign_call_x86 hL hI s h hc
  coreCT := by rw [coreK_secp256k1]; exact coreCT_of Proof.Ecdsa.X86_64.Secp256k1.sign_ct
  coreNs := Code.noRsp_of_bits rfl secp256k1_bits
  coreSp := Code.sp_of_bits rfl secp256k1_bits
  coreMx := Code.noMx_of_bits rfl secp256k1_bits
  coreD := by lit_decide
  blk := secp256k1_blk

/-! ## The function as emitted -/

theorem secp256k1_stub (hL : Weierstrass.Law Spec.Secp256k1.curve) (hI : Weierstrass.X86_64.InvSounds) :
    Shared.Scrub.WrapStub (secp256k1 hL hI) Spec.Ecdsa.Rfc6979.Curves.secp256k1.tries := by
  dsimp only [Shared.Scrub.WrapStub, cfgS, cfgT, secp256k1]
  exact ⟨by lit_decide, by decide, by decide, by lit_decide⟩

/-- `vg_ecdsa_secp256k1_sign`, with the tables of `vs`, as emitted (`Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign`), its
cleanup included, meets its contract in constant time and returns without secret residue. -/
theorem secp256k1T_scrubbed (hL : Weierstrass.Law Spec.Secp256k1.curve) (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs)
    (hu : ∀ w ∈ vs, Proof.HmacTable.X86_64.HmacUp w) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign (cfgT (secp256k1 hL hI) Spec.Ecdsa.Rfc6979.Curves.secp256k1.tries vs))
      (Shared.specKW Spec.Ecdsa.Rfc6979.Curves.secp256k1 Impl.Ecdsa.X86_64.secp256k1.combConsts vs (secp256k1 hL hI).coreN
        (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgT (secp256k1 hL hI) Spec.Ecdsa.Rfc6979.Curves.secp256k1.tries vs) + 16)) 32 :=
  Shared.Scrub.wrapT_scrubbed (R := (secp256k1 hL hI)) (T := Spec.Ecdsa.Rfc6979.Curves.secp256k1) ⟨rfl, by decide, by decide⟩ rfl h (by decide)
    (fun k hk => Shared.sat_nilW (T := Spec.Ecdsa.Rfc6979.Curves.secp256k1) h (by decide) rfl _ k hk) hu (secp256k1_stub hL hI)

theorem secp256k1T_spSafe (hL : Weierstrass.Law Spec.Secp256k1.curve) (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) :
    (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign (cfgT (secp256k1 hL hI) Spec.Ecdsa.Rfc6979.Curves.secp256k1.tries vs)).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Shared.Scrub.wrapT_spSafe _ _ _ (by decide) .sse

end VG.Proof.Ecdsa.Rfc6979.X86_64
