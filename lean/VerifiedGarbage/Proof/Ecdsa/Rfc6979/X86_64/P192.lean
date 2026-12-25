module

import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Scrub
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.TableSat
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P192.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.P192.Lit
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.OmegaLit
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.TableSat
meta import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P192.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P192.Lit
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.OmegaLit
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Shared
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Shared

/-!
# Deterministic ECDSA on x86-64: p192

p192 as the proof's curve (`p192`): scalars of 24 bytes in 4 words, the
order `n` of exactly 192 bits with `2^192 < 2 n`, and `vg_ecdsa_p192_sign`,
proven correct (given the group law and the inversions'
soundness) and constant time against its contract (`coreK` at p192's sizes,
which is `Proof.Ecdsa.X86_64.P192.signX86_64`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64

theorem coreK_p192 : coreK Impl.Ecdsa.X86_64.p192 = Proof.Ecdsa.X86_64.P192.signX86_64 := by
  simp only [coreK, TblsOk, Impl.Ecdsa.X86_64.Cfg.combConsts, Impl.Ecdsa.X86_64.p192,
    Abi.constRegions, Abi.constsHeld, List.map_nil, List.append_nil, List.not_mem_nil, false_implies,
    implies_true, and_true, Proof.Ecdsa.X86_64.P192.signX86_64]
  rfl

/-! ## The curve's blocks -/

theorem p192_blk : RfcT (cfgC Impl.Ecdsa.X86_64.p192 false 0) := by rfcT_decide

/-- The tests of the instructions of `signP192`: one walk of it, and one
match for each instruction (`Proof/Framework/X86_64/InstrBits.lean`). -/
theorem p192_bits : Impl.Ecdsa.X86_64.signP192.allInstrs (hasBits (bMx + bSp + bNs)) = true := by
  lit_decide

/-- p192, with the group law `hL` and the inversions'
soundness `hI`. -/
def p192 (hL : Weierstrass.Law Spec.P192.curve)
    (hI : Weierstrass.X86_64.InvSounds) : RfcCurve where
  E := Impl.Ecdsa.X86_64.p192
  inst := Spec.Ecdsa.P192.inst
  curve := rfl
  big := false
  sizes := ⟨.inl rfl, .inr ⟨rfl, .inr rfl⟩, Proof.Ecdsa.X86_64.P192.p192_nBits, by decide +kernel⟩
  n_lt := by decide +kernel
  sh := 0
  sh_eq := Proof.Ecdsa.X86_64.P192.p192_sh
  coreN := "vg_ecdsa_p192_sign_k"
  coreC := Impl.Ecdsa.X86_64.signP192
  coreX := by rw [coreK_p192]; exact fun s h hc => Proof.Ecdsa.X86_64.P192.sign_call_x86 hL hI s h hc
  coreCT := by rw [coreK_p192]; exact coreCT_of Proof.Ecdsa.X86_64.P192.sign_ct
  coreNs := Code.noRsp_of_bits rfl p192_bits
  coreSp := Code.sp_of_bits rfl p192_bits
  coreMx := Code.noMx_of_bits rfl p192_bits
  coreD := by lit_decide
  blk := p192_blk

/-! ## The function as emitted -/

theorem p192_stub (hL : Weierstrass.Law Spec.P192.curve) (hI : Weierstrass.X86_64.InvSounds) :
    Shared.Scrub.WrapStub (p192 hL hI) Spec.Ecdsa.Rfc6979.Curves.p192.tries := by
  dsimp only [Shared.Scrub.WrapStub, cfgS, cfgT, p192]
  exact ⟨by lit_decide, by decide, by decide, by lit_decide⟩

/-- `vg_ecdsa_p192_sign`, with the tables of `vs`, as emitted (`Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign`), its
cleanup included, meets its contract in constant time and returns without secret residue. -/
theorem p192T_scrubbed (hL : Weierstrass.Law Spec.P192.curve) (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (h : OK vs)
    (hu : ∀ w ∈ vs, Proof.HmacTable.X86_64.HmacUp w) :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign (cfgT (p192 hL hI) Spec.Ecdsa.Rfc6979.Curves.p192.tries vs))
      (Shared.specKW Spec.Ecdsa.Rfc6979.Curves.p192 Impl.Ecdsa.X86_64.p192.combConsts vs (p192 hL hI).coreN
        (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgT (p192 hL hI) Spec.Ecdsa.Rfc6979.Curves.p192.tries vs) + 16)) 32 :=
  Shared.Scrub.wrapT_scrubbed (R := (p192 hL hI)) (T := Spec.Ecdsa.Rfc6979.Curves.p192) ⟨rfl, by decide, by decide⟩ rfl h (by decide)
    (fun k hk => Shared.sat_nilW (T := Spec.Ecdsa.Rfc6979.Curves.p192) h (by decide) rfl _ k hk) hu (p192_stub hL hI)

theorem p192T_spSafe (hL : Weierstrass.Law Spec.P192.curve) (hI : Weierstrass.X86_64.InvSounds) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) :
    (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign (cfgT (p192 hL hI) Spec.Ecdsa.Rfc6979.Curves.p192.tries vs)).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Shared.Scrub.wrapT_spSafe _ _ _ (by decide) .sse

end VG.Proof.Ecdsa.Rfc6979.X86_64
