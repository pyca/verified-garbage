module

public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.AArch64.Hash
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.AArch64.TableSat
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.AArch64.Scrub
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P384.Lit
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P384.Lit
import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Contract
public import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Verified
import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Lit
import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.AArch64.Hash
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.AArch64.TableSat
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Verified
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Lit
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
public import VerifiedGarbage.Impl.Ecdsa.P384.AArch64
public import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.AArch64
public import VerifiedGarbage.Spec.Ecdsa.Verify.P384
public import VerifiedGarbage.Impl.Ecdh.P384.AArch64
public import VerifiedGarbage.Proof.Variants.MdHash.AArch64
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P384.Verified
public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
import VerifiedGarbage.Proof.Framework.AArch64.GoEntry
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local
import VerifiedGarbage.Proof.Framework.GetElem

/-!
# Deterministic ECDSA on AArch64: P-384

P-384 as the proof's curve (`p384`): scalars of 6 words, the order `n` of
exactly 384 bits with `2^384 < 2 n`, and `vg_ecdsa_p384_sign`, proven correct
(given the group law and the comb's tables) and constant time against its
contract (`coreK` at P-384's sizes, which is `Proof.Ecdsa.AArch64.P384.signAArch64`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.AArch64

open VG VG.AArch64

theorem p384_nBits : Spec.Ecdsa.nBits Spec.P384.curve = 384 := by
  show Spec.P384.curve.n.log2 + 1 = 384
  have h₁ : 383 ≤ Spec.P384.curve.n.log2 := (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h₂ : Spec.P384.curve.n.log2 < 384 := (Nat.log2_lt (by decide +kernel)).mpr (by decide +kernel)
  omega_using [h₁, h₂]

/-! ## The curve's blocks -/

theorem p384_blk : RfcT (cfgC Impl.Ecdsa.AArch64.p384 false 0) := by rfcT_decide

/-- P-384's signing contract, with the working space that this target's takes. -/
abbrev p384T : Spec.Ecdsa.Rfc6979.TableInstance := { Spec.Ecdsa.Rfc6979.Curves.p384 with scratchWords := Spec.EcKey.P384.compactScratchWords }

/-- P-384, with the group law `hL`, the order `hO` and the inversions' soundness `hI`. -/
def p384 (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hI : Weierstrass.AArch64.InvSounds) : RfcCurve where
  E := Impl.Ecdsa.AArch64.p384
  inst := Spec.Ecdsa.P384.inst
  curve := rfl
  big := false
  sizes := ⟨.inr (.inr (.inl rfl)), .inl rfl, p384_nBits, by decide +kernel⟩
  n_lt := by decide +kernel
  sh := 0
  sh_eq := by show 8 * 48 - Spec.Ecdsa.nBits Spec.P384.curve = 0; rw [p384_nBits]
  coreN := "vg_ecdsa_p384_sign_k"
  coreC := Impl.Ecdsa.AArch64.signP384
  coreX := Proof.Ecdsa.AArch64.P384.sign_a64 hL hO hI
  coreCT := Proof.Ecdsa.AArch64.P384.sign_ct
  coreNoFrames := by lit_decide
  coreKeepsV := by lit_decide
  blk := p384_blk

/-- A state meets the contract of `vg_ecdsa_p384_sign` in its frame. -/
theorem p384_sat (vs : List Proof.Pbkdf2.Md.AArch64.MdHash)
    (h : OK vs ∧ "VG_P384_TREE" ∉ Proof.HmacTable.AArch64.names vs) :
    ∃ s, (specF p384T Impl.Ecdsa.AArch64.p384.combConsts vs).pre s :=
  sat_one (T := p384T) h.1 Proof.Ecdsa.AArch64.P384.satMem h.2
    (by rw [Proof.Ecdsa.AArch64.P384.p384_combWords_length]; decide) Proof.Ecdsa.AArch64.P384.satMem_held (by decide) (by decide)

/-- `vg_ecdsa_p384_sign`, with the tables of `vs`. -/
theorem p384T_verified (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hI : Weierstrass.AArch64.InvSounds) (vs : List Proof.Pbkdf2.Md.AArch64.MdHash)
    (h : OK vs ∧ "VG_P384_TREE" ∉ Proof.HmacTable.AArch64.names vs) :
    Verified AArch64.target (signCodeT (p384 hL hO hI) p384T.tries vs)
      (specK p384T Impl.Ecdsa.AArch64.p384.combConsts vs) := by
  have hsat := (p384_sat vs h).imp fun _ => specF_pre
  exact signT_verified ⟨rfl, by decide, by decide⟩ rfl rfl h.1 hsat

/-! ## What the scrubbed functions clear

The registers the tails of `vg_ecdsa_p384_sign` and `vg_ecdsa_p384_verify`
clear, and what `Scrub.verifiedScrubbedAll` needs of their code
(`Scrub.scrubSide`): evaluated here, by the kernel, so that the emitter
works out nothing. -/

/-- No instruction of `vg_ecdsa_p384_sign_k` writes PSTATE.DIT, and it calls
nothing indirectly. -/
theorem p384_core_side :
    AArch64.Scrub.sideAll (fun i => !i.writesDit)
      Impl.Ecdsa.AArch64.signP384 = true := by
  lit_decide

/-- `vg_ecdsa_p384_sign` as emitted, cleanup included
(`Impl.Ecdsa.Rfc6979.AArch64.Fn.p384`), with the tables of every hash
function: it meets its contract in constant time and returns without secret
residue. What the cleanup needs of the code is evaluated here, once, with
nothing in the place of `vg_ecdsa_p384_sign_k`, whose own is evaluated
apart. -/
theorem p384Sign_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hI : Weierstrass.AArch64.InvSounds) :
    VerifiedScrubbed AArch64.target
      (Impl.Ecdsa.Rfc6979.AArch64.Fn.p384 Proof.Variants.MdHash.AArch64.hashes)
      (specF p384T Impl.Ecdsa.AArch64.p384.combConsts
        Proof.Variants.MdHash.AArch64.variants)
      32 :=
  Scrub.sign_scrubbed (R := p384 hL hO hI)
    (p384T_verified hL hO hI _ ⟨Scrub.variants_ok, of_decide_eq_true (by kernel_rfl)⟩)
    (p384_sat _ ⟨Scrub.variants_ok, of_decide_eq_true (by kernel_rfl)⟩)
    rfl p384_core_side
    (by kernel_rfl) (by kernel_rfl) (Nat.le_of_ble_eq_true (by kernel_rfl))

/-- `p384Verify`, before the function is put in its frame. -/
theorem p384Verify.body (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) :
    VerifiedScrubbed AArch64.target Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP384.body
      (Spec.Ecdsa.P384.inst.verifyHashContract (words := Spec.EcKey.P384.compactScratchWords) (AArch64.abi.withConsts Impl.Ecdsa.Verify.AArch64.P384Joint.consts) 80) 32 :=
  AArch64.Scrub.verifiedScrubbedAllC (api := Spec.Ecdsa.P384.verifyHashApi Spec.EcKey.P384.compactScratchWords)
    { code := Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false
        Impl.Ecdsa.Verify.AArch64.verifyP384
      verified := Proof.Ecdsa.Verify.AArch64.P384.verifyHash_verified hL hO hI hT } _
    (Proof.EcKey.AArch64.Scrub.verifyHashOk_consts _ _ _ Spec.EcKey.P384.compactScratchWords) (by dsimp only; lit_decide)

/-- `vg_ecdsa_p384_verify` as emitted, cleanup included
(`Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP384`): it meets its contract in
constant time and returns without secret residue. What the cleanup needs of
the code (`Scrub.scrubSide`) is evaluated here, by the kernel. -/
theorem p384Verify (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) :
    VerifiedScrubbed AArch64.target Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP384
      (Spec.Ecdsa.P384.inst.verifyHashContract (words := Spec.EcKey.P384.compactScratchWords) (AArch64.abi.withConsts Impl.Ecdsa.Verify.AArch64.P384Joint.consts) (80 + 16 * 1 + 16)) 32 :=
  AArch64.framed_recorded (d := 1) (K := fun n => Spec.Ecdsa.P384.inst.verifyHashContract (words := Spec.EcKey.P384.compactScratchWords) (AArch64.abi.withConsts Impl.Ecdsa.Verify.AArch64.P384Joint.consts) n)
    (.withConsts .abi _) (.withConsts .abi _) (Proof.EcKey.verifyHash_local Spec.Ecdsa.P384.inst _ _)
    (p384Verify.body hL hO hI hT) (by lit_decide) (by decide)
    (AArch64.sat_constsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (AArch64.tablesOk_one Proof.Ecdsa.Verify.AArch64.P384.Joint.gwords_length (by decide)) trivial)

/-- `p384Verify`, for the function as Go's. -/
theorem p384Verify.go (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.AArch64.InvSounds)
    (hT : Weierstrass.CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start) :
    VerifiedScrubbed AArch64.target Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP384.go
      (Spec.Ecdsa.P384.inst.verifyHashContract (words := Spec.EcKey.P384.compactScratchWords) (AArch64.abi.withConsts Impl.Ecdsa.Verify.AArch64.P384Joint.consts) (80 + 16 * 1 + 48)) 32 :=
  AArch64.goCalls_verified (d := 1) (K := fun n => Spec.Ecdsa.P384.inst.verifyHashContract (words := Spec.EcKey.P384.compactScratchWords) (AArch64.abi.withConsts Impl.Ecdsa.Verify.AArch64.P384Joint.consts) n)
    (.withConsts .abi _) (.withConsts .abi _) (Proof.EcKey.verifyHash_local Spec.Ecdsa.P384.inst _ _)
    (Proof.Ecdsa.Verify.AArch64.P384.verifyHash_verified hL hO hI hT)
    (Proof.EcKey.AArch64.Scrub.verifyHashOk_consts _ _ _ Spec.EcKey.P384.compactScratchWords) (by decide) (by lit_decide) (by decide) (Nat.le_refl _)
    (AArch64.sat_constsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (AArch64.tablesOk_one Proof.Ecdsa.Verify.AArch64.P384.Joint.gwords_length (by decide)) trivial)

end VG.Proof.Ecdsa.Rfc6979.AArch64
