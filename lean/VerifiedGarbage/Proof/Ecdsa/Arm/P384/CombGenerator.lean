module

public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombH
public import VerifiedGarbage.Proof.Ecdsa.Arm.HCombS
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.Weierstrass.Law3
public import VerifiedGarbage.Impl.NatPairs
public import VerifiedGarbage.Impl.Ecdsa.P384.ArmComb
public import VerifiedGarbage.Proof.Ecdsa.Arm.Main
import VerifiedGarbage.Proof.Ecdsa.Arm.GenCall
import VerifiedGarbage.Proof.P384.Arm.CombLit
import VerifiedGarbage.Proof.Ecdsa.Arm.P384.Umaal
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Arm.MontModuli
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Weierstrass.Arm.LadderP
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Weierstrass.TCombWords
public import VerifiedGarbage.Proof.P384.HComb6
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.BytesLen

/-! ### `P384.Arm.Comb`, which this module and modules that import it used -/

section

/-!
# P-384's Hamburg comb on 32-bit ARM

The configuration the comb's proof takes (on the signature's layout: the
ladder's `R`, `a` and `3b`, zero at `ZERO`, `-y` in `ACC`, the bits of `B` in
the ladder's slots from `DX`), and the memory of satisfiable contracts with
its table: the table at 1 MiB, the working space at zero.
-/

@[expose] public section
set_option exponentiation.threshold 512
namespace VG.Proof.P384.Arm
open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.P384
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH

theorem comb_layout (u : Bool := false) : Layout (p384CombWith u) := by
  refine ⟨by decide +revert,by decide +revert,?_,?_,?_,?_,?_⟩
  · exact ⟨by decide +revert,by decide +revert⟩
  all_goals decide +kernel +revert

theorem comb_config (hC : Law Spec.P384.curve) (u : Bool := false) :
    HConfig (p384CombWith u) Spec.P384.curve
      (ptN Spec.P384.curve Proof.P384.hcomb6P) hcomb6 2
      ((VG.Impl.Ecdsa.Arm.p384With u).sl VG.Impl.Ecdsa.Arm.DX) where
  layout := comb_layout u
  fieldK := rfl
  fieldM := rfl
  modulus := Mont.p384p_ok
  unit := unitMod_pow_two (by decide +kernel +revert) _
  hamb := Proof.P384.hcomb6Ok hC
  one_lt := by decide +kernel +revert
  one := toM_one (unitMod_pow_two (by decide +kernel +revert) _)
  w2 := by decide +revert
  w9 := by decide +revert
  st1 := by decide +revert
  J2 := by decide +revert
  J8 := by decide +revert
  st10 := by decide +revert
  rowWrap := by decide +revert
  encRound := by decide +revert
  bitsEnd := by decide +revert
  bitsApart := by decide +kernel +revert
  encJ := by decide +revert
  encLast := by decide +revert
  encWs := by decide +revert
  encRow := by decide +revert
  encEntry := by decide +revert
  encH := by decide +revert

theorem comb_words_length : p384CombWords.length = 12288 := by
  unfold p384CombWords
  rw [tcombWords_length (H := 32) (J := 32) (by rfl) (by decide)]

@[irreducible] def combSatMem : Mem := constMem 0x100000 p384CombWords

def combSatState : State where
  gpr r := match r with
    | .r0 => 0x10000 | .r1 => 0x12000 | .r2 => 0x14000 | .r3 => 0x16000 | _ => 0
  sp := 0x20000
  n := false
  z := false
  c := false
  v := false
  mem := combSatMem
  rd := [⟨0x12000,48⟩,⟨0x14000,48⟩,⟨0x16000,48⟩,⟨0x20000,4⟩,⟨0x100000,98304⟩]
  wr := [⟨0x10000,96⟩,⟨0,8192⟩]
  syms _ := 0x100000

end VG.Proof.P384.Arm

end

end

/-! P-384's comb meets the ECDSA generator result and write frame, which
signing, public-key derivation and verification share. -/

@[expose] public section
set_option exponentiation.threshold 512

namespace VG.Proof.Ecdsa.Arm.P384
open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Impl.Weierstrass.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.Weierstrass.Arm.TComb

theorem comb_words_eq (u : Bool) : tableWords (p384CombWith u) Spec.P384.curve
    VG.Impl.P384.hcomb6 = p384CombWords := by
  unfold p384CombWords
  rfl

theorem comb_writes_cover (u : Bool) : ∀ w ∈ hPrepWf (p384With u) ++ writes (p384CombWith u),
    ∃ v ∈ genW (p384With u), v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide +kernel +revert

theorem comb_fix_cover (u : Bool) : ∀ w ∈ hfixW (p384With u), ∃ v ∈ genW (p384With u),
    v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by cases u <;> decide +kernel

theorem comb_k_apart (u : Bool) : ∀ w ∈ genW (p384With u),
    (p384With u).sl K + 8 * (p384With u).n ≤ w.1 ∨ w.1 + w.2 ≤ (p384With u).sl K := by
  cases u <;> decide +kernel

/-- The results the comb cannot give, each `[k]G`. -/
theorem comb_fix (hC : Law Spec.P384.curve) (u : Bool) : ∀ f ∈ p384Fix, f.1 < 2 ^ (64 * (p384With u).n) ∧
    Rep Spec.P384.curve (Fin.ofNat Spec.P384.curve.p f.2.1) (Fin.ofNat Spec.P384.curve.p f.2.2.1)
      (Fin.ofNat Spec.P384.curve.p f.2.2.2) (Spec.Weierstrass.mul f.1 (Spec.Weierstrass.G Spec.P384.curve)) := by
  obtain hT := VG.Proof.P384.hcomb6Ok hC
  obtain hb : ∀ f ∈ p384Fix, f.1 < 2 ^ 384 := by decide +kernel
  obtain hN : (p384With u).n = 6 := by cases u <;> rfl
  intro f hf
  refine ⟨by rw [hN]; exact hb f hf, ?_⟩
  unfold p384Fix at hf
  exact fix5_ok hC hT.onP hT.dbl hT.ord (by decide) (N := 384) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (VG.Proof.P384.mul717 hC) (VG.Proof.P384.mulN717 hC) f hf

/-- The comb's code, from `k` in `K`, with the constants in place. -/
theorem comb_body_ok (hC : Law Spec.P384.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (p384With u) base g s.mem)
    (ht : TableMem s T p384CombWords) (sym : State.addr (s.syms (p384CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * p384CombWords.length⟩ ⟨base, 4096⟩)
    (hk : sv (p384With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.P384.curve.len)) :
    WP isa (combGeneratorP384With u) s (GeneratorPostW (p384With u) base k (genW (p384With u)) s) := by
  rw [← comb_words_eq u] at ht hd
  obtain hT := (VG.Proof.P384.Arm.comb_config hC u).hamb
  obtain hc0 : (p384With u).hC0 ((p384CombWith u).w * 2 * (p384CombWith u).J) =
      694062309031186191973521007654973366310363626097168182086 := by cases u <;> decide +kernel
  obtain hw : (p384CombWith u).w = 6 := by cases u <;> rfl
  obtain hN : (p384With u).n = 6 := by cases u <;> rfl
  obtain hCC : (p384With u).C = Spec.P384.curve := by cases u <;> rfl
  refine hGenS_ok (p384With_ok u) (by cases u <;> decide) (VG.Proof.P384.Arm.comb_config hC u) hC
    (hsafe2_of_prime hC hT.onP hT.dbl hT.ord (by unfold AM3; decide) VG.Proof.P384.n_prime (by decide)
      (by cases u <;> decide))
    rfl rfl (comb_writes_cover u) (comb_fix_cover u) (by cases u <;> decide) (by cases u <;> decide)
    (by cases u <;> decide) ?_ (by cases u <;> decide +kernel) ?_ hs hf F ht sym hd (by decide) (by decide)
    (comb_k_apart u) hk (by cases u <;> exact hkl)
  · intro f hf
    obtain ⟨b, r⟩ := comb_fix hC u f hf
    exact ⟨b, by cases u <;> exact r⟩
  · rw [hc0, hw]
    intro k hk hf
    obtain s62 := safe62 (n := Spec.P384.curve.n) (c0 := 694062309031186191973521007654973366310363626097168182086) (k1 := 717)
      (L := 8 * Spec.P384.curve.len) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      VG.Proof.P384.hcomb6Lo VG.Proof.P384.hcomb6Hi k (by cases u <;> exact hk)
    have hf' : ∀ f ∈ p384Fix, f.1 ≠ k := by cases u <;> exact hf
    unfold p384Fix at hf'
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf'
    obtain ⟨a0, a1, a2, a3, a4⟩ := hf'
    obtain r := s62 (Ne.symm a0) (Ne.symm a1) (Ne.symm a2) (Ne.symm a3) (Ne.symm a4)
    cases u <;> exact r

theorem comb_save_apart (u : Bool) : ∀ w ∈ genW (p384With u),
    mulGSaveP384With u + 36 ≤ w.1 ∨ w.1 + w.2 ≤ mulGSaveP384With u := by
  cases u <;> decide +kernel

theorem comb_save_cover (u : Bool) :
    ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp (p384With u).ladderCfg (p384With u).wk ++ genX (p384With u),
      v.1 ≤ mulGSaveP384With u ∧ mulGSaveP384With u + 36 ≤ v.1 + v.2 := by
  cases u <;> decide +kernel

/-- The comb as a generator, by a call of `vg_p384_mul_g`, from `k` in `K`, with the constants in place. -/
theorem comb_generator_ok (hC : Law Spec.P384.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (p384With u) base g s.mem)
    (ht : TableMem s T p384CombWords) (sym : State.addr (s.syms (p384CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * p384CombWords.length⟩ ⟨base, 4096⟩)
    (hk : sv (p384With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.P384.curve.len)) :
    WP isa (mulGeneratorP384With u) s (GeneratorPost (p384With u) base k s) :=
  callGen_comb_ok (p384With_ok u) _ (Impl.Weierstrass.Arm.mulGFnP384_noFrames u) (by cases u <;> decide)
    (by cases u <;> decide) (by cases u <;> decide) (comb_save_apart u) (comb_save_cover u) (genW_cover _)
    hs hf F ht sym hd hk fun hs₂ hf₂ F₂ ht₂ sym₂ hk₂ => comb_body_ok hC hs₂ hf₂ F₂ ht₂ sym₂ hd hk₂ hkl

/-- Setup and bit extraction preserve the ROM used by either signing or key generation. -/
theorem comb_generator_stage (hC : Law Spec.P384.curve) {u : Bool} {s₀ s : State} {base T : Addr} {A : Args}
    (S : St₁ (p384With u) A s₀ base s) (sy : s.syms=s₀.syms)
    (ht : TableMem s₀ T p384CombWords) (sym : State.addr (s₀.syms (p384CombWith u).tsym)=T)
    (hd : Region.Disjoint ⟨T,8*p384CombWords.length⟩ ⟨base,8192⟩) :
    WP isa (mulGeneratorP384With u) s (GeneratorPost (p384With u) base (kv (p384With u) A s₀) s) := by
  have frame : Frame [⟨base,8192⟩] s₀.mem s.mem := outside_frame
    (S.whole.outside (o := 0) (n := 8192) (by simp)) (Nat.le_refl _)
  have ht' := ht.of_frame (by rw [S.rest.rd,S.rest.wr]) frame
    (by simpa only [List.mem_singleton,forall_eq] using hd)
  exact comb_generator_ok hC S.scr S.far S.fixed ht' (by rw [sy]; exact sym)
    (hd.sub_right (Region.sub_prefix (by decide))) S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _)
      (VG.Proof.Weierstrass.ofBytes_bytesAt_lt _ _ Spec.P384.curve.len))

end VG.Proof.Ecdsa.Arm.P384
