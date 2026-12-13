module

public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombH
public import VerifiedGarbage.Proof.Ecdsa.Arm.HCombSS
public import VerifiedGarbage.Proof.Secp256k1.HComb2
import VerifiedGarbage.Proof.Secp256k1.Prime
public import VerifiedGarbage.Impl.NatPairs
public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombSecp256k1
public import VerifiedGarbage.Proof.Weierstrass.Arm.LadderP
import VerifiedGarbage.Proof.Weierstrass.BytesLen
import VerifiedGarbage.Proof.Secp256k1.Point
import VerifiedGarbage.Proof.Ecdsa.Arm.Secp256k1.Verified
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Ecdsa.Arm.Main
import VerifiedGarbage.Proof.Ecdsa.Arm.GenCall
import VerifiedGarbage.Proof.Ecdsa.Arm.Secp256k1.CombLit

/-! ### `Secp256k1.Arm.CombCorrect`, which only this module used -/

section

/-! ### `Secp256k1.Arm.CombLayout`, which only this module used -/

section

/-! The secp256k1 comb's layout, on the signature's. -/

@[expose] public section
namespace VG.Proof.Secp256k1.Arm
open VG VG.Impl.Weierstrass.Arm VG.Proof.Weierstrass.Arm.TComb

theorem comb_layout (u : Bool := false) : Layout (secp256k1CombWith u) := by
  refine ⟨by decide +revert,by decide +revert,?_,?_,?_,?_,?_⟩
  · exact ⟨by decide +revert,by decide +revert⟩
  all_goals decide +kernel +revert

end VG.Proof.Secp256k1.Arm

end

end


/-! The checked Hamburg tables of secp256k1 satisfy the comb's proof. -/

@[expose] public section
namespace VG.Proof.Secp256k1.Arm
open VG VG.Arm VG.Impl.Weierstrass.Arm VG.Impl.Secp256k1
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH

theorem comb_spec : Proof.Secp256k1.hcomb2Spec = TCombSS.sSpec 6 21 2 := by decide

theorem comb_config (hC : Law Spec.Secp256k1.curve) (u : Bool := false) :
    HConfig (secp256k1CombWith u) Spec.Secp256k1.curve
      (ptN Spec.Secp256k1.curve Proof.Secp256k1.hcomb2P) (hcomb2.take 21) 2
      ((VG.Impl.Ecdsa.Arm.secp256k1With u).sl VG.Impl.Ecdsa.Arm.DX) where
  layout := comb_layout u
  fieldK := rfl
  fieldM := rfl
  modulus := Mont.secp256k1p_ok
  unit := unitMod_pow_two (by decide +kernel +revert) _
  hamb := by
    have h := Proof.Secp256k1.hcomb2Rows hC
    rw [comb_spec] at h
    exact TCombSS.hambOk_of_gRows h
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

theorem top_layout (u : Bool := false) : Layout ((secp256k1CombWith u).topK 2) := by
  refine ⟨by decide +revert,by decide +revert,?_,?_,?_,?_,?_⟩
  · exact ⟨by decide +revert,by decide +revert⟩
  all_goals decide +kernel +revert

theorem top_config (u : Bool := false) :
    TCombSS.TConfig ((secp256k1CombWith u).topK 2) Spec.Secp256k1.curve 2
      ((VG.Impl.Ecdsa.Arm.secp256k1With u).sl VG.Impl.Ecdsa.Arm.DX + 2 * (secp256k1CombWith u).J * ((secp256k1CombWith u).w - 2)) where
  layout := top_layout u
  fieldK := rfl
  fieldM := rfl
  modulus := Mont.secp256k1p_ok
  unit := unitMod_pow_two (by decide +kernel +revert) _
  one_lt := by decide +kernel +revert
  one := toM_one (unitMod_pow_two (by decide +kernel +revert) _)
  w2 := by decide +revert
  w9 := by decide +revert
  st10 := by decide +revert
  bitsEnd := by decide +revert
  bitsApart := by decide +kernel +revert
  encWs := by decide +revert
  encRow := by decide +revert
  encEntry := by decide +revert
  encH := by decide +revert

theorem comb_top (hC : Law Spec.Secp256k1.curve) (u : Bool := false) :
    TCombSS.STop (secp256k1CombWith u) Spec.Secp256k1.curve (ptN Spec.Secp256k1.curve Proof.Secp256k1.hcomb2P) hcomb2
      ((VG.Impl.Ecdsa.Arm.secp256k1With u).sl VG.Impl.Ecdsa.Arm.DX) 2 where
  cfg := (comb_config hC u).toHConfigR
  top := top_config u
  rows := by
    have h := Proof.Secp256k1.hcomb2Rows hC
    rw [comb_spec] at h
    exact h
  ww := by decide +revert
  off := by decide +revert
  topOff := by decide +revert

end VG.Proof.Secp256k1.Arm

end

end


/-! The comb meets the existing ECDSA generator result and write frame. -/

@[expose] public section
namespace VG.Proof.Ecdsa.Arm.Secp256k1
open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Impl.Weierstrass.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombS

theorem comb_words_eq (u : Bool) : tableWords (secp256k1CombWith u) Spec.Secp256k1.curve
    VG.Impl.Secp256k1.hcomb2 = secp256k1CombWords := by
  unfold secp256k1CombWords
  rfl

theorem comb_writes_cover (u : Bool) : ∀ w ∈ hPrepWf (secp256k1With u) ++ writes (secp256k1CombWith u),
    ∃ v ∈ genW (secp256k1With u), v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide +kernel +revert

theorem comb_fix_cover (u : Bool) : ∀ w ∈ hfixW (secp256k1With u), ∃ v ∈ genW (secp256k1With u),
    v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by cases u <;> decide +kernel

theorem comb_k_apart (u : Bool) : ∀ w ∈ genW (secp256k1With u),
    (secp256k1With u).sl K + 8 * (secp256k1With u).n ≤ w.1 ∨ w.1 + w.2 ≤ (secp256k1With u).sl K := by
  cases u <;> decide +kernel

/-- No scalar below `n` makes the comb's last addition exceptional. -/
theorem comb_last : evCheck Spec.Secp256k1.curve.n 216210193282829828426210433197484072799 6 (fun e => evDig 6 0 e) 1 = true := by
  decide +kernel

/-- The comb as a generator, from `k` in `K`, with the constants in place. -/
theorem comb_body_ok (hC : Law Spec.Secp256k1.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (secp256k1With u) base g s.mem)
    (ht : TableMem s T secp256k1CombWords) (sym : State.addr (s.syms (secp256k1CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * secp256k1CombWords.length⟩ ⟨base, 4096⟩)
    (hk : sv (secp256k1With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.Secp256k1.curve.len)) :
    WP isa (combGeneratorSecp256k1With u) s (GeneratorPostW (secp256k1With u) base k (genW (secp256k1With u)) s) := by
  rw [← comb_words_eq u] at ht hd
  obtain hT := (VG.Proof.Secp256k1.Arm.comb_top hC u)
  obtain hc0 : (secp256k1With u).hC0 (2 * ((secp256k1CombWith u).w * (secp256k1CombWith u).J + 2)) =
      216210193282829828426210433197484072799 := by cases u <;> decide +kernel
  obtain hw : (secp256k1CombWith u).w = 6 := by cases u <;> rfl
  refine hGenSS_ok (secp256k1With_ok u) (by cases u <;> decide) hT hC
    (hsafe2A_of_prime hC hT.rows.onP hT.rows.dbl hT.rows.ord VG.Proof.Secp256k1.n_prime (by cases u <;> decide))
    (fun h => by cases u <;> (revert h; rw [Impl.Weierstrass.CombForm.ofA, ite_eq_left (by decide)]; nofun)) rfl rfl (comb_writes_cover u) (comb_fix_cover u)
    (by cases u <;> decide) (by cases u <;> decide) (by cases u <;> decide) (by cases u <;> decide +kernel)
    (fix := none) trivial (by cases u <;> decide +kernel) ?_
    hs hf F ht sym hd (by decide) (by decide) (comb_k_apart u) hk (by cases u <;> exact hkl)
  rw [hc0, hw]
  intro k _ _
  cases u <;> exact safe_of_evCheck comb_last (k % Spec.Secp256k1.curve.n) (Nat.mod_lt _ (by decide))

theorem comb_save_apart (u : Bool) : ∀ w ∈ (genW (secp256k1With u)),
    mulGSaveSecp256k1With u + 36 ≤ w.1 ∨ w.1 + w.2 ≤ mulGSaveSecp256k1With u := by
  cases u <;> decide +kernel

theorem comb_save_cover (u : Bool) :
    ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp (secp256k1With u).ladderCfg (secp256k1With u).wk ++ genX (secp256k1With u),
      v.1 ≤ mulGSaveSecp256k1With u ∧ mulGSaveSecp256k1With u + 36 ≤ v.1 + v.2 := by
  cases u <;> decide +kernel

/-- The comb as a generator, by a call of `vg_secp256k1_mul_g`, from `k` in `K`, with the constants in place. -/
theorem comb_generator_ok (hC : Law Spec.Secp256k1.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (secp256k1With u) base g s.mem)
    (ht : TableMem s T secp256k1CombWords) (sym : State.addr (s.syms (secp256k1CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * secp256k1CombWords.length⟩ ⟨base, 4096⟩)
    (hk : sv (secp256k1With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.Secp256k1.curve.len)) :
    WP isa (mulGeneratorSecp256k1With u) s (GeneratorPost (secp256k1With u) base k s) :=
  callGen_comb_ok (secp256k1With_ok u) _ (Impl.Weierstrass.Arm.mulGFnSecp256k1_noFrames u) (by cases u <;> decide)
    (by cases u <;> decide) (by cases u <;> decide) (comb_save_apart u) (comb_save_cover u) (genW_cover _)
    hs hf F ht sym hd hk fun hs₂ hf₂ F₂ ht₂ sym₂ hk₂ => comb_body_ok hC hs₂ hf₂ F₂ ht₂ sym₂ hd hk₂ hkl

/-- Setup and bit extraction preserve the ROM used by either signing or key generation. -/
theorem comb_generator_stage (hC : Law Spec.Secp256k1.curve) {u : Bool} {s₀ s : State} {base T : Addr} {A : Args}
    (S : St₁ (secp256k1With u) A s₀ base s) (sy : s.syms=s₀.syms)
    (ht : TableMem s₀ T secp256k1CombWords) (sym : State.addr (s₀.syms (secp256k1CombWith u).tsym)=T)
    (hd : Region.Disjoint ⟨T,8*secp256k1CombWords.length⟩ ⟨base,8192⟩) :
    WP isa (mulGeneratorSecp256k1With u) s (GeneratorPost (secp256k1With u) base (kv (secp256k1With u) A s₀) s) := by
  have frame : Frame [⟨base,8192⟩] s₀.mem s.mem := outside_frame
    (S.whole.outside (o := 0) (n := 8192) (by simp)) (Nat.le_refl _)
  have ht' := ht.of_frame (by rw [S.rest.rd,S.rest.wr]) frame
    (by simpa only [List.mem_singleton,forall_eq] using hd)
  exact comb_generator_ok hC S.scr S.far S.fixed ht' (by rw [sy]; exact sym)
    (hd.sub_right (Region.sub_prefix (by decide))) S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _)
      (VG.Proof.Weierstrass.ofBytes_bytesAt_lt _ _ Spec.Secp256k1.curve.len))

end VG.Proof.Ecdsa.Arm.Secp256k1
