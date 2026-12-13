module

public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombH
public import VerifiedGarbage.Proof.Ecdsa.Arm.HCombSS
public import VerifiedGarbage.Impl.NatPairs
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.ArmComb
public import VerifiedGarbage.Proof.Ecdsa.Arm.Main
import VerifiedGarbage.Proof.Ecdsa.Arm.GenCall
import VerifiedGarbage.Proof.BrainpoolP256r1.Arm.CombLit
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP256r1.Verified
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Weierstrass.Arm.LadderP
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Weierstrass.TCombWords
public import VerifiedGarbage.Proof.BrainpoolP256r1.HComb2
import VerifiedGarbage.Proof.BrainpoolP256r1.Prime
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.BytesLen

/-! ### `BrainpoolP256r1.Arm.Comb`, which this module and modules that import it used -/

section

/-!
# brainpoolP256r1's Hamburg comb on 32-bit ARM

The configuration the comb's proof takes (on the signature's layout: the
ladder's `R`, `a` and `3b`, zero at `ZERO`, `-y` in `ACC`, the bits of `B` in
the ladder's slots from `DX`), and the memory of satisfiable contracts with
its table: the table at 1 MiB, the working space at zero.
-/

@[expose] public section
namespace VG.Proof.BrainpoolP256r1.Arm
open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.BrainpoolP256r1
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH

theorem comb_layout (u : Bool := false) : Layout (brainpoolp256r1CombWith u) := by
  refine ⟨by decide +revert,by decide +revert,?_,?_,?_,?_,?_⟩
  · exact ⟨by decide +revert,by decide +revert⟩
  all_goals decide +kernel +revert

theorem comb_spec : Proof.BrainpoolP256r1.hcomb2Spec = TCombSS.sSpec 6 21 2 := by decide

theorem comb_config (hC : Law Spec.BrainpoolP256r1.curve) (u : Bool := false) :
    HConfig (brainpoolp256r1CombWith u) Spec.BrainpoolP256r1.curve
      (ptN Spec.BrainpoolP256r1.curve Proof.BrainpoolP256r1.hcomb2P) (hcomb2.take 21) 2
      ((VG.Impl.Ecdsa.Arm.brainpoolp256r1With u).sl VG.Impl.Ecdsa.Arm.DX) where
  layout := comb_layout u
  fieldK := rfl
  fieldM := rfl
  modulus := Mont.brainpoolp256r1p_ok
  unit := unitMod_pow_two (by decide +kernel +revert) _
  hamb := by
    have h := Proof.BrainpoolP256r1.hcomb2Rows hC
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

theorem top_layout (u : Bool := false) : Layout ((brainpoolp256r1CombWith u).topK 2) := by
  refine ⟨by decide +revert,by decide +revert,?_,?_,?_,?_,?_⟩
  · exact ⟨by decide +revert,by decide +revert⟩
  all_goals decide +kernel +revert

theorem top_config (u : Bool := false) :
    TCombSS.TConfig ((brainpoolp256r1CombWith u).topK 2) Spec.BrainpoolP256r1.curve 2
      ((VG.Impl.Ecdsa.Arm.brainpoolp256r1With u).sl VG.Impl.Ecdsa.Arm.DX + 2 * (brainpoolp256r1CombWith u).J * ((brainpoolp256r1CombWith u).w - 2)) where
  layout := top_layout u
  fieldK := rfl
  fieldM := rfl
  modulus := Mont.brainpoolp256r1p_ok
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

theorem comb_top (hC : Law Spec.BrainpoolP256r1.curve) (u : Bool := false) :
    TCombSS.STop (brainpoolp256r1CombWith u) Spec.BrainpoolP256r1.curve (ptN Spec.BrainpoolP256r1.curve Proof.BrainpoolP256r1.hcomb2P) hcomb2
      ((VG.Impl.Ecdsa.Arm.brainpoolp256r1With u).sl VG.Impl.Ecdsa.Arm.DX) 2 where
  cfg := (comb_config hC u).toHConfigR
  top := top_config u
  rows := by
    have h := Proof.BrainpoolP256r1.hcomb2Rows hC
    rw [comb_spec] at h
    exact h
  ww := by decide +revert
  off := by decide +revert
  topOff := by decide +revert

theorem comb_words_length : brainpoolp256r1CombWords.length = 5392 := by
  unfold brainpoolp256r1CombWords
  rw [← List.take_append_drop 21 hcomb2, tcombWords, List.flatMap_append, List.length_append]
  rw [← tcombWords, ← tcombWords, tcombWords_length (H := 32) (J := 21) (by rfl) (by decide),
    tcombWords_length (H := 2) (J := 1) (by rfl) (by decide)]

@[irreducible] def combSatMem : Mem := constMem 0x100000 brainpoolp256r1CombWords

def combSatState : State where
  gpr r := match r with
    | .r0 => 0x10000 | .r1 => 0x12000 | .r2 => 0x14000 | .r3 => 0x16000 | _ => 0
  sp := 0x20000
  n := false
  z := false
  c := false
  v := false
  mem := combSatMem
  rd := [⟨0x12000,32⟩,⟨0x14000,32⟩,⟨0x16000,32⟩,⟨0x20000,4⟩,⟨0x100000,43136⟩]
  wr := [⟨0x10000,64⟩,⟨0,8192⟩]
  syms _ := 0x100000

end VG.Proof.BrainpoolP256r1.Arm

end

end

/-! brainpoolP256r1's comb meets the ECDSA generator result and write frame, which
signing, public-key derivation and verification share. -/

@[expose] public section

namespace VG.Proof.Ecdsa.Arm.BrainpoolP256r1
open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Impl.Weierstrass.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombS

theorem comb_words_eq (u : Bool) : tableWords (brainpoolp256r1CombWith u) Spec.BrainpoolP256r1.curve
    VG.Impl.BrainpoolP256r1.hcomb2 = brainpoolp256r1CombWords := by
  unfold brainpoolp256r1CombWords
  rfl

theorem comb_writes_cover (u : Bool) : ∀ w ∈ hPrepWf (brainpoolp256r1With u) ++ writes (brainpoolp256r1CombWith u),
    ∃ v ∈ genW (brainpoolp256r1With u), v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide +kernel +revert

theorem comb_fix_cover (u : Bool) : ∀ w ∈ hfixW (brainpoolp256r1With u), ∃ v ∈ genW (brainpoolp256r1With u),
    v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by cases u <;> decide +kernel

theorem comb_k_apart (u : Bool) : ∀ w ∈ genW (brainpoolp256r1With u),
    (brainpoolp256r1With u).sl K + 8 * (brainpoolp256r1With u).n ≤ w.1 ∨ w.1 + w.2 ≤ (brainpoolp256r1With u).sl K := by
  cases u <;> decide +kernel

/-- No scalar below `n` makes the comb's last addition exceptional. -/
theorem comb_last : evCheck Spec.BrainpoolP256r1.curve.n 19453566420135425601380619189843129380266226440613017250351032472424796640428 6 (fun e => evDig 6 0 e) 1 = true := by
  decide +kernel

/-- The comb as a generator, from `k` in `K`, with the constants in place. -/
theorem comb_body_ok (hC : Law Spec.BrainpoolP256r1.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (brainpoolp256r1With u) base g s.mem)
    (ht : TableMem s T brainpoolp256r1CombWords) (sym : State.addr (s.syms (brainpoolp256r1CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * brainpoolp256r1CombWords.length⟩ ⟨base, 4096⟩)
    (hk : sv (brainpoolp256r1With u) base s K = k) (hkl : k < 2 ^ 256) :
    WP isa (combGeneratorBrainpoolP256r1With u) s (GeneratorPostW (brainpoolp256r1With u) base k (genW (brainpoolp256r1With u)) s) := by
  rw [← comb_words_eq u] at ht hd
  obtain hT := (VG.Proof.BrainpoolP256r1.Arm.comb_top hC u)
  obtain hc0 : (brainpoolp256r1With u).hC0 (2 * ((brainpoolp256r1CombWith u).w * (brainpoolp256r1CombWith u).J + 2)) =
      19453566420135425601380619189843129380266226440613017250351032472424796640428 := by cases u <;> decide +kernel
  obtain hw : (brainpoolp256r1CombWith u).w = 6 := by cases u <;> rfl
  refine hGenSS_ok (brainpoolp256r1With_ok u) (by cases u <;> decide) hT hC
    (hsafe2A_of_prime hC hT.rows.onP hT.rows.dbl hT.rows.ord VG.Proof.BrainpoolP256r1.n_prime (by cases u <;> decide))
    (fun h => by cases u <;> (revert h; rw [Impl.Weierstrass.CombForm.ofA, ite_eq_right (by decide), ite_eq_right (by decide)]; nofun)) rfl rfl (comb_writes_cover u) (comb_fix_cover u)
    (by cases u <;> decide) (by cases u <;> decide) (by cases u <;> decide) (by cases u <;> decide +kernel)
    (fix := none) trivial (by cases u <;> decide +kernel) ?_
    hs hf F ht sym hd (by decide) (by decide) (comb_k_apart u) hk (by cases u <;> exact hkl)
  rw [hc0, hw]
  intro k _ _
  cases u <;> exact safe_of_evCheck comb_last (k % Spec.BrainpoolP256r1.curve.n) (Nat.mod_lt _ (by decide))

theorem comb_save_apart (u : Bool) : ∀ w ∈ (genW (brainpoolp256r1With u)),
    mulGSaveBrainpoolP256r1With u + 36 ≤ w.1 ∨ w.1 + w.2 ≤ mulGSaveBrainpoolP256r1With u := by
  cases u <;> decide +kernel

theorem comb_save_cover (u : Bool) :
    ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp (brainpoolp256r1With u).ladderCfg (brainpoolp256r1With u).wk ++ genX (brainpoolp256r1With u),
      v.1 ≤ mulGSaveBrainpoolP256r1With u ∧ mulGSaveBrainpoolP256r1With u + 36 ≤ v.1 + v.2 := by
  cases u <;> decide +kernel

/-- The comb as a generator, by a call of `vg_brainpoolp256r1_mul_g`, from `k` in `K`, with the constants in place. -/
theorem comb_generator_ok (hC : Law Spec.BrainpoolP256r1.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (brainpoolp256r1With u) base g s.mem)
    (ht : TableMem s T brainpoolp256r1CombWords) (sym : State.addr (s.syms (brainpoolp256r1CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * brainpoolp256r1CombWords.length⟩ ⟨base, 4096⟩)
    (hk : sv (brainpoolp256r1With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.BrainpoolP256r1.curve.len)) :
    WP isa (mulGeneratorBrainpoolP256r1With u) s (GeneratorPost (brainpoolp256r1With u) base k s) :=
  callGen_comb_ok (brainpoolp256r1With_ok u) _ (Impl.Weierstrass.Arm.mulGFnBrainpoolP256r1_noFrames u) (by cases u <;> decide)
    (by cases u <;> decide) (by cases u <;> decide) (comb_save_apart u) (comb_save_cover u) (genW_cover _)
    hs hf F ht sym hd hk fun hs₂ hf₂ F₂ ht₂ sym₂ hk₂ => comb_body_ok hC hs₂ hf₂ F₂ ht₂ sym₂ hd hk₂ hkl

/-- Setup and bit extraction preserve the ROM used by either signing or key generation. -/
theorem comb_generator_stage (hC : Law Spec.BrainpoolP256r1.curve) {u : Bool} {s₀ s : State} {base T : Addr} {A : Args}
    (S : St₁ (brainpoolp256r1With u) A s₀ base s) (sy : s.syms=s₀.syms)
    (ht : TableMem s₀ T brainpoolp256r1CombWords) (sym : State.addr (s₀.syms (brainpoolp256r1CombWith u).tsym)=T)
    (hd : Region.Disjoint ⟨T,8*brainpoolp256r1CombWords.length⟩ ⟨base,8192⟩) :
    WP isa (mulGeneratorBrainpoolP256r1With u) s (GeneratorPost (brainpoolp256r1With u) base (kv (brainpoolp256r1With u) A s₀) s) := by
  have frame : Frame [⟨base,8192⟩] s₀.mem s.mem := outside_frame
    (S.whole.outside (o := 0) (n := 8192) (by simp)) (Nat.le_refl _)
  have ht' := ht.of_frame (by rw [S.rest.rd,S.rest.wr]) frame
    (by simpa only [List.mem_singleton,forall_eq] using hd)
  exact comb_generator_ok hC S.scr S.far S.fixed ht' (by rw [sy]; exact sym)
    (hd.sub_right (Region.sub_prefix (by decide))) S.k
    (by rw [← S.k]; exact wordsVal_lt _ _ _ _)

end VG.Proof.Ecdsa.Arm.BrainpoolP256r1
