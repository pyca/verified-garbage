module

public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombH
public import VerifiedGarbage.Proof.Ecdsa.Arm.HCombSS
import VerifiedGarbage.Proof.P224.Prime
import VerifiedGarbage.Proof.Weierstrass.Law3
public import VerifiedGarbage.Impl.NatPairs
public import VerifiedGarbage.Impl.Ecdsa.P224.ArmComb
public import VerifiedGarbage.Proof.Ecdsa.Arm.Main
import VerifiedGarbage.Proof.Ecdsa.Arm.GenCall
import VerifiedGarbage.Proof.P224.Arm.CombLit
import VerifiedGarbage.Proof.Ecdsa.Arm.P224.Umaal
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Arm.MontModuli
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.BytesLen
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Weierstrass.Arm.LadderP
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Weierstrass.TCombWords
public import VerifiedGarbage.Proof.P224.HComb2
import VerifiedGarbage.Proof.Framework.Offset

/-! ### `P224.Arm.Comb`, which this module and modules that import it used -/

section

/-!
# P-224's Hamburg comb on 32-bit ARM

The configuration the comb's proof takes (on the signature's layout: the
ladder's `R`, `a` and `3b`, zero at `ZERO`, `-y` in `ACC`, the bits of `B` in
the ladder's slots from `DX`), and the memory of satisfiable contracts with
its table: the table at 1 MiB, the working space at zero.
-/

@[expose] public section
namespace VG.Proof.P224.Arm
open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.P224
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH

theorem comb_layout (u : Bool := false) : Layout (p224CombWith u) := by
  refine ⟨by decide +revert,by decide +revert,?_,?_,?_,?_,?_⟩
  · exact ⟨by decide +revert,by decide +revert⟩
  all_goals decide +kernel +revert

theorem comb_spec : Proof.P224.hcomb2Spec = TCombSS.sSpec 6 18 4 := by decide

theorem comb_config (hC : Law Spec.P224.curve) (u : Bool := false) :
    HConfig (p224CombWith u) Spec.P224.curve
      (ptN Spec.P224.curve Proof.P224.hcomb2P) (hcomb2.take 18) 2
      ((VG.Impl.Ecdsa.Arm.p224With u).sl VG.Impl.Ecdsa.Arm.DX) where
  layout := comb_layout u
  fieldK := rfl
  fieldM := rfl
  modulus := Mont.p224p_ok
  unit := unitMod_pow_two (by decide +kernel +revert) _
  hamb := by
    have h := Proof.P224.hcomb2Rows hC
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

theorem top_layout (u : Bool := false) : Layout ((p224CombWith u).topK 4) := by
  refine ⟨by decide +revert,by decide +revert,?_,?_,?_,?_,?_⟩
  · exact ⟨by decide +revert,by decide +revert⟩
  all_goals decide +kernel +revert

theorem top_config (u : Bool := false) :
    TCombSS.TConfig ((p224CombWith u).topK 4) Spec.P224.curve 2
      ((VG.Impl.Ecdsa.Arm.p224With u).sl VG.Impl.Ecdsa.Arm.DX + 2 * (p224CombWith u).J * ((p224CombWith u).w - 4)) where
  layout := top_layout u
  fieldK := rfl
  fieldM := rfl
  modulus := Mont.p224p_ok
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

theorem comb_top (hC : Law Spec.P224.curve) (u : Bool := false) :
    TCombSS.STop (p224CombWith u) Spec.P224.curve (ptN Spec.P224.curve Proof.P224.hcomb2P) hcomb2 
      ((VG.Impl.Ecdsa.Arm.p224With u).sl VG.Impl.Ecdsa.Arm.DX) 4 where
  cfg := (comb_config hC u).toHConfigR
  top := top_config u
  rows := by
    have h := Proof.P224.hcomb2Rows hC
    rw [comb_spec] at h
    exact h
  ww := by decide +revert
  off := by decide +revert
  topOff := by decide +revert

theorem comb_words_length : p224CombWords.length = 4672 := by
  unfold p224CombWords
  rw [← List.take_append_drop 18 hcomb2, tcombWords, List.flatMap_append, List.length_append]
  rw [← tcombWords, ← tcombWords, tcombWords_length (H := 32) (J := 18) (by rfl) (by decide),
    tcombWords_length (H := 8) (J := 1) (by rfl) (by decide)]

@[irreducible] def combSatMem : Mem := constMem 0x100000 p224CombWords

def combSatState : State where
  gpr r := match r with
    | .r0 => 0x10000 | .r1 => 0x12000 | .r2 => 0x14000 | .r3 => 0x16000 | _ => 0
  sp := 0x20000
  n := false
  z := false
  c := false
  v := false
  mem := combSatMem
  rd := [⟨0x12000,28⟩,⟨0x14000,28⟩,⟨0x16000,28⟩,⟨0x20000,4⟩,⟨0x100000,37376⟩]
  wr := [⟨0x10000,56⟩,⟨0,8192⟩]
  syms _ := 0x100000

end VG.Proof.P224.Arm

end

end

/-! P-224's comb meets the ECDSA generator result and write frame, which
signing, public-key derivation and verification share. -/

@[expose] public section

namespace VG.Proof.Ecdsa.Arm.P224
open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Impl.Weierstrass.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombS

theorem comb_words_eq (u : Bool) : tableWords (p224CombWith u) Spec.P224.curve
    VG.Impl.P224.hcomb2 = p224CombWords := by
  unfold p224CombWords
  rfl

theorem comb_writes_cover (u : Bool) : ∀ w ∈ hPrepWf (p224With u) ++ writes (p224CombWith u),
    ∃ v ∈ genW (p224With u), v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide +kernel +revert

theorem comb_fix_cover (u : Bool) : ∀ w ∈ hfixW (p224With u), ∃ v ∈ genW (p224With u),
    v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by cases u <;> decide +kernel

theorem comb_k_apart (u : Bool) : ∀ w ∈ genW (p224With u),
    (p224With u).sl K + 8 * (p224With u).n ≤ w.1 ∨ w.1 + w.2 ≤ (p224With u).sl K := by
  cases u <;> decide +kernel

/-- The comb's code, from `k` in `K`, with the constants in place. -/
theorem comb_body_ok (hC : Law Spec.P224.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (p224With u) base g s.mem)
    (ht : TableMem s T p224CombWords) (sym : State.addr (s.syms (p224CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * p224CombWords.length⟩ ⟨base, 4096⟩)
    (hk : sv (p224With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.P224.curve.len)) :
    WP isa (combGeneratorP224With u) s (GeneratorPostW (p224With u) base k (genW (p224With u)) s) := by
  rw [← comb_words_eq u] at ht hd
  obtain hT := (VG.Proof.P224.Arm.comb_top hC u)
  obtain hc0 : (p224With u).hC0 (2 * ((p224CombWith u).w * (p224CombWith u).J + 4)) =
      2366589668354058090379710443940577 := by cases u <;> decide +kernel
  obtain hw : (p224CombWith u).w = 6 := by cases u <;> rfl
  obtain hG : Spec.Weierstrass.mul 1235 (Spec.Weierstrass.G (p224With u).C) =
      ptN (p224With u).C (VG.Impl.P224.hcomb2G1235.1, VG.Impl.P224.hcomb2G1235.2) := by
    cases u <;> exact VG.Proof.P224.mul1235 hC
  obtain hGn : Spec.Weierstrass.mul ((p224With u).C.n - 1235) (Spec.Weierstrass.G (p224With u).C) =
      ptN (p224With u).C (VG.Impl.P224.hcomb2G1235.1, (p224With u).C.p - VG.Impl.P224.hcomb2G1235.2) := by
    cases u <;> exact VG.Proof.P224.mulN1235 hC
  obtain hG2 : Spec.Weierstrass.mul ((p224With u).C.n + 1235) (Spec.Weierstrass.G (p224With u).C) =
      Spec.Weierstrass.mul 1235 (Spec.Weierstrass.G (p224With u).C) := by
    cases u <;> exact mul_eq_of_mod hC hT.rows.onP hT.rows.dbl hT.rows.ord (by decide) (N := 224) (by decide +kernel)
      (by decide) (by decide +kernel) (Nat.add_mod_left _ _).symm
  refine hGenSS_ok (p224With_ok u) (by cases u <;> decide) hT hC
    (hsafe2A_of_prime hC hT.rows.onP hT.rows.dbl hT.rows.ord VG.Proof.P224.n_prime (by cases u <;> decide))
    (fun _ => by cases u <;> (unfold AM3; decide)) rfl rfl (comb_writes_cover u) (comb_fix_cover u) (by cases u <;> decide) (by cases u <;> decide)
    (by cases u <;> decide) (by cases u <;> decide +kernel)
    (fix := some (1235, VG.Impl.P224.hcomb2G1235.1, VG.Impl.P224.hcomb2G1235.2))
    ⟨by cases u <;> decide +kernel, hG, hGn, hG2⟩ (by cases u <;> decide +kernel) ?_
    hs hf F ht sym hd (by decide) (by decide) (comb_k_apart u) hk (by cases u <;> exact hkl)
  rw [hc0, hw]
  intro k hk hx
  simp only [FixHit, not_or] at hx
  obtain ⟨a1, a2, a3⟩ := hx
  obtain r := safe62 (n := Spec.P224.curve.n) (c0 := 2366589668354058090379710443940577)
    (k1 := 1235) (L := 8 * Spec.P224.curve.len) (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) VG.Proof.P224.hcomb2Lo VG.Proof.P224.hcomb2Hi k (by cases u <;> exact hk)
    (by cases u <;> exact a1) (by cases u <;> exact a2) (by cases u <;> exact a3)
  cases u <;> exact r

theorem comb_save_apart (u : Bool) : ∀ w ∈ genW (p224With u),
    mulGSaveP224With u + 36 ≤ w.1 ∨ w.1 + w.2 ≤ mulGSaveP224With u := by
  cases u <;> decide +kernel

theorem comb_save_cover (u : Bool) :
    ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp (p224With u).ladderCfg (p224With u).wk ++ genX (p224With u),
      v.1 ≤ mulGSaveP224With u ∧ mulGSaveP224With u + 36 ≤ v.1 + v.2 := by
  cases u <;> decide +kernel

/-- The comb as a generator, by a call of `vg_p224_mul_g`, from `k` in `K`, with the constants in place. -/
theorem comb_generator_ok (hC : Law Spec.P224.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (p224With u) base g s.mem)
    (ht : TableMem s T p224CombWords) (sym : State.addr (s.syms (p224CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * p224CombWords.length⟩ ⟨base, 4096⟩)
    (hk : sv (p224With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.P224.curve.len)) :
    WP isa (mulGeneratorP224With u) s (GeneratorPost (p224With u) base k s) :=
  callGen_comb_ok (p224With_ok u) _ (Impl.Weierstrass.Arm.mulGFnP224_noFrames u) (by cases u <;> decide)
    (by cases u <;> decide) (by cases u <;> decide) (comb_save_apart u) (comb_save_cover u) (genW_cover _)
    hs hf F ht sym hd hk fun hs₂ hf₂ F₂ ht₂ sym₂ hk₂ => comb_body_ok hC hs₂ hf₂ F₂ ht₂ sym₂ hd hk₂ hkl

/-- Setup and bit extraction preserve the ROM used by either signing or key generation. -/
theorem comb_generator_stage (hC : Law Spec.P224.curve) {u : Bool} {s₀ s : State} {base T : Addr} {A : Args}
    (S : St₁ (p224With u) A s₀ base s) (sy : s.syms=s₀.syms)
    (ht : TableMem s₀ T p224CombWords) (sym : State.addr (s₀.syms (p224CombWith u).tsym)=T)
    (hd : Region.Disjoint ⟨T,8*p224CombWords.length⟩ ⟨base,8192⟩) :
    WP isa (mulGeneratorP224With u) s (GeneratorPost (p224With u) base (kv (p224With u) A s₀) s) := by
  have frame : Frame [⟨base,8192⟩] s₀.mem s.mem := outside_frame
    (S.whole.outside (o := 0) (n := 8192) (by simp)) (Nat.le_refl _)
  have ht' := ht.of_frame (by rw [S.rest.rd,S.rest.wr]) frame
    (by simpa only [List.mem_singleton,forall_eq] using hd)
  exact comb_generator_ok hC S.scr S.far S.fixed ht' (by rw [sy]; exact sym)
    (hd.sub_right (Region.sub_prefix (by decide))) S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _)
      (VG.Proof.Weierstrass.ofBytes_bytesAt_lt _ _ Spec.P224.curve.len))

end VG.Proof.Ecdsa.Arm.P224
