module

public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombH
public import VerifiedGarbage.Proof.Ecdsa.Arm.HCombSS
import VerifiedGarbage.Proof.P256.Prime
import VerifiedGarbage.Proof.Weierstrass.Law3
public import VerifiedGarbage.Impl.NatPairs
public import VerifiedGarbage.Impl.Ecdsa.P256.ArmComb
public import VerifiedGarbage.Proof.Ecdsa.Arm.Main
import VerifiedGarbage.Proof.Ecdsa.Arm.GenCall
import VerifiedGarbage.Proof.P256.Arm.CombLit
import VerifiedGarbage.Proof.Ecdsa.Arm.P256.Umaal
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Arm.MontModuli
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Weierstrass.Arm.LadderP
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Weierstrass.TCombWords
public import VerifiedGarbage.Proof.P256.HComb2
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.BytesLen

/-! ### `P256.Arm.Comb`, which this module and modules that import it used -/

section

/-!
# P-256's Hamburg comb on 32-bit ARM

The configuration the comb's proof takes (on the signature's layout: the
ladder's `R`, `a` and `3b`, zero at `ZERO`, `-y` in `ACC`, the bits of `B` in
the ladder's slots from `DX`), and the memory of satisfiable contracts with
its table: the table at 1 MiB, the working space at zero.
-/

@[expose] public section
namespace VG.Proof.P256.Arm
open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.P256
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH

theorem comb_layout (u : Bool := false) : Layout (p256CombWith u) := by
  refine ⟨by decide +revert,by decide +revert,?_,?_,?_,?_,?_⟩
  · exact ⟨by decide +revert,by decide +revert⟩
  all_goals decide +kernel +revert

theorem comb_spec : Proof.P256.hcomb2Spec = TCombSS.sSpec 5 25 3 := by decide

theorem comb_config (hC : Law Spec.P256.curve) (u : Bool := false) :
    HConfig (p256CombWith u) Spec.P256.curve
      (ptN Spec.P256.curve Proof.P256.hcomb2P) (hcomb2.take 25) 2
      ((VG.Impl.Ecdsa.Arm.p256With u).sl VG.Impl.Ecdsa.Arm.DX) where
  layout := comb_layout u
  fieldK := rfl
  fieldM := rfl
  modulus := Mont.p256p_ok
  unit := unitMod_pow_two (by decide +kernel +revert) _
  hamb := by
    have h := Proof.P256.hcomb2Rows hC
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

theorem top_layout (u : Bool := false) : Layout ((p256CombWith u).topK 3) := by
  refine ⟨by decide +revert,by decide +revert,?_,?_,?_,?_,?_⟩
  · exact ⟨by decide +revert,by decide +revert⟩
  all_goals decide +kernel +revert

theorem top_config (u : Bool := false) :
    TCombSS.TConfig ((p256CombWith u).topK 3) Spec.P256.curve 2
      ((VG.Impl.Ecdsa.Arm.p256With u).sl VG.Impl.Ecdsa.Arm.DX + 2 * (p256CombWith u).J * ((p256CombWith u).w - 3)) where
  layout := top_layout u
  fieldK := rfl
  fieldM := rfl
  modulus := Mont.p256p_ok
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

theorem comb_top (hC : Law Spec.P256.curve) (u : Bool := false) :
    TCombSS.STop (p256CombWith u) Spec.P256.curve (ptN Spec.P256.curve Proof.P256.hcomb2P) hcomb2 
      ((VG.Impl.Ecdsa.Arm.p256With u).sl VG.Impl.Ecdsa.Arm.DX) 3 where
  cfg := (comb_config hC u).toHConfigR
  top := top_config u
  rows := by
    have h := Proof.P256.hcomb2Rows hC
    rw [comb_spec] at h
    exact h
  ww := by decide +revert
  off := by decide +revert
  topOff := by decide +revert

theorem comb_words_length : p256CombWords.length = 3232 := by
  unfold p256CombWords
  rw [← List.take_append_drop 25 hcomb2, tcombWords, List.flatMap_append, List.length_append]
  rw [← tcombWords, ← tcombWords, tcombWords_length (H := 16) (J := 25) (by rfl) (by decide),
    tcombWords_length (H := 4) (J := 1) (by rfl) (by decide)]

@[irreducible] def combSatMem : Mem := constMem 0x100000 p256CombWords

def combSatState : State where
  gpr r := match r with
    | .r0 => 0x10000 | .r1 => 0x12000 | .r2 => 0x14000 | .r3 => 0x16000 | _ => 0
  sp := 0x20000
  n := false
  z := false
  c := false
  v := false
  mem := combSatMem
  rd := [⟨0x12000,32⟩,⟨0x14000,32⟩,⟨0x16000,32⟩,⟨0x20000,4⟩,⟨0x100000,25856⟩]
  wr := [⟨0x10000,64⟩,⟨0,8192⟩]
  syms _ := 0x100000

end VG.Proof.P256.Arm

end

end

/-! P-256's comb meets the ECDSA generator result and write frame, which
signing, public-key derivation and verification share. -/

@[expose] public section

namespace VG.Proof.Ecdsa.Arm.P256
open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Impl.Weierstrass.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombS

theorem comb_words_eq (u : Bool) : tableWords (p256CombWith u) Spec.P256.curve
    VG.Impl.P256.hcomb2 = p256CombWords := by
  unfold p256CombWords
  rfl

theorem comb_writes_cover (u : Bool) : ∀ w ∈ hPrepWf (p256With u) ++ writes (p256CombWith u),
    ∃ v ∈ genW (p256With u), v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide +kernel +revert

theorem comb_fix_cover (u : Bool) : ∀ w ∈ hfixW (p256With u), ∃ v ∈ genW (p256With u),
    v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by cases u <;> decide +kernel

theorem comb_k_apart (u : Bool) : ∀ w ∈ genW (p256With u),
    (p256With u).sl K + 8 * (p256With u).n ≤ w.1 ∨ w.1 + w.2 ≤ (p256With u).sl K := by
  cases u <;> decide +kernel

/-- The comb's code, from `k` in `K`, with the constants in place. -/
theorem comb_body_ok (hC : Law Spec.P256.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (p256With u) base g s.mem)
    (ht : TableMem s T p256CombWords) (sym : State.addr (s.syms (p256CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * p256CombWords.length⟩ ⟨base, 4096⟩)
    (hk : sv (p256With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.P256.curve.len)) :
    WP isa (combGeneratorP256With u) s (GeneratorPostW (p256With u) base k (genW (p256With u)) s) := by
  rw [← comb_words_eq u] at ht hd
  obtain hT := (VG.Proof.P256.Arm.comb_top hC u)
  obtain hc0 : (p256With u).hC0 (2 * ((p256CombWith u).w * (p256CombWith u).J + 3)) =
      13479973330436769029640167161636514720752401848517662473422308797783 := by cases u <;> decide +kernel
  obtain hw : (p256CombWith u).w = 5 := by cases u <;> rfl
  refine hGenSS_ok (p256With_ok u) (by cases u <;> decide) hT hC
    (hsafe2A_of_prime hC hT.rows.onP hT.rows.dbl hT.rows.ord VG.Proof.P256.n_prime (by cases u <;> decide))
    (fun _ => by cases u <;> (unfold AM3; decide)) rfl rfl (comb_writes_cover u) (comb_fix_cover u) (by cases u <;> decide) (by cases u <;> decide)
    (by cases u <;> decide) (by cases u <;> decide +kernel) (fix := none) trivial (by cases u <;> decide +kernel) ?_
    hs hf F ht sym hd (by decide) (by decide) (comb_k_apart u) hk (by cases u <;> exact hkl)
  rw [hc0, hw]
  intro k hk _
  obtain r := safe52 (n := Spec.P256.curve.n) (c0 := 13479973330436769029640167161636514720752401848517662473422308797783) (L := 8 * Spec.P256.curve.len)
    (by decide) (by decide +kernel) VG.Proof.P256.hcomb2Lo VG.Proof.P256.hcomb2Hi k (by cases u <;> exact hk)
  cases u <;> exact r

theorem comb_save_apart (u : Bool) : ∀ w ∈ genW (p256With u),
    mulGSaveP256With u + 36 ≤ w.1 ∨ w.1 + w.2 ≤ mulGSaveP256With u := by
  cases u <;> decide +kernel

theorem comb_save_cover (u : Bool) :
    ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp (p256With u).ladderCfg (p256With u).wk ++ genX (p256With u),
      v.1 ≤ mulGSaveP256With u ∧ mulGSaveP256With u + 36 ≤ v.1 + v.2 := by
  cases u <;> decide +kernel

/-- The comb as a generator, by a call of `vg_p256_mul_g`, from `k` in `K`, with the constants in place. -/
theorem comb_generator_ok (hC : Law Spec.P256.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (p256With u) base g s.mem)
    (ht : TableMem s T p256CombWords) (sym : State.addr (s.syms (p256CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * p256CombWords.length⟩ ⟨base, 4096⟩)
    (hk : sv (p256With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.P256.curve.len)) :
    WP isa (mulGeneratorP256With u) s (GeneratorPost (p256With u) base k s) :=
  callGen_comb_ok (p256With_ok u) _ (Impl.Weierstrass.Arm.mulGFnP256_noFrames u) (by cases u <;> decide)
    (by cases u <;> decide) (by cases u <;> decide) (comb_save_apart u) (comb_save_cover u) (genW_cover _)
    hs hf F ht sym hd hk fun hs₂ hf₂ F₂ ht₂ sym₂ hk₂ => comb_body_ok hC hs₂ hf₂ F₂ ht₂ sym₂ hd hk₂ hkl

/-- Setup and bit extraction preserve the ROM used by either signing or key generation. -/
theorem comb_generator_stage (hC : Law Spec.P256.curve) {u : Bool} {s₀ s : State} {base T : Addr} {A : Args}
    (S : St₁ (p256With u) A s₀ base s) (sy : s.syms=s₀.syms)
    (ht : TableMem s₀ T p256CombWords) (sym : State.addr (s₀.syms (p256CombWith u).tsym)=T)
    (hd : Region.Disjoint ⟨T,8*p256CombWords.length⟩ ⟨base,8192⟩) :
    WP isa (mulGeneratorP256With u) s (GeneratorPost (p256With u) base (kv (p256With u) A s₀) s) := by
  have frame : Frame [⟨base,8192⟩] s₀.mem s.mem := outside_frame
    (S.whole.outside (o := 0) (n := 8192) (by simp)) (Nat.le_refl _)
  have ht' := ht.of_frame (by rw [S.rest.rd,S.rest.wr]) frame
    (by simpa only [List.mem_singleton,forall_eq] using hd)
  exact comb_generator_ok hC S.scr S.far S.fixed ht' (by rw [sy]; exact sym)
    (hd.sub_right (Region.sub_prefix (by decide))) S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _)
      (VG.Proof.Weierstrass.ofBytes_bytesAt_lt _ _ Spec.P256.curve.len))

end VG.Proof.Ecdsa.Arm.P256
