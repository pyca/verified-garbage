module

public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombH
public import VerifiedGarbage.Proof.Ecdsa.Arm.HComb
public import VerifiedGarbage.Impl.NatPairs
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.ArmComb
public import VerifiedGarbage.Proof.Ecdsa.Arm.Main
import VerifiedGarbage.Proof.Ecdsa.Arm.GenCall
import VerifiedGarbage.Proof.BrainpoolP320r1.Arm.CombLit
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP320r1.Verified
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.BrainpoolP320r1.Comb7
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Weierstrass.Arm.LadderP
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Weierstrass.TCombWords
public import VerifiedGarbage.Proof.BrainpoolP320r1.HComb
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.BytesLen

/-! ### `BrainpoolP320r1.Arm.Comb`, which this module and modules that import it used -/

section

/-!
# brainpoolP320r1's Hamburg comb on 32-bit ARM

The configuration the comb's proof takes (on the signature's layout: the
ladder's `R`, `a` and `3b`, zero at `ZERO`, `-y` in `ACC`, the bits of `B` in
the ladder's slots from `DX`), and the memory of satisfiable contracts with
its table: the table at 1 MiB, the working space at zero.
-/

@[expose] public section
set_option exponentiation.threshold 512
namespace VG.Proof.BrainpoolP320r1.Arm
open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.BrainpoolP320r1
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH

theorem comb_layout (u : Bool := false) : Layout (brainpoolp320r1CombWith u) := by
  refine ⟨by decide +revert,by decide +revert,?_,?_,?_,?_,?_⟩
  · exact ⟨by decide +revert,by decide +revert⟩
  all_goals decide +kernel +revert

theorem comb_config (hC : Law Spec.BrainpoolP320r1.curve) (u : Bool := false) :
    HConfig (brainpoolp320r1CombWith u) Spec.BrainpoolP320r1.curve
      (ptN Spec.BrainpoolP320r1.curve Proof.BrainpoolP320r1.hcombP) hcomb 2
      ((VG.Impl.Ecdsa.Arm.brainpoolp320r1With u).sl VG.Impl.Ecdsa.Arm.DX) where
  layout := comb_layout u
  fieldK := rfl
  fieldM := rfl
  modulus := Mont.brainpoolp320r1p_ok
  unit := unitMod_pow_two (by decide +kernel +revert) _
  hamb := Proof.BrainpoolP320r1.hcombOk hC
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

theorem comb_words_length : brainpoolp320r1CombWords.length = 14720 := by
  unfold brainpoolp320r1CombWords
  rw [tcombWords_length (H := 64) (J := 23) (by rfl) (by decide)]

@[irreducible] def combSatMem : Mem := constMem 0x100000 brainpoolp320r1CombWords

def combSatState : State where
  gpr r := match r with
    | .r0 => 0x10000 | .r1 => 0x12000 | .r2 => 0x14000 | .r3 => 0x16000 | _ => 0
  sp := 0x20000
  n := false
  z := false
  c := false
  v := false
  mem := combSatMem
  rd := [⟨0x12000,40⟩,⟨0x14000,40⟩,⟨0x16000,40⟩,⟨0x20000,4⟩,⟨0x100000,117760⟩]
  wr := [⟨0x10000,80⟩,⟨0,8192⟩]
  syms _ := 0x100000

end VG.Proof.BrainpoolP320r1.Arm

end

end

/-! brainpoolP320r1's comb meets the ECDSA generator result and write frame, which
signing, public-key derivation and verification share. -/

@[expose] public section
set_option exponentiation.threshold 512

namespace VG.Proof.Ecdsa.Arm.BrainpoolP320r1
open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Impl.Weierstrass.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.Weierstrass.Arm.TComb

theorem comb_words_eq (u : Bool) : tableWords (brainpoolp320r1CombWith u) Spec.BrainpoolP320r1.curve
    VG.Impl.BrainpoolP320r1.hcomb = brainpoolp320r1CombWords := by
  unfold brainpoolp320r1CombWords
  rfl

theorem comb_writes_cover (u : Bool) : ∀ w ∈ hPrepWf (brainpoolp320r1With u) ++ writes (brainpoolp320r1CombWith u),
    ∃ v ∈ genW (brainpoolp320r1With u), v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide +kernel +revert

/-- The comb as a generator, from `k` in `K`, with the constants in place. -/
theorem comb_body_ok (hC : Law Spec.BrainpoolP320r1.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (brainpoolp320r1With u) base g s.mem)
    (ht : TableMem s T brainpoolp320r1CombWords) (sym : State.addr (s.syms (brainpoolp320r1CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * brainpoolp320r1CombWords.length⟩ ⟨base, 4096⟩)
    (hk : sv (brainpoolp320r1With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.BrainpoolP320r1.curve.len)) :
    WP isa (combGeneratorBrainpoolP320r1With u) s (GeneratorPostW (brainpoolp320r1With u) base k (genW (brainpoolp320r1With u)) s) := by
  rw [← comb_words_eq u] at ht hd
  exact hGen_ok (brainpoolp320r1With_ok u) (by cases u <;> decide) (VG.Proof.BrainpoolP320r1.Arm.comb_config hC u) hC
    rfl rfl (comb_writes_cover u) (by cases u <;> decide) (by cases u <;> decide) (by cases u <;> decide) hs hf F ht sym hd
    (by decide) (by decide) hk (fun h => nomatch h)
    (.inr ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; exact hkl, by cases u <;> decide⟩)

theorem comb_save_apart (u : Bool) : ∀ w ∈ (genW (brainpoolp320r1With u)),
    mulGSaveBrainpoolP320r1With u + 36 ≤ w.1 ∨ w.1 + w.2 ≤ mulGSaveBrainpoolP320r1With u := by
  cases u <;> decide +kernel

theorem comb_save_cover (u : Bool) :
    ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp (brainpoolp320r1With u).ladderCfg (brainpoolp320r1With u).wk ++ genX (brainpoolp320r1With u),
      v.1 ≤ mulGSaveBrainpoolP320r1With u ∧ mulGSaveBrainpoolP320r1With u + 36 ≤ v.1 + v.2 := by
  cases u <;> decide +kernel

/-- The comb as a generator, by a call of `vg_brainpoolp320r1_mul_g`, from `k` in `K`, with the constants in place. -/
theorem comb_generator_ok (hC : Law Spec.BrainpoolP320r1.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (brainpoolp320r1With u) base g s.mem)
    (ht : TableMem s T brainpoolp320r1CombWords) (sym : State.addr (s.syms (brainpoolp320r1CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * brainpoolp320r1CombWords.length⟩ ⟨base, 4096⟩)
    (hk : sv (brainpoolp320r1With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.BrainpoolP320r1.curve.len)) :
    WP isa (mulGeneratorBrainpoolP320r1With u) s (GeneratorPost (brainpoolp320r1With u) base k s) :=
  callGen_comb_ok (brainpoolp320r1With_ok u) _ (Impl.Weierstrass.Arm.mulGFnBrainpoolP320r1_noFrames u) (by cases u <;> decide)
    (by cases u <;> decide) (by cases u <;> decide) (comb_save_apart u) (comb_save_cover u) (genW_cover _)
    hs hf F ht sym hd hk fun hs₂ hf₂ F₂ ht₂ sym₂ hk₂ => comb_body_ok hC hs₂ hf₂ F₂ ht₂ sym₂ hd hk₂ hkl

/-- Setup and bit extraction preserve the ROM used by either signing or key generation. -/
theorem comb_generator_stage (hC : Law Spec.BrainpoolP320r1.curve) {u : Bool} {s₀ s : State} {base T : Addr} {A : Args}
    (S : St₁ (brainpoolp320r1With u) A s₀ base s) (sy : s.syms=s₀.syms)
    (ht : TableMem s₀ T brainpoolp320r1CombWords) (sym : State.addr (s₀.syms (brainpoolp320r1CombWith u).tsym)=T)
    (hd : Region.Disjoint ⟨T,8*brainpoolp320r1CombWords.length⟩ ⟨base,8192⟩) :
    WP isa (mulGeneratorBrainpoolP320r1With u) s (GeneratorPost (brainpoolp320r1With u) base (kv (brainpoolp320r1With u) A s₀) s) := by
  have frame : Frame [⟨base,8192⟩] s₀.mem s.mem := outside_frame
    (S.whole.outside (o := 0) (n := 8192) (by simp)) (Nat.le_refl _)
  have ht' := ht.of_frame (by rw [S.rest.rd,S.rest.wr]) frame
    (by simpa only [List.mem_singleton,forall_eq] using hd)
  exact comb_generator_ok hC S.scr S.far S.fixed ht' (by rw [sy]; exact sym)
    (hd.sub_right (Region.sub_prefix (by decide))) S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _)
      (VG.Proof.Weierstrass.ofBytes_bytesAt_lt _ _ Spec.BrainpoolP320r1.curve.len))

end VG.Proof.Ecdsa.Arm.BrainpoolP320r1
