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
public import VerifiedGarbage.Proof.P256.HComb54
import VerifiedGarbage.Proof.Weierstrass.HambDown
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

theorem comb_config (hC : Law Spec.P256.curve) (u : Bool := false) :
    HConfig (p256CombWith u) Spec.P256.curve
      (ptN Spec.P256.curve Proof.P256.hcomb54P) hcomb54 4
      ((VG.Impl.Ecdsa.Arm.p256With u).sl VG.Impl.Ecdsa.Arm.DX) where
  layout := comb_layout u
  fieldK := rfl
  fieldM := rfl
  modulus := Mont.p256p_ok
  unit := unitMod_pow_two (by decide +kernel +revert) _
  hamb := Proof.P256.hcomb54Ok hC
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

theorem comb_words_length : p256CombWords.length = 1664 := by
  unfold p256CombWords
  rw [tcombWords_length (H := 16) (J := 13) (by rfl) (by decide)]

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
  rd := [⟨0x12000,32⟩,⟨0x14000,32⟩,⟨0x16000,32⟩,⟨0x20000,4⟩,⟨0x100000,13312⟩]
  wr := [⟨0x10000,64⟩,⟨0,8192⟩]
  syms _ := 0x100000

end VG.Proof.P256.Arm

end

end

/-! P-256's comb meets the ECDSA generator result and write frame, which
signing, public-key derivation and verification share. -/

@[expose] public section
set_option exponentiation.threshold 512

namespace VG.Proof.Ecdsa.Arm.P256
open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Impl.Weierstrass.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombS

theorem comb_words_eq (u : Bool) : tableWords (p256CombWith u) Spec.P256.curve
    VG.Impl.P256.hcomb54 = p256CombWords := by
  unfold p256CombWords
  rfl

theorem comb_writes_cover (u : Bool) : ∀ w ∈ hPrepWf (p256With u) ++ writes (p256CombWith u),
    ∃ v ∈ genW (p256With u), v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by decide +kernel +revert

theorem comb_fix_cover (u : Bool) : ∀ w ∈ hfixW (p256With u), ∃ v ∈ genW (p256With u),
    v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by cases u <;> decide +kernel

theorem comb_k_apart (u : Bool) : ∀ w ∈ genW (p256With u),
    (p256With u).sl K + 8 * (p256With u).n ≤ w.1 ∨ w.1 + w.2 ≤ (p256With u).sl K := by
  cases u <;> decide +kernel

def combC0 : Nat := (2 ^ 260 - 1 - Spec.P256.curve.n) / 2

/-- The scalars whose `[k]G` the comb's last addition cannot give, which the code sets after it. -/
def combEx : List Nat := [69359, Spec.P256.curve.n - 69359]

/-- The incomplete additions of the combs from the top down are exact for every scalar from `1`
to `n - 1` but those of `combEx`, whose last addition is not (`oneOkX`, evaluated by the kernel). -/
theorem comb_one : oneOkX Spec.P256.curve.n 13 5 4 combC0 ((List.range 13).reverse) combEx = true := by
  decide +kernel

/-- And for `0`. -/
theorem comb_last0 : VG.Proof.Weierstrass.last0Ok Spec.P256.curve.n 5 4 = true := by
  decide +kernel

/-- No addition of the comb is exceptional for any `k` below `2^256` the fix does not set. -/
theorem comb_safe (u : Bool) : ∀ k < 2 ^ (8 * (p256With u).C.len),
    ¬ FixHit (p256With u) (some (69359, VG.Impl.P256.hcomb54G69359.1, VG.Impl.P256.hcomb54G69359.2)) k →
    SafeDown (p256With u).C (k % (p256With u).C.n + (p256With u).hC0 ((p256CombWith u).w * 4 * (p256CombWith u).J))
      (p256CombWith u).w (p256CombWith u).J 4 := by
  intro k hk hx
  obtain hc0 : (p256With u).hC0 ((p256CombWith u).w * 4 * (p256CombWith u).J) = combC0 := by
    cases u <;> rfl
  obtain hw : (p256CombWith u).w = 5 := by cases u <;> rfl
  obtain hJ : (p256CombWith u).J = 13 := by cases u <;> rfl
  obtain hCC : (p256With u).C = Spec.P256.curve := by cases u <;> rfl
  obtain hL : 8 * (p256With u).C.len = 256 := by cases u <;> rfl
  rw [hc0, hw, hJ, hCC]
  rw [hL] at hk
  simp only [FixHit, hCC, not_or] at hx
  obtain ⟨x1, x2, x3⟩ := hx
  generalize hN : Spec.P256.curve.n = N at x2 x3 ⊢
  obtain hN1 : 69359 < N ∧ 2 ^ 256 < 2 * N - 69359 := by rw [← hN]; decide
  have hex : k % N ∉ [69359, N - 69359] := by
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases Nat.lt_or_ge k N with h | h
    · rw [Nat.mod_eq_of_lt h] at hm; omega_using [hm, x1, x3]
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega_using [hk, hN1])] at hm
      omega_using [hm, h, x2, hk, hN1]
  subst hN
  exact safeDown_of_oneOkX (ex := combEx) (by decide) (by decide) (by decide) (by decide) (by decide)
    comb_one comb_last0 (by decide +kernel) rfl (Nat.mod_lt _ (by decide)) hex

/-- The comb's code, from `k` in `K`, with the constants in place. -/
theorem comb_body_ok (hC : Law Spec.P256.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (p256With u) base g s.mem)
    (ht : TableMem s T p256CombWords) (sym : State.addr (s.syms (p256CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * p256CombWords.length⟩ ⟨base, 4096⟩)
    (hk : sv (p256With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.P256.curve.len)) :
    WP isa (combGeneratorP256With u) s (GeneratorPostW (p256With u) base k (genW (p256With u)) s) := by
  rw [← comb_words_eq u] at ht hd
  obtain hT := (VG.Proof.P256.Arm.comb_config hC u).hamb
  obtain hfix : FixOk (p256With u) (some (69359, VG.Impl.P256.hcomb54G69359.1, VG.Impl.P256.hcomb54G69359.2)) := by
    refine ⟨by cases u <;> decide +kernel, ?_, ?_, ?_⟩
    · cases u <;> exact VG.Proof.P256.mul69359 hC
    · cases u <;> exact VG.Proof.P256.mulN69359 hC
    · cases u <;> exact mul_eq_of_mod hC hT.onP hT.dbl hT.ord (by decide) (N := 256) (by decide +kernel) (by decide)
        (by decide +kernel) (Nat.add_mod_left _ _).symm
  exact hGenSD_ok (p256With_ok u) (by cases u <;> decide) (VG.Proof.P256.Arm.comb_config hC u) hC
    (hsafe2_of_prime hC hT.onP hT.dbl hT.ord (by unfold AM3; decide) VG.Proof.P256.n_prime (by decide)
      (by cases u <;> decide))
    rfl rfl (comb_writes_cover u) (comb_fix_cover u) (by cases u <;> decide) (by cases u <;> decide)
    (by cases u <;> decide +kernel) (by cases u <;> decide +kernel) hfix (comb_safe u)
    hs hf F ht sym hd (by decide) (by decide) (comb_k_apart u) hk (by cases u <;> exact hkl)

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
