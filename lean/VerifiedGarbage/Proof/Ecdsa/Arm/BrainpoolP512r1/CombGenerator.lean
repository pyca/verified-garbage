module

public import VerifiedGarbage.Impl.NatPairs
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombSSI
public import VerifiedGarbage.Proof.Ecdsa.Arm.HCombSSW
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.ArmComb
public import VerifiedGarbage.Proof.Ecdsa.Arm.Main
import VerifiedGarbage.Proof.Ecdsa.Arm.GenCall
import VerifiedGarbage.Proof.BrainpoolP512r1.Arm.CombLit
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP512r1.Config
import VerifiedGarbage.Proof.Weierstrass.Arm.TCombCorrect
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Weierstrass.TCombWords
public import VerifiedGarbage.Proof.BrainpoolP512r1.HComb2
import VerifiedGarbage.Proof.BrainpoolP512r1.Prime
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.BytesLen

/-! ### `BrainpoolP512r1.Arm.Comb`, which this module and modules that import it used -/

section

/-!
# brainpoolP512r1's Hamburg comb on 32-bit ARM

Its layout (the comb with one accumulator and the formulas inlined, on the
signature's: the ladder's `R`, `a` and `3b`, the entry in its `T`, `-y` in
its `D`, the accumulator in the slots past the numbered ones, zero at
`ZERO`, the bits of `B` in the windows' table), the configuration the comb's
proof takes, of its `42` full combs and its top comb, and the memory of
satisfiable contracts with its table: the table at 1 MiB, the working space
at zero.
-/

@[expose] public section
namespace VG.Proof.BrainpoolP512r1.Arm
open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.BrainpoolP512r1
open VG.Impl.Ecdsa.Arm (GX GY)
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombHI
open VG.Proof.Ecdsa.Arm VG.Proof.Ecdsa.Arm.BrainpoolP512r1

theorem comb_layout (u : Bool := false) : LayoutI (brainpoolp512r1CombWith u) where
  lad := pLadLay (px := GX) (py := GY) (brainpoolp512r1With_ok u) (by decide)
  wk := pLadWk (px := GX) (py := GY) (brainpoolp512r1With_ok u) (by decide)
  qT := by cases u <;> rfl
  negD := rfl
  zeroLe := by decide +revert
  zeroW := by decide +kernel +revert
  apart := ⟨by decide +kernel +revert, by decide +kernel +revert⟩

theorem comb_spec : Proof.BrainpoolP512r1.hcomb2Spec = TCombSS.sSpec 6 42 4 := by decide

set_option exponentiation.threshold 512 in
theorem comb_config (hC : Law Spec.BrainpoolP512r1.curve) (u : Bool := false) :
    HConfigI (brainpoolp512r1CombWith u) Spec.BrainpoolP512r1.curve
      (ptN Spec.BrainpoolP512r1.curve Proof.BrainpoolP512r1.hcomb2P) (hcomb2.take 42) 2
      (VG.Impl.Ecdsa.Arm.brainpoolp512r1With u).hbW ((VG.Impl.Ecdsa.Arm.brainpoolp512r1With u).sl VG.Impl.Ecdsa.Arm.ACC) where
  layout := comb_layout u
  fieldK := rfl
  fieldM := rfl
  modulus := Mont.brainpoolp512r1p_ok
  unit := unitMod_pow_two (by decide +kernel +revert) _
  hamb := by
    have h := Proof.BrainpoolP512r1.hcomb2Rows hC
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
  encRound := by decide +revert
  bitsLow := by decide +revert
  bitsEnd := by decide +revert
  encJ := by decide +revert
  encLast := by decide +revert
  encWs := by decide +revert
  encRow := by decide +revert
  encEntry := by decide +revert
  encH := by decide +revert
  bLe := by decide +revert
  bMo := by decide +revert
  bTmp := by decide +revert
  bSlots := by decide +revert
  bW := by decide +revert
  bZero := by decide +revert

theorem top_layout (u : Bool := false) : LayoutI ((brainpoolp512r1CombWith u).topK 4) where
  lad := pLadLay (px := GX) (py := GY) (brainpoolp512r1With_ok u) (by decide)
  wk := pLadWk (px := GX) (py := GY) (brainpoolp512r1With_ok u) (by decide)
  qT := by cases u <;> rfl
  negD := rfl
  zeroLe := by decide +revert
  zeroW := by decide +kernel +revert
  apart := ⟨by decide +kernel +revert, by decide +kernel +revert⟩

set_option exponentiation.threshold 512 in
theorem top_config (u : Bool := false) :
    TCombSSI.TConfigI ((brainpoolp512r1CombWith u).topK 4) Spec.BrainpoolP512r1.curve 2
      ((VG.Impl.Ecdsa.Arm.brainpoolp512r1With u).hbW + 2 * (brainpoolp512r1CombWith u).J * ((brainpoolp512r1CombWith u).w - 4))
      ((VG.Impl.Ecdsa.Arm.brainpoolp512r1With u).sl VG.Impl.Ecdsa.Arm.ACC) where
  layout := top_layout u
  fieldK := rfl
  fieldM := rfl
  modulus := Mont.brainpoolp512r1p_ok
  unit := unitMod_pow_two (by decide +kernel +revert) _
  one_lt := by decide +kernel +revert
  one := toM_one (unitMod_pow_two (by decide +kernel +revert) _)
  w2 := by decide +revert
  w9 := by decide +revert
  st10 := by decide +revert
  bitsLow := by decide +revert
  bitsEnd := by decide +revert
  encWs := by decide +revert
  encRow := by decide +revert
  encEntry := by decide +revert
  encH := by decide +revert
  bLe := by decide +revert
  bW := by decide +revert

/-- The comb's accumulator, in the three slots past the numbered ones. -/
theorem comb_acc (u : Bool) :
    VG.Proof.Weierstrass.Arm.TCombAI.AccOk (brainpoolp512r1CombWith u)
      ((VG.Impl.Ecdsa.Arm.brainpoolp512r1With u).sl VG.Impl.Ecdsa.Arm.ACC) (VG.Impl.Ecdsa.Arm.brainpoolp512r1With u).accW where
  le := by cases u <;> decide
  ne := by cases u <;> decide
  sl := by cases u <;> decide
  mo := by cases u <;> decide
  tmp := by cases u <;> decide
  b := by cases u <;> decide
  zero := by cases u <;> decide
  wx := by cases u <;> decide
  mR := by cases u <;> exact ⟨by decide, by decide⟩
  mA := by cases u <;> exact ⟨by decide, by decide⟩
  dR := by cases u <;> exact ⟨by decide, by decide⟩
  dA := by cases u <;> exact ⟨by decide, by decide⟩
  sg := by cases u <;> exact ⟨by decide, by decide⟩
  s3 := by cases u <;> exact ⟨by decide, by decide⟩

theorem comb_top (hC : Law Spec.BrainpoolP512r1.curve) (u : Bool := false) :
    TCombSSI.STopI (brainpoolp512r1CombWith u) Spec.BrainpoolP512r1.curve
      (ptN Spec.BrainpoolP512r1.curve Proof.BrainpoolP512r1.hcomb2P) hcomb2
      (VG.Impl.Ecdsa.Arm.brainpoolp512r1With u).hbW 4 ((VG.Impl.Ecdsa.Arm.brainpoolp512r1With u).sl VG.Impl.Ecdsa.Arm.ACC)
      (VG.Impl.Ecdsa.Arm.brainpoolp512r1With u).accW where
  cfg := comb_config hC u
  acc := comb_acc u
  top := top_config u
  rows := by
    have h := Proof.BrainpoolP512r1.hcomb2Rows hC
    rw [comb_spec] at h
    exact h
  ww := by decide +revert
  off := by decide +revert
  topOff := by decide +revert
  zok := ⟨by cases u <;> decide, by cases u <;> decide, by cases u <;> decide,
      by cases u <;> decide⟩
  rowWrap := by cases u <;> decide

set_option exponentiation.threshold 512 in
theorem comb_words_length : brainpoolp512r1CombWords.length = 21632 := by
  unfold brainpoolp512r1CombWords
  rw [← List.take_append_drop 42 hcomb2, tcombWords, List.flatMap_append, List.length_append]
  rw [← tcombWords, ← tcombWords, tcombWords_length (H := 32) (J := 42) (by rfl) (by decide),
    tcombWords_length (H := 8) (J := 1) (by rfl) (by decide)]

/-- The memory of the witnesses with the table: the table at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def combSatMem : Mem := constMem 0x100000 brainpoolp512r1CombWords

def combSatState : State where
  gpr r := match r with
    | .r0 => 0x10000 | .r1 => 0x12000 | .r2 => 0x14000 | .r3 => 0x16000 | _ => 0
  sp := 0x20000
  n := false
  z := false
  c := false
  v := false
  mem := combSatMem
  rd := [⟨0x12000,64⟩,⟨0x14000,64⟩,⟨0x16000,64⟩,⟨0x20000,4⟩,⟨0x100000,173056⟩]
  wr := [⟨0x10000,128⟩,⟨0,8192⟩]
  syms _ := 0x100000

end VG.Proof.BrainpoolP512r1.Arm

end

end

/-! brainpoolP512r1's comb meets the ECDSA generator result and write frame, which
signing, public-key derivation and verification share. -/

@[expose] public section

-- Powers of two up to `2^512` are evaluated.
set_option exponentiation.threshold 512
namespace VG.Proof.Ecdsa.Arm.BrainpoolP512r1
open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Impl.Weierstrass.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.Weierstrass.Arm.TComb

theorem comb_words_eq (u : Bool) : tableWords (brainpoolp512r1CombWith u) Spec.BrainpoolP512r1.curve
    VG.Impl.BrainpoolP512r1.hcomb2 = brainpoolp512r1CombWords := by
  unfold brainpoolp512r1CombWords
  rfl

/-- What the comb writes (`hGenSSW_ok`): `B`'s and its bits', `b`'s, the
ladder's, the accumulator's, and the fix's. -/
abbrev combW (u : Bool) : List (Nat × Nat) :=
  hPrepWRg (brainpoolp512r1With u) ++ (((brainpoolp512r1With u).sl ACC, 8 * (brainpoolp512r1CombWith u).L.M.n) ::
    VG.Proof.Weierstrass.Arm.TCombAI.lwA (brainpoolp512r1CombWith u) (brainpoolp512r1With u).accW) ++
    hfixW (brainpoolp512r1With u)

theorem comb_fixed (u : Bool) : FixedOk (brainpoolp512r1With u) (combW u) := by
  unfold FixedOk; cases u <;> decide +kernel

theorem comb_k_apart (u : Bool) : ∀ w ∈ combW u,
    (brainpoolp512r1With u).sl K + 8 * (brainpoolp512r1With u).n ≤ w.1 ∨ w.1 + w.2 ≤ (brainpoolp512r1With u).sl K := by
  cases u <;> decide +kernel

theorem comb_writes_cover (u : Bool) : ∀ w ∈ combW u,
    ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp (brainpoolp512r1With u).ladderCfg (brainpoolp512r1With u).wk ++
      genX (brainpoolp512r1With u), v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by
  cases u <;> decide +kernel

theorem comb_save_apart (u : Bool) : ∀ w ∈ combW u,
    mulGSaveBrainpoolP512r1With u + 36 ≤ w.1 ∨ w.1 + w.2 ≤ mulGSaveBrainpoolP512r1With u := by
  cases u <;> decide +kernel

theorem comb_save_cover (u : Bool) :
    ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp (brainpoolp512r1With u).ladderCfg (brainpoolp512r1With u).wk ++ genX (brainpoolp512r1With u),
      v.1 ≤ mulGSaveBrainpoolP512r1With u ∧ mulGSaveBrainpoolP512r1With u + 36 ≤ v.1 + v.2 := by
  cases u <;> decide +kernel

/-- No scalar below `n` makes the comb's last addition exceptional. -/
theorem comb_last : evCheck Spec.BrainpoolP512r1.curve.n 2229422861146182273958711091523346352658378088247019433189482128260853509830064224211446283761689233916290229908228385135329833599032262986539628445269963 6 (fun e => evDig 6 0 e) 1 = true := by
  decide +kernel

/-- The comb as a generator, from `k` in `K`, with the constants in place. -/
theorem comb_body_ok (hC : Law Spec.BrainpoolP512r1.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (brainpoolp512r1With u) base g s.mem)
    (ht : TableMem s T brainpoolp512r1CombWords) (sym : State.addr (s.syms (brainpoolp512r1CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * brainpoolp512r1CombWords.length⟩ ⟨base, 8192⟩)
    (hk : sv (brainpoolp512r1With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.BrainpoolP512r1.curve.len)) :
    WP isa (combGeneratorBrainpoolP512r1With u) s (GeneratorPostW (brainpoolp512r1With u) base k (combW u) s) := by
  rw [← comb_words_eq u] at ht hd
  obtain hT := VG.Proof.BrainpoolP512r1.Arm.comb_top hC u
  obtain hc0 : (brainpoolp512r1With u).hC0 (2 * ((brainpoolp512r1CombWith u).w * (brainpoolp512r1CombWith u).J + 4)) =
      2229422861146182273958711091523346352658378088247019433189482128260853509830064224211446283761689233916290229908228385135329833599032262986539628445269963 := by cases u <;> decide +kernel
  obtain hw : (brainpoolp512r1CombWith u).w = 6 := by cases u <;> rfl
  refine hGenSSW_ok (brainpoolp512r1With_ok u) (by cases u <;> decide) hT hC
    (hsafe2A_of_prime hC hT.rows.onP hT.rows.dbl hT.rows.ord VG.Proof.BrainpoolP512r1.n_prime (by cases u <;> decide))
    (fun h => by cases u <;> (revert h; rw [Impl.Weierstrass.CombForm.ofA, ite_eq_right (by decide),
      ite_eq_right (by decide)]; nofun)) rfl rfl (comb_fixed u)
    (fun w hw => ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩)
    (fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩)
    (by cases u <;> decide) (by cases u <;> decide) (by cases u <;> decide) (by cases u <;> decide +kernel)
    (fix := none) trivial (by cases u <;> decide +kernel) ?_
    hs hf F ht sym hd (by decide) (by decide) (comb_k_apart u) hk (by cases u <;> exact hkl)
  rw [hc0, hw]
  intro k _ _
  cases u <;> exact safe_of_evCheck comb_last (k % Spec.BrainpoolP512r1.curve.n) (Nat.mod_lt _ (by decide))

/-- The comb as a generator, by a call of `vg_brainpoolp512r1_mul_g`, from `k` in `K`, with the constants in place. -/
theorem comb_generator_ok (hC : Law Spec.BrainpoolP512r1.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (brainpoolp512r1With u) base g s.mem)
    (ht : TableMem s T brainpoolp512r1CombWords) (sym : State.addr (s.syms (brainpoolp512r1CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * brainpoolp512r1CombWords.length⟩ ⟨base, 8192⟩)
    (hk : sv (brainpoolp512r1With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.BrainpoolP512r1.curve.len)) :
    WP isa (mulGeneratorBrainpoolP512r1With u) s (GeneratorPost (brainpoolp512r1With u) base k s) :=
  callGen_comb_ok (brainpoolp512r1With_ok u) _ (Impl.Weierstrass.Arm.mulGFnBrainpoolP512r1_noFrames u) (by cases u <;> decide)
    (by cases u <;> decide) (by cases u <;> decide) (comb_save_apart u) (comb_save_cover u) (comb_writes_cover u)
    hs hf F ht sym (hd.sub_right (Region.sub_prefix (by decide))) hk fun hs₂ hf₂ F₂ ht₂ sym₂ hk₂ => comb_body_ok hC hs₂ hf₂ F₂ ht₂ sym₂ hd hk₂ hkl

/-- Setup and bit extraction preserve the ROM used by either signing or key generation. -/
theorem comb_generator_stage (hC : Law Spec.BrainpoolP512r1.curve) {u : Bool} {s₀ s : State} {base T : Addr} {A : Args}
    (S : St₁ (brainpoolp512r1With u) A s₀ base s) (sy : s.syms=s₀.syms)
    (ht : TableMem s₀ T brainpoolp512r1CombWords) (sym : State.addr (s₀.syms (brainpoolp512r1CombWith u).tsym)=T)
    (hd : Region.Disjoint ⟨T,8*brainpoolp512r1CombWords.length⟩ ⟨base,8192⟩) :
    WP isa (mulGeneratorBrainpoolP512r1With u) s (GeneratorPost (brainpoolp512r1With u) base (kv (brainpoolp512r1With u) A s₀) s) := by
  have frame : Frame [⟨base,8192⟩] s₀.mem s.mem := outside_frame
    (S.whole.outside (o := 0) (n := 8192) (by simp)) (Nat.le_refl _)
  have ht' := ht.of_frame (by rw [S.rest.rd,S.rest.wr]) frame
    (by simpa only [List.mem_singleton,forall_eq] using hd)
  exact comb_generator_ok hC S.scr S.far S.fixed ht' (by rw [sy]; exact sym) hd S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _)
      (VG.Proof.Weierstrass.ofBytes_bytesAt_lt _ _ Spec.BrainpoolP512r1.curve.len))

end VG.Proof.Ecdsa.Arm.BrainpoolP512r1
