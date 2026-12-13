module

public import VerifiedGarbage.Impl.NatPairs
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombHI
public import VerifiedGarbage.Proof.Ecdsa.Arm.HCombSSW
import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.Weierstrass.Law3
public import VerifiedGarbage.Impl.Ecdsa.P521.ArmComb
public import VerifiedGarbage.Proof.Ecdsa.Arm.Main
import VerifiedGarbage.Proof.Ecdsa.Arm.GenCall
import VerifiedGarbage.Proof.P521.Arm.CombLit
import VerifiedGarbage.Proof.Ecdsa.Arm.P521.Umaal
import VerifiedGarbage.Proof.Ecdsa.Arm.P521.Verified
import VerifiedGarbage.Proof.Weierstrass.Arm.MontModuli
import VerifiedGarbage.Proof.Weierstrass.Arm.TCombCorrect
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Weierstrass.TCombWords
public import VerifiedGarbage.Proof.P521.HComb63
import VerifiedGarbage.Proof.Weierstrass.HambDown
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.BytesLen

/-! ### `P521.Arm.Comb`, which this module and modules that import it used -/

section

/-!
# P-521's Hamburg comb on 32-bit ARM

Its layout (the comb with one accumulator and the formulas inlined, on the
signature's: the ladder's `R`, `a` and `3b`, the entry in its `T`, `-y` in
its `D`, the accumulator in the slots past the numbered ones, zero at
`ZERO`, the bits of `B` in the windows' table), the configuration the comb's
proof takes, and the memory of satisfiable contracts with its table: the
table at 1 MiB, the working space at zero.
-/

@[expose] public section
namespace VG.Proof.P521.Arm
open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.P521
open VG.Impl.Ecdsa.Arm (GX GY)
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombHI
open VG.Proof.Ecdsa.Arm VG.Proof.Ecdsa.Arm.P521

theorem comb_layout (u : Bool := false) : LayoutI (p521CombWith u) where
  lad := pLadLay (px := GX) (py := GY) (p521With_ok u) (by decide)
  wk := pLadWk (px := GX) (py := GY) (p521With_ok u) (by decide)
  qT := by cases u <;> rfl
  negD := rfl
  zeroLe := by decide +revert
  zeroW := by decide +kernel +revert
  apart := ⟨by decide +kernel +revert, by decide +kernel +revert⟩

set_option exponentiation.threshold 1024 in
theorem comb_config (hC : Law Spec.P521.curve) (u : Bool := false) :
    HConfigI (p521CombWith u) Spec.P521.curve
      (ptN Spec.P521.curve Proof.P521.hcomb63P) hcomb63 3
      (VG.Impl.Ecdsa.Arm.p521With u).hbW ((VG.Impl.Ecdsa.Arm.p521With u).sl VG.Impl.Ecdsa.Arm.ACC) where
  layout := comb_layout u
  fieldK := rfl
  fieldM := rfl
  modulus := Mont.p521p_ok
  unit := unitMod_pow_two (by decide +kernel +revert) _
  hamb := Proof.P521.hcomb63Ok hC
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

set_option exponentiation.threshold 1024 in
theorem comb_words_length : p521CombWords.length = 16704 := by
  unfold p521CombWords
  rw [tcombWords_length (H := 32) (J := 29) (by rfl) (by decide)]

/-- The memory of the witnesses with the table: the table at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def combSatMem : Mem := constMem 0x100000 p521CombWords

def combSatState : State where
  gpr r := match r with
    | .r0 => 0x10000 | .r1 => 0x12000 | .r2 => 0x14000 | .r3 => 0x16000 | _ => 0
  sp := 0x20000
  n := false
  z := false
  c := false
  v := false
  mem := combSatMem
  rd := [⟨0x12000,66⟩,⟨0x14000,66⟩,⟨0x16000,66⟩,⟨0x20000,4⟩,⟨0x100000,133632⟩]
  wr := [⟨0x10000,132⟩,⟨0,8192⟩]
  syms _ := 0x100000

end VG.Proof.P521.Arm

end

end

/-! P-521's comb meets the ECDSA generator result and write frame, which
signing, public-key derivation and verification share. -/

@[expose] public section

-- Powers of two up to `2^576` are evaluated.
set_option exponentiation.threshold 1024
namespace VG.Proof.Ecdsa.Arm.P521
open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Impl.Weierstrass.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.Weierstrass.Arm.TComb

theorem comb_words_eq (u : Bool) : tableWords (p521CombWith u) Spec.P521.curve
    VG.Impl.P521.hcomb63 = p521CombWords := by
  unfold p521CombWords
  rfl

/-- What the comb writes (`hGenUW_ok`): `k mod n`'s, `B`'s and its bits',
`b`'s, the ladder's, the accumulator's, and the fix's. -/
abbrev combW (u : Bool) : List (Nat × Nat) :=
  hPrepWMg (p521With u) ++ (((p521With u).sl ACC, 8 * (p521CombWith u).L.M.n) ::
    VG.Proof.Weierstrass.Arm.TCombAI.lwA (p521CombWith u) (p521With u).accW) ++ hfixW (p521With u)

theorem comb_fixed (u : Bool) : FixedOk (p521With u) (combW u) := by
  unfold FixedOk; cases u <;> decide +kernel

theorem comb_k_apart (u : Bool) : ∀ w ∈ combW u,
    (p521With u).sl K + 8 * (p521With u).n ≤ w.1 ∨ w.1 + w.2 ≤ (p521With u).sl K := by
  cases u <;> decide +kernel

theorem comb_writes_cover (u : Bool) : ∀ w ∈ combW u,
    ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp (p521With u).ladderCfg (p521With u).wk ++
      genX (p521With u), v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 := by
  cases u <;> decide +kernel

theorem comb_save_apart (u : Bool) : ∀ w ∈ combW u,
    mulGSaveP521With u + 36 ≤ w.1 ∨ w.1 + w.2 ≤ mulGSaveP521With u := by
  cases u <;> decide +kernel

theorem comb_save_cover (u : Bool) :
    ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp (p521With u).ladderCfg (p521With u).wk ++ genX (p521With u),
      v.1 ≤ mulGSaveP521With u ∧ mulGSaveP521With u + 36 ≤ v.1 + v.2 := by
  cases u <;> decide +kernel

/-- The comb's accumulator, in the three slots past the numbered ones. -/
theorem comb_acc (u : Bool) :
    VG.Proof.Weierstrass.Arm.TCombAI.AccOk (p521CombWith u) ((p521With u).sl ACC) (p521With u).accW where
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

/-- The comb's configuration: `comb_config`, the accumulator, and its XYZZ slots distinct. -/
theorem comb_ucfg (hC : Law Spec.P521.curve) (u : Bool) :
    VG.Proof.Weierstrass.Arm.TCombUI.UCfgI (p521CombWith u) Spec.P521.curve
      (ptN Spec.P521.curve Proof.P521.hcomb63P) VG.Impl.P521.hcomb63 3 (p521With u).hbW ((p521With u).sl ACC)
      (p521With u).accW where
  cfg := VG.Proof.P521.Arm.comb_config hC u
  acc := comb_acc u
  zok := ⟨by cases u <;> decide, by cases u <;> decide, by cases u <;> decide, by cases u <;> decide⟩

/-- `B`'s offset for the comb's `522` bits. -/
def combC0 : Nat := (2 ^ 522 - 1 - Spec.P521.curve.n) / 2

/-- The incomplete additions of the combs from the top down are exact for every scalar from `1`
to `n - 1` (`oneOk`, evaluated by the kernel). -/
theorem comb_one : oneOk Spec.P521.curve.n 29 6 3 combC0 ((List.range 29).reverse) = true := by
  decide +kernel

/-- And for `0`. -/
theorem comb_last0 : VG.Proof.Weierstrass.last0Ok Spec.P521.curve.n 6 3 = true := by
  decide +kernel

/-- No addition of the comb is exceptional for any `k < n`. -/
theorem comb_safe (u : Bool) : ∀ k < Spec.P521.curve.n,
    VG.Proof.Weierstrass.Arm.TCombUI.SafeU Spec.P521.curve
      (k + (p521With u).hC0 (3 * ((p521CombWith u).w * (p521CombWith u).J))) (p521CombWith u).w
      (p521CombWith u).J 3 := by
  intro k hk
  obtain hc0 : (p521With u).hC0 (3 * ((p521CombWith u).w * (p521CombWith u).J)) = combC0 := by
    cases u <;> rfl
  obtain hw : (p521CombWith u).w = 6 := by cases u <;> rfl
  obtain hJ : (p521CombWith u).J = 29 := by cases u <;> rfl
  rw [hc0, hw, hJ]
  exact VG.Proof.Weierstrass.Arm.TCombUI.safeU_of_oneOk (by decide) (by decide) (by decide) (by decide) (by decide)
    comb_one comb_last0 (by decide +kernel) rfl hk

/-- The comb's code, from `k` in `K`, with the constants in place. -/
theorem comb_body_ok (hC : Law Spec.P521.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (p521With u) base g s.mem)
    (ht : TableMem s T p521CombWords) (sym : State.addr (s.syms (p521CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * p521CombWords.length⟩ ⟨base, 8192⟩)
    (hk : sv (p521With u) base s K = k) (_hkl : k < 2 ^ (8 * Spec.P521.curve.len)) :
    WP isa (combGeneratorP521With u) s (GeneratorPostW (p521With u) base k (combW u) s) := by
  rw [← comb_words_eq u] at ht hd
  obtain hT := comb_ucfg hC u
  exact hGenUW_ok (p521With_ok u) (by cases u <;> decide) hT hC
    (hsafe2A_of_prime hC hT.cfg.hamb.onP hT.cfg.hamb.dbl hT.cfg.hamb.ord VG.Proof.P521.n_prime (by cases u <;> decide))
    (fun _ => by cases u <;> (unfold AM3; decide)) rfl rfl (comb_fixed u)
    (fun w hw => ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩)
    (fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩)
    (by cases u <;> decide) (by cases u <;> decide) (by cases u <;> decide +kernel) (comb_safe u)
    hs hf F ht sym hd (by decide) (by decide) (comb_k_apart u) hk

/-- The comb as a generator, by a call of `vg_p521_mul_g`, from `k` in `K`, with the constants in place. -/
theorem comb_generator_ok (hC : Law Spec.P521.curve) {u : Bool} {s : State} {base T : Addr} {k : Nat}
    (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed (p521With u) base g s.mem)
    (ht : TableMem s T p521CombWords) (sym : State.addr (s.syms (p521CombWith u).tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * p521CombWords.length⟩ ⟨base, 8192⟩)
    (hk : sv (p521With u) base s K = k) (hkl : k < 2 ^ (8 * Spec.P521.curve.len)) :
    WP isa (mulGeneratorP521With u) s (GeneratorPost (p521With u) base k s) :=
  callGen_comb_ok (p521With_ok u) _ (Impl.Weierstrass.Arm.mulGFnP521_noFrames u) (by cases u <;> decide)
    (by cases u <;> decide) (by cases u <;> decide) (comb_save_apart u) (comb_save_cover u) (comb_writes_cover u)
    hs hf F ht sym (hd.sub_right (Region.sub_prefix (by decide))) hk
    fun hs₂ hf₂ F₂ ht₂ sym₂ hk₂ => comb_body_ok hC hs₂ hf₂ F₂ ht₂ sym₂ hd hk₂ hkl

/-- Setup and bit extraction preserve the ROM used by either signing or key generation. -/
theorem comb_generator_stage (hC : Law Spec.P521.curve) {u : Bool} {s₀ s : State} {base T : Addr} {A : Args}
    (S : St₁ (p521With u) A s₀ base s) (sy : s.syms=s₀.syms)
    (ht : TableMem s₀ T p521CombWords) (sym : State.addr (s₀.syms (p521CombWith u).tsym)=T)
    (hd : Region.Disjoint ⟨T,8*p521CombWords.length⟩ ⟨base,8192⟩) :
    WP isa (mulGeneratorP521With u) s (GeneratorPost (p521With u) base (kv (p521With u) A s₀) s) := by
  have frame : Frame [⟨base,8192⟩] s₀.mem s.mem := outside_frame
    (S.whole.outside (o := 0) (n := 8192) (by simp)) (Nat.le_refl _)
  have ht' := ht.of_frame (by rw [S.rest.rd,S.rest.wr]) frame
    (by simpa only [List.mem_singleton,forall_eq] using hd)
  exact comb_generator_ok hC S.scr S.far S.fixed ht' (by rw [sy]; exact sym) hd S.k
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _)
      (VG.Proof.Weierstrass.ofBytes_bytesAt_lt _ _ Spec.P521.curve.len))

end VG.Proof.Ecdsa.Arm.P521
