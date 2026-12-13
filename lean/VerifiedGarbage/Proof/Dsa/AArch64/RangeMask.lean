module

public import Aesop.BuiltinRules
public import VerifiedGarbage.Impl.Dsa.AArch64.Checks
public import VerifiedGarbage.Proof.Bignum.AArch64.Called
public import VerifiedGarbage.Proof.Bignum.AArch64.MontCore
public import VerifiedGarbage.Proof.Bignum.AArch64.Run
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Bignum.AArch64.Copy
import VerifiedGarbage.Proof.Bignum.AArch64.PubOut
import VerifiedGarbage.Proof.Dsa.AArch64.Masks
import VerifiedGarbage.Proof.Dsa.AArch64.OrWords
import VerifiedGarbage.Proof.Dsa.AArch64.ZeroMask
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.RsaKeyGen.CandMath


/-! ### `Dsa.AArch64.RangeLow`, which this module and modules that import it used -/

section

/-! # The low boundary of DSA scalar and group-element ranges -/

@[expose] public section

namespace VG.Proof.Dsa.AArch64
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64
open VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64

def rangeLow (aboveOne : Bool) (x : BitVec 64) : BitVec 64 := if aboveOne then x >>> 1 else x

theorem rangeLow_zero (aboveOne : Bool) (x : BitVec 64) :
    rangeLow aboveOne x = 0 ↔ x.toNat ≤ (if aboveOne then 1 else 0) := by
  cases aboveOne
  · simp only [rangeLow, Bool.false_eq_true, ite_false, Nat.le_zero]
    exact ⟨fun h => congrArg BitVec.toNat h, fun h => BitVec.eq_of_toNat_eq h⟩
  · simp only [rangeLow, ite_true]
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight]
    change x.toNat / 2 = 0 ↔ x.toNat ≤ 1
    omega_using []

/-- OR-ing all high limbs and testing the adjusted low limb characterizes
exactly the rejected lower interval: zero, or zero and one. -/
theorem rangeLow_words {mem : Mem} {B : Addr} {d w : Nat} (hw : 1 ≤ w) (aboveOne : Bool) :
    (rangeLow aboveOne (word mem B d) = 0 ∧
      ∀ i, 1 ≤ i → i < w → word mem B (d + 8 * i) = 0) ↔
      wv mem B d w ≤ (if aboveOne then 1 else 0) := by
  cases aboveOne
  · rw [rangeLow_zero]
    simp only [Bool.false_eq_true, ite_false, Nat.le_zero]
    rw [wv_eq_zero_iff]
    constructor
    · rintro ⟨h0, h⟩ i hi
      by_cases hz : i = 0
      · subst i
        simpa only [Nat.mul_zero, Nat.add_zero] using BitVec.eq_of_toNat_eq h0
      · exact h i (by omega_using [hz]) hi
    · intro h
      exact ⟨congrArg BitVec.toNat (by simpa using h 0 (by omega_using [hw])), fun i _ hi => h i hi⟩
  · simp only [ite_true]
    rw [VG.Proof.RsaKeyGen.wv_le_one hw, VG.Proof.RsaKeyGen.and_m2_eq_zero, rangeLow_zero]
    rfl

/-- Load the low limb and optionally ignore its least significant bit. -/
theorem rangeLow_ok {s : State} {B : Addr} {Z e : Nat}
    (hs : Scr s B Z) (hbx : s.gpr .x16 = off B e) (he : e + 8 ≤ Z) (aboveOne : Bool) :
    WP isa (.block (([ld .x15 .x16] : List Instr) ++
      (if aboveOne then [.lsr .x .x15 .x15 1] else []))) s fun t =>
      t.gpr .x15 = rangeLow aboveOne (word s.mem B e) ∧
      t.mem = s.mem ∧ Keep [.x15] s t := by
  refine WP.mono (WP.keep [.x15] (Q := fun t =>
    t.gpr .x15 = rangeLow aboveOne (word s.mem B e) ∧ t.mem = s.mem) ?_ ?_ ?_ ?_)
    fun t ⟨⟨hv, hm⟩, hk⟩ => ⟨hv, hm, hk⟩
  · cases aboveOne <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.append_nil, List.cons_append, List.nil_append, rangeLow]
    all_goals brun [hbx, hs.ld he]
  all_goals cases aboveOne <;> rfl

end VG.Proof.Dsa.AArch64

end

end

/-! # Rejecting zero and one with a fixed-length limb scan -/
@[expose] public section
namespace VG.Proof.Dsa.AArch64
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public
open VG.Impl.Dsa.AArch64
open VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64

theorem lowerScan_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64}
    (hg : Good s B Z w minv) (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31)
    (aboveOne : Bool) :
    WP isa (Checks.lowerScan aboveOne) s fun t =>
      (t.gpr .x15 = 0 ↔ wv s.mem B (slot w aX) w ≤ (if aboveOne then 1 else 0)) ∧
      t.mem = s.mem ∧ Keep mmRegs s t := by
  have hx := Nat.le_trans (slot_le (w := w) (show aX < 8 by decide)) hZ
  unfold Checks.lowerScan seqs
  refine WP.seq (WP.mono (WP.keep [.x12, .x16] (Q := fun u =>
    u.gpr .x12 = BitVec.ofNat 64 w ∧ u.gpr .x16 = off B (slot w aX) ∧ u.mem = s.mem)
    (by brun [hg.x0, hdr_enc (show sW < 32 by decide), hdr_enc (show sArr aX < 32 by decide),
      hg.hdr.hw, hg.hdr.harr aX (by decide), hg.ld hZ (show sW < 32 by decide), hg.ld hZ (show sArr aX < 32 by decide)])
    rfl rfl rfl) fun u ⟨⟨hu12, hu16, hum⟩, hku⟩ => ?_)
  refine WP.seq (WP.mono (rangeLow_ok (hg.scr.congr hku.wr) hu16 (by omega_using [hx]) aboveOne)
    fun v ⟨hv15, hvm, hkv⟩ => ?_)
  have hv12 := (hkv.gpr .x12 (by decide)).trans hu12
  have hv16 := (hkv.gpr .x16 (by decide)).trans hu16
  have hsub : BitVec.ofNat 64 w - (1#64) = BitVec.ofNat 64 (w - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    simp only [Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide)]
    omega_using [hw]
  refine WP.seq (WP.mono (WP.keep [.x16, .x14] (Q := fun z =>
    z.gpr .x16 = off B (slot w aX + 8) ∧ z.gpr .x14 = BitVec.ofNat 64 (w - 1) ∧ z.mem = v.mem)
    (by brun [hv16, hv12, hsub]) rfl rfl rfl) fun z ⟨⟨hz16, hz14, hzm⟩, hkz⟩ => ?_)
  have hk : Keep mmRegs s z := ((hku.trans hkv).trans hkz).mono (by decide)
  have hz15 : z.gpr .x15 = 0 ↔ rangeLow aboveOne (word s.mem B (slot w aX)) = 0 := by
    rw [hkz.gpr .x15 (by decide), hv15, hum]
  refine WP.mono (orWords_ok (hg.scr.congr hk.wr) hz16 hz14 hz15 (by omega_using [hw]) (by omega_using [hw']) (by omega_using [hx]))
    fun t ⟨ht, htm, hkt⟩ => ?_
  have hm : z.mem = s.mem := hzm.trans (hvm.trans hum)
  rw [hm] at ht
  have he : (∀ i < w - 1, word s.mem B (slot w aX + 8 + 8 * i) = 0) ↔
      ∀ i, 1 ≤ i → i < w → word s.mem B (slot w aX + 8 * i) = 0 := by
    constructor
    · intro h i hi hiw
      have hh := h (i - 1) (by omega_using [hw, hiw])
      rwa [show slot w aX + 8 + 8 * (i - 1) = slot w aX + 8 * i by omega_using [hi]] at hh
    · intro h i hi
      have hh := h (i + 1) (by omega_using []) (by omega_using [hi])
      rwa [show slot w aX + 8 * (i + 1) = slot w aX + 8 + 8 * i by omega_using []] at hh
  rw [he, rangeLow_words (by omega_using [hw]) aboveOne] at ht
  exact ⟨ht, htm.trans hm, (hk.trans hkt).mono (by decide)⟩

end VG.Proof.Dsa.AArch64

end

/-! # Exact scalar and element range checks -/
@[expose] public section
namespace VG.Proof.Dsa.AArch64
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public
open VG.Impl.Dsa.AArch64
open VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64

theorem rangeMask_inl (b : Bool) : (Checks.rangeMask b).inl.nrm = (Checks.rangeMaskBody b).nrm := by
  cases b <;> kernel_rfl
theorem rangeMask_dirty (b : Bool) : Dirty.okK lanes (Checks.rangeMask b) = true := by
  cases b <;> kernel_rfl

theorem rangeMask_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64}
    (hg : Good s B Z w minv) (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31)
    (aboveOne : Bool) :
    WP isa (Checks.rangeMask aboveOne) s fun t =>
      t.gpr .x3 = mask (decide ((if aboveOne then 1 else 0) < wv s.mem B (slot w aX) w ∧
        wv s.mem B (slot w aX) w < wv s.mem B (slot w aN) w)) ∧
      t.mem = s.mem ∧ Keep mmRegs s t := by
  have hx := Nat.le_trans (slot_le (w := w) (show aX < 8 by decide)) hZ
  have hn := Nat.le_trans (slot_le (w := w) (show aN < 8 by decide)) hZ
  refine WP.mono (WP.of_inlK _ (rangeMask_inl aboveOne) (rangeMask_dirty aboveOne) (Q := fun t =>
      t.gpr .x3 = mask (decide ((if aboveOne then 1 else 0) < wv s.mem B (slot w aX) w ∧
        wv s.mem B (slot w aX) w < wv s.mem B (slot w aN) w)) ∧
      t.mem = s.mem ∧ Keep mmRegs s t) ?_) fun t ⟨t', ⟨h1, h2, h3⟩, he, hx⟩ =>
      ⟨(he.gpr .x3 (by decide) (by decide) (by decide)).trans h1, he.mem.trans h2,
        keep_of_end he hx lanes_free (by decide) (by decide) h3⟩
  unfold Checks.rangeMaskBody seqs
  refine WP.seq (WP.mono (lowerScan_ok hg hZ hw hw' aboveOne) fun u ⟨hu15, hum, hku⟩ => ?_)
  have hgu : Good u B Z w minv := ⟨hg.scr.congr hku.wr, (hku.gpr .x0 (by decide)).trans hg.x0, hum ▸ hg.hdr⟩
  refine WP.seq (WP.mono (WP.keep [.x16, .x17, .x14, .x7, .x3] (Q := fun v =>
    v.gpr .x16 = off B (slot w aX) ∧ v.gpr .x17 = off B (slot w aN) ∧
    v.gpr .x14 = BitVec.ofNat 64 w ∧ v.c = true ∧ v.mem = u.mem)
    (by brun [hgu.x0, hdr_enc (show sArr aX < 32 by decide), hdr_enc (show sArr aN < 32 by decide),
      hdr_enc (show sW < 32 by decide), hgu.hdr.harr aX (by decide), hgu.hdr.harr aN (by decide), hgu.hdr.hw,
      hgu.ld hZ (show sArr aX < 32 by decide), hgu.ld hZ (show sArr aN < 32 by decide), hgu.ld hZ (show sW < 32 by decide)])
    rfl rfl rfl) fun v ⟨⟨hv16, hv17, hv14, hvc, hvm⟩, hkv⟩ => ?_)
  have hk : Keep mmRegs s v := (hku.trans hkv).mono (by decide)
  refine WP.seq (WP.mono (cmpLoop_ok (hg.scr.congr hk.wr) hv16 hv17 hv14 hvc (by omega_using [hw]) hw' (by omega_using [hx]) (by omega_using [hn]))
    fun z ⟨hzc, hzm, hkz⟩ => ?_)
  rw [hvm, hum] at hzc
  refine WP.seq (WP.mono (WP.keep [.x3, .x4, .x5] (Q := fun f =>
    f.gpr .x5 = mask (decide (wv s.mem B (slot w aX) w < wv s.mem B (slot w aN) w)) ∧ f.mem = z.mem)
    ?_ rfl rfl rfl) fun f ⟨⟨hf5, hfm⟩, hkf⟩ => ?_)
  · brun [hzc]
    generalize decide (wv s.mem B (slot w aX) w < wv s.mem B (slot w aN) w) = b
    cases b <;> rfl
  have hf15 : f.gpr .x15 = 0 ↔ wv s.mem B (slot w aX) w ≤ (if aboveOne then 1 else 0) := by
    rw [hkf.gpr .x15 (by decide), hkz.gpr .x15 (by decide), hkv.gpr .x15 (by decide)]
    exact hu15
  change WP isa (.block _) f _
  rw [WP.block_append_iff]
  refine WP.mono (zeroMask_ok .x15 true) fun l ⟨hl3, hlm, hkl⟩ => ?_
  have hl5 := (hkl.gpr .x5 (by decide)).trans hf5
  have he : (!decide (f.gpr .x15 = 0) && decide (wv s.mem B (slot w aX) w < wv s.mem B (slot w aN) w)) =
      decide ((if aboveOne then 1 else 0) < wv s.mem B (slot w aX) w ∧ wv s.mem B (slot w aX) w < wv s.mem B (slot w aN) w) := by
    rw [decide_eq_decide.mpr hf15, ← decide_not, ← Bool.decide_and]
    exact decide_eq_decide.mpr (by omega_using [])
  refine WP.mono (WP.keep [.x3] (Q := fun t =>
    t.gpr .x3 = mask (decide ((if aboveOne then 1 else 0) < wv s.mem B (slot w aX) w ∧
      wv s.mem B (slot w aX) w < wv s.mem B (slot w aN) w)) ∧ t.mem = l.mem)
    (by brun [hl3, hl5, mask_intersect, he]) rfl rfl rfl) fun t ⟨⟨ht, htm⟩, hkt⟩ => ?_
  have hkz' : Keep mmRegs s z := (hk.trans hkz).mono (by decide)
  have hkf' : Keep mmRegs s f := (hkz'.trans hkf).mono (by decide)
  exact ⟨ht, htm.trans (hlm.trans (hfm.trans (hzm.trans (hvm.trans hum)))), ((hkf'.trans hkl).trans hkt).mono (by decide)⟩

end VG.Proof.Dsa.AArch64
