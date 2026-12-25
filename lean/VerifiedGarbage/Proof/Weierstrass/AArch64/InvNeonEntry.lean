module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.InvNeon
public import VerifiedGarbage.Proof.Mont.AArch64.Words
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvNeonCore
public import VerifiedGarbage.Proof.Ed25519.AArch64.Step
public import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Mont.Read
import Mathlib.Tactic.Ring

/-! # The NEON inversion's entry

The limbs of the modulus, of `x` and of the seed, 30 bits each (`limbV`),
from the words in memory (`limbAt_ok`), stored veiled as the core's entries
(`entry_ok`, `entries_ok`), and the modulus's limbs in pairs (`mods_ok`):
what the core reads (`neonInit_ok`). -/

-- separate module: the NEON core's entry, which a change to the proofs of its exit (`InvNeonSound`) does not rebuild

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.Neon
open VG VG.AArch64 VG.Impl.Weierstrass.AArch64.Neon VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps)

/-- Limb `k` of `X`: 30 bits, 32 for the top limb `L - 1`. -/
def limbV (L X k : Nat) : Nat := if k + 1 < L then X / 2 ^ (30 * k) % 2 ^ 30 else X / 2 ^ (30 * k) % 2 ^ 32

theorem wordsVal_div (m : Mem) (base : Addr) : ∀ (d k w : Nat), w ≤ k →
    wordsVal m base d k / 2 ^ (64 * w) = wordsVal m base (d + 8 * w) (k - w)
  | d, k, 0, _ => by simp
  | d, 0, w + 1, h => by omega
  | d, k + 1, w + 1, h => by
    rw [wordsVal, show 64 * (w + 1) = 64 + 64 * w by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (VG.Proof.Mont.word m base d).isLt, Nat.zero_add,
      wordsVal_div m base (d + 8) k w (by omega), show d + 8 + 8 * w = d + 8 * (w + 1) by omega,
      show k + 1 - (w + 1) = k - w by omega]

theorem wordsVal_split (m : Mem) (base : Addr) (d k : Nat) (hk : 1 ≤ k) :
    wordsVal m base d k = (VG.Proof.Mont.word m base d).toNat + 2 ^ 64 * wordsVal m base (d + 8) (k - 1) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

theorem div_mod_low {w0 Y o width : Nat} (hw : o + width ≤ 64) :
    (w0 + 2 ^ 64 * Y) / 2 ^ o % 2 ^ width = w0 / 2 ^ o % 2 ^ width := by
  rw [show 2 ^ 64 * Y = 2 ^ o * (2 ^ width * (2 ^ (64 - o - width) * Y)) by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, show o + width + (64 - o - width) = 64 by omega],
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]

theorem div_mod_two {w0 w1 Y o width : Nat} (ho : o < 64) (hw : width ≤ 64) :
    (w0 + 2 ^ 64 * (w1 + 2 ^ 64 * Y)) / 2 ^ o % 2 ^ width = (w0 + 2 ^ 64 * w1) / 2 ^ o % 2 ^ width := by
  rw [show w0 + 2 ^ 64 * (w1 + 2 ^ 64 * Y) = (w0 + 2 ^ 64 * w1) + 2 ^ o * (2 ^ width * (2 ^ (128 - o - width) * Y)) by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
        show o + width + (128 - o - width) = 64 + 64 by omega, Nat.pow_add]; ring_nf,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]

theorem limb_width (L X k : Nat) : limbV L X k = X / 2 ^ (30 * k) % 2 ^ (if k + 1 < L then 30 else 32) := by
  unfold limbV; split_ifs <;> rfl

/-- `X / 2^(30 k)` from the word at `30 k / 64`. -/
theorem shift_words (m : Mem) (base : Addr) (src n k : Nat) (hk : 30 * k < 64 * n) :
    wordsVal m base src n / 2 ^ (30 * k) =
      wordsVal m base (src + 8 * (30 * k / 64)) (n - 30 * k / 64) / 2 ^ (30 * k % 64) := by
  rw [← wordsVal_div m base src n _ (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 2; omega

theorem limbV_zero {L X k n : Nat} (hX : X < 2 ^ (64 * n)) (h : 64 * n ≤ 30 * k) : limbV L X k = 0 := by
  rw [limb_width, Nat.div_eq_of_lt (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) h)), Nat.zero_mod]

theorem limbV_one (m : Mem) (base : Addr) {L src n k : Nat} (h0 : 30 * k < 64 * n)
    (h : 30 * k % 64 + (if k + 1 < L then 30 else 32) ≤ 64 ∨ n ≤ 30 * k / 64 + 1) :
    limbV L (wordsVal m base src n) k =
      (VG.Proof.Mont.word m base (src + 8 * (30 * k / 64))).toNat / 2 ^ (30 * k % 64) %
        2 ^ (min (if k + 1 < L then 30 else 32) (64 - 30 * k % 64)) := by
  rw [limb_width, shift_words m base src n k h0,
    wordsVal_split m base _ _ (by omega)]
  generalize (if k + 1 < L then 30 else 32) = width at h ⊢
  generalize hw : 30 * k / 64 = w at h ⊢
  generalize ho : 30 * k % 64 = o at h ⊢
  have ho64 : o < 64 := by omega
  rcases h with h | h
  · rw [div_mod_low h, Nat.min_eq_left (by omega)]
  · rw [show n - w - 1 = 0 by omega, wordsVal, Nat.mul_zero, Nat.add_zero]
    have hlt : (VG.Proof.Mont.word m base (src + 8 * w)).toNat / 2 ^ o < 2 ^ (64 - o) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show 64 - o + o = 64 by omega]
      exact (VG.Proof.Mont.word m base _).isLt
    rcases Nat.le_total width (64 - o) with hle | hle
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right hle, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle))]

theorem limbV_two (m : Mem) (base : Addr) {L src n k : Nat} (h0 : 30 * k < 64 * n)
    (h : ¬ (30 * k % 64 + (if k + 1 < L then 30 else 32) ≤ 64 ∨ n ≤ 30 * k / 64 + 1)) :
    limbV L (wordsVal m base src n) k =
      ((VG.Proof.Mont.word m base (src + 8 * (30 * k / 64))).toNat + 2 ^ 64 * (VG.Proof.Mont.word m base (src + 8 * (30 * k / 64 + 1))).toNat) /
        2 ^ (30 * k % 64) % 2 ^ 64 % 2 ^ (if k + 1 < L then 30 else 32) := by
  rw [limb_width, shift_words m base src n k h0,
    wordsVal_split m base _ _ (by omega), wordsVal_split m base _ _ (by omega)]
  have hW : (if k + 1 < L then 30 else 32) ≤ 32 := by split <;> decide
  generalize (if k + 1 < L then 30 else 32) = width at h hW ⊢
  generalize hw : 30 * k / 64 = w at h ⊢
  generalize ho : 30 * k % 64 = o at h ⊢
  rw [show src + 8 * w + 8 = src + 8 * (w + 1) by omega, div_mod_two (by omega) (by omega),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

theorem ubfx_val (x : BitVec 64) (o w : Nat) :
    (x.extractLsb' o w).setWidth 64 = BitVec.ofNat 64 (x.toNat / 2 ^ o % 2 ^ w) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]

theorem extr_val (hi lo : BitVec 64) (o : Nat) :
    ((hi ++ lo).extractLsb' o Size.x.bits).toNat = (lo.toNat + 2 ^ 64 * hi.toNat) / 2 ^ o % 2 ^ 64 := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.add_comm, Nat.mul_comm]

/-- Limb `k` (`limbV`) of the `n` words at `src` into `r`, with `t` for scratch. -/
theorem limbAt_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {n L src : Nat}
    (hsrc : src + 8 * n ≤ size) (ha : src % 8 = 0) {r t : Reg} (hr : r ≠ .x0) (hrt : r ≠ t) (k : Nat) :
    WP isa (.block (limbAt n L src r t k)) s fun s' =>
      s'.gpr r = BitVec.ofNat 64 (limbV L (wordsVal s.mem base src n) k) ∧ Keeps [r, t] s s' := by
  have keep : ∀ (v : BitVec 64) q, q ∉ [r, t] → (s.write .x r v).gpr q = s.gpr q := fun v q hq => by
    rw [RegUpd.gpr_write_of_ne (s := s) .x v (by rintro rfl; simp at hq)]
  unfold limbAt
  dsimp only
  generalize hW : (if k + 1 < L then 30 else 32) = W
  by_cases h0 : 64 * n ≤ 30 * k
  · simp only [h0, ↓reduceIte]
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left',
      RegUpd.gpr_write_self, BitVec.setWidth_eq]
    refine ⟨?_, ⟨keep 0, rfl, rfl, rfl, rfl⟩⟩
    rw [limbV_zero (wordsVal_lt _ _ _ _) h0]; rfl
  simp only [h0, ↓reduceIte]
  by_cases h1 : 30 * k % 64 + W ≤ 64 ∨ n ≤ 30 * k / 64 + 1
  · simp only [h1, ↓reduceIte]
    have hw : src + 8 * (30 * k / 64) + 8 ≤ size := by omega
    have hc : 1 ≤ min W (64 - 30 * k % 64) ∧ 30 * k % 64 + min W (64 - 30 * k % 64) ≤ 64 := by
      subst hW; constructor <;> split <;> omega
    apply WP.of_runBlock
    simp only [runBlock_cons, exec_ld hs hw (by omega), runStep_some]
    simp only [runStep_some, runBlock_nil, exec, State.read, RegUpd.gpr_write_self, BitVec.setWidth_eq, hc, and_self, ↓reduceIte, Option.some.injEq,
      exists_eq_left']
    refine ⟨?_, ⟨fun q hq => ?_, rfl, rfl, rfl, rfl⟩⟩
    · subst hW; rw [ubfx_val, limbV_one s.mem base (by omega) h1]
    · rw [RegUpd.gpr_write_of_ne (s := _) .x _ (by rintro rfl; simp at hq), keep _ q hq]
  · simp only [h1, ↓reduceIte]
    have hw : src + 8 * (30 * k / 64 + 1) + 8 ≤ size := by omega
    have hw' : src + 8 * (30 * k / 64) + 8 ≤ size := by omega
    have hW64 : 1 ≤ W ∧ 0 + W ≤ 64 := by subst hW; split <;> omega
    have hs' : Scr (s.write .x r (VG.Proof.Mont.word s.mem base (src + 8 * (30 * k / 64)))) base size :=
      ⟨by rw [RegUpd.gpr_write_of_ne (s := _) .x _ (Ne.symm hr)]; exact hs.x0, hs.wr, hs.nowrap, hs.enc⟩
    apply WP.of_runBlock
    simp only [runBlock_cons, exec_ld hs hw' (by omega), runStep_some]
    simp only [exec_ld hs' hw (by omega), runStep_some]
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, RegUpd.gpr_write_self, BitVec.setWidth_eq,
      RegUpd.mem_write, RegUpd.gpr_write_of_ne (s := _) .x _ hrt,
      hW64, and_self, ↓reduceIte, Option.some.injEq, exists_eq_left', show 30 * k % 64 < Size.x.bits by
        simp only [Size.bits]; omega]
    refine ⟨?_, ⟨fun q hq => ?_, rfl, rfl, rfl, rfl⟩⟩
    · subst hW
      rw [ubfx_val, extr_val, Nat.pow_zero, Nat.div_one, limbV_two s.mem base (by omega) h1]
    · have hqt : q ≠ t := by rintro rfl; simp at hq
      have hqr : q ≠ r := by rintro rfl; simp at hq
      simp only [RegUpd.gpr_write, hqr, hqt, ↓reduceIte]

end VG.Proof.Weierstrass.AArch64.Neon

namespace VG.Proof.Weierstrass.AArch64.Neon
open VG VG.AArch64

theorem toNat_app {w v : Nat} (x : BitVec w) (y : BitVec v) : (x ++ y).toNat = x.toNat * 2 ^ v + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- An entry's two words, veiled, are its slot. -/
theorem slot_eq {f g e : Nat} (hf : f < 2 ^ 32) (hg : g < 2 ^ 32) (he : e < 2 ^ 32) :
    (BitVec.ofNat 64 (2 ^ 32 * e) ^^^ 0x5555555555555555#64) ++
      (BitVec.ofNat 64 (f + 2 ^ 32 * g) ^^^ 0x5555555555555555#64) = ofLimb f g 0 e ^^^ V128 := by
  have hV : V128 = 0x5555555555555555#64 ++ 0x5555555555555555#64 := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_app]; rfl
  rw [hV, ← BitVec.xor_append]
  refine congrArg (· ^^^ _) ?_
  apply BitVec.eq_of_toNat_eq
  rw [ofLimb, ofVWords, toNat_app, toNat_app, toNat_app, toNat_app, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ 32 * e < 2 ^ 64), Nat.mod_eq_of_lt (by omega : f + 2 ^ 32 * g < 2 ^ 64),
    Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt he, show (BitVec.ofInt 32 0).toNat = 0 from rfl]
  ring


open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Impl.Weierstrass.AArch64.Neon VG.Impl.Mont.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps)

theorem or_shl32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b <<< 32 = BitVec.ofNat 64 (a + 2 ^ 32 * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : b * 2 ^ 32 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a + 2 ^ 32 * b < 2 ^ 64),
    ← Nat.shiftLeft_eq, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq, Nat.add_comm,
    Nat.mul_comm]

theorem shl32 {e : Nat} (he : e < 2 ^ 32) : BitVec.ofNat 64 e <<< 32 = BitVec.ofNat 64 (2 ^ 32 * e) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e < 2 ^ 64),
    Nat.shiftLeft_eq, Nat.mul_comm]

theorem scr_write {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {r : Reg} (hr : r ≠ .x0)
    (v : BitVec 64) : Scr (s.write .x r v) base size :=
  ⟨by rw [RegUpd.gpr_write_of_ne (s := _) .x _ (Ne.symm hr)]; exact hs.x0, hs.wr, hs.nowrap, hs.enc⟩

/-- `[x0 + o] = (x3 | x2 << 32) ^ veil`. -/
theorem pack0_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {o a b : Nat}
    (ho : o + 8 ≤ size) (ha : o % 8 = 0) (h3 : s.gpr .x3 = BitVec.ofNat 64 a) (h2 : s.gpr .x2 = BitVec.ofNat 64 b)
    (ha32 : a < 2 ^ 32) (hb32 : b < 2 ^ 32) :
    WP isa (.block [.logicShift .orr .lsl .x .x3 .x3 .x2 32, veilX .x3 .x3, st .x3 o]) s fun s' =>
      s'.mem = s.mem.writeW (off base o) (BitVec.ofNat 64 (a + 2 ^ 32 * b) ^^^ 0x5555555555555555#64) ∧
      Keeps [.x3] { s with mem := s'.mem } s' := by
  rw [show ([.logicShift .orr .lsl .x .x3 .x3 .x2 32, veilX .x3 .x3, st .x3 o] : List Instr) =
    [.logicShift .orr .lsl .x .x3 .x3 .x2 32, veilX .x3 .x3] ++ [st .x3 o] from rfl]
  apply WP.block_append
  apply WP.of_runBlock
  simp only [veilX, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, Nat.reduceLT, ↓reduceIte,
    veil_valid, veil_mask, RegShift.eval, BitVec.setWidth_eq, h3, h2, Option.some.injEq, exists_eq_left']
  refine WP.mono (st_ok (scr_write (scr_write hs (by decide) _) (by decide) _) ho ha .x3) fun u hu => ?_
  subst hu
  refine ⟨?_, ⟨fun q hq => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.gpr_write_self, BitVec.setWidth_eq, or_shl32 ha32 hb32, RegUpd.mem_write]
  · simp only [RegUpd.gpr_write, show q ≠ .x3 by rintro rfl; simp at hq, ↓reduceIte]

/-- `[x0 + o] = (x3 << 32) ^ veil`. -/
theorem pack1_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {o e : Nat}
    (ho : o + 8 ≤ size) (ha : o % 8 = 0) (h3 : s.gpr .x3 = BitVec.ofNat 64 e) (he32 : e < 2 ^ 32) :
    WP isa (.block [.lsl .x .x3 .x3 32, veilX .x3 .x3, st .x3 o]) s fun s' =>
      s'.mem = s.mem.writeW (off base o) (BitVec.ofNat 64 (2 ^ 32 * e) ^^^ 0x5555555555555555#64) ∧
      Keeps [.x3] { s with mem := s'.mem } s' := by
  rw [show ([.lsl .x .x3 .x3 32, veilX .x3 .x3, st .x3 o] : List Instr) =
    [.lsl .x .x3 .x3 32, veilX .x3 .x3] ++ [st .x3 o] from rfl]
  apply WP.block_append
  apply WP.of_runBlock
  simp only [veilX, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, Nat.reduceLT, ↓reduceIte,
    veil_valid, veil_mask, BitVec.setWidth_eq, h3, Option.some.injEq, exists_eq_left']
  refine WP.mono (st_ok (scr_write (scr_write hs (by decide) _) (by decide) _) ho ha .x3) fun u hu => ?_
  subst hu
  refine ⟨?_, ⟨fun q hq => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.gpr_write_self, BitVec.setWidth_eq, shl32 he32, RegUpd.mem_write]
  · simp only [RegUpd.gpr_write, show q ≠ .x3 by rintro rfl; simp at hq, ↓reduceIte]

theorem read16_words (m : Mem) (base : Addr) (d : Nat) :
    m.read (off base d) 16 = VG.Proof.Mont.word m base (d + 8) ++ VG.Proof.Mont.word m base d := by
  apply BitVec.eq_of_toNat_eq
  have h := read_eq_wordsVal m base 2 d
  simp only [VG.Proof.Mont.wordsVal, Nat.mul_zero, Nat.add_zero] at h
  rw [toNat_app]
  have : (m.read (off base d) 16).toNat = (m.read (off base d) (8 * 2)).toNat := rfl
  rw [this, h]; ring

theorem limbV_lt (L X k : Nat) : limbV L X k < 2 ^ 32 := by
  unfold limbV; split
  · exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  · exact Nat.mod_lt _ (by decide)

theorem scr_keeps {s s' : State} {base : Addr} {size : Nat} (hs : Scr s base size) {rs : List Reg}
    (h : Keeps rs s s') (hr : .x0 ∉ rs) : Scr s' base size := hs.of_keeps h hr

/-- Entry `k + 1`: limb `k` of the modulus at `mo`, of `x` at `b`, of the seed
at `sd`, veiled, as `f`, `g`, `e` (`d = 0`). -/
theorem entry_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (P : VG.Impl.Weierstrass.AArch64.InvCfg) (sd k : Nat)
    (hmo : P.M.mo + 8 * P.M.n ≤ size) (hmo8 : P.M.mo % 8 = 0) (hb : P.base + 8 * P.M.n ≤ size)
    (hb8 : P.base % 8 = 0) (hsd : sd + 8 * P.M.n ≤ size) (hsd8 : sd % 8 = 0)
    (ho : loOf P + 16 * (k + 1) + 16 ≤ size) (ho8 : loOf P % 8 = 0)
    (hdis : sd + 8 * P.M.n ≤ loOf P + 16 * (k + 1) ∨ loOf P + 16 * (k + 1) + 8 ≤ sd) :
    WP isa (.block (entry P sd k)) s fun s' =>
      s'.mem.read (off base (loOf P + 16 * (k + 1))) 16 =
        ofLimb (limbV (limbsOf P) (wordsVal s.mem base P.M.mo P.M.n) k)
          (limbV (limbsOf P) (wordsVal s.mem base P.base P.M.n) k) 0
          (limbV (limbsOf P) (wordsVal s.mem base sd P.M.n) k) ^^^ V128 ∧
      Outside base (loOf P + 16 * (k + 1)) 16 s.mem s'.mem ∧
      Keeps [.x2, .x3, .x4] { s with mem := s'.mem } s' := by
  have nw := hs.nowrap
  generalize hO : loOf P + 16 * (k + 1) = O at ho hdis ⊢
  have hO8 : O % 8 = 0 := by omega
  unfold entry
  simp only [List.append_assoc]
  rw [hO]
  apply WP.block_append
  refine WP.mono (limbAt_ok hs hmo hmo8 (r := .x3) (t := .x4) (by decide) (by decide) k) fun s1 ⟨v1, k1⟩ => ?_
  have hs1 := scr_keeps hs k1 (by decide)
  apply WP.block_append
  refine WP.mono (limbAt_ok hs1 hb hb8 (r := .x2) (t := .x4) (by decide) (by decide) k) fun s2 ⟨v2, k2⟩ => ?_
  have hs2 := scr_keeps hs1 k2 (by decide)
  apply WP.block_append
  refine WP.mono (pack0_ok hs2 (by omega) hO8 (a := limbV (limbsOf P) (wordsVal s.mem base P.M.mo P.M.n) k)
    (by rw [k2.gpr _ (by decide), v1]) v2 (limbV_lt ..) (limbV_lt ..))
    fun s3 ⟨m3, k3⟩ => ?_
  have hs3 : Scr s3 base size := ⟨(k3.gpr _ (by decide)).trans hs2.x0, k3.wr ▸ hs2.wr, hs2.nowrap, hs2.enc⟩
  apply WP.block_append
  refine WP.mono (limbAt_ok hs3 hsd hsd8 (r := .x3) (t := .x4) (by decide) (by decide) k) fun s4 ⟨v4, k4⟩ => ?_
  have hs4 := scr_keeps hs3 k4 (by decide)
  refine WP.mono (pack1_ok hs4 (by omega) (by omega) v4 (limbV_lt ..)) fun s5 ⟨m5, k5⟩ => ?_
  rw [k2.mem, k1.mem] at m3
  have hsdv : wordsVal s3.mem base sd P.M.n = wordsVal s.mem base sd P.M.n := by
    rw [m3]; exact (writeW_outside _ _ _ (by omega)).wordsVal (by omega) (by omega)
  rw [hsdv, k4.mem, m3] at m5
  have q2 : ∀ q, q ∉ [Reg.x2, .x3, .x4] → s5.gpr q = s.gpr q := fun q hq => by
    have h3 : q ∉ [Reg.x3] := by simp at hq ⊢; exact hq.2.1
    have h34 : q ∉ [Reg.x3, .x4] := by simp at hq ⊢; exact ⟨hq.2.1, hq.2.2⟩
    have h24 : q ∉ [Reg.x2, .x4] := by simp at hq ⊢; exact ⟨hq.1, hq.2.2⟩
    rw [k5.gpr q h3, k4.gpr q h34, k3.gpr q h3, k2.gpr q h24, k1.gpr q h34]
  refine ⟨?_, ?_, ⟨q2, rfl, ?_, ?_, ?_⟩⟩
  · rw [m5, read16_words, word_writeW_self, (writeW_outside _ _ _ (by omega)).word (by omega) (by omega),
      word_writeW_self, slot_eq (limbV_lt ..) (limbV_lt ..) (limbV_lt ..)]
  · rw [m5]
    exact ((writeW_outside _ _ _ (by omega)).mono (le_refl _) (by omega)).trans
      ((writeW_outside _ _ _ (by omega)).mono (by omega) (by omega))
  · exact k5.rd.trans (k4.rd.trans (k3.rd.trans (k2.rd.trans k1.rd)))
  · exact k5.wr.trans (k4.wr.trans (k3.wr.trans (k2.wr.trans k1.wr)))
  · exact k5.sp.trans (k4.sp.trans (k3.sp.trans (k2.sp.trans k1.sp)))

theorem read16_outside {base : Addr} {o n : Nat} {m m' : Mem} (h : Outside base o n m m') {d : Nat}
    (hd : d + 16 ≤ o ∨ o + n ≤ d) (hd' : d + 16 ≤ 2 ^ 64) : m'.read (off base d) 16 = m.read (off base d) 16 := by
  rw [read16_words, read16_words, h.word (by omega) (by omega), h.word (by omega) (by omega)]

/-- What the entries leave: slot `t + 1` holds limb `t` of `m`, `x`, the seed. -/
def EInv (P : VG.Impl.Weierstrass.AArch64.InvCfg) (sd : Nat) (base : Addr) (s : State) (j : Nat) (u : State) : Prop :=
  (∀ t < j, u.mem.read (off base (loOf P + 16 * (t + 1))) 16 =
    ofLimb (limbV (limbsOf P) (wordsVal s.mem base P.M.mo P.M.n) t)
      (limbV (limbsOf P) (wordsVal s.mem base P.base P.M.n) t) 0
      (limbV (limbsOf P) (wordsVal s.mem base sd P.M.n) t) ^^^ V128) ∧
  Outside base (loOf P + 16) (16 * j) s.mem u.mem ∧ Keeps [.x2, .x3, .x4] { s with mem := u.mem } u

theorem entries_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (P : VG.Impl.Weierstrass.AArch64.InvCfg) (sd : Nat)
    (hmo : P.M.mo + 8 * P.M.n ≤ loOf P + 16 ∨ moOf P + 8 * (limbsOf P / 2) ≤ P.M.mo) (hmo8 : P.M.mo % 8 = 0) (hb : P.base + 8 * P.M.n ≤ loOf P + 16 ∨ moOf P + 8 * (limbsOf P / 2) ≤ P.base)
    (hb8 : P.base % 8 = 0) (hsd : sd + 8 * P.M.n ≤ loOf P + 16 ∨ moOf P + 8 * (limbsOf P / 2) ≤ sd) (hsd8 : sd % 8 = 0)
    (hmoS : P.M.mo + 8 * P.M.n ≤ size) (hbS : P.base + 8 * P.M.n ≤ size) (hsdS : sd + 8 * P.M.n ≤ size)
    (ho : loOf P + 16 * (limbsOf P + 1) ≤ size) (ho8 : loOf P % 8 = 0) :
    WP isa (.block ((List.range (limbsOf P)).flatMap (entry P sd))) s (EInv P sd base s (limbsOf P)) := by
  have nw := hs.nowrap
  refine wp_range_flatMap (M := isa) (f := entry P sd) (N := limbsOf P) (EInv P sd base s) (fun j u hj hu => ?_) _ (le_refl _) s
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), VG.Proof.Mont.Outside.refl _ _ _ _, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨slots, out, keep⟩ := hu
  have hsu : Scr u base size := ⟨(keep.gpr _ (by decide)).trans hs.x0, keep.wr ▸ hs.wr, hs.nowrap, hs.enc⟩
  have hmoOf : moOf P = loOf P + 16 * (limbsOf P + 1) := rfl
  have same : ∀ X, X + 8 * P.M.n ≤ size → (X + 8 * P.M.n ≤ loOf P + 16 ∨ moOf P + 8 * (limbsOf P / 2) ≤ X) →
      wordsVal u.mem base X P.M.n = wordsVal s.mem base X P.M.n :=
    fun X hS hX => out.wordsVal (by omega) (by omega)
  refine WP.mono (entry_ok hsu P sd j (by omega) hmo8 (by omega) hb8 (by omega) hsd8 (by omega) ho8 (by omega))
    fun u' ⟨slot, out', keep'⟩ => ?_
  rw [same _ hmoS hmo, same _ hbS hb, same _ hsdS hsd] at slot
  refine ⟨fun t ht => ?_, ?_, ⟨fun q hq => ?_, rfl, ?_, ?_, ?_⟩⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · rw [read16_outside out' (by omega) (by omega)]; exact slots t ht
    · exact slot
  · exact (VG.Proof.Mont.Outside.mono out (le_refl _) (by omega)).trans (VG.Proof.Mont.Outside.mono out' (by omega) (by omega))
  · rw [keep'.gpr q hq, keep.gpr q hq]
  · exact keep'.rd.trans keep.rd
  · exact keep'.wr.trans keep.wr
  · exact keep'.sp.trans keep.sp

/-- `[x0 + o] = x3 | x2 << 32`. -/
theorem packP_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {o a b : Nat}
    (ho : o + 8 ≤ size) (ha : o % 8 = 0) (h3 : s.gpr .x3 = BitVec.ofNat 64 a) (h2 : s.gpr .x2 = BitVec.ofNat 64 b)
    (ha32 : a < 2 ^ 32) (hb32 : b < 2 ^ 32) :
    WP isa (.block [.logicShift .orr .lsl .x .x3 .x3 .x2 32, st .x3 o]) s fun s' =>
      s'.mem = s.mem.writeW (off base o) (BitVec.ofNat 64 (a + 2 ^ 32 * b)) ∧
      Keeps [.x3] { s with mem := s'.mem } s' := by
  rw [show ([.logicShift .orr .lsl .x .x3 .x3 .x2 32, st .x3 o] : List Instr) =
    [.logicShift .orr .lsl .x .x3 .x3 .x2 32] ++ [st .x3 o] from rfl]
  apply WP.block_append
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, Nat.reduceLT, ↓reduceIte,
    RegShift.eval, BitVec.setWidth_eq, h3, h2, Option.some.injEq, exists_eq_left']
  refine WP.mono (st_ok (scr_write hs (by decide) _) ho ha .x3) fun u hu => ?_
  subst hu
  refine ⟨?_, ⟨fun q hq => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.gpr_write_self, BitVec.setWidth_eq, or_shl32 ha32 hb32, RegUpd.mem_write]
  · simp only [RegUpd.gpr_write, show q ≠ .x3 by rintro rfl; simp at hq, ↓reduceIte]

theorem slotM_eq {a b c d : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hd : d < 2 ^ 32) :
    BitVec.ofNat 64 (c + 2 ^ 32 * d) ++ BitVec.ofNat 64 (a + 2 ^ 32 * b) = ofLimb a b c d := by
  apply BitVec.eq_of_toNat_eq
  rw [ofLimb, ofVWords, toNat_app, toNat_app, toNat_app, toNat_app, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c + 2 ^ 32 * d < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a + 2 ^ 32 * b < 2 ^ 64),
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd]
  ring

/-- The pairs of the modulus's limbs written so far. -/
def MInv (P : VG.Impl.Weierstrass.AArch64.InvCfg) (base : Addr) (s : State) (i : Nat) (u : State) : Prop :=
  (∀ t < i, VG.Proof.Mont.word u.mem base (moOf P + 8 * t) =
    BitVec.ofNat 64 (limbV (limbsOf P) (wordsVal s.mem base P.M.mo P.M.n) (2 * t) +
      2 ^ 32 * limbV (limbsOf P) (wordsVal s.mem base P.M.mo P.M.n) (2 * t + 1))) ∧
  Outside base (moOf P) (8 * i) s.mem u.mem ∧ Keeps [.x2, .x3, .x4] { s with mem := u.mem } u

theorem mods_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (P : VG.Impl.Weierstrass.AArch64.InvCfg)
    (hmo : P.M.mo + 8 * P.M.n ≤ moOf P ∨ moOf P + 8 * (limbsOf P / 2) ≤ P.M.mo) (hmo8 : P.M.mo % 8 = 0)
    (hmoS : P.M.mo + 8 * P.M.n ≤ size) (ho : moOf P + 8 * (limbsOf P / 2) ≤ size) (ho8 : moOf P % 8 = 0) :
    WP isa (.block ((List.range (limbsOf P / 2)).flatMap fun i =>
      limbAt P.M.n (limbsOf P) P.M.mo .x3 .x4 (2 * i) ++ limbAt P.M.n (limbsOf P) P.M.mo .x2 .x4 (2 * i + 1) ++
        ([.logicShift .orr .lsl .x .x3 .x3 .x2 32, st .x3 (moOf P + 8 * i)] : List Instr))) s (MInv P base s (limbsOf P / 2)) := by
  have nw := hs.nowrap
  refine wp_range_flatMap (M := isa) (N := limbsOf P / 2) (MInv P base s) (fun j u hj hu => ?_) _ (le_refl _) s
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), VG.Proof.Mont.Outside.refl _ _ _ _, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨words, out, keep⟩ := hu
  have hsu : Scr u base size := ⟨(keep.gpr _ (by decide)).trans hs.x0, keep.wr ▸ hs.wr, hs.nowrap, hs.enc⟩
  have same : wordsVal u.mem base P.M.mo P.M.n = wordsVal s.mem base P.M.mo P.M.n := out.wordsVal (by omega) (by omega)
  simp only [List.append_assoc]
  apply WP.block_append
  refine WP.mono (limbAt_ok hsu (by omega) hmo8 (r := .x3) (t := .x4) (by decide) (by decide) (2 * j))
    fun u1 ⟨v1, k1⟩ => ?_
  have hs1 := scr_keeps hsu k1 (by decide)
  apply WP.block_append
  refine WP.mono (limbAt_ok hs1 (by omega) hmo8 (r := .x2) (t := .x4) (by decide) (by decide) (2 * j + 1))
    fun u2 ⟨v2, k2⟩ => ?_
  have hs2 := scr_keeps hs1 k2 (by decide)
  rw [k1.mem, same] at v2
  rw [same] at v1
  refine WP.mono (packP_ok hs2 (by omega) (by omega)
    (a := limbV (limbsOf P) (wordsVal s.mem base P.M.mo P.M.n) (2 * j))
    (by rw [k2.gpr _ (by decide), v1]) v2 (limbV_lt ..) (limbV_lt ..)) fun u3 ⟨m3, k3⟩ => ?_
  rw [k2.mem, k1.mem] at m3
  refine ⟨fun t ht => ?_, ?_, ⟨fun q hq => ?_, rfl, ?_, ?_, ?_⟩⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · rw [m3, (writeW_outside _ _ _ (by omega)).word (by omega) (by omega)]; exact words t ht
    · rw [m3, word_writeW_self]
  · rw [m3]
    exact (VG.Proof.Mont.Outside.mono out (le_refl _) (by omega)).trans
      (VG.Proof.Mont.Outside.mono (writeW_outside _ _ _ (by omega)) (by omega) (by omega))
  · have h3 : q ∉ [Reg.x3] := by simp at hq ⊢; exact hq.2.1
    have h34 : q ∉ [Reg.x3, .x4] := by simp at hq ⊢; exact ⟨hq.2.1, hq.2.2⟩
    have h24 : q ∉ [Reg.x2, .x4] := by simp at hq ⊢; exact ⟨hq.1, hq.2.2⟩
    rw [k3.gpr q h3, k2.gpr q h24, k1.gpr q h34, keep.gpr q hq]
  · exact k3.rd.trans (k2.rd.trans (k1.rd.trans keep.rd))
  · exact k3.wr.trans (k2.wr.trans (k1.wr.trans keep.wr))
  · exact k3.sp.trans (k2.sp.trans (k1.sp.trans keep.sp))

theorem lsum_digits (X : Nat) : ∀ N, lsum (fun t => ((X / 2 ^ (30 * t) % 2 ^ 30 : Nat) : Int)) N = (X % 2 ^ (30 * N) : Nat)
  | 0 => by simp [lsum]
  | N + 1 => by
    rw [lsum, lsum_digits X N, show 30 * (N + 1) = 30 * N + 30 by omega, Nat.pow_add, Nat.mod_mul]
    push_cast; ring

/-- Below `2^(30 (L - 1))`, every limb is a digit. -/
theorem limbV_digit {L X t : Nat} (hX : X < 2 ^ (30 * (L - 1))) (ht : t < L) :
    limbV L X t = X / 2 ^ (30 * t) % 2 ^ 30 := by
  unfold limbV; split
  · rfl
  · have : t = L - 1 := by omega
    subst this
    rw [Nat.div_eq_of_lt hX, Nat.zero_mod, Nat.zero_mod]

theorem limbs_range {L X : Nat} (hX : X < 2 ^ (30 * (L - 1))) :
    ∀ t < L, 0 ≤ ((limbV L X t : Nat) : Int) ∧ ((limbV L X t : Nat) : Int) < 2 ^ 30 := fun t ht => by
  rw [limbV_digit hX ht]
  exact ⟨Int.natCast_nonneg _, by have := Nat.mod_lt (X / 2 ^ (30 * t)) (show 0 < 2 ^ 30 by decide); omega⟩

theorem lsum_limbs {L X : Nat} (hX : X < 2 ^ (30 * (L - 1))) :
    lsum (fun t => ((limbV L X t : Nat) : Int)) L = X := by
  rw [lsum_congr (g := fun t => ((X / 2 ^ (30 * t) % 2 ^ 30 : Nat) : Int)) fun t ht => by rw [limbV_digit hX ht],
    lsum_digits, Nat.mod_eq_of_lt (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem neonInit_split (P : VG.Impl.Weierstrass.AArch64.InvCfg) (sd : Nat) : neonInit P sd =
    (List.range (limbsOf P)).flatMap (entry P sd) ++ (List.range (limbsOf P / 2)).flatMap fun i =>
      limbAt P.M.n (limbsOf P) P.M.mo .x3 .x4 (2 * i) ++ limbAt P.M.n (limbsOf P) P.M.mo .x2 .x4 (2 * i + 1) ++
        ([.logicShift .orr .lsl .x .x3 .x3 .x2 32, st .x3 (moOf P + 8 * i)] : List Instr) := rfl

/-- The limbs of the `n` words at `X`. -/
abbrev limbsAt (P : VG.Impl.Weierstrass.AArch64.InvCfg) (m : Mem) (base : Addr) (X : Nat) (t : Nat) : Int :=
  ((limbV (limbsOf P) (wordsVal m base X P.M.n) t : Nat) : Int)

/-- The entry: the entries and the modulus's limbs, as the core reads them. -/
theorem neonInit_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (P : VG.Impl.Weierstrass.AArch64.InvCfg) (sd : Nat)
    (hmo : P.M.mo + 8 * P.M.n ≤ loOf P + 16 ∨ moOf P + 8 * (limbsOf P / 2) ≤ P.M.mo) (hmo8 : P.M.mo % 8 = 0) (hb : P.base + 8 * P.M.n ≤ loOf P + 16 ∨ moOf P + 8 * (limbsOf P / 2) ≤ P.base)
    (hb8 : P.base % 8 = 0) (hsd : sd + 8 * P.M.n ≤ loOf P + 16 ∨ moOf P + 8 * (limbsOf P / 2) ≤ sd) (hsd8 : sd % 8 = 0)
    (hmoS : P.M.mo + 8 * P.M.n ≤ size) (hbS : P.base + 8 * P.M.n ≤ size) (hsdS : sd + 8 * P.M.n ≤ size)
    (ho : moOf P + 8 * (limbsOf P / 2) ≤ size) (ho8 : loOf P % 8 = 0) :
    WP isa (.block (neonInit P sd)) s fun u =>
      (∀ t < limbsOf P, u.mem.read (slotA (base + BitVec.ofNat 64 (loOf P)) (t + 1)) 16 =
        ofLimb (limbsAt P s.mem base P.M.mo t) (limbsAt P s.mem base P.base t) 0 (limbsAt P s.mem base sd t) ^^^ V128) ∧
      (∀ k, 4 * k < limbsOf P → u.mem.read (slotA (base + BitVec.ofNat 64 (loOf P)) (limbsOf P + 1 + k)) 16 =
        ofLimb (limbsAt P s.mem base P.M.mo (4 * k)) (limbsAt P s.mem base P.M.mo (4 * k + 1))
          (limbsAt P s.mem base P.M.mo (4 * k + 2)) (limbsAt P s.mem base P.M.mo (4 * k + 3))) ∧
      Outside base (loOf P + 16) (16 * limbsOf P + 8 * (limbsOf P / 2)) s.mem u.mem ∧
      Keeps [.x2, .x3, .x4] { s with mem := u.mem } u := by
  have nw := hs.nowrap
  have hL : limbsOf P = 12 := rfl
  have hmoOf : moOf P = loOf P + 16 * (limbsOf P + 1) := rfl
  rw [neonInit_split, WP.block_append_iff]
  refine WP.mono (entries_ok hs P sd hmo hmo8 hb hb8 hsd hsd8 hmoS hbS hsdS (by omega) ho8) fun u ⟨slots, out, keep⟩ => ?_
  have hsu : Scr u base size := ⟨(keep.gpr _ (by decide)).trans hs.x0, keep.wr ▸ hs.wr, hs.nowrap, hs.enc⟩
  have same : wordsVal u.mem base P.M.mo P.M.n = wordsVal s.mem base P.M.mo P.M.n := out.wordsVal (by omega) (by omega)
  refine WP.mono (mods_ok hsu P (by omega) hmo8 hmoS ho (by omega)) fun u' ⟨words, out', keep'⟩ => ?_
  have addr : ∀ d, slotA (base + BitVec.ofNat 64 (loOf P)) d = off base (loOf P + 16 * d) := fun d => by
    simp only [slotA, off]; rw [VG.Offset.add_add]
  refine ⟨fun t ht => ?_, fun k hk => ?_, ?_, ⟨fun q hq => ?_, rfl, ?_, ?_, ?_⟩⟩
  · rw [addr, read16_outside out' (by omega) (by omega)]; exact slots t ht
  · rw [addr, read16_words, show loOf P + 16 * (limbsOf P + 1 + k) + 8 = moOf P + 8 * (2 * k + 1) by omega,
      show loOf P + 16 * (limbsOf P + 1 + k) = moOf P + 8 * (2 * k) by omega, words _ (by omega), words _ (by omega),
      same, show 2 * (2 * k + 1) = 4 * k + 2 by omega, show 4 * k + 2 + 1 = 4 * k + 3 by omega,
      show 2 * (2 * k) = 4 * k by omega, slotM_eq (limbV_lt ..) (limbV_lt ..) (limbV_lt ..) (limbV_lt ..)]
  · exact (VG.Proof.Mont.Outside.mono out (le_refl _) (by omega)).trans
      (VG.Proof.Mont.Outside.mono out' (by omega) (by omega))
  · rw [keep'.gpr q hq, keep.gpr q hq]
  · exact keep'.rd.trans keep.rd
  · exact keep'.wr.trans keep.wr
  · exact keep'.sp.trans keep.sp

end VG.Proof.Weierstrass.AArch64.Neon
