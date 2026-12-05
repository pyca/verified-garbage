module

public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Round.W1
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Contracts
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.W1
public import VerifiedGarbage.Proof.MlDsa.Round.Decompose
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows
import VerifiedGarbage.Proof.MlKem.X86_64.Cbd
import VerifiedGarbage.Proof.MlKem.X86_64.VPack
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.StraightY
public import VerifiedGarbage.Proof.MlDsa.Round.Mem
public import VerifiedGarbage.Proof.MlDsa.W1Contract
import VerifiedGarbage.Proof.MlDsa.Pack.Bits
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Contracts
import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Bits
import VerifiedGarbage.Proof.Framework.X86_64.Steps
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.SimpleBitPack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.PackY
import VerifiedGarbage.Proof.MlKem.X86_64.Encode12Avx2
import VerifiedGarbage.Proof.MlKem.X86_64.Decode12Avx2
import VerifiedGarbage.Proof.MlKem.X86_64.CompressEncodeAvx2
import VerifiedGarbage.Proof.MlKem.X86_64.S4Vec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86_64.YLanes
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YBase
public import VerifiedGarbage.Proof.MlKem.X86_64.VLanes

/-!
# ML-DSA on x86-64: `vg_mldsa_high_pack` and `vg_mldsa_use_hint_pack`

Untrusted: everything here is checked by Lean. Each coefficient is rounded in
16 bits: `c` (`cN`) is the coefficient plus `γ₂`, divided by 256, whose product
with `M` gives `HighBits` (`cN_mul`) and, with a hint, the sign of `LowBits`.
The fields are joined four at a time (`body_ok`), written 32 at a time
(`put_ok`), and are what `SimpleBitPack` writes (`packed`). Both functions have
an AVX2 version (`y`), which does in each lane what the SSE2 one does.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Round.W1

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Round.W1
open VG.Impl.MlDsa.X86_64.Round (g32 g88)
open VG.Proof.MlDsa.Round (hbF hbM q_eq)
open VG.Spec.MlDsa (q)

/-! ## A coefficient -/

/-- `UseHint(h, a)` for `h` 0 or 1; `HighBits(a)` for `h = 0`. -/
def fld (g a h : Nat) : Nat :=
  (if h = 0 then hbF g a + hbM g else if hbF g a * (2 * g) < a then hbF g a + hbM g + 1 else hbF g a + hbM g - 1) % hbM g

theorem fld_lt {g : Nat} (hg : g = g32 ∨ g = g88) (a h : Nat) : fld g a h < 2 ^ wD g :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (by rcases hg with rfl | rfl <;> decide)) (by rcases hg with rfl | rfl <;> decide)

/-- `c` of the code. -/
def cN (g a : Nat) : Nat := min ((a + g + 255) / 256) 32767

theorem cN_mul {g a : Nat} (hg : g = g32 ∨ g = g88) (ha : a < q) : cN g a * wM g / 65536 / 2 ^ wS g = hbF g a := by
  rw [q_eq] at ha
  rcases hg with rfl | rfl
  · show min ((a + 261888 + 255) / 256) 32767 * 16400 / 65536 / 512 = (a + 261888 - 1) / (2 * 261888)
    omega_arith
  · show min ((a + 95232 + 255) / 256) 32767 * 22550 / 65536 / 256 = (a + 95232 - 1) / (2 * 95232)
    omega_arith

theorem cN_pos {g a : Nat} (hg : g = g32 ∨ g = g88) (ha : a < q) :
    (hbF g a * (2 * g) < a ↔ hbF g a * (g / 128) + g / 256 < cN g a) ∧ cN g a ≤ hbF g a * (g / 128) + g / 128 ∧
      hbF g a * (g / 128) < cN g a := by
  rw [q_eq] at ha
  rcases hg with rfl | rfl
  · show (((a + 261888 - 1) / (2 * 261888)) * (2 * 261888) < a ↔ ((a + 261888 - 1) / (2 * 261888)) * 2046 + 1023 <
        min ((a + 261888 + 255) / 256) 32767) ∧
      min ((a + 261888 + 255) / 256) 32767 ≤ ((a + 261888 - 1) / (2 * 261888)) * 2046 + 2046 ∧
      ((a + 261888 - 1) / (2 * 261888)) * 2046 < min ((a + 261888 + 255) / 256) 32767
    omega_arith
  · show (((a + 95232 - 1) / (2 * 95232)) * (2 * 95232) < a ↔ ((a + 95232 - 1) / (2 * 95232)) * 744 + 372 < min ((a + 95232 + 255) / 256) 32767) ∧
      min ((a + 95232 + 255) / 256) 32767 ≤ ((a + 95232 - 1) / (2 * 95232)) * 744 + 744 ∧
      ((a + 95232 - 1) / (2 * 95232)) * 744 < min ((a + 95232 + 255) / 256) 32767
    omega_arith

/-- A word of `c`. -/
def cW (g : Nat) (a : BitVec 32) : BitVec 16 := satSignedWord ((a + BitVec.ofNat 32 (g + 255)) >>> 8)

/-- A word of `f`. -/
def fW (g : Nat) (c : BitVec 16) : BitVec 16 :=
  (mulWordsSigned c (BitVec.ofNat 16 (wM g))).extractLsb' 16 16 >>> wS g

/-- The words where `r₀ > 0`. -/
def pW (g : Nat) (c f : BitVec 16) : BitVec 16 :=
  ((mulWordsSigned f (BitVec.ofNat 16 (g / 128))).extractLsb' 0 16 + BitVec.ofNat 16 (g / 256) - c).sshiftRight 15

/-- What `hintX` makes of `f`. -/
def hW (g : Nat) (c f h : BitVec 16) : BitVec 16 := f - h + ((pW g c f &&& h) + (pW g c f &&& h))

/-- What `modX` makes of a word. -/
def mW (u : Bool) (g : Nat) (x : BitVec 16) : BitVec 16 :=
  if g = g32 then x &&& BitVec.ofNat 16 (wC g)
  else let y := if u then x + (x.sshiftRight 15 &&& BitVec.ofNat 16 (wC g)) else x
    y &&& (y - BitVec.ofNat 16 (wC g)).sshiftRight 15

theorem cW_toNat {g : Nat} (hg : g = g32 ∨ g = g88) {a : BitVec 32} (ha : a.toNat < q) : (cW g a).toNat = cN g a.toNat := by
  rw [q_eq] at ha
  have hg' : g ≤ 261888 := by rcases hg with rfl | rfl <;> decide
  have e : ((a + BitVec.ofNat 32 (g + 255)) >>> 8).toNat = (a.toNat + g + 255) / 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_arith
  have ei : ((a + BitVec.ofNat 32 (g + 255)) >>> 8).toInt = ((a.toNat + g + 255) / 256 : Nat) := by
    rw [BitVec.toInt_eq_toNat_cond, e, ite_eq_left (by omega_arith)]
  rw [cW, satSignedWord, ei, cN]
  split
  · rw [show (BitVec.toNat 32767 : Nat) = 32767 from rfl]; omega_arith
  · rename_i h
    rw [ite_eq_right (by omega_arith), BitVec.toNat_setWidth, e]; omega_arith

theorem mulWords_small {x y : BitVec 16} (hx : x.toNat < 2 ^ 15) (hy : y.toNat < 2 ^ 15) :
    (mulWordsSigned x y).toNat = x.toNat * y.toNat := by
  obtain ex : x.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega_arith)
  obtain ey : y.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega_arith)
  rw [mulWordsSigned, BitVec.signExtend_eq_setWidth_of_msb_false ex, BitVec.signExtend_eq_setWidth_of_msb_false ey,
    BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := x.toNat) (by omega_arith),
    Nat.mod_eq_of_lt (a := y.toNat) (by omega_arith)]
  have := Nat.mul_lt_mul'' hx hy
  exact Nat.mod_eq_of_lt (by omega_arith)

theorem fW_toNat {g : Nat} (hg : g = g32 ∨ g = g88) {c : BitVec 16} {a : Nat} (ha : a < q) (hc : c.toNat = cN g a) :
    (fW g c).toNat = hbF g a := by
  have hM : (BitVec.ofNat 16 (wM g)).toNat = wM g := by rcases hg with rfl | rfl <;> rfl
  have hM' : wM g < 2 ^ 15 := by rcases hg with rfl | rfl <;> decide
  have hc' : c.toNat < 2 ^ 15 := by rw [hc, cN]; omega_arith
  have hp : c.toNat * wM g < 2 ^ 15 * 2 ^ 15 := Nat.mul_lt_mul'' hc' hM'
  rw [fW, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    mulWords_small hc' (by rw [hM]; exact hM'), hM, Nat.mod_eq_of_lt (by omega_arith), hc]
  exact cN_mul hg ha

theorem sar15 (x : BitVec 16) : x.sshiftRight 15 = if 2 ^ 15 ≤ x.toNat then BitVec.allOnes 16 else 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e : (x.sshiftRight 15).getLsbD i = x.msb := by
    rw [BitVec.getLsbD_sshiftRight, decide_eq_false (by omega_arith), Bool.not_false, Bool.true_and]
    split
    · rw [show 15 + i = 15 by omega_arith]; exact (BitVec.msb_eq_getLsbD_last x).symm
    · rfl
  rw [e, BitVec.msb_eq_decide]
  split
  · rename_i h; rw [BitVec.getLsbD_allOnes, decide_eq_true hi]; exact decide_eq_true h
  · rename_i h; rw [show (0 : BitVec 16).getLsbD i = false from BitVec.getLsbD_zero]; exact decide_eq_false h

theorem pW_eq {g : Nat} (hg : g = g32 ∨ g = g88) {c f : BitVec 16} {a : Nat} (ha : a < q) (hc : c.toNat = cN g a)
    (hf : f.toNat = hbF g a) : pW g c f = if hbF g a * (2 * g) < a then BitVec.allOnes 16 else 0 := by
  obtain ⟨h1, h2, h3⟩ := cN_pos hg ha
  have hK : (BitVec.ofNat 16 (g / 128)).toNat = g / 128 := by rcases hg with rfl | rfl <;> rfl
  have hK2 : (BitVec.ofNat 16 (g / 256)).toNat = g / 256 := by rcases hg with rfl | rfl <;> rfl
  have hk : g / 128 ≤ 2046 ∧ g / 128 = 2 * (g / 256) := by rcases hg with rfl | rfl <;> decide
  have hF : f.toNat < 2 ^ 15 := by
    have := Round.hbF_le (γ₂ := g) (by rcases hg with rfl | rfl <;> decide) ha
    have : hbM g ≤ 44 := by rcases hg with rfl | rfl <;> decide
    omega_arith
  have hc' : cN g a ≤ 32767 := Nat.min_le_right _ _
  have e : ((mulWordsSigned f (BitVec.ofNat 16 (g / 128))).extractLsb' 0 16 + BitVec.ofNat 16 (g / 256) - c).toNat =
      (hbF g a * (g / 128) + g / 256 + 65536 - cN g a) % 65536 := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
      mulWords_small hF (by rw [hK]; omega_arith), hK, hK2, hc, hf]
    generalize hbF g a * (g / 128) = p at *
    omega_arith
  rw [pW, sar15, e]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  rw [h1]
  generalize hbF g a * (g / 128) = p at *
  omega_arith

theorem mW_f : ∀ u, ∀ g ∈ [g32, g88], ∀ f < hbM g + 1, (mW u g (BitVec.ofNat 16 f)).toNat = (f + hbM g) % hbM g := by decide +kernel
theorem mW_p : ∀ g ∈ [g32, g88], ∀ f < hbM g, (mW true g (BitVec.ofNat 16 f + 1)).toNat = (f + hbM g + 1) % hbM g := by decide +kernel
theorem mW_n : ∀ g ∈ [g32, g88], ∀ f < hbM g + 1, (mW true g (BitVec.ofNat 16 f - 1)).toNat = (f + hbM g - 1) % hbM g := by decide +kernel

/-- The field without a hint. -/
theorem high_toNat {g : Nat} (hg : g = g32 ∨ g = g88) (u : Bool) {a : BitVec 32} (ha : a.toNat < q) :
    (mW u g (fW g (cW g a))).toNat = fld g a.toNat 0 := by
  have hg' : g ∈ [g32, g88] := by simpa using hg
  have hf := fW_toNat hg ha (cW_toNat hg ha)
  have hl := Round.hbF_le (γ₂ := g) (by rcases hg with rfl | rfl <;> decide) ha
  rw [show fW g (cW g a) = BitVec.ofNat 16 (hbF g a.toNat) by rw [← hf, BitVec.ofNat_toNat, BitVec.setWidth_eq], mW_f u g hg' _ (by omega_arith)]; rfl

/-- The field with a hint. -/
theorem hint_toNat {g : Nat} (hg : g = g32 ∨ g = g88) {a : BitVec 32} {h : BitVec 16} (ha : a.toNat < q) (hh : h.toNat ≤ 1) :
    (mW true g (hW g (cW g a) (fW g (cW g a)) h)).toNat = fld g a.toNat h.toNat := by
  have hg' : g ∈ [g32, g88] := by simpa using hg
  have hc := cW_toNat hg ha
  have hf := fW_toNat hg ha hc
  have hl := Round.hbF_le (γ₂ := g) (by rcases hg with rfl | rfl <;> decide) ha
  have hm := Round.hbM_mul (γ₂ := g) (by rcases hg with rfl | rfl <;> decide)
  have ef : fW g (cW g a) = BitVec.ofNat 16 (hbF g a.toNat) := by rw [← hf, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rcases (by omega_using [hh] : h.toNat = 0 ∨ h.toNat = 1) with h0 | h0
  · obtain rfl : h = 0#16 := BitVec.eq_of_toNat_eq h0
    rw [hW, BitVec.and_zero, BitVec.add_zero, BitVec.sub_zero, BitVec.add_zero]
    exact high_toNat hg true ha
  · obtain rfl : h = 1#16 := BitVec.eq_of_toNat_eq h0
    rw [hW, pW_eq hg ha hc hf, ef, fld, ite_eq_right (show ¬ (1#16).toNat = 0 by decide)]
    by_cases hp : hbF g a.toNat * (2 * g) < a.toNat
    · simp only [hp, ite_true]
      have hlt : hbF g a.toNat < hbM g := by
        refine Nat.lt_of_le_of_ne hl fun e => ?_
        rw [e, hm] at hp; omega_arith
      rw [BitVec.allOnes_and, ← BitVec.add_assoc, BitVec.sub_add_cancel]
      exact mW_p g hg' _ hlt
    · simp only [hp, ite_false]
      rw [show ((0 : BitVec 16) &&& 1#16) + ((0 : BitVec 16) &&& 1#16) = 0#16 from rfl, BitVec.add_zero]
      exact mW_n g hg' _ (by omega_arith)

/-! ## A lane -/

open VG.Impl.MlKem.X86_64 (xb xmov toY at_)
open VG.Proof.MlKem.X86_64 (XOnly Keep)
open VG.Proof.MlDsa.X86_64.Arith.AddWindows (sseOnly EOnly Ln em_ok EOnly.refl)

/-- `v` in every doubleword. -/
abbrev dd (v : BitVec 32) : BitVec 128 := ofDwords v v v v

/-- A lane of the constants. -/
structure Lc (u : Bool) (g : Nat) (t : State) : Prop where
  c8 : t.xmm .xmm8 = dd (BitVec.ofNat 32 (g + 255))
  c9 : t.xmm .xmm9 = dd (two (wM g))
  c10 : t.xmm .xmm10 = dd (two (wC g))
  c11 : t.xmm .xmm11 = dd (BitVec.ofNat 32 (2 ^ wD g * 65536 + 1))
  c12 : t.xmm .xmm12 = dd (BitVec.ofNat 32 (2 ^ (2 * wD g) * 65536 + 1))
  c14 : u = true → t.xmm .xmm14 = dd (two (g / 128)) ∧ t.xmm .xmm15 = dd (two (g / 256))

theorem Lc.keep {u : Bool} {g : Nat} {t t' : State} (h : Lc u g t)
    (hk : ∀ r ∈ [XReg.xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm14, .xmm15], t'.xmm r = t.xmm r) : Lc u g t' :=
  ⟨(hk _ (by simp)).trans h.c8, (hk _ (by simp)).trans h.c9, (hk _ (by simp)).trans h.c10, (hk _ (by simp)).trans h.c11,
    (hk _ (by simp)).trans h.c12, fun e => ⟨(hk _ (by simp)).trans (h.c14 e).1, (hk _ (by simp)).trans (h.c14 e).2⟩⟩

theorem word_two : ∀ g ∈ [g32, g88], ∀ i < 8, word (dd (two (wM g))) i = BitVec.ofNat 16 (wM g) ∧
    word (dd (two (wC g))) i = BitVec.ofNat 16 (wC g) ∧ word (dd (two (g / 128))) i = BitVec.ofNat 16 (g / 128) ∧
    word (dd (two (g / 256))) i = BitVec.ofNat 16 (g / 256) := by decide +kernel

theorem word_pair : ∀ g ∈ [g32, g88], ∀ i < 4,
    word (dd (BitVec.ofNat 32 (2 ^ wD g * 65536 + 1))) (2 * i) = 1 ∧
    word (dd (BitVec.ofNat 32 (2 ^ wD g * 65536 + 1))) (2 * i + 1) = BitVec.ofNat 16 (2 ^ wD g) ∧
    word (dd (BitVec.ofNat 32 (2 ^ (2 * wD g) * 65536 + 1))) (2 * i) = 1 ∧
    word (dd (BitVec.ofNat 32 (2 ^ (2 * wD g) * 65536 + 1))) (2 * i + 1) = BitVec.ofNat 16 (2 ^ (2 * wD g)) := by decide +kernel

theorem dword_dd (v : BitVec 32) {i : Nat} (hi : i < 4) : dword (dd v) i = v := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp [dd]

/-- The doublewords of two registers, as `packssdw` takes them. -/
def two8 (a b : BitVec 128) (i : Nat) : BitVec 32 := if i < 4 then dword a i else dword b (i - 4)

theorem word_pack (a b : BitVec 128) {i : Nat} (hi : i < 8) : word (XBinOp.eval .packssdw a b) i = satSignedWord (two8 a b i) := by
  rw [word_packssdw _ _ hi, two8]; split <;> rfl

/-- A pair of fields in a doubleword. -/
theorem pmadd_pair {x k : BitVec 128} {d i : Nat} (hd : d ≤ 13) (h0 : word k (2 * i) = 1) (h1 : word k (2 * i + 1) = BitVec.ofNat 16 (2 ^ d))
    (hi : i < 4) (a0 : (word x (2 * i)).toNat < 2 ^ d) (a1 : (word x (2 * i + 1)).toNat < 2 ^ d) :
    (dword (XBinOp.eval .pmaddwd x k) i).toNat = (word x (2 * i)).toNat + 2 ^ d * (word x (2 * i + 1)).toNat := by
  have e : dword (XBinOp.eval .pmaddwd x k) i = mulWordsSigned (word x (2 * i)) (word k (2 * i)) +
      mulWordsSigned (word x (2 * i + 1)) (word k (2 * i + 1)) := by
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp [XBinOp.eval]
  have hp : 2 ^ d ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) hd
  have e2 : (BitVec.ofNat 16 (2 ^ d)).toNat = 2 ^ d := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_arith)
  have hm : (word x (2 * i + 1)).toNat * 2 ^ d < 2 ^ 13 * 2 ^ 13 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right a1 (Nat.two_pow_pos d)) (Nat.mul_le_mul hp hp)
  rw [e, h0, h1, BitVec.toNat_add, mulWords_small (by omega_arith) (by decide), mulWords_small (by omega_arith) (by rw [e2]; omega_arith),
    e2, show (1 : BitVec 16).toNat = 1 from rfl, Nat.mul_one, Nat.mul_comm (2 ^ d)]
  exact Nat.mod_eq_of_lt (by omega_arith)

section
variable {u : Bool} {g : Nat} (hg : g ∈ [g32, g88]) {t : State} (hc : Lc u g t)
include hg hc

omit hg in
theorem cX_ok : WP isa (.block cX) t fun t' => (∀ i < 8, word (t'.xmm .xmm0) i = cW g (two8 (t.xmm .xmm0) (t.xmm .xmm1) i)) ∧
    XOnly [.xmm0, .xmm1] t t' := by
  simp only [cX, xb]
  vrun [eval_movdqa]
  refine ⟨fun i hi => ?_, by xonly⟩
  rw [word_pack _ _ hi, cW, hc.c8]
  refine congrArg _ ?_
  unfold two8
  split
  · rename_i h; rw [dword_psrld _ _ (by decide) h, dword_paddd _ _ h, dword_dd _ h]; rfl
  · rw [dword_psrld _ _ (by decide) (by omega_using [hi]), dword_paddd _ _ (by omega_using [hi]), dword_dd _ (by omega_using [hi])]; rfl

theorem fX_ok {C : Nat → BitVec 16} (h : ∀ i < 8, word (t.xmm .xmm0) i = C i) :
    WP isa (.block (fX g)) t fun t' => (∀ i < 8, word (t'.xmm .xmm0) i = fW g (C i)) ∧ XOnly [.xmm0] t t' := by
  have hs : (BitVec.ofNat 8 (wS g)).toNat = wS g ∧ wS g ≤ 15 :=
    (by decide +kernel : ∀ g ∈ [g32, g88], (BitVec.ofNat 8 (wS g)).toNat = wS g ∧ wS g ≤ 15) g hg
  simp only [fX, xb]
  vrun [eval_movdqa]
  refine ⟨fun i hi => ?_, by xonly⟩
  rw [VG.Proof.MlKem.X86_64.Cbd.word_psrlw _ _ (by rw [hs.1]; exact hs.2) hi, word_pmulhw _ _ hi, hc.c9, (word_two g hg i hi).1, h i hi, hs.1, fW]

theorem hintX_ok (hu : u = true) {C : Nat → BitVec 16} (h : ∀ i < 8, word (t.xmm .xmm0) i = C i) :
    WP isa (.block (hintX g)) t fun t' =>
      (∀ i < 8, word (t'.xmm .xmm0) i = hW g (C i) (fW g (C i)) (satSignedWord (two8 (t.xmm .xmm2) (t.xmm .xmm3) i))) ∧
      XOnly [.xmm0, .xmm1, .xmm2, .xmm3] t t' := by
  obtain ⟨c14, c15⟩ := hc.c14 hu
  rw [hintX, List.append_assoc, WP.block_append_iff]
  simp only [xb, xmov]
  vrun [eval_movdqa]
  rw [WP.block_append_iff]
  refine WP.mono (fX_ok hg (hc.keep fun r hr => ?_) (C := C) fun i hi => ?_) fun s1 ⟨h1, k1⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact h i hi
  have e1 : s1.xmm .xmm1 = t.xmm .xmm0 := k1.xmm _ (by decide)
  have e2 : s1.xmm .xmm2 = XBinOp.eval .packssdw (t.xmm .xmm2) (t.xmm .xmm3) := k1.xmm _ (by decide)
  have e14 : s1.xmm .xmm14 = _ := (k1.xmm _ (by decide)).trans c14
  have e15 : s1.xmm .xmm15 = _ := (k1.xmm _ (by decide)).trans c15
  vrun [eval_movdqa]
  refine ⟨fun i hi => ?_, ?_⟩
  · simp only [word_paddw _ _ hi, word_psubw _ _ hi, word_pand, word_psraw _ _ hi, word_pmullw _ _ hi, e1, e2, e14, e15,
      (word_two g hg i hi).2.2.1, (word_two g hg i hi).2.2.2, h1 i hi, h i hi, word_pack _ _ hi]
    rfl
  · have k : XOnly [.xmm0, .xmm1, .xmm2, .xmm3] t s1 :=
      ((((XOnly.refl [.xmm2, .xmm1] t).setXmm (by simp) _).setXmm (by simp) _).trans k1).mono (by decide)
    (repeat (refine XOnly.setXmm (by simp) ?_ _)) <;> exact k

theorem modX_ok {C : Nat → BitVec 16} (h : ∀ i < 8, word (t.xmm .xmm0) i = C i) :
    WP isa (.block (modX u g)) t fun t' => (∀ i < 8, word (t'.xmm .xmm0) i = mW u g (C i)) ∧ XOnly [.xmm0, .xmm1] t t' := by
  have c10 := hc.c10
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · simp only [modX, ite_true, xb]
    vrun [eval_movdqa]
    refine ⟨fun i hi => ?_, by xonly⟩
    rw [word_pand, c10, (word_two g32 (by decide) i hi).2.1, h i hi]; rfl
  · cases u <;> simp only [modX, show ¬ g88 = g32 by decide, ite_false, ite_true, Bool.false_eq_true, xb, xmov, List.cons_append, List.nil_append]
    all_goals
      vrun [eval_movdqa]
      refine ⟨fun i hi => ?_, by xonly⟩
      simp only [word_pand, word_paddw _ _ hi, word_psubw _ _ hi, word_psraw _ _ hi, c10, (word_two g88 (by decide) i hi).2.1, h i hi]
      rfl

/-- The hint of coefficient `i`, 0 without hints. -/
def hv (u : Bool) (t : State) (i : Nat) : Nat := if u then (two8 (t.xmm .xmm2) (t.xmm .xmm3) i).toNat else 0

omit hc in
theorem halfX_ok (hc : Lc u g t) (ha : ∀ i < 8, (two8 (t.xmm .xmm0) (t.xmm .xmm1) i).toNat < q) (hh : ∀ i < 8, hv u t i ≤ 1) :
    WP isa (.block (halfX u g)) t fun t' => (∀ i < 4, (dword (t'.xmm .xmm0) i).toNat =
      fld g (two8 (t.xmm .xmm0) (t.xmm .xmm1) (2 * i)).toNat (hv u t (2 * i)) +
        2 ^ wD g * fld g (two8 (t.xmm .xmm0) (t.xmm .xmm1) (2 * i + 1)).toNat (hv u t (2 * i + 1))) ∧
      XOnly [.xmm0, .xmm1, .xmm2, .xmm3] t t' := by
  have hg' : g = g32 ∨ g = g88 := by simpa using hg
  rw [halfX, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (cX_ok hc) fun s1 ⟨h1, k1⟩ => ?_
  rw [WP.block_append_iff]
  have hc1 : Lc u g s1 := hc.keep fun r hr => k1.xmm r (by revert r; decide)
  have m : WP isa (.block (if u then hintX g else fX g)) s1 fun s2 => (∀ i < 8, (mW u g (word (s2.xmm .xmm0) i)).toNat =
      fld g (two8 (t.xmm .xmm0) (t.xmm .xmm1) i).toNat (hv u t i)) ∧ XOnly [.xmm0, .xmm1, .xmm2, .xmm3] s1 s2 := by
    cases u
    · refine WP.mono (fX_ok hg hc1 h1) fun s2 ⟨h2, k2⟩ => ⟨fun i hi => ?_, k2.mono (by decide)⟩
      rw [h2 i hi]; exact high_toNat hg' false (ha i hi)
    · refine WP.mono (hintX_ok hg hc1 rfl h1) fun s2 ⟨h2, k2⟩ => ⟨fun i hi => ?_, k2⟩
      have e := hh i hi
      simp only [hv, ite_true] at e ⊢
      have e' : (satSignedWord (two8 (t.xmm .xmm2) (t.xmm .xmm3) i)).toNat = (two8 (t.xmm .xmm2) (t.xmm .xmm3) i).toNat := by
        rw [MlKem.X86_64.satSignedWord_small (by omega_using [e]), BitVec.toNat_setWidth]; omega_using [e]
      rw [h2 i hi, k1.xmm _ (by decide), k1.xmm _ (by decide), ← e']
      exact hint_toNat hg' (ha i hi) (by rw [e']; exact e)
  refine WP.mono m fun s2 ⟨h2, k2⟩ => ?_
  rw [WP.block_append_iff]
  have hc2 : Lc u g s2 := hc1.keep fun r hr => k2.xmm r (by revert r; decide)
  refine WP.mono (modX_ok hg hc2 fun i _ => rfl) fun s3 ⟨h3, k3⟩ => ?_
  have e11 : s3.xmm .xmm11 = _ := (k3.xmm _ (by decide)).trans hc2.c11
  simp only [xb]
  vrun [eval_movdqa]
  refine ⟨fun i hi => ?_, ?_⟩
  · have w := word_pair g hg i hi
    have b0 : ∀ j < 8, (word (s3.xmm .xmm0) j).toNat = fld g (two8 (t.xmm .xmm0) (t.xmm .xmm1) j).toNat (hv u t j) :=
      fun j hj => by rw [h3 j hj]; exact h2 j hj
    have hd : wD g ≤ 12 := by rcases hg' with rfl | rfl <;> decide
    rw [pmadd_pair (Nat.le_succ_of_le hd) (by rw [e11]; exact w.1) (by rw [e11]; exact w.2.1) hi (by rw [b0 _ (by omega_using [hi])]; exact fld_lt hg' _ _)
      (by rw [b0 _ (by omega_using [hi])]; exact fld_lt hg' _ _), b0 _ (by omega_using [hi]), b0 _ (by omega_using [hi])]
  · refine XOnly.setXmm (by simp) ?_ _
    exact ((k1.trans k2).trans k3).mono (by decide)

end

/-! ## Sixteen coefficients of each lane -/

variable {y : Bool}

/-- A load, lane by lane. -/
theorem ld_ok {d : XReg} {p : Reg} {o : Nat} {s : State} (h : InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 o) (16 * Ln y)) :
    WP isa (.block (ld y d (at_ p o))) s fun s' => (∀ l < Ln y, s'.lane d l =
      s.mem.readW (s.gpr p + BitVec.ofNat 64 o + BitVec.ofNat 64 (16 * l)) 128) ∧ EOnly y [d] s s' := by
  cases y
  · have h' : InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 o) 16 := h
    simp only [ld, Bool.cond_false]
    vrund [h', State.load128]
    refine ⟨fun l hl => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun r hr l hl => ?_⟩
    · rw [show l = 0 from Nat.lt_one_iff.mp hl]
      simp only [State.lane, ite_true, MlKem.X86_64.xmm_setXmm, Nat.mul_zero, MlKem.X86_64.add_ofNat_zero]
    · rw [show l = 0 from Nat.lt_one_iff.mp hl]
      simp only [List.mem_singleton] at hr
      simp only [State.lane, ite_true, MlKem.X86_64.xmm_setXmm, hr, ite_false]
  · exact WP.mono (MlKem.X86_64.yld_ok h) fun s' ⟨p, o⟩ => ⟨p, o.toXKeep, o.lane⟩

theorem EOnly.gpr {rs : List XReg} {s s' : State} (h : EOnly y rs s s') : s'.gpr = s.gpr := h.toXKeep.gpr

/-- The constants, in each lane. -/
def Cs (y u : Bool) (g : Nat) (s : State) : Prop := ∀ l < Ln y, Lc u g (s.proj l)

theorem Cs.keep {u : Bool} {g : Nat} {rs : List XReg} {s s' : State} (h : Cs y u g s) (o : EOnly y rs s s')
    (hr : ∀ r ∈ [XReg.xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm14, .xmm15], r ∉ rs) : Cs y u g s' := fun l hl =>
  (h l hl).keep fun r hm => o.lane r (hr r hm) l hl

open VG.Proof.MlDsa.Arith (coeffAddr coeffAt_eq coeffAddr_add)
open VG.Proof.MlDsa (coeffAt)

/-- Field `c` of the output. -/
def fv (u : Bool) (g : Nat) (m : Mem) (h r : Addr) (c : Nat) : Nat :=
  fld g (coeffAt m r c).toNat (if u then (coeffAt m h c).toNat else 0)

theorem laneSse_half : ∀ u, ∀ g ∈ [g32, g88], laneSseBlock (toY (halfX u g)) = some (halfX u g) ∧ sseOnly (halfX u g) = true := by
  decide +kernel

/-- What `half` and `body` need of memory, for the coefficients from `j`. -/
structure InP (y u : Bool) (m : Mem) (h r : Addr) (s : State) : Prop where
  mem : s.mem = m
  pr : Arith.pR r ∈ s.rd ++ s.wr
  ph : u = true → Arith.pR h ∈ s.rd ++ s.wr
  ra : ∀ c < 256, (coeffAt m r c).toNat < q
  ha : u = true → ∀ c < 256, (coeffAt m h c).toNat ≤ 1

theorem pR_c (p : Addr) {j k : Nat} (hj : j + 4 * k ≤ 256) : (Arith.pR p).Contains (coeffAddr p j) (16 * k) :=
  Offset.contains_base p (by omega_using [hj]) (by omega_using [hj])

theorem dword_coeff (m : Mem) (p : Addr) (j l : Nat) {i : Nat} (hi : i < 4) :
    dword (m.readW (coeffAddr p j + BitVec.ofNat 64 (16 * l)) 128) i = coeffAt m p (j + 4 * l + i) := by
  rw [Arith.lane_load, dword_readW _ _ hi, coeffAddr_add, ← coeffAt_eq]

/-- Pair `i` of lane `l` of what `half` computes. -/
def ix (l i : Nat) : Nat := 4 * l + i + (if i < 4 then 0 else 4)

theorem two8_coeff {m : Mem} {p : Addr} {j l : Nat} {a b : BitVec 128} (ha : a = m.readW (coeffAddr p j + BitVec.ofNat 64 (16 * l)) 128)
    (hb : b = m.readW (coeffAddr p (j + 8) + BitVec.ofNat 64 (16 * l)) 128) {i : Nat} (hi : i < 8) :
    two8 a b i = coeffAt m p (j + ix l i) := by
  unfold two8 ix
  split
  · rename_i h; rw [ha, dword_coeff _ _ _ _ h]; exact congrArg _ (by omega_using [])
  · rename_i h; rw [hb, dword_coeff _ _ _ _ (by omega_using [hi])]; exact congrArg _ (by omega_using [h])

theorem half_ok {u : Bool} {g : Nat} (hg : g ∈ [g32, g88]) {m : Mem} {h r : Addr} {o j : Nat} (hj : j + 8 + 4 * Ln y ≤ 256) {s : State}
    (hc : Cs y u g s) (hi : InP y u m h r s) (hr : s.gpr .rsi + BitVec.ofNat 64 o = coeffAddr r j)
    (hh : u = true → s.gpr .rdi + BitVec.ofNat 64 o = coeffAddr h j) :
    WP isa (.block (half y u g o)) s fun s' => (∀ l < Ln y, ∀ i < 4, (dword (s'.lane .xmm0 l) i).toNat =
      fv u g m h r (j + ix l (2 * i)) + 2 ^ wD g * fv u g m h r (j + ix l (2 * i + 1))) ∧ EOnly y [.xmm0, .xmm1, .xmm2, .xmm3] s s' := by
  have add32 : ∀ {p : Reg} {f : Addr}, s.gpr p + BitVec.ofNat 64 o = coeffAddr f j → s.gpr p + BitVec.ofNat 64 (o + 32) = coeffAddr f (j + 8) :=
    fun e => by rw [BitVec.ofNat_add, ← BitVec.add_assoc, e, ← coeffAddr_add]
  rw [half, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (ld_ok (y := y) ⟨_, hi.pr, by rw [hr]; exact pR_c r (by omega_using [hj])⟩) fun s1 ⟨v1, o1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (ld_ok (y := y) ⟨_, by rw [o1.rd, o1.wr]; exact hi.pr, by rw [o1.gpr, add32 hr]; exact pR_c r (by omega_using [hj])⟩)
    fun s2 ⟨v2, o2⟩ => ?_
  rw [WP.block_append_iff]
  have m3 : WP isa (.block (if u then ld y .xmm2 (at_ .rdi o) ++ ld y .xmm3 (at_ .rdi (o + 32)) else [])) s2 fun s3 =>
      (u = true → ∀ l < Ln y, s3.lane .xmm2 l = m.readW (coeffAddr h j + BitVec.ofNat 64 (16 * l)) 128 ∧
        s3.lane .xmm3 l = m.readW (coeffAddr h (j + 8) + BitVec.ofNat 64 (16 * l)) 128) ∧ EOnly y [.xmm2, .xmm3] s2 s3 := by
    cases u
    · exact WP.block_nil ⟨fun e => (Bool.false_ne_true e).elim, EOnly.refl _ _⟩
    · rw [ite_eq_left rfl, WP.block_append_iff]
      have hh := hh rfl; have hih := hi.ph rfl
      refine WP.mono (ld_ok (y := y) ⟨_, by rw [o2.rd, o2.wr, o1.rd, o1.wr]; exact hih, by
        rw [o2.gpr, o1.gpr, hh]; exact pR_c h (by omega_using [hj])⟩) fun s3 ⟨v3, o3⟩ => ?_
      refine WP.mono (ld_ok (y := y) ⟨_, by rw [o3.rd, o3.wr, o2.rd, o2.wr, o1.rd, o1.wr]; exact hih, by
        rw [o3.gpr, o2.gpr, o1.gpr, add32 hh]; exact pR_c h (by omega_using [hj])⟩) fun s4 ⟨v4, o4⟩ =>
        ⟨fun _ l hl => ⟨?_, ?_⟩, (o3.trans o4).mono (by decide)⟩
      · rw [o4.lane _ (by decide) l hl, v3 l hl, o2.gpr, o1.gpr, hh, o2.mem, o1.mem, hi.mem]
      · rw [v4 l hl, o3.gpr, o2.gpr, o1.gpr, add32 hh, o3.mem, o2.mem, o1.mem, hi.mem]
  refine WP.mono m3 fun s3 ⟨v3, o3⟩ => ?_
  have o13 := (o1.trans o2).trans o3
  have hc3 : Cs y u g s3 := hc.keep o13 (by decide)
  have r0 : ∀ l < Ln y, s3.lane .xmm0 l = m.readW (coeffAddr r j + BitVec.ofNat 64 (16 * l)) 128 := fun l hl => by
    rw [o3.lane _ (by decide) l hl, o2.lane _ (by decide) l hl, v1 l hl, hr, hi.mem]
  have r1 : ∀ l < Ln y, s3.lane .xmm1 l = m.readW (coeffAddr r (j + 8) + BitVec.ofNat 64 (16 * l)) 128 := fun l hl => by
    rw [o3.lane _ (by decide) l hl, v2 l hl, o1.gpr, add32 hr, o1.mem, hi.mem]
  have B : ∀ {l i : Nat}, l < Ln y → i < 8 → j + ix l i < 256 := fun hl h8 => by
    unfold ix; split <;> omega_arith
  have ef : ∀ l < Ln y, ∀ i < 8, (two8 ((s3.proj l).xmm .xmm0) ((s3.proj l).xmm .xmm1) i).toNat = (coeffAt m r (j + ix l i)).toNat ∧
      hv u (s3.proj l) i = (if u then (coeffAt m h (j + ix l i)).toNat else 0) := fun l hl i h8 => by
    refine ⟨congrArg _ (two8_coeff (r0 l hl) (r1 l hl) h8), ?_⟩
    cases u
    · rfl
    · exact congrArg BitVec.toNat (two8_coeff (v3 rfl l hl).1 (v3 rfl l hl).2 h8)
  have P : ∀ l < Ln y, WP isa (.block (halfX u g)) (s3.proj l) fun t' => (∀ i < 4, (dword (t'.xmm .xmm0) i).toNat =
      fv u g m h r (j + ix l (2 * i)) + 2 ^ wD g * fv u g m h r (j + ix l (2 * i + 1))) ∧
      XOnly [.xmm0, .xmm1, .xmm2, .xmm3] (s3.proj l) t' := fun l hl => by
    refine WP.mono (halfX_ok hg (hc3 l hl) (fun i h8 => ?_) fun i h8 => ?_) fun t' ⟨v, o⟩ => ⟨fun i h4 => ?_, o⟩
    · rw [(ef l hl i h8).1]; exact hi.ra _ (B hl h8)
    · rw [(ef l hl i h8).2]
      cases u
      · exact Nat.zero_le _
      · exact hi.ha rfl _ (B hl h8)
    · rw [v i h4, (ef l hl _ (by omega_using [h4])).1, (ef l hl _ (by omega_using [h4])).2, (ef l hl _ (by omega_using [h4])).1,
        (ef l hl _ (by omega_using [h4])).2]
      rfl
  exact WP.mono (em_ok (laneSse_half u g hg).1 (laneSse_half u g hg).2 P) fun s4 ⟨v4, o4⟩ => ⟨v4, (o13.trans o4).mono (by decide)⟩

/-- Four fields of `d` bits. -/
def four (d : Nat) (F : Nat → Nat) (c : Nat) : Nat := F c + 2 ^ d * F (c + 1) + 2 ^ (2 * d) * (F (c + 2) + 2 ^ d * F (c + 3))

theorem pair_lt {d a b : Nat} (ha : a < 2 ^ d) (hb : b < 2 ^ d) : a + 2 ^ d * b < 2 ^ (2 * d) := by
  rw [Nat.two_mul, Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha _) (by
    rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb)

theorem joinX_ok {u : Bool} {g : Nat} (hg : g ∈ [g32, g88]) {t : State} (hc : Lc u g t) {A B : Nat → Nat} (ha : ∀ i < 4, A i < 2 ^ (2 * wD g))
    (hb : ∀ i < 4, B i < 2 ^ (2 * wD g)) (a4 : ∀ i < 4, (dword (t.xmm .xmm4) i).toNat = A i)
    (a0 : ∀ i < 4, (dword (t.xmm .xmm0) i).toNat = B i) :
    WP isa (.block [xb .packssdw .xmm4 .xmm0, xb .pmaddwd .xmm4 .xmm12]) t fun t' =>
      (dword (t'.xmm .xmm4) 0).toNat = A 0 + 2 ^ (2 * wD g) * A 1 ∧ (dword (t'.xmm .xmm4) 1).toNat = A 2 + 2 ^ (2 * wD g) * A 3 ∧
      (dword (t'.xmm .xmm4) 2).toNat = B 0 + 2 ^ (2 * wD g) * B 1 ∧ (dword (t'.xmm .xmm4) 3).toNat = B 2 + 2 ^ (2 * wD g) * B 3 ∧
      XOnly [.xmm4] t t' := by
  have hd : 2 * wD g ≤ 12 := (by decide : ∀ g ∈ [g32, g88], 2 * wD g ≤ 12) g hg
  have hp : 2 ^ (2 * wD g) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hd
  have w : ∀ i < 8, (word (XBinOp.eval .packssdw (t.xmm .xmm4) (t.xmm .xmm0)) i).toNat = if i < 4 then A i else B (i - 4) := fun i hi => by
    rw [MlKem.X86_64.word_packssdw_small _ _ hi (fun j hj => by rw [a4 j hj]; have := ha j hj; omega_arith)
      fun j hj => by rw [a0 j hj]; have := hb j hj; omega_arith]
    split
    · rename_i h; exact a4 i h
    · exact a0 _ (by omega_using [hi])
  have wl : ∀ i < 8, (word (XBinOp.eval .packssdw (t.xmm .xmm4) (t.xmm .xmm0)) i).toNat < 2 ^ (2 * wD g) := fun i hi => by
    rw [w i hi]; split
    · rename_i h; exact ha i h
    · exact hb _ (by omega_using [hi])
  simp only [xb]
  vrun [eval_movdqa]
  have e : ∀ i < 4, _ := fun i hi => pmadd_pair (k := t.xmm .xmm12) (Nat.le_succ_of_le hd) (by rw [hc.c12]; exact (word_pair g hg i hi).2.2.1)
    (by rw [hc.c12]; exact (word_pair g hg i hi).2.2.2) hi (wl _ (by omega_using [hi])) (wl _ (by omega_using [hi]))
  refine ⟨?_, ?_, ?_, ?_, by xonly⟩
  · rw [e 0 (by decide), w _ (by decide), w _ (by decide)]; rfl
  · rw [e 1 (by decide), w _ (by decide), w _ (by decide)]; rfl
  · rw [e 2 (by decide), w _ (by decide), w _ (by decide)]; rfl
  · rw [e 3 (by decide), w _ (by decide), w _ (by decide)]; rfl

theorem InP.keep {u : Bool} {m : Mem} {h r : Addr} {rs : List XReg} {s s' : State} (hi : InP y u m h r s) (o : EOnly y rs s s') :
    InP y u m h r s' := ⟨o.mem.trans hi.mem, by rw [o.rd, o.wr]; exact hi.pr, by rw [o.rd, o.wr]; exact hi.ph, hi.ra, hi.ha⟩

theorem em_mov : laneSseBlock (toY [xmov .xmm4 .xmm0]) = some [xmov .xmm4 .xmm0] ∧ sseOnly [xmov .xmm4 .xmm0] = true ∧
    laneSseBlock (toY [xb .packssdw .xmm4 .xmm0, xb .pmaddwd .xmm4 .xmm12]) = some [xb .packssdw .xmm4 .xmm0, xb .pmaddwd .xmm4 .xmm12] ∧
    sseOnly [xb .packssdw .xmm4 .xmm0, xb .pmaddwd .xmm4 .xmm12] = true := by decide +kernel

local macro "ixa" : tactic => `(tactic| (simp only [ix, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false]; omega_using []))

theorem body_ok {u : Bool} {g : Nat} (hg : g ∈ [g32, g88]) {m : Mem} {h r : Addr} {o j : Nat} (hj : j + 24 + 4 * Ln y ≤ 256) {s : State}
    (hc : Cs y u g s) (hi : InP y u m h r s) (hr : s.gpr .rsi + BitVec.ofNat 64 o = coeffAddr r j)
    (hh : u = true → s.gpr .rdi + BitVec.ofNat 64 o = coeffAddr h j) :
    WP isa (.block (body y u g o)) s fun s' => (∀ l < Ln y, ∀ k < 4, (dword (s'.lane .xmm4 l) k).toNat =
      four (wD g) (fv u g m h r) (j + 8 * k + 4 * l)) ∧ EOnly y [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4] s s' := by
  have hg' : g = g32 ∨ g = g88 := by simpa using hg
  have add64 : ∀ {p : Reg} {f : Addr}, s.gpr p + BitVec.ofNat 64 o = coeffAddr f j → s.gpr p + BitVec.ofNat 64 (o + 64) = coeffAddr f (j + 16) :=
    fun e => by rw [BitVec.ofNat_add, ← BitVec.add_assoc, e, ← coeffAddr_add]
  rw [body, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (half_ok hg (j := j) (by omega_using [hj]) hc hi hr hh) fun s1 ⟨v1, o1⟩ => ?_
  rw [WP.block_append_iff]
  have M : ∀ l < Ln y, WP isa (.block [xmov .xmm4 .xmm0]) (s1.proj l) fun t' => t'.xmm .xmm4 = s1.lane .xmm0 l ∧
      XOnly [.xmm4] (s1.proj l) t' := fun l hl => by simp only [xmov, xb]; vrun [eval_movdqa]; exact ⟨rfl, by xonly⟩
  refine WP.mono (em_ok em_mov.1 em_mov.2.1 M) fun s2 ⟨v2, o2⟩ => ?_
  rw [WP.block_append_iff]
  have o12 := o1.trans o2
  have hc2 := hc.keep o12 (by decide)
  refine WP.mono (half_ok hg (j := j + 16) (by omega_using [hj]) hc2 (hi.keep o12) (by rw [o12.gpr]; exact add64 hr)
    fun e => by rw [o12.gpr]; exact add64 (hh e)) fun s3 ⟨v3, o3⟩ => ?_
  have hc3 := hc2.keep o3 (by decide)
  have fl : ∀ c, fv u g m h r c < 2 ^ wD g := fun c => fld_lt hg' _ _
  have P : ∀ l < Ln y, WP isa (.block [xb .packssdw .xmm4 .xmm0, xb .pmaddwd .xmm4 .xmm12]) (s3.proj l) fun t' =>
      (∀ k < 4, (dword (t'.xmm .xmm4) k).toNat = four (wD g) (fv u g m h r) (j + 8 * k + 4 * l)) ∧ XOnly [.xmm4] (s3.proj l) t' := fun l hl => by
    have e4 : s3.lane .xmm4 l = s1.lane .xmm0 l := (o3.lane _ (by decide) l hl).trans (v2 l hl)
    refine WP.mono (joinX_ok hg (hc3 l hl) (fun _ _ => pair_lt (fl _) (fl _)) (fun _ _ => pair_lt (fl _) (fl _))
      (fun i h4 => (congrArg (fun x => (dword x i).toNat) e4).trans (v1 l hl i h4)) (v3 l hl))
      fun t' ⟨a, b, c, d, o⟩ => ⟨fun k hk => ?_, o⟩
    have K : ∀ {c0 c1 c2 c3 c : Nat}, c0 = c → c1 = c + 1 → c2 = c + 2 → c3 = c + 3 → fv u g m h r c0 + 2 ^ wD g * fv u g m h r c1 +
        2 ^ (2 * wD g) * (fv u g m h r c2 + 2 ^ wD g * fv u g m h r c3) = four (wD g) (fv u g m h r) c := by
      rintro _ _ _ _ _ rfl rfl rfl rfl; rfl
    rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · rw [a]; exact K (by ixa) (by ixa) (by ixa) (by ixa)
    · rw [b]; exact K (by ixa) (by ixa) (by ixa) (by ixa)
    · rw [c]; exact K (by ixa) (by ixa) (by ixa) (by ixa)
    · rw [d]; exact K (by ixa) (by ixa) (by ixa) (by ixa)
  exact WP.mono (em_ok em_mov.2.2.1 em_mov.2.2.2 P) fun s4 ⟨v4, o4⟩ => ⟨v4, ((o12.trans o3).trans o4).mono (by decide)⟩

/-! ## Writing the fields -/

open VG.Proof.MlDsa.X86_64.Pack (bytesOf written_writeW)
open VG.Proof.MlDsa.X86_64.Pack.PackY (or_toNat)
open VG.Proof.MlKem.X86_64 (Written Written.append Written.congr WP.keep)
open VG.Proof.MlKem.X86_64.S4 (LUpd GUpd wp_vpermd wp_addi')
open VG.Proof.MlKem.X86_64.CEY (wp_vsh128 wp_vext1 wp_vst128 wp_movqR toNat_eq_dwords toNat_ofDwords)

/-- The number with the base-`2ᴮ` digits `E 0, …, E 7`. -/
def nE (B : Nat) (E : Nat → Nat) : Nat :=
  E 0 + 2 ^ B * (E 1 + 2 ^ B * (E 2 + 2 ^ B * (E 3 + 2 ^ B * (E 4 + 2 ^ B * (E 5 + 2 ^ B * (E 6 + 2 ^ B * E 7))))))

/-- `a` bytes and the `b` after them. -/
theorem written_app {m m₁ m₂ : Mem} {o : Addr} {a b A B : Nat} (h₁ : Written m m₁ o a (bytesOf A))
    (h₂ : Written m₁ m₂ (o + BitVec.ofNat 64 a) b (bytesOf B)) (hA : A < 2 ^ (8 * a)) (hab : a + b < 2 ^ 64) :
    Written m m₂ o (a + b) (bytesOf (A + 2 ^ (8 * a) * B)) := by
  refine (Written.append h₁ h₂ hab).congr fun j hj => ?_
  apply BitVec.eq_of_toNat_eq
  split
  · rename_i h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 2 ^ (8 * a) * B = 2 ^ (8 * j) * (2 ^ 8 * (2 ^ (8 * a - 8 * j - 8) * B)) by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega_using [h],
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
  · rename_i h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 8 * j = 8 * a + 8 * (j - a) by omega_using [h], Nat.pow_add,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hA, Nat.zero_add]

/-- The vector registers that writing the fields changes. -/
def pW1 (y : Bool) : List XReg := bif y then [.xmm0, .xmm4] else [.xmm0, .xmm4, .xmm5]

/-- `n` bytes written at `r8`. -/
structure Put (y : Bool) (n N : Nat) (s s' : State) : Prop where
  wr : Written s.mem s'.mem (s.gpr .r8) n (bytesOf N)
  r8 : s'.gpr .r8 = s.gpr .r8 + BitVec.ofNat 64 n
  keep : Keep [.rax, .r10, .r11, .r8] s s'
  lane : ∀ r ∉ pW1 y, ∀ l < Ln y, s'.lane r l = s.lane r l

/-- Two 16-bit fields in each doubleword. -/
theorem num4 {x z : BitVec 128} {E : Nat → Nat} (hx : ∀ k < 4, (dword x k).toNat = E (2 * k)) (hz : ∀ k < 4, (dword z k).toNat = E (2 * k + 1))
    (hE : ∀ c < 8, E c < 2 ^ 16) : (XBinOp.eval .por x (XShiftOp.eval .pslld z 16)).toNat = nE 16 E := by
  have e : ∀ k < 4, (dword (XBinOp.eval .por x (XShiftOp.eval .pslld z 16)) k).toNat = E (2 * k) + 2 ^ 16 * E (2 * k + 1) := fun k hk => by
    have h1 := hE (2 * k) (by omega_using [hk])
    have h2 := hE (2 * k + 1) (by omega_using [hk])
    rw [dword_por, dword_pslld _ _ (by decide) hk, or_toNat (m := 16) (b := E (2 * k + 1)) (by rw [hx k hk]; exact h1) ?_, hx k hk,
      BitVec.toNat_shiftLeft, hz k hk, Nat.shiftLeft_eq]
    · exact congrArg _ (by rw [show (16 : BitVec 8).toNat = 16 from rfl]; omega_arith)
    · rw [BitVec.toNat_shiftLeft, hz k hk, Nat.shiftLeft_eq, show (16 : BitVec 8).toNat = 16 from rfl]; omega_arith
  rw [toNat_eq_dwords, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), nE]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]
  omega_using []

theorem put4Y_ok {E : Nat → Nat} (hE : ∀ c < 8, E c < 2 ^ 16) {s : State}
    (h4 : ∀ l < 2, ∀ k < 4, (dword (s.lane .xmm4 l) k).toNat = E (2 * k + l)) (hw : InRegions s.wr (s.gpr .r8) 16) :
    WP isa (.block (put4Y ++ ([.alu .add .r8 (.imm 16)] : List Instr))) s (Put true 16 (nE 16 E) s) := by
  simp only [put4Y, List.cons_append, List.nil_append]
  refine wp_vext1 fun s1 u1 => wp_vsh128 fun s2 u2 => MlKem.X86_64.D12Y.wp_vbin128 fun s3 u3 => wp_vst128 (a := s.gpr .r8)
    (by rw [MlKem.X86_64.ea_at, u3.gpr, u2.gpr, u1.gpr, MlKem.X86_64.add_ofNat_zero]) (by rw [u3.wr, u2.wr, u1.wr]; exact hw)
    fun s4 g4 l4 m4 r4 w4 => wp_addi' fun s5 u5 => WP.block_nil ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · have e : s3.lane .xmm4 0 = XBinOp.eval .por (s.lane .xmm4 0) (XShiftOp.eval .pslld (s.lane .xmm4 1) 16) := by
      rw [u3.val 0 (by decide), ite_eq_left rfl, u2.val 0 (by decide), ite_eq_left rfl, u1.val 0 (by decide), ite_eq_left rfl,
        u2.other .xmm4 (by decide) 0 (by decide), u1.other .xmm4 (by decide) 0 (by decide)]; rfl
    rw [u5.mem, m4, u3.mem, u2.mem, u1.mem, e, ← num4 (h4 0 (by decide)) (h4 1 (by decide)) hE]
    exact written_writeW _ _ (by decide) _
  · rw [u5.gpr, g4, u3.gpr, u2.gpr, u1.gpr]; rfl
  · intro r hr
    rw [u5.other _ (fun e => hr (by simp [e])), g4, u3.gpr, u2.gpr, u1.gpr]
  · rw [u5.rd, r4, u3.rd, u2.rd, u1.rd]
  · rw [u5.wr, w4, u3.wr, u2.wr, u1.wr]
  · intro r hr l hl
    have h0 : r ≠ .xmm0 := fun e => hr (by simp [e, pW1])
    have h4 : r ≠ .xmm4 := fun e => hr (by simp [e, pW1])
    rw [u5.lane, l4, u3.other _ h4 l hl, u2.other _ h0 l hl, u1.other _ h0 l hl]

theorem or_comm' (a b : BitVec 128) : XBinOp.eval .por a b = XBinOp.eval .por b a := BitVec.or_comm a b

theorem put4_ok {E : Nat → Nat} (hE : ∀ c < 8, E c < 2 ^ 16) {s : State}
    (h5 : ∀ k < 4, (dword (s.xmm .xmm5) k).toNat = E (2 * k)) (h4 : ∀ k < 4, (dword (s.xmm .xmm4) k).toNat = E (2 * k + 1))
    (hw : InRegions s.wr (s.gpr .r8) 16) :
    WP isa (.block (put4 ++ ([.alu .add .r8 (.imm 16)] : List Instr))) s (Put false 16 (nE 16 E) s) := by
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun s' : State => Written s.mem s'.mem (s.gpr .r8) 16 (bytesOf (nE 16 E)) ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧
    s'.wr = s.wr ∧ ∀ r, r ≠ .xmm4 → s'.xmm r = s.xmm r) ?_ fun s1 ⟨w1, g1, r1, w1', x1⟩ =>
      wp_addi' fun s2 u2 => WP.block_nil ⟨?_, ?_, ⟨fun r hr => ?_, ?_, ?_⟩, fun r hr l hl => ?_⟩
  · simp only [put4, xb]
    vrund [eval_movdqa, State.store128, MlKem.X86_64.add_ofNat_zero, hw]
    refine ⟨?_, ?_⟩
    · rw [or_comm', ← num4 h5 h4 hE]; exact written_writeW _ _ (by decide) _
    · intro r hr; simp only [hr, ite_false]
  · rw [u2.mem]; exact w1
  · rw [u2.gpr, g1]; rfl
  · rw [u2.other _ (fun e => hr (by simp [e])), g1]
  · rw [u2.rd, r1]
  · rw [u2.wr, w1']
  · rw [u2.lane, show l = 0 from Nat.lt_one_iff.mp hl]
    exact x1 r fun e => hr (by simp [e, pW1])

/-- Twelve bytes of two 48-bit fields. -/
theorem put12_ok {r : XReg} {A B : Nat} {s : State} (hA : (qword (s.xmm r) 0).toNat = A) (hB : (qword (s.xmm r) 1).toNat = B)
    (lA : A < 2 ^ 48) (lB : B < 2 ^ 48) (hw : ∀ u k, u + k ≤ 12 → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) :
    WP isa (.block (put12 r)) s fun s' => Written s.mem s'.mem (s.gpr .r8) 12 (bytesOf (A + 2 ^ 48 * B)) ∧
      s'.gpr .r8 = s.gpr .r8 + BitVec.ofNat 64 12 ∧ Keep [.rax, .r10, .r11, .r8] s s' ∧ ∀ x, x ≠ r → s'.xmm x = s.xmm x := by
  rw [put12, List.append_assoc, WP.block_append_iff]
  refine WP.mono (Q := fun s' : State => ((s'.gpr .r10).toNat = A ∧ (s'.gpr .rax).toNat = B ∧ s'.mem = s.mem ∧ (∀ x, x ≠ r → s'.xmm x = s.xmm x)) ∧
    Keep [.rax, .r10] s s') (WP.keep _ ?_ (by rfl)) fun s1 ⟨⟨a1, b1, m1, x1⟩, k1⟩ => ?_
  · simp only [xb]
    vrund [eval_movdqa]
    exact ⟨hA, by rw [← hB, ← Pack.qword_punpckhqdq0 (s.xmm r) (s.xmm r)]; rfl, fun x hx => ite_eq_right hx⟩
  · rw [WP.block_append_iff]
    refine WP.mono (Pack.packJoin_ok (d := 12) (by decide) s1 (by rw [a1]; exact lA) (by rw [b1]; exact lB) fun u k h => by
      rw [k1.2.2, k1.gpr (by decide)]; exact hw u k h) fun s2 ⟨⟨w2, x2, y2⟩, k2⟩ => ?_
    have r8 : s2.gpr .r8 = s.gpr .r8 := by rw [k2.gpr (by decide), k1.gpr (by decide)]
    have k12 := k1.trans k2
    refine wp_addi' fun s3 u3 => WP.block_nil ⟨?_, ?_, ⟨fun r hr => ?_, ?_, ?_⟩, fun x hx => ?_⟩
    · rw [u3.mem]
      rw [a1, b1, m1, k1.gpr (by decide)] at w2
      exact w2
    · rw [u3.gpr, r8]; rfl
    · rw [u3.other _ (fun e => hr (by simp [e]))]; exact k12.1 r fun h =>
        hr (by revert h; simp only [List.mem_append, List.mem_cons, List.not_mem_nil]; grind)
    · rw [u3.rd]; exact k12.2.1
    · rw [u3.wr]; exact k12.2.2
    · exact (u3.lane x 0).trans ((congrFun x2 x).trans (x1 x hx))

/-- The doublewords `E 0, E 2, E 4, E 6` and `E 1, E 3, E 5, E 7`, 24 bits each, as two pairs of quadwords. -/
theorem put6X_ok {E : Nat → Nat} (hE : ∀ c < 8, E c < 2 ^ 24) {s : State}
    (h5 : ∀ k < 4, (dword (s.xmm .xmm5) k).toNat = E (2 * k)) (h4 : ∀ k < 4, (dword (s.xmm .xmm4) k).toNat = E (2 * k + 1)) :
    WP isa (.block [.xop (.shift .pslld .xmm5 8), xmov .xmm0 .xmm5, xb .punpckldq .xmm0 .xmm4, xb .punpckhdq .xmm5 .xmm4,
      .xop (.shift .psrlq .xmm0 8), .xop (.shift .psrlq .xmm5 8)]) s fun s' =>
      (∀ i < 2, (qword (s'.xmm .xmm0) i).toNat = E (2 * i) + 2 ^ 24 * E (2 * i + 1) ∧
        (qword (s'.xmm .xmm5) i).toNat = E (2 * i + 4) + 2 ^ 24 * E (2 * i + 5)) ∧ XOnly [.xmm0, .xmm5] s s' := by
  simp only [xmov, xb]
  vrun [eval_movdqa]
  have sh : ∀ k < 4, (dword (XShiftOp.eval .pslld (s.xmm .xmm5) 8) k).toNat = 2 ^ 8 * E (2 * k) := fun k hk => by
    have := hE (2 * k) (by omega_using [hk])
    rw [dword_pslld _ _ (by decide) hk, BitVec.toNat_shiftLeft, h5 k hk, Nat.shiftLeft_eq, show (8 : BitVec 8).toNat = 8 from rfl]; omega_arith
  have q : ∀ {X : BitVec 128} {a b a' b' : Nat}, (dword X 0).toNat = 2 ^ 8 * a → (dword X 1).toNat = b → (dword X 2).toNat = 2 ^ 8 * a' →
      (dword X 3).toNat = b' → (qword (XShiftOp.eval .psrlq X 8) 0).toNat = a + 2 ^ 24 * b ∧
        (qword (XShiftOp.eval .psrlq X 8) 1).toNat = a' + 2 ^ 24 * b' := fun h0 h1 h2 h3 => by
    rw [VG.X86_64.StraightY.qword_psrlq _ (by decide) (by decide), VG.X86_64.StraightY.qword_psrlq _ (by decide) (by decide),
      BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      MlKem.X86_64.CEY.toNat_qword0, MlKem.X86_64.CEY.toNat_qword1, h0, h1, h2, h3, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      show (8 : BitVec 8).toNat = 8 from rfl]
    omega_arith
  have A := q (X := XBinOp.eval .punpckldq (XShiftOp.eval .pslld (s.xmm .xmm5) 8) (s.xmm .xmm4)) (a := E 0) (b := E 1) (a' := E 2)
    (b' := E 3) (by rw [dword_punpckldq, dword_ofDwords_0]; exact sh 0 (by decide))
    (by rw [dword_punpckldq, dword_ofDwords_1]; exact h4 0 (by decide)) (by rw [dword_punpckldq, dword_ofDwords_2]; exact sh 1 (by decide))
    (by rw [dword_punpckldq, dword_ofDwords_3]; exact h4 1 (by decide))
  have B := q (X := XBinOp.eval .punpckhdq (XShiftOp.eval .pslld (s.xmm .xmm5) 8) (s.xmm .xmm4)) (a := E 4) (b := E 5) (a' := E 6)
    (b' := E 7) (by rw [dword_punpckhdq, dword_ofDwords_0]; exact sh 2 (by decide))
    (by rw [dword_punpckhdq, dword_ofDwords_1]; exact h4 2 (by decide)) (by rw [dword_punpckhdq, dword_ofDwords_2]; exact sh 3 (by decide))
    (by rw [dword_punpckhdq, dword_ofDwords_3]; exact h4 3 (by decide))
  refine ⟨fun i hi => ?_, by xonly⟩
  rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl
  · exact ⟨A.1, B.1⟩
  · exact ⟨A.2, B.2⟩

/-- The `vpshufb` of `put6Y`. -/
theorem shuf_num {X T : BitVec 128} (hT : T = (0xffffffff0e0d0c06 : BitVec 64) ++ (0x05040a0908020100 : BitVec 64))
    (h : ∀ k < 4, (dword X k).toNat < 2 ^ 24) :
    (XBinOp.eval .pshufb X T).toNat = (dword X 0).toNat + 2 ^ 24 * (dword X 2).toNat + 2 ^ 48 * (dword X 1).toNat + 2 ^ 72 * (dword X 3).toNat := by
  subst hT
  have e : XBinOp.eval .pshufb X ((0xffffffff0e0d0c06 : BitVec 64) ++ (0x05040a0908020100 : BitVec 64)) =
      MlKem.X86_64.E12Y.shufV (ofDwords (dword X 0) (dword X 2) (dword X 1) (dword X 3)) := by
    have c : ∀ i < 16, (byte ((0xffffffff0e0d0c06 : BitVec 64) ++ (0x05040a0908020100 : BitVec 64)) i).msb = (byte MlKem.X86_64.E12Y.shufM i).msb ∧
        ((byte MlKem.X86_64.E12Y.shufM i).msb = false →
          ((byte ((0xffffffff0e0d0c06 : BitVec 64) ++ (0x05040a0908020100 : BitVec 64)) i).extractLsb' 0 4).toNat =
          4 * [0, 2, 1, 3].getD (((byte MlKem.X86_64.E12Y.shufM i).extractLsb' 0 4).toNat / 4) 0 +
            ((byte MlKem.X86_64.E12Y.shufM i).extractLsb' 0 4).toNat % 4) := by decide +kernel
    have w : ∀ k < 4, dword (ofDwords (dword X 0) (dword X 2) (dword X 1) (dword X 3)) k = dword X ([0, 2, 1, 3].getD k 0) := fun k hk => by
      rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        simp only [dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3] <;> rfl
    refine MlKem.X86_64.CEY.ext_byte fun i hi => ?_
    obtain ⟨c1, c2⟩ := c i hi
    simp only [MlKem.X86_64.E12Y.shufV, XBinOp.eval, MlKem.X86_64.CEY.byte_ofBytes _ hi, c1]
    cases hm : (byte MlKem.X86_64.E12Y.shufM i).msb
    · simp only [Bool.false_eq_true, ite_false]
      rw [c2 hm]
      have l := ((byte MlKem.X86_64.E12Y.shufM i).extractLsb' 0 4).isLt
      generalize ((byte MlKem.X86_64.E12Y.shufM i).extractLsb' 0 4).toNat = j at l ⊢
      rw [MlKem.X86_64.E12Y.toNat_byte_dword _ _ _ (Nat.mod_lt _ (by decide)), ← w _ (by omega_using [l]),
        ← MlKem.X86_64.E12Y.toNat_byte_dword _ _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
    · rfl
  rw [e, MlKem.X86_64.E12Y.toNat_shufV _ fun k hk => by
    rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp only
      [dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3] <;> exact h _ (by decide)]
  simp only [dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]

theorem lt48 {a b : Nat} (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) : a + 2 ^ 24 * b < 2 ^ 48 := by omega_using [ha, hb]

theorem put6_ok {E : Nat → Nat} (hE : ∀ c < 8, E c < 2 ^ 24) {s : State}
    (h5 : ∀ k < 4, (dword (s.xmm .xmm5) k).toNat = E (2 * k)) (h4 : ∀ k < 4, (dword (s.xmm .xmm4) k).toNat = E (2 * k + 1))
    (hw : ∀ u k, u + k ≤ 24 → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) :
    WP isa (.block put6) s (Put false 24 (nE 24 E) s) := by
  rw [put6, List.append_assoc, WP.block_append_iff]
  refine WP.mono (put6X_ok hE h5 h4) fun s1 ⟨v1, o1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (put12_ok (r := .xmm0) (A := E 0 + 2 ^ 24 * E 1) (B := E 2 + 2 ^ 24 * E 3) (v1 0 (by decide)).1 (v1 1 (by decide)).1
    (lt48 (hE _ (by decide)) (hE _ (by decide)))
    (lt48 (hE _ (by decide)) (hE _ (by decide))) fun u k h => by rw [o1.wr, o1.gpr]; exact hw u k (by omega_using [h]))
    fun s2 ⟨w2, g2, k2, x2⟩ => ?_
  have x5 : s2.xmm .xmm5 = s1.xmm .xmm5 := x2 _ (by decide)
  refine WP.mono (put12_ok (r := .xmm5) (A := E 4 + 2 ^ 24 * E 5) (B := E 6 + 2 ^ 24 * E 7) (by rw [x5]; exact (v1 0 (by decide)).2)
    (by rw [x5]; exact (v1 1 (by decide)).2)
    (lt48 (hE _ (by decide)) (hE _ (by decide))) (lt48 (hE _ (by decide)) (hE _ (by decide))) fun u k h => by
      rw [k2.2.2, g2, o1.wr, o1.gpr, Offset.add_add]; exact hw _ k (by omega_using [h]))
    fun s3 ⟨w3, g3, k3, x3⟩ => ⟨?_, ?_, ⟨fun r hr => ?_, ?_, ?_⟩, fun r hr l hl => ?_⟩
  · rw [g2] at w3
    have h := written_app w2 w3 (by
      have a0 := lt48 (hE 0 (by decide)) (hE 1 (by decide)); have a1 := lt48 (hE 2 (by decide)) (hE 3 (by decide))
      simp only [Nat.reduceMul, Nat.reducePow] at *; omega_using [a0, a1]) (by decide)
    rw [o1.mem, o1.gpr] at h
    refine h.congr fun j _ => congrArg (fun N => bytesOf N j) ?_
    simp only [nE, Nat.reduceMul, Nat.reducePow]
    omega_using []
  · rw [g3, g2, o1.gpr, Offset.add_add]
  · rw [(k2.trans k3).1 r (by revert hr; simp only [List.mem_append, List.mem_cons, List.not_mem_nil]; grind), o1.gpr]
  · rw [(k2.trans k3).2.1, o1.rd]
  · rw [(k2.trans k3).2.2, o1.wr]
  · have h0 : r ≠ .xmm0 := fun e => hr (by simp [e, pW1])
    have h5 : r ≠ .xmm5 := fun e => hr (by simp [e, pW1])
    rw [show l = 0 from Nat.lt_one_iff.mp hl]
    exact (x3 r h5).trans ((x2 r h0).trans (o1.xmm r (by simp [h0, h5])))

/-- The constants of `put6Y`. -/
structure Tb (s : State) : Prop where
  c5 : ∀ l < 2, s.lane .xmm5 l = (0xffffffff0e0d0c06 : BitVec 64) ++ (0x05040a0908020100 : BitVec 64)
  c6 : s.ymm .xmm6 = (0 : BitVec 64) ++ (0x0000000600000005 : BitVec 64) ++ (0x0000000400000002 : BitVec 64) ++ (0x0000000100000000 : BitVec 64)

open MlKem.X86_64.E12Y MlKem.X86_64.CEY in
/-- The 24 bytes of two lanes of 12 bytes. -/
private theorem gather6 {A B : BitVec 128} (hA : A.toNat < 2 ^ 96) (hB : B.toNat < 2 ^ 96) :
    ((permDwords MlKem.X86_64.E12Y.I9 (B ++ A)).extractLsb' 0 128).toNat +
      2 ^ 128 * (((permDwords MlKem.X86_64.E12Y.I9 (B ++ A)).extractLsb' 128 128).extractLsb' 0 64).toNat = A.toNat + 2 ^ 96 * B.toNat := by
  have q0 : ∀ X : BitVec 128, (X.extractLsb' 0 64).toNat = (dword X 0).toNat + 2 ^ 32 * (dword X 1).toNat := toNat_qword0
  rw [permDwords_eq, lo8, hi8, q0]
  simp only [pdw, show ((I9).extractLsb' (32 * 0) 3).toNat = 0 by decide, show ((I9).extractLsb' (32 * 1) 3).toNat = 1 by decide,
    show ((I9).extractLsb' (32 * 2) 3).toNat = 2 by decide, show ((I9).extractLsb' (32 * 3) 3).toNat = 4 by decide,
    show ((I9).extractLsb' (32 * 4) 3).toNat = 5 by decide, show ((I9).extractLsb' (32 * 5) 3).toNat = 6 by decide, toNat_ofDwords,
    dword_ofDwords_0, dword_ofDwords_1]
  simp only [dword256 _ _ (show (0 : Nat) < 8 by decide), dword256 _ _ (show (1 : Nat) < 8 by decide),
    dword256 _ _ (show (2 : Nat) < 8 by decide), dword256 _ _ (show (4 : Nat) < 8 by decide),
    dword256 _ _ (show (5 : Nat) < 8 by decide), dword256 _ _ (show (6 : Nat) < 8 by decide),
    Nat.reduceLT, Nat.reduceSub, ite_true, ite_false]
  have za := dword3_zero hA
  have zb := dword3_zero hB
  rw [toNat_eq_dwords A, toNat_eq_dwords B, za, zb]
  omega_arith

theorem wp_st64 {s : State} {is : List Instr} {Q : State → Prop} {m : MemOp} {r : Reg} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 8)
    (k : ∀ s', s'.gpr = s.gpr → (∀ x l, s'.lane x l = s.lane x l) → s'.mem = s.mem.writeW a (s.gpr r) →
      s'.rd = s.rd → s'.wr = s.wr → WP isa (.block is) s' Q) : WP isa (.block (.store m r :: is)) s Q := by
  refine VG.X86_64.Steps.WP.cons (s' := { s with mem := s.mem.writeW a (s.gpr r) }) ?_ (k _ rfl (fun _ _ => rfl) rfl rfl rfl)
  simp [exec, State.store64, ha, hout]

theorem put6Y_ok {E : Nat → Nat} (hE : ∀ c < 8, E c < 2 ^ 24) {s : State} (ht : Tb s)
    (h4 : ∀ l < 2, ∀ k < 4, (dword (s.lane .xmm4 l) k).toNat = E (2 * k + l))
    (hw : ∀ u k, u + k ≤ 24 → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) :
    WP isa (.block (put6Y ++ ([.alu .add .r8 (.imm 24)] : List Instr))) s (Put true 24 (nE 24 E) s) := by
  simp only [put6Y, VG.Impl.Sha3.X86_64.X4.vb, List.cons_append, List.nil_append]
  refine MlKem.X86_64.E12Y.wp_vpermqD8 fun s1 u1 => MlKem.X86_64.S4.wp_vbin fun s2 u2 => wp_vpermd fun s3 u3 => wp_vst128 (a := s.gpr .r8)
    (by rw [MlKem.X86_64.ea_at, u3.gpr, u2.gpr, u1.gpr, MlKem.X86_64.add_ofNat_zero])
    (by rw [u3.wr, u2.wr, u1.wr, ← MlKem.X86_64.add_ofNat_zero (s.gpr .r8)]; exact hw 0 16 (by decide))
    fun s4 g4 l4 m4 r4 w4 => wp_vext1 fun s5 u5 => MlKem.X86_64.CEY.wp_movqR fun s6 u6 => wp_st64 (a := s.gpr .r8 + BitVec.ofNat 64 16)
    (by rw [MlKem.X86_64.ea_at, u6.other _ (by decide), u5.gpr, g4, u3.gpr, u2.gpr, u1.gpr])
    (by rw [u6.wr, u5.wr, w4, u3.wr, u2.wr, u1.wr]; exact hw 16 8 (by decide))
    fun s7 g7 l7 m7 r7 w7 => wp_addi' fun s8 u8 => WP.block_nil ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · have dl : ∀ k < 4, (dword (XBinOp.eval .punpcklqdq (s.lane .xmm4 0) (s.lane .xmm4 1)) k).toNat = E ([0, 2, 1, 3].getD k 0) := fun k hk => by
      rw [MlKem.X86_64.Cbd.dword_punpcklqdq _ _ hk]
      rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        simp only [Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, h4 _ (show 0 < 2 by decide) _ (show 0 < 4 by decide),
          h4 _ (show 0 < 2 by decide) _ (show 1 < 4 by decide), h4 _ (show 1 < 2 by decide) _ (show 0 < 4 by decide),
          h4 _ (show 1 < 2 by decide) _ (show 1 < 4 by decide)] <;> rfl
    have dh : ∀ k < 4, (dword (XBinOp.eval .punpckhqdq (s.lane .xmm4 0) (s.lane .xmm4 1)) k).toNat = E (4 + [0, 2, 1, 3].getD k 0) := fun k hk => by
      rw [MlKem.X86_64.Cbd.dword_punpckhqdq _ _ hk]
      rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        simp only [Nat.reduceLT, ite_true, ite_false, Nat.reduceAdd, h4 _ (show 0 < 2 by decide) _ (show 2 < 4 by decide),
          h4 _ (show 0 < 2 by decide) _ (show 3 < 4 by decide), h4 _ (show 1 < 2 by decide) _ (show 2 < 4 by decide),
          h4 _ (show 1 < 2 by decide) _ (show 3 < 4 by decide)] <;> rfl
    have lt : ∀ k < 4, [0, 2, 1, 3].getD k 0 < 4 := by decide
    have e0 : s2.lane .xmm4 0 = XBinOp.eval .pshufb (XBinOp.eval .punpcklqdq (s.lane .xmm4 0) (s.lane .xmm4 1)) (s.lane .xmm5 0) := by
      rw [u2.val 0 (by decide), u1.val 0 (by decide), u1.other _ (by decide) 0 (by decide)]; rfl
    have e1 : s2.lane .xmm4 1 = XBinOp.eval .pshufb (XBinOp.eval .punpckhqdq (s.lane .xmm4 0) (s.lane .xmm4 1)) (s.lane .xmm5 1) := by
      rw [u2.val 1 (by decide), u1.val 1 (by decide), u1.other _ (by decide) 1 (by decide)]; rfl
    have n0 := shuf_num (ht.c5 0 (by decide)) fun k hk => by rw [dl k hk]; exact hE _ (Nat.lt_trans (lt k hk) (by decide))
    have n1 := shuf_num (ht.c5 1 (by decide)) fun k hk => by rw [dh k hk]; exact hE _ (Nat.add_lt_add_left (lt k hk) 4)
    rw [← e0, dl 0 (by decide), dl 1 (by decide), dl 2 (by decide), dl 3 (by decide)] at n0
    rw [← e1, dh 0 (by decide), dh 1 (by decide), dh 2 (by decide), dh 3 (by decide)] at n1
    have y6 : s2.ymm .xmm6 = MlKem.X86_64.E12Y.I9 := by
      rw [State.ymm_eq, u2.other _ (by decide) 0 (by decide), u2.other _ (by decide) 1 (by decide), u1.other _ (by decide) 0 (by decide),
        u1.other _ (by decide) 1 (by decide), ← State.ymm_eq]; exact ht.c6
    have q := fun c hc => hE c hc
    have a0 := q 0 (by decide); have a1 := q 1 (by decide); have a2 := q 2 (by decide); have a3 := q 3 (by decide)
    have a4 := q 4 (by decide); have a5 := q 5 (by decide); have a6 := q 6 (by decide); have a7 := q 7 (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd] at n0 n1
    have G := gather6 (A := s2.lane .xmm4 0) (B := s2.lane .xmm4 1) (by rw [n0]; omega_using [a0, a1, a2, a3])
      (by rw [n1]; omega_using [a4, a5, a6, a7])
    rw [← State.ymm_eq, ← y6, n0, n1] at G
    have W := written_app (written_writeW s.mem (s.gpr .r8) (n := 16) (by decide) (s3.lane .xmm4 0))
      (written_writeW _ (s.gpr .r8 + BitVec.ofNat 64 16) (n := 8) (by decide) (s7.gpr .rax)) (BitVec.isLt _) (by decide)
    have M : s8.mem = (s.mem.writeW (s.gpr .r8) (s3.lane .xmm4 0)).writeW (s.gpr .r8 + BitVec.ofNat 64 16) (s7.gpr .rax) := by
      rw [u8.mem, m7, u6.mem, u5.mem, m4, u3.mem, u2.mem, u1.mem, g7]
    have X : s7.gpr .rax = ((permDwords (s2.ymm .xmm6) (s2.ymm .xmm4)).extractLsb' 128 128).extractLsb' 0 64 := by
      rw [g7, u6.gpr, show s5.xmm .xmm4 = s5.lane .xmm4 0 from rfl, u5.val 0 (by decide), ite_eq_left rfl, l4, u3.val 1 (by decide)]
    rw [← M, X, u3.val 0 (by decide), G] at W
    refine W.congr fun j _ => congrArg (fun N => bytesOf N j) ?_
    simp only [nE, Nat.reducePow]
    omega_using []
  · rw [u8.gpr, g7, u6.other _ (by decide), u5.gpr, g4, u3.gpr, u2.gpr, u1.gpr]; rfl
  · intro r hr
    rw [u8.other _ (fun e => hr (by simp [e])), g7, u6.other _ (fun e => hr (by simp [e])), u5.gpr, g4, u3.gpr, u2.gpr, u1.gpr]
  · rw [u8.rd, r7, u6.rd, u5.rd, r4, u3.rd, u2.rd, u1.rd]
  · rw [u8.wr, w7, u6.wr, u5.wr, w4, u3.wr, u2.wr, u1.wr]
  · intro r hr l hl
    have h4 : r ≠ .xmm4 := fun e => hr (by simp [e, pW1])
    rw [u8.lane, l7, u6.lane, u5.other _ h4 l hl, l4, u3.other _ h4 l hl, u2.other _ h4 l hl, u1.other _ h4 l hl]

/-! ## 32 coefficients -/

/-- The fields `body` left, 4 coefficients in each of `E 0, …, E 7`. -/
def In (y : Bool) (E : Nat → Nat) (s : State) : Prop :=
  bif y then ∀ l < 2, ∀ k < 4, (dword (s.lane .xmm4 l) k).toNat = E (2 * k + l)
  else (∀ k < 4, (dword (s.xmm .xmm5) k).toNat = E (2 * k)) ∧ ∀ k < 4, (dword (s.xmm .xmm4) k).toNat = E (2 * k + 1)

theorem put_ok {g : Nat} (hg : g ∈ [g32, g88]) {E : Nat → Nat} (hE : ∀ c < 8, E c < 2 ^ (4 * wD g)) {s : State}
    (ht : y = true → g ≠ g32 → Tb s) (hv : In y E s) (hw : ∀ u k, u + k ≤ 4 * wD g → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) :
    WP isa (.block (put y g)) s (Put y (4 * wD g) (nE (4 * wD g) E) s) := by
  have h0 : ∀ {n : Nat}, (∀ u k, u + k ≤ n → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) → InRegions s.wr (s.gpr .r8) n := fun h => by
    rw [← MlKem.X86_64.add_ofNat_zero (s.gpr .r8)]; exact h 0 _ (by omega_using [])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> cases y
  · exact put4_ok hE hv.1 hv.2 (h0 hw)
  · exact put4Y_ok hE hv (h0 hw)
  · exact put6_ok hE hv.1 hv.2 hw
  · exact put6Y_ok hE (ht rfl (by decide)) hv hw

/-- The fields of 32 coefficients. -/
theorem bodies_ok {u : Bool} {g : Nat} (hg : g ∈ [g32, g88]) {m : Mem} {h r : Addr} {j : Nat} (hj : j + 32 ≤ 256) {s : State}
    (hc : Cs y u g s) (hi : InP y u m h r s) (hr : s.gpr .rsi = coeffAddr r j) (hh : u = true → s.gpr .rdi = coeffAddr h j) :
    WP isa (.block (body y u g 0 ++ (bif y then [] else xmov .xmm5 .xmm4 :: body y u g 16))) s fun s' =>
      In y (fun c => four (wD g) (fv u g m h r) (j + 4 * c)) s' ∧
        EOnly y (bif y then [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4] else [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5]) s s' := by
  rw [WP.block_append_iff]
  refine WP.mono (body_ok hg (j := j) (by have := Arith.AddWindows.Ln_le y; omega_using [this, hj]) hc hi
    (by rw [MlKem.X86_64.add_ofNat_zero]; exact hr)
    fun e => by rw [MlKem.X86_64.add_ofNat_zero]; exact hh e) fun s1 ⟨v1, o1⟩ => ?_
  cases y
  · have k1 := hc.keep o1 (by decide)
    have i1 := hi.keep o1
    refine VG.X86_64.Steps.WP.cons (s' := s1.setXmm .xmm5 (s1.xmm .xmm4)) rfl ?_
    have o2 : EOnly false [.xmm5] s1 (s1.setXmm .xmm5 (s1.xmm .xmm4)) := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun r hr l hl => by
      rw [show l = 0 from Nat.lt_one_iff.mp hl]; exact RegUpd.xmm_setXmm_of_ne _ _ (fun e => hr (by simp [e]))⟩
    have a16 : ∀ p, coeffAddr p j + BitVec.ofNat 64 16 = coeffAddr p (j + 4) := fun p => coeffAddr_add p j 4
    refine WP.mono (body_ok hg (j := j + 4) (by simp only [Ln, Bool.cond_false]; omega_using [hj]) (k1.keep o2 (by decide)) (i1.keep o2)
      (by rw [o2.gpr, o1.gpr, hr, a16]) fun e => by rw [o2.gpr, o1.gpr, hh e, a16]) fun s3 ⟨v3, o3⟩ =>
      ⟨⟨fun k hk => ?_, fun k hk => ?_⟩, ((o1.trans o2).trans o3).mono (by decide)⟩
    · have e : s3.xmm .xmm5 = s1.xmm .xmm4 := (o3.lane .xmm5 (by decide) 0 (by decide)).trans (RegUpd.xmm_setXmm_self _ _ _)
      rw [e]; exact (v1 0 (by decide) k hk).trans (congrArg _ (by omega_using []))
    · exact (v3 0 (by decide) k hk).trans (congrArg _ (by omega_using []))
  · exact WP.block_nil ⟨fun l hl k hk => (v1 l hl k hk).trans (congrArg _ (by omega_using [])), o1⟩

/-- The pointers and the count. -/
theorem tail_ok (u : Bool) (s : State) :
    WP isa (.block ((if u then [.alu .add .rdi (.imm 128)] else []) ++ ([.alu .add .rsi (.imm 128), .alu .sub .rcx (.imm 1)] : List Instr))) s
      fun s' => (u = true → s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 128) ∧ s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 128 ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) ∧ s'.gpr .r8 = s.gpr .r8 ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
        s'.wr = s.wr ∧ ∀ r l, s'.lane r l = s.lane r l := by
  cases u
  · simp only [Bool.false_eq_true, ite_false, List.nil_append]
    vrund [MlKem.X86_64.sx32]
    exact ⟨fun e => e.elim, rfl, fun _ _ => rfl⟩
  · simp only [ite_true, List.cons_append, List.nil_append]
    vrund [MlKem.X86_64.sx32]
    exact ⟨fun _ => rfl, rfl, fun _ _ => rfl⟩

/-! ## All of them -/

/-- Byte `k` of the output. -/
def outB (u : Bool) (g : Nat) (m : Mem) (h r : Addr) (k : Nat) : Byte :=
  bytesOf (nE (4 * wD g) fun c => four (wD g) (fv u g m h r) (32 * (k / (4 * wD g)) + 4 * c)) (k % (4 * wD g))

/-- What the loop is given. -/
structure Env (u : Bool) (m : Mem) (h r out : Addr) (len : Nat) (rd wr : List Region) : Prop where
  rr : Arith.pR r ∈ rd
  rh : u = true → Arith.pR h ∈ rd
  ro : ⟨out, len⟩ ∈ wr
  dr : (Arith.pR r).Disjoint ⟨out, len⟩
  dh : u = true → (Arith.pR h).Disjoint ⟨out, len⟩
  ra : ∀ c < 256, (coeffAt m r c).toNat < q
  ha : u = true → ∀ c < 256, (coeffAt m h c).toNat ≤ 1

/-- After `i` groups of 32 coefficients. -/
structure J (y u : Bool) (g : Nat) (m : Mem) (h r out : Addr) (rd wr : List Region) (i : Nat) (s : State) : Prop where
  rsi : s.gpr .rsi = coeffAddr r (32 * i)
  rdi : u = true → s.gpr .rdi = coeffAddr h (32 * i)
  r8 : s.gpr .r8 = out + BitVec.ofNat 64 (4 * wD g * i)
  rd : s.rd = rd
  wr : s.wr = wr
  cs : Cs y u g s
  tb : y = true → g ≠ g32 → Tb s
  fr : Frame [⟨out, 32 * wD g⟩] m s.mem
  bs : ∀ k < 4 * wD g * i, s.mem (out + BitVec.ofNat 64 k) = outB u g m h r k

theorem Tb.keep {s s' : State} (h : Tb s) (hk : ∀ r ∈ [XReg.xmm5, .xmm6], ∀ l < 2, s'.lane r l = s.lane r l) : Tb s' :=
  ⟨fun l hl => (hk _ (by simp) l hl).trans (h.c5 l hl), by
    rw [State.ymm_eq, hk _ (by simp) 0 (by decide), hk _ (by simp) 1 (by decide), ← State.ymm_eq]; exact h.c6⟩

theorem Cs.keep' {u : Bool} {g : Nat} {s s' : State} (h : Cs y u g s)
    (hk : ∀ r ∈ [XReg.xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm14, .xmm15], ∀ l < Ln y, s'.lane r l = s.lane r l) : Cs y u g s' := fun l hl =>
  (h l hl).keep fun r hm => hk r hm l hl

theorem four_lt {d : Nat} {F : Nat → Nat} (hF : ∀ c, F c < 2 ^ d) (c : Nat) : four d F c < 2 ^ (4 * d) := by
  rw [show 4 * d = 2 * (2 * d) by omega_using [], four]
  exact pair_lt (pair_lt (hF _) (hF _)) (pair_lt (hF _) (hF _))

theorem nE_congr {B : Nat} {E E' : Nat → Nat} (h : ∀ c < 8, E c = E' c) : nE B E = nE B E' := by
  unfold nE
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem four_congr {d c : Nat} {F F' : Nat → Nat} (h : ∀ k < 4, F (c + k) = F' (c + k)) : four d F c = four d F' c := by
  unfold four
  rw [h 1 (by decide), h 2 (by decide), h 3 (by decide), show F c = F' c from h 0 (by decide)]

theorem step_ok {u : Bool} {g : Nat} (hg : g ∈ [g32, g88]) {m : Mem} {h r out : Addr} {rd wr : List Region}
    (E : Env u m h r out (32 * wD g) rd wr) {i : Nat} (hi : i < 8) {s : State} (hI : J y u g m h r out rd wr i s) :
    WP isa (.block (step y u g)) s fun s' => J y u g m h r out rd wr (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧
      s'.zf = some (s.gpr .rcx - 1 == 0) := by
  have hd : wD g = 4 ∨ wD g = 6 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> decide
  have hg' : g = g32 ∨ g = g88 := by simpa using hg
  have er : ∀ c < 256, coeffAt s.mem r c = coeffAt m r c := fun c hc => VG.Proof.MlDsa.Round.coeffAt_frame hI.fr (by simpa using E.dr) hc
  have eh : u = true → ∀ c < 256, coeffAt s.mem h c = coeffAt m h c := fun e c hc => VG.Proof.MlDsa.Round.coeffAt_frame hI.fr
    (by simpa using E.dh e) hc
  have ef : ∀ c < 256, fv u g s.mem h r c = fv u g m h r c := fun c hc => by
    unfold fv; rw [er c hc]; cases u
    · rfl
    · rw [ite_eq_left rfl, ite_eq_left rfl, eh rfl c hc]
  have inp : InP y u s.mem h r s := ⟨rfl, by rw [hI.rd]; exact List.mem_append_left _ E.rr,
    fun e => by rw [hI.rd]; exact List.mem_append_left _ (E.rh e), fun c hc => by rw [er c hc]; exact E.ra c hc,
    fun e c hc => by rw [eh e c hc]; exact E.ha e c hc⟩
  rw [step, ← List.append_assoc, WP.block_append_iff]
  refine WP.mono (bodies_ok hg (j := 32 * i) (by omega_using [hi]) hI.cs inp hI.rsi hI.rdi) fun s1 ⟨v1, o1⟩ => ?_
  have l1 : ∀ r ∈ [XReg.xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm14, .xmm15], ∀ l < Ln y, s1.lane r l = s.lane r l := fun r hr l hl =>
    o1.lane r (by revert hr; cases y <;> revert r <;> decide) l hl
  have t1 : y = true → g ≠ g32 → Tb s1 := fun e1 e2 => (hI.tb e1 e2).keep fun r hr l hl => by
    subst e1; exact o1.lane r (by revert hr; revert r; decide) l hl
  rw [WP.block_append_iff]
  refine WP.mono (put_ok hg (fun c _ => four_lt (fun c => fld_lt hg' _ _) _) t1 v1 fun a k hk => ?_) fun s2 p2 => ?_
  · rw [o1.gpr, o1.wr, hI.r8, hI.wr, Offset.add_add]
    exact ⟨_, E.ro, Offset.contains_base out (by rcases hd with e | e <;> rw [e] at hk ⊢ <;> omega_using [hk, hi])
      (by rcases hd with e | e <;> rw [e] at hk ⊢ <;> omega_using [hk, hi])⟩
  refine WP.mono (tail_ok u s2) fun s3 ⟨a3, b3, c3, z3, d3, m3, r3, w3, l3⟩ => ?_
  have k2 := p2.keep
  have st := VG.Proof.MlKem.X86_64.Written.step (len := 32 * wD g) (val := outB u g m h r) hI.fr hI.bs (c := 4 * wD g) (m' := s2.mem) ?_
    (by rcases hd with e | e <;> rw [e] <;> omega_using [hi]) (by rcases hd with e | e <;> rw [e] <;> decide)
  · refine ⟨⟨?_, fun e => ?_, ?_, ?_, ?_, ?_, fun e1 e2 => ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [b3, k2.gpr (by decide), o1.gpr, hI.rsi]; exact coeffAddr_add r (32 * i) 32
    · rw [a3 e, k2.gpr (by decide), o1.gpr, hI.rdi e]; exact coeffAddr_add h (32 * i) 32
    · rw [d3, p2.r8, o1.gpr, hI.r8]; exact MlKem.X86_64.ptr_step _ _ _
    · rw [r3, k2.2.1, o1.rd, hI.rd]
    · rw [w3, k2.2.2, o1.wr, hI.wr]
    · refine hI.cs.keep' fun r hr l hl => ?_
      rw [l3, p2.lane r (by revert hr; cases y <;> revert r <;> decide) l hl, l1 r hr l hl]
    · subst e1
      refine (t1 rfl e2).keep fun r hr l hl => ?_
      rw [l3, p2.lane r (by revert hr; revert r; decide) l hl]
    · rw [m3]; exact st.1
    · rw [m3]; exact st.2
    · rw [c3, k2.gpr (by decide), o1.gpr]
    · rw [z3, k2.gpr (by decide), o1.gpr]
  · have w := p2.wr
    rw [o1.mem, o1.gpr, hI.r8] at w
    refine w.congr fun j hj => ?_
    unfold outB
    rw [Nat.mul_add_div (by rcases hd with e | e <;> rw [e] <;> decide), Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    refine congrArg (fun N => bytesOf N j) (nE_congr fun c hc => ?_)
    exact four_congr fun k hk => ef (32 * i + 4 * c + k) (by omega_using [hi, hc, hk])

open VG.Impl.MlDsa.X86_64.Arith.Small (cst) in
/-- A constant, after others. -/
theorem cst_then {r : XReg} {v : BitVec 32} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s' : State, (∀ l < Ln y, s'.lane r l = dd v) → Keep [.rax] s s' → s'.mem = s.mem →
      (∀ r' ≠ r, ∀ l < Ln y, s'.lane r' l = s.lane r' l) → WP isa (.block is) s' Q) : WP isa (.block (cst y r v ++ is)) s Q := by
  rw [WP.block_append_iff]
  exact WP.mono (Arith.AddWindows.cst_ok r v s) fun s' ⟨a, b, c, d⟩ => k s' a b c d

theorem csts_ok (u : Bool) (g : Nat) (s : State) :
    WP isa (.block (csts y u g)) s fun s' => Cs y u g s' ∧ Keep [.rax] s s' ∧ s'.mem = s.mem := by
  simp only [csts, List.append_assoc]
  refine cst_then fun s1 v1 k1 m1 o1 => cst_then fun s2 v2 k2 m2 o2 => cst_then fun s3 v3 k3 m3 o3 => cst_then fun s4 v4 k4 m4 o4 =>
    cst_then fun s5 v5 k5 m5 o5 => ?_
  have k := ((((k1.trans k2).trans k3).trans k4).trans k5)
  have m : s5.mem = s.mem := by rw [m5, m4, m3, m2, m1]
  have b : ∀ l < Ln y, s5.lane .xmm8 l = dd (BitVec.ofNat 32 (g + 255)) ∧ s5.lane .xmm9 l = dd (two (wM g)) ∧ s5.lane .xmm10 l = dd (two (wC g)) ∧
      s5.lane .xmm11 l = dd (BitVec.ofNat 32 (2 ^ wD g * 65536 + 1)) ∧ s5.lane .xmm12 l = dd (BitVec.ofNat 32 (2 ^ (2 * wD g) * 65536 + 1)) :=
    fun l hl => ⟨by rw [o5 _ (by decide) l hl, o4 _ (by decide) l hl, o3 _ (by decide) l hl, o2 _ (by decide) l hl, v1 l hl],
      by rw [o5 _ (by decide) l hl, o4 _ (by decide) l hl, o3 _ (by decide) l hl, v2 l hl],
      by rw [o5 _ (by decide) l hl, o4 _ (by decide) l hl, v3 l hl], by rw [o5 _ (by decide) l hl, v4 l hl], v5 l hl⟩
  cases u
  · exact WP.block_nil ⟨fun l hl => ⟨(b l hl).1, (b l hl).2.1, (b l hl).2.2.1, (b l hl).2.2.2.1, (b l hl).2.2.2.2, fun e => by cases e⟩,
      k.mono (by decide), m⟩
  · rw [ite_eq_left rfl, ← List.append_nil (VG.Impl.MlDsa.X86_64.Arith.Small.cst y .xmm15 _)]
    refine cst_then fun s6 v6 k6 m6 o6 => cst_then fun s7 v7 k7 m7 o7 => WP.block_nil
      ⟨fun l hl => ?_, ((k.trans k6).trans k7).mono (by decide), by rw [m7, m6, m]⟩
    have o : ∀ r, r ≠ .xmm14 → r ≠ .xmm15 → s7.lane r l = s5.lane r l := fun r h h' => by rw [o7 _ h' l hl, o6 _ h l hl]
    exact ⟨(o _ (by decide) (by decide)).trans (b l hl).1, (o _ (by decide) (by decide)).trans (b l hl).2.1,
      (o _ (by decide) (by decide)).trans (b l hl).2.2.1, (o _ (by decide) (by decide)).trans (b l hl).2.2.2.1,
      (o _ (by decide) (by decide)).trans (b l hl).2.2.2.2, fun _ => ⟨(o7 _ (by decide) l hl).trans (v6 l hl), v7 l hl⟩⟩

theorem tabs_ok (s : State) : WP isa (.block tabs) s fun s' => Tb s' ∧ Keep [.rax] s s' ∧ s'.mem = s.mem ∧
    ∀ r, r ≠ .xmm5 → r ≠ .xmm6 → ∀ l < 2, s'.lane r l = s.lane r l := by
  refine VG.X86_64.Steps.WP.cons (s' := s.setReg .rax (s.syms w1TabName)) rfl ?_
  refine MlKem.X86_64.S4.wp_vtbl (o := 0) rfl (by rw [MlKem.X86_64.ea_at]; exact congrArg BitVec.toNat (Offset.add_sub_cancel_left _ _))
    (by decide) fun s1 u1 => MlKem.X86_64.S4.wp_vtbl (o := 4) (by rw [u1.gpr, u1.syms]; rfl)
    (by rw [MlKem.X86_64.ea_at, u1.gpr, u1.syms]; exact congrArg BitVec.toNat (Offset.add_sub_cancel_left _ _)) (by decide)
      fun s2 u2 => WP.block_nil ⟨⟨fun l hl => ?_, ?_⟩, ⟨fun r hr => ?_, ?_, ?_⟩, ?_, fun r h h' l hl => ?_⟩
  · rw [u2.other _ (by decide) l hl, u1.val l hl]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> rfl
  · rw [State.ymm_eq, u2.val 0 (by decide), u2.val 1 (by decide)]; decide +kernel
  · rw [u2.gpr, u1.gpr]; exact RegUpd.gpr_setReg_of_ne _ _ (fun e => hr (by simp [e]))
  · rw [u2.rd, u1.rd]; rfl
  · rw [u2.wr, u1.wr]; rfl
  · rw [u2.mem, u1.mem]; rfl
  · rw [u2.other _ h' l hl, u1.other _ h l hl]; rfl

theorem all_ok {u : Bool} {g : Nat} (hg : g ∈ [g32, g88]) {m : Mem} {h r out : Addr} {rd wr : List Region}
    (E : Env u m h r out (32 * wD g) rd wr) {s : State} (h1 : s.gpr .rsi = r) (h2 : u = true → s.gpr .rdi = h) (h3 : s.gpr .r8 = out)
    (h4 : s.rd = rd) (h5 : s.wr = wr) (h6 : s.mem = m) :
    WP isa (all y u g) s fun s' => Frame [⟨out, 32 * wD g⟩] m s'.mem ∧ ∀ k < 32 * wD g, s'.mem (out + BitVec.ofNat 64 k) = outB u g m h r k := by
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (csts_ok u g s) fun s1 ⟨c1, k1, m1⟩ => ?_
  rw [WP.block_append_iff]
  have T : WP isa (.block (if y && g != g32 then tabs else [])) s1 fun s2 => (y = true → g ≠ g32 → Tb s2) ∧ Cs y u g s2 ∧
      Keep [.rax] s1 s2 ∧ s2.mem = s1.mem := by
    split
    · rename_i e
      refine WP.mono (tabs_ok s1) fun s2 ⟨t2, k2, m2, l2⟩ => ⟨fun _ _ => t2, c1.keep' fun r hr l hl => ?_, k2, m2⟩
      exact l2 r (by revert hr; revert r; decide) (by revert hr; revert r; decide) l (Nat.lt_of_lt_of_le hl (Arith.AddWindows.Ln_le y))
    · rename_i e
      exact WP.block_nil ⟨fun e1 e2 => absurd (by simp [e1, e2]) e, c1, Keep.refl _ _, rfl⟩
  refine WP.mono T fun s2 ⟨t2, c2, k2, m2⟩ => ?_
  refine VG.X86_64.Steps.WP.cons (s' := s2.setReg .rcx (BitVec.ofNat 64 8)) rfl (WP.block_nil ?_)
  have k12 := k1.trans k2
  refine MlKem.X86_64.wp_countdown (N := 8) (by decide) (by decide) (J y u g m h r out rd wr) (fun i hi s hI _ => step_ok hg E hi hI)
    (fun s hI => ⟨hI.fr, fun k hk => hI.bs k (by omega_using [hk])⟩) ⟨?_, fun e => ?_, ?_, ?_, ?_, ?_, fun e1 e2 => ?_, ?_, fun k hk => ?_⟩ rfl
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), k12.gpr (by decide), h1]; exact (MlKem.X86_64.add_ofNat_zero r).symm
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), k12.gpr (by decide), h2 e]; exact (MlKem.X86_64.add_ofNat_zero h).symm
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), k12.gpr (by decide), h3]; exact (MlKem.X86_64.add_ofNat_zero out).symm
  · exact k12.2.1.trans h4
  · exact k12.2.2.trans h5
  · exact c2.keep' fun _ _ _ _ => rfl
  · exact (t2 e1 e2).keep fun _ _ _ _ => rfl
  · rw [show (s2.setReg .rcx (BitVec.ofNat 64 8)).mem = m from (m2.trans m1).trans h6]; exact Frame.refl _ _
  · exact absurd hk (Nat.not_lt_zero _)

/-! ## The encoding -/

open VG.Spec.MlDsa (n bitlen simpleBitPack Zq highBits useHint)
open VG.Proof.MlKem (digits digits_cons digits_nil)
open VG.Proof.MlDsa (highMax polyAt hintAt Reduced gamma2s)

theorem gammas {g : Nat} (h : g ∈ gamma2s) : g ∈ [g32, g88] := by
  rcases VG.Proof.MlDsa.Round.mem_gamma2s h with rfl | rfl <;> decide

theorem width : ∀ g ∈ [g32, g88], bitlen (highMax g) = wD g ∧ 0 < wD g := by decide +kernel

theorem digits4 (d : Nat) (f : Nat → Nat) (a k : Nat) : digits d ((List.range' a (4 * (k + 1))).map f) =
    four d f a + 2 ^ (4 * d) * digits d ((List.range' (a + 4) (4 * k)).map f) := by
  show digits d (f a :: f (a + 1) :: f (a + 2) :: f (a + 3) :: (List.range' (a + 4) (4 * k)).map f) = _
  simp only [digits_cons, four]
  rw [show 4 * d = d + d + d + d by omega_using [], show 2 * d = d + d by omega_using []]
  simp only [Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem digits32 (d : Nat) (f : Nat → Nat) (a : Nat) : digits d ((List.range' a 32).map f) = nE (4 * d) fun c => four d f (a + 4 * c) := by
  rw [show 32 = 4 * (7 + 1) from rfl, digits4, digits4 _ _ _ 6, digits4 _ _ _ 5, digits4 _ _ _ 4, digits4 _ _ _ 3, digits4 _ _ _ 2,
    digits4 _ _ _ 1, digits4 _ _ _ 0]
  simp only [nE, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd, List.range'_zero, List.map_nil, digits_nil, Nat.mul_zero, Nat.add_zero]

theorem chunk {w : Vector Nat n} {F : Nat → Nat} (hF : ∀ c < 256, w[c]! = F c) {i : Nat} (hi : i < 8) :
    (w.toList.drop (32 * i)).take 32 = (List.range' (32 * i) 32).map F := by
  have hl : w.toList.length = 256 := (Vector.length_toList : w.toList.length = n)
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, hl, List.length_map, List.length_range']; omega_using [hi]
  · intro c h1 h2
    rw [List.length_map, List.length_range'] at h2
    rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range', Nat.one_mul, ← hF _ (by omega_using [hi, h2]),
      getElem!_pos w _ (show 32 * i + c < n by show _ < 256; omega_using [hi, h2])]
    exact Vector.getElem_toList _

theorem packed {g : Nat} (hg : g ∈ [g32, g88]) {w : Vector Nat n} {u : Bool} {m m' : Mem} {h r out : Addr}
    (hF : ∀ c < 256, w[c]! = fv u g m h r c) (hb : ∀ k < 32 * wD g, m' (out + BitVec.ofNat 64 k) = outB u g m h r k) :
    Spec.Sha3.bytesAt m' out (32 * wD g) = simpleBitPack w (highMax g) := by
  have hg' : g = g32 ∨ g = g88 := by simpa using hg
  obtain ⟨e, d0⟩ := width g hg
  have hl : w.toList.length = 256 := (Vector.length_toList : w.toList.length = n)
  have hlt : ∀ a ∈ w.toList, a < 2 ^ wD g := fun a ha => by
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem ha
    rw [hl] at hc
    rw [Vector.getElem_toList, ← getElem!_pos w c hc, hF c hc]
    exact fld_lt hg' _ _
  rw [Pack.simpleBitPack_eq, e]
  apply List.ext_getElem
  · rw [Pack.pack_length _ _ hl, Spec.Sha3.bytesAt, List.length_map, List.length_range]
  · intro k h1 h2
    rw [Pack.pack_length _ _ hl] at h2
    refine Eq.trans ?_ (getElem!_pos _ k _)
    simp only [Spec.Sha3.bytesAt, List.getElem_map, List.getElem_range, hb k h2]
    have hk := Nat.div_add_mod k (4 * wD g)
    have p4 : 0 < 4 * wD g := by omega_using [d0]
    have hi : k / (4 * wD g) < 8 := Nat.div_lt_of_lt_mul (by omega_using [h2])
    have P := Pack.pack_group (d := wD g) (c := 32) (nb := 4 * wD g) d0 (by omega_using []) hl hlt (g := k / (4 * wD g)) (t := k % (4 * wD g))
      (Nat.mod_lt _ p4) (by rw [hk]; exact h2)
    rw [hk, chunk hF hi, digits32] at P
    exact P.symm

/-! ## The functions -/

open VG.Proof.MlDsa.X86_64.Round (arg32)
open VG.Proof.MlKem.X86_64 (retR)
open VG.Proof.MlDsa.X86_64.Arith (pR)

/-- `vg_mldsa_high_pack(r = rdi, gamma2 = esi, out = rdx, len = rcx)`. -/
def highK : Contract isa where
  pre s :=
    s.rd = [pR (s.gpr .rdi)] ∧ s.wr = [⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩] ∧
    (pR (s.gpr .rdi)).Disjoint ⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩ ∧ (retR s).Disjoint (pR (s.gpr .rdi)) ∧
    (retR s).Disjoint ⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩ ∧ arg32 s .rsi ∈ gamma2s ∧
    (s.gpr .rcx).toNat = 32 * bitlen (highMax (arg32 s .rsi)) ∧ Reduced s.mem (s.gpr .rdi)
  post s s' := Spec.Sha3.bytesAt s'.mem (s.gpr .rdx) (s.gpr .rcx).toNat =
    simpleBitPack ((polyAt s.mem (s.gpr .rdi)).map fun c => (highBits (arg32 s .rsi) c).toNat) (highMax (arg32 s .rsi))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧
    s₁.gpr .rsp = s₂.gpr .rsp ∧ (s₁.gpr .rsi).setWidth 32 = (s₂.gpr .rsi).setWidth 32

/-- `vg_mldsa_use_hint_pack(h = rdi, r = rsi, gamma2 = edx, out = rcx, len = r8)`. -/
def hintK : Contract isa where
  pre s :=
    s.rd = [pR (s.gpr .rdi), pR (s.gpr .rsi)] ∧ s.wr = [⟨s.gpr .rcx, (s.gpr .r8).toNat⟩] ∧
    (pR (s.gpr .rdi)).Disjoint ⟨s.gpr .rcx, (s.gpr .r8).toNat⟩ ∧ (pR (s.gpr .rsi)).Disjoint ⟨s.gpr .rcx, (s.gpr .r8).toNat⟩ ∧
    (retR s).Disjoint (pR (s.gpr .rdi)) ∧ (retR s).Disjoint (pR (s.gpr .rsi)) ∧
    (retR s).Disjoint ⟨s.gpr .rcx, (s.gpr .r8).toNat⟩ ∧ arg32 s .rdx ∈ gamma2s ∧
    (s.gpr .r8).toNat = 32 * bitlen (highMax (arg32 s .rdx)) ∧ Reduced s.mem (s.gpr .rsi) ∧
    ∀ i < n, (coeffAt s.mem (s.gpr .rdi) i).toNat ≤ 1
  post s s' := Spec.Sha3.bytesAt s'.mem (s.gpr .rcx) (s.gpr .r8).toNat =
    simpleBitPack (Vector.zipWith (fun hj rj => (useHint (arg32 s .rdx) hj rj).toNat)
      ((hintAt s.mem (s.gpr .rdi) 1).headD (Vector.replicate n false)) (polyAt s.mem (s.gpr .rsi))) (highMax (arg32 s .rdx))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    s₁.gpr .rsp = s₂.gpr .rsp ∧ (s₁.gpr .rdx).setWidth 32 = (s₂.gpr .rdx).setWidth 32

/-- The register that holds `γ₂`. -/
def gReg (u : Bool) : Reg := bif u then .rdx else .rsi

theorem pro_ok (u : Bool) (s : State) : WP isa (.block (pro u)) s fun s' =>
    s'.zf = some (BitVec.setWidth 32 (s.gpr (gReg u)) - BitVec.ofNat 32 g32 == 0) ∧
    (u = true → s'.gpr .rdi = s.gpr .rdi) ∧ s'.gpr .rsi = s.gpr (bif u then .rsi else .rdi) ∧ s'.gpr .r8 = s.gpr (bif u then .rcx else .rdx) ∧
    s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  cases u <;> simp only [pro, Bool.cond_true, Bool.cond_false, VG.Impl.MlDsa.X86_64.Round.gammaCmp, gReg] <;> xrun [List.cons_append, List.nil_append]

theorem w1_ok {u : Bool} {s₀ : State} (hg : arg32 s₀ (gReg u) ∈ gamma2s) {h r out : Addr} (hh : u = true → s₀.gpr .rdi = h)
    (hr : s₀.gpr (bif u then .rsi else .rdi) = r) (ho : s₀.gpr (bif u then .rcx else .rdx) = out)
    (E : Env u s₀.mem h r out (32 * wD (arg32 s₀ (gReg u))) s₀.rd s₀.wr) :
    WP isa (w1 y u) s₀ fun s' => Frame [⟨out, 32 * wD (arg32 s₀ (gReg u))⟩] s₀.mem s'.mem ∧
      ∀ k < 32 * wD (arg32 s₀ (gReg u)), s'.mem (out + BitVec.ofNat 64 k) = outB u (arg32 s₀ (gReg u)) s₀.mem h r k := by
  refine WP.seq (WP.mono (pro_ok u s₀) fun s1 ⟨z, a1, a2, a3, m1, r1, w1'⟩ => ?_)
  have go : WP isa (.ite .e (all y u g32) (all y u g88)) s1 fun s' => Frame [⟨out, 32 * wD (arg32 s₀ (gReg u))⟩] s₀.mem s'.mem ∧
      ∀ k < 32 * wD (arg32 s₀ (gReg u)), s'.mem (out + BitVec.ofNat 64 k) = outB u (arg32 s₀ (gReg u)) s₀.mem h r k := by
    refine WP.ite (M := isa) _ (show isa.eval .e s1 = _ from z) (fun e => ?_) (fun e => ?_)
    · rw [VG.Proof.MlDsa.X86_64.Round.sub_beq_zero32, decide_eq_true_eq] at e
      have g := (VG.Proof.MlDsa.X86_64.Round.gamma_cases hg).1 e
      rw [g] at E ⊢
      exact all_ok (by simp) E (a2.trans hr) (fun e => (a1 e).trans (hh e)) (a3.trans ho) r1 w1' m1
    · rw [VG.Proof.MlDsa.X86_64.Round.sub_beq_zero32, decide_eq_false_iff_not] at e
      have g := (VG.Proof.MlDsa.X86_64.Round.gamma_cases hg).2 e
      rw [g] at E ⊢
      exact all_ok (by simp) E (a2.trans hr) (fun e => (a1 e).trans (hh e)) (a3.trans ho) r1 w1' m1
  refine WP.seq (WP.mono go fun s2 p => ?_)
  cases y
  · exact WP.block_nil p
  · exact VG.X86_64.Steps.WP.cons rfl (WP.block_nil p)

theorem high_correct (y : Bool) (s : State) (hs : highK.pre s) :
    ∃ t s', Exec isa (highPack y) s t s' ∧ abiPreserved s s' ∧ highK.post s s' := by
  obtain ⟨h1, h2, h3, h4, h5, hg, hl, hr⟩ := hs
  have e := (width _ (gammas hg)).1
  rw [hl, e] at h2 h3 h5
  obtain ⟨t, s', he, ⟨hf, hb⟩, hk⟩ := WP.keep (c := highPack y) [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r10, .r11]
    (w1_ok (u := false) (h := 0) hg (fun e => (Bool.false_ne_true e).elim) rfl rfl
      ⟨by rw [h1]; exact List.mem_singleton_self _, fun e => (Bool.false_ne_true e).elim,
      by rw [h2]; exact List.mem_singleton_self _, h3, fun e => (Bool.false_ne_true e).elim, hr, fun e => (Bool.false_ne_true e).elim⟩)
    (Proof.MlKem.X86_64.writesOnly_of (by cases y <;> decide +kernel))
  refine ⟨t, s', he, abiPreserved_of_exec (by cases y <;> decide +kernel) he
    (MlKem.X86_64.gprPreserved_of hk (by decide) hf fun r hr => by rw [List.mem_singleton.mp hr]; exact h5), ?_⟩
  show Spec.Sha3.bytesAt _ _ _ = _
  rw [hl, e]
  refine packed (gammas hg) (fun c hc => ?_) hb
  rw [VG.Proof.MlDsa.Round.map_get _ _ hc, VG.Proof.MlDsa.Round.highBits_eq hg, VG.Proof.MlDsa.Round.polyAt_val hr hc, Int.toNat_natCast]
  exact (Nat.add_mod_right _ _).symm

theorem hint_correct (y : Bool) (s : State) (hs : hintK.pre s) :
    ∃ t s', Exec isa (useHintPack y) s t s' ∧ abiPreserved s s' ∧ hintK.post s s' := by
  obtain ⟨h1, h2, h3, h3', h4, h4', h5, hg, hl, hr, hh⟩ := hs
  have e := (width _ (gammas hg)).1
  rw [hl, e] at h2 h3 h3' h5
  obtain ⟨t, s', he, ⟨hf, hb⟩, hk⟩ := WP.keep (c := useHintPack y) [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r10, .r11]
    (w1_ok (u := true) hg (fun _ => rfl) rfl rfl ⟨by rw [h1]; simp, fun _ => by rw [h1]; simp,
      by rw [h2]; exact List.mem_singleton_self _, h3', fun _ => h3, hr, fun _ => hh⟩)
    (Proof.MlKem.X86_64.writesOnly_of (by cases y <;> decide +kernel))
  refine ⟨t, s', he, abiPreserved_of_exec (by cases y <;> decide +kernel) he
    (MlKem.X86_64.gprPreserved_of hk (by decide) hf fun r hr => by rw [List.mem_singleton.mp hr]; exact h5), ?_⟩
  show Spec.Sha3.bytesAt _ _ _ = _
  rw [hl, e]
  refine packed (gammas hg) (fun c hc => ?_) hb
  rw [VG.Proof.MlDsa.Round.zipWith_get _ _ _ hc, VG.Proof.MlDsa.Round.hintAt_get _ _ hc, VG.Proof.MlDsa.Round.useHint_eq hg,
    VG.Proof.MlDsa.Round.polyAt_val hr hc, Int.toNat_natCast]
  have z : (coeffAt s.mem (s.gpr .rdi) c).toNat = 0 ↔ coeffAt s.mem (s.gpr .rdi) c = 0 := by
    rw [← BitVec.toNat_inj]; rfl
  simp only [fv, fld, ite_true, z, decide_eq_true_eq, ne_eq]
  by_cases h0 : coeffAt s.mem (s.gpr .rdi) c = 0
  · simp only [h0, not_true_eq_false, ite_true, ite_false]; rfl
  · simp only [h0, not_false_eq_true, ite_true, ite_false]; rfl

/-! ## Constant time -/

theorem high_ct (y : Bool) : ConstantTime isa highK.pre highK.pub (highPack y) := by
  have agree : ∀ s₁ s₂, highK.pre s₁ → highK.pre s₂ → highK.pub s₁ s₂ → taint.Agree (regsLo [.rdi, .rdx, .rcx, .rsp] [.rsi]) s₁ s₂ :=
    fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1])
      fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hp.2.2.2.2
  cases y
  · exact VG.Taint.constantTime (A := taint) _ agree (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) _ agree (by taint_decide)

theorem hint_ct (y : Bool) : ConstantTime isa hintK.pre hintK.pub (useHintPack y) := by
  have agree : ∀ s₁ s₂, hintK.pre s₁ → hintK.pre s₂ → hintK.pub s₁ s₂ → taint.Agree (regsLo [.rdi, .rsi, .rcx, .r8, .rsp] [.rdx]) s₁ s₂ :=
    fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1])
      fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hp.2.2.2.2.2
  cases y
  · exact VG.Taint.constantTime (A := taint) _ agree (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) _ agree (by taint_decide)

/-! ## The contracts -/

/-- A state satisfying the precondition. -/
def highSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 261888 | .rdx => 0x2000 | .rcx => 128 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 1024⟩]
  wr := [⟨0x2000, 128⟩]

/-- A state satisfying the precondition. -/
def hintSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 261888 | .rcx => 0x3000 | .r8 => 128 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 1024⟩, ⟨0x2000, 1024⟩]
  wr := [⟨0x3000, 128⟩]

open VG.Proof.MlDsa (w1HighContract w1HighSig w1HintContract w1HintSig)

theorem high_verified (y : Bool) : Verified X86_64.target (highPack y) (w1HighContract X86_64.abi) :=
  Verified.of_correct (high_correct y) (high_ct y) {
    pre := by sig_implies_pre [w1HighContract, w1HighSig, highK, X86_64.abi, X86_64.argRegs]
    post := by sig_implies_post [w1HighContract, w1HighSig, highK, X86_64.abi, X86_64.argRegs]
    pub := by sig_implies_pub [w1HighContract, w1HighSig, highK, X86_64.abi, X86_64.argRegs]
    sat := by
      refine ⟨highSat, ?_⟩
      sig_pre [w1HighContract, w1HighSig, X86_64.abi, X86_64.argRegs]
      and_intros
      all_goals first
        | rfl
        | exact Region.disjoint_of_sep (by decide)
        | exact fun i _ => by rw [Pack.coeffAt_zero]; decide
        | decide }

theorem hint_verified (y : Bool) : Verified X86_64.target (useHintPack y) (w1HintContract X86_64.abi) :=
  Verified.of_correct (hint_correct y) (hint_ct y) {
    pre := by sig_implies_pre [w1HintContract, w1HintSig, hintK, X86_64.abi, X86_64.argRegs]
    post := by sig_implies_post [w1HintContract, w1HintSig, hintK, X86_64.abi, X86_64.argRegs]
    pub := by sig_implies_pub [w1HintContract, w1HintSig, hintK, X86_64.abi, X86_64.argRegs]
    sat := by
      refine ⟨hintSat, ?_⟩
      sig_pre [w1HintContract, w1HintSig, X86_64.abi, X86_64.argRegs]
      and_intros
      all_goals first
        | rfl
        | exact Region.disjoint_of_sep (by decide)
        | exact fun i _ => by rw [Pack.coeffAt_zero]; decide
        | decide }

end VG.Proof.MlDsa.X86_64.Round.W1
