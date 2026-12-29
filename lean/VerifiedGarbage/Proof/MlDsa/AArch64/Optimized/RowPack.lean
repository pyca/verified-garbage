module
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.RowPack
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Base
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.Framework.Offset
public meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.RowPack
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.MlDsa.Round.Decompose
public import VerifiedGarbage.Proof.MlDsa.Pack.Bits
import VerifiedGarbage.Proof.MlDsa.Arith.Zq
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.CmacTripleDes.AArch64.Block
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-!
# ML-DSA on AArch64: rounding and packing a row of key generation, verified

`code` writes the encodings of `t₁` and `t₀`, for the `t` that is the sum of its
two polynomials (`Post`), and leaks nothing but its pointers.

The proof follows single bits: bit `i` of the fields joined in a doubleword
(`joined_bit`), then of the bytes that table lookups take from them
(`high_byte`, `low_byte`), is the bit that the standard's packing has there
(`one_bits`, `zero_bits`).
-/

@[expose] public section
namespace VG.Proof.MlDsa.AArch64.Optimized.RowPack

open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.AesGcm.AArch64 (rel_taint ct_of)
open VG.Proof.MlDsa.Round (power2Round_eq)
open VG.Impl.MlDsa.AArch64.Optimized.RowPack (ones zeros consts words name load code)
open VG.Proof.MlKem.AArch64 (VUpd VChg wp_vop wp_ldrq wp_strq Lanes lanes_add lanes_sub lanes_umin)
open VG.Proof.CmacTripleDes.AArch64 (getLsbD_vdword getLsbD_ofVDwords)

/-! ## Bits of vectors -/

theorem word_bit (x : BitVec 128) {i : Nat} : x.getLsbD i = (vword x (i / 32)).getLsbD (i % 32) := by
  rw [vword, BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, Nat.div_add_mod]

theorem dword_bit (x : BitVec 128) {i : Nat} : x.getLsbD i = (vdword x (i / 64)).getLsbD (i % 64) := by
  rw [getLsbD_vdword _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]

theorem sli_bit {w : Nat} (a b : BitVec w) {sh j : Nat} (hj : j < w) :
    (VShiftOp.eval .sli sh w a b).getLsbD j = if j < sh then a.getLsbD j else b.getLsbD (j - sh) := by
  simp only [VShiftOp.eval, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and,
    BitVec.getLsbD_allOnes]
  by_cases h : j < sh
  · simp [h]
  · simp [h, show j - sh < w by omega]

theorem sli32_bit (x y : BitVec 128) {sh i : Nat} (hi : i < 128) :
    (VArr.s4.map2 (fun w a b => VShiftOp.eval .sli sh w a b) x y).getLsbD i = if i % 32 < sh then x.getLsbD i else y.getLsbD (i - sh) := by
  rw [word_bit, VG.Proof.MlKem.AArch64.vword_map2 _ _ _ (by omega), sli_bit _ _ (Nat.mod_lt _ (by decide))]
  split
  · rw [← word_bit]
  · rw [word_bit y, show (i - sh) / 32 = i / 32 by omega_arith, show (i - sh) % 32 = i % 32 - sh by omega_arith]

theorem sli64_bit (x y : BitVec 128) {sh i : Nat} (hi : i < 128) :
    (VArr.d2.map2 (fun w a b => VShiftOp.eval .sli sh w a b) x y).getLsbD i = if i % 64 < sh then x.getLsbD i else y.getLsbD (i - sh) := by
  have e : vdword (VArr.d2.map2 (fun w a b => VShiftOp.eval .sli sh w a b) x y) (i / 64) =
      VShiftOp.eval .sli sh 64 (vdword x (i / 64)) (vdword y (i / 64)) := by
    simp only [VArr.map2]
    rcases (by omega : i / 64 = 0 ∨ i / 64 = 1) with h | h <;> rw [h]
    · exact VG.AArch64.vdword_ofVDwords_0 ..
    · exact VG.AArch64.vdword_ofVDwords_1 ..
  rw [dword_bit, e, sli_bit _ _ (Nat.mod_lt _ (by decide))]
  split
  · rw [← dword_bit]
  · rw [dword_bit y, show (i - sh) / 64 = i / 64 by omega_arith, show (i - sh) % 64 = i % 64 - sh by omega_arith]

theorem ushr64_bit (x y : BitVec 128) {sh i : Nat} (hi : i < 128) :
    (VArr.d2.map2 (fun w a b => VShiftOp.eval .ushr sh w a b) x y).getLsbD i = (decide (i % 64 + sh < 64) && y.getLsbD (i + sh)) := by
  have e : vdword (VArr.d2.map2 (fun w a b => VShiftOp.eval .ushr sh w a b) x y) (i / 64) = vdword y (i / 64) >>> sh := by
    simp only [VArr.map2]
    rcases (by omega : i / 64 = 0 ∨ i / 64 = 1) with h | h <;> rw [h]
    · exact VG.AArch64.vdword_ofVDwords_0 ..
    · exact VG.AArch64.vdword_ofVDwords_1 ..
  rw [dword_bit, e, BitVec.getLsbD_ushiftRight]
  by_cases h : i % 64 + sh < 64
  · rw [decide_eq_true h, Bool.true_and, Nat.add_comm, getLsbD_vdword _ h]
    exact congrArg _ (by omega)
  · rw [decide_eq_false h, Bool.false_and]
    exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem byte_bit (x : BitVec 128) (i : Nat) {j : Nat} (hj : j < 8) : (vbyte x i).getLsbD j = x.getLsbD (8 * i + j) := by
  rw [vbyte, BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]

theorem rev32h_bit (x : BitVec 128) {i : Nat} (hi : i < 128) :
    (VRevOp.eval .rev32h x).getLsbD i = x.getLsbD (32 * (i / 32) + (i % 32 + 16) % 32) := by
  show (ofVBytes fun k => vbyte x (4 * (k / 4) + (k % 4 + 2) % 4)).getLsbD i = _
  rw [show i = 8 * (i / 8) + i % 8 by omega, getLsbD_ofVBytes _ (by omega) (Nat.mod_lt _ (by decide)), byte_bit _ _ (Nat.mod_lt _ (by decide))]
  exact congrArg _ (by omega_arith)

theorem rev64s_bit (x : BitVec 128) {i : Nat} (hi : i < 128) :
    (VRevOp.eval .rev64s x).getLsbD i = x.getLsbD (64 * (i / 64) + (i % 64 + 32) % 64) := by
  show (ofVBytes fun k => vbyte x (8 * (k / 8) + (k % 8 + 4) % 8)).getLsbD i = _
  rw [show i = 8 * (i / 8) + i % 8 by omega, getLsbD_ofVBytes _ (by omega) (Nat.mod_lt _ (by decide)), byte_bit _ _ (Nat.mod_lt _ (by decide))]
  exact congrArg _ (by omega_arith)

/-- The fields of `b` bits in the halfwords of `x`, joined by twos. -/
def two (b : Nat) (x : BitVec 128) : BitVec 128 :=
  VArr.s4.map2 (fun w a c => VShiftOp.eval .sli b w a c) x (VRevOp.eval .rev32h x)

/-- And by fours. -/
def joined (b : Nat) (x : BitVec 128) : BitVec 128 :=
  VArr.d2.map2 (fun w a c => VShiftOp.eval .sli (2 * b) w a c) (two b x) (VRevOp.eval .rev64s (two b x))

theorem two_bit (b : Nat) (hb : b = 10 ∨ b = 13) (x : BitVec 128) {i : Nat} (hi : i < 128) (h : i % 32 < 2 * b) :
    (two b x).getLsbD i = x.getLsbD (32 * (i / 32) + 16 * (i % 32 / b) + i % 32 % b) := by
  rw [two, sli32_bit _ _ hi]
  rcases hb with rfl | rfl
  all_goals
    split
    · exact congrArg _ (by omega_arith)
    · rw [rev32h_bit _ (by omega)]
      exact congrArg _ (by omega_arith)

theorem joined_bit (b : Nat) (hb : b = 10 ∨ b = 13) (x : BitVec 128) {m i : Nat} (hm : m < 2) (h : i < 4 * b) :
    (joined b x).getLsbD (64 * m + i) = x.getLsbD (64 * m + 16 * (i / b) + i % b) := by
  rw [joined, sli64_bit _ _ (by omega)]
  split
  · rw [two_bit b hb _ (by omega) (by omega)]
    rcases hb with rfl | rfl <;> exact congrArg _ (by omega_arith)
  · rw [rev64s_bit _ (by omega), two_bit b hb _ (by omega) (by omega)]
    rcases hb with rfl | rfl <;> exact congrArg _ (by omega_arith)

variable {s : State} {is : List Instr} {Q : State → Prop}

theorem join_ok {d e : VReg} (b : Nat) (hd : d ≠ e) (hb : b = 10 ∨ b = 13) (k : ∀ t, VG.Proof.MlKem.AArch64.VChg [d, e] s t → t.v d = joined b (s.v d) → WP isa (.block is) t Q) :
    WP isa (.block (Impl.MlDsa.AArch64.Optimized.RowPack.join d e b ++ is)) s Q := by
  unfold Impl.MlDsa.AArch64.Optimized.RowPack.join
  have o {a : VArr} {sh : Nat} (u : State) (h : VShiftOp.ok .sli a.esize sh = true) :
      VOp.eval u (.shift .sli a d e sh) = some (d, a.map2 (fun w x y => VShiftOp.eval .sli sh w x y) (u.v d) (u.v e)) := ite_eq_left h
  refine wp_vop rfl fun s1 h1 => wp_vop (o _ (by rcases hb with rfl | rfl <;> rfl)) fun s2 h2 => wp_vop rfl fun s3 h3 =>
    wp_vop (o _ (by rcases hb with rfl | rfl <;> rfl)) fun s4 h4 => k _ ?_ ?_
  · exact (((h1.chg.trans h2.chg).trans h3.chg).trans h4.chg).mono (by simp)
  · have e2 : s2.v d = two b (s.v d) := by rw [h2.v, h1.v, h1.other _ hd]; rfl
    rw [h4.v, h3.v, h3.other _ hd, e2]; rfl

/-! ## Groups of sixteen fields -/

/-- The halfwords of `x` start with the fields `F`, of `b` bits. -/
def Half (b : Nat) (x : BitVec 128) (F : Nat → Nat) : Prop := ∀ e < 8, ∀ q < b, x.getLsbD (16 * e + q) = (F e).testBit q

/-- Bit `p` of the fields `F` of `b` bits. -/
abbrev fbit (b : Nat) (F : Nat → Nat) (p : Nat) : Bool := (F (p / b)).testBit (p % b)

theorem Half.joined {b : Nat} {x : BitVec 128} {F : Nat → Nat} (hb : b = 10 ∨ b = 13) (h : Half b x F) {m i : Nat} (hm : m < 2) (hi : i < 4 * b) :
    (joined b x).getLsbD (64 * m + i) = fbit b F (4 * b * m + i) := by
  rw [joined_bit b hb x hm hi, fbit]
  have hd : i / b < 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  rw [show 64 * m + 16 * (i / b) + i % b = 16 * (4 * m + i / b) + i % b by omega, h _ (by omega) _ (Nat.mod_lt _ (by omega))]
  rcases hb with rfl | rfl <;> exact congr (congrArg _ (congrArg _ (by omega))) (by omega)

theorem fbit_add {b : Nat} (hb : b = 10 ∨ b = 13) (c : Nat) (F : Nat → Nat) (p : Nat) : fbit b (fun e => F (c + e)) p = fbit b F (c * b + p) := by
  rw [fbit, fbit, Nat.mul_comm, Nat.mul_add_mod, Nat.mul_add_div (by omega)]

/-- `tbl` with two registers. -/
abbrev look (x y : BitVec 128) (k : Nat) : BitVec 8 := if k < 16 then vbyte x k else vbyte y (k - 16)

theorem high_byte {x y : BitVec 128} {F : Nat → Nat} (hx : Half 10 x F) (hy : Half 10 y fun e => F (8 + e)) {i j : Nat} (hi : i < 20) (hj : j < 8) :
    (look (joined 10 x) (joined 10 y) (8 * (i / 5) + i % 5)).getLsbD j = fbit 10 F (8 * i + j) := by
  rw [look]
  split
  · rw [byte_bit _ _ hj, show 8 * (8 * (i / 5) + i % 5) + j = 64 * (i / 5) + (8 * (i % 5) + j) by omega, hx.joined (.inl rfl) (by omega) (by omega)]
    exact congrArg _ (by omega)
  · rw [byte_bit _ _ hj, show 8 * (8 * (i / 5) + i % 5 - 16) + j = 64 * (i / 5 - 2) + (8 * (i % 5) + j) by omega, hy.joined (.inl rfl) (by omega) (by omega), fbit_add (.inl rfl)]
    exact congrArg _ (by omega)

theorem zip1_bit (x y : BitVec 128) {m i : Nat} (hm : m < 2) (hi : i < 64) :
    (VPermOp.eval .zip1 .d2 x y).getLsbD (64 * m + i) = if m = 0 then x.getLsbD i else y.getLsbD i := by
  rw [show VPermOp.eval .zip1 .d2 x y = ofVDwords (vdword x 0) (vdword y 0) by simp [VPermOp.eval, VArr.lanes, VArr.ofLanes], getLsbD_ofVDwords _ _ hm hi, getLsbD_vdword _ hi, getLsbD_vdword _ hi]
  simp

theorem zip2_bit (x y : BitVec 128) {m i : Nat} (hm : m < 2) (hi : i < 64) :
    (VPermOp.eval .zip2 .d2 x y).getLsbD (64 * m + i) = if m = 0 then x.getLsbD (64 + i) else y.getLsbD (64 + i) := by
  rw [show VPermOp.eval .zip2 .d2 x y = ofVDwords (vdword x 1) (vdword y 1) by simp [VPermOp.eval, VArr.lanes, VArr.ofLanes], getLsbD_ofVDwords _ _ hm hi, getLsbD_vdword _ hi, getLsbD_vdword _ hi]

/-- The first and last halves of two doublewords' 104 bits, at byte 6. -/
abbrev firsts (x y : BitVec 128) : BitVec 128 := VPermOp.eval .zip1 .d2 x y
abbrev lasts (x y z : BitVec 128) : BitVec 128 :=
  VArr.d2.map2 (fun w a c => VShiftOp.eval .sli 4 w a c) (VArr.d2.map2 (fun w a c => VShiftOp.eval .ushr 48 w a c) z (firsts x y)) (VPermOp.eval .zip2 .d2 x y)

theorem low_byte {x y z : BitVec 128} {F : Nat → Nat} (hx : Half 13 x F) (hy : Half 13 y fun e => F (8 + e)) {i j : Nat} (hi : i < 26) (hj : j < 8) :
    (look (firsts (joined 13 x) (joined 13 y)) (lasts (joined 13 x) (joined 13 y) z)
      (if i % 13 < 6 then 8 * (i / 13) + i % 13 else 10 + 8 * (i / 13) + i % 13)).getLsbD j = fbit 13 F (8 * i + j) := by
  have hz {m p : Nat} (hm : m < 2) (hp : p < 104) : (if p < 52 then (firsts (joined 13 x) (joined 13 y)).getLsbD (64 * m + p)
      else (VPermOp.eval .zip2 .d2 (joined 13 x) (joined 13 y)).getLsbD (64 * m + (p - 52))) = fbit 13 F (104 * m + p) := by
    split
    · rw [firsts, zip1_bit _ _ hm (by omega)]
      split
      · have := hx.joined (.inr rfl) (m := 0) (i := p) (by decide) (by omega)
        rw [Nat.mul_zero, Nat.zero_add] at this
        rw [this]; exact congrArg _ (by omega)
      · have := hy.joined (.inr rfl) (m := 0) (i := p) (by decide) (by omega)
        rw [Nat.mul_zero, Nat.zero_add] at this
        rw [this, fbit_add (.inr rfl)]; exact congrArg _ (by omega)
    · rw [zip2_bit _ _ hm (by omega)]
      split
      · rw [show 64 + (p - 52) = 64 * 1 + (p - 52) by omega, hx.joined (.inr rfl) (by decide) (by omega)]; exact congrArg _ (by omega)
      · rw [show 64 + (p - 52) = 64 * 1 + (p - 52) by omega, hy.joined (.inr rfl) (by decide) (by omega), fbit_add (.inr rfl)]
        exact congrArg _ (by omega)
  rw [show 8 * i + j = 104 * (i / 13) + (8 * (i % 13) + j) by omega, ← hz (by omega) (by omega), look]
  by_cases h : i % 13 < 6
  · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega), byte_bit _ _ hj]
    exact congrArg _ (by omega)
  · rw [ite_eq_right h, ite_eq_right (by omega), byte_bit _ _ hj, lasts, sli64_bit _ _ (by omega)]
    by_cases h4 : 8 * (i % 13) + j < 52
    · rw [ite_eq_left (by omega), ite_eq_left h4, ushr64_bit _ _ (by omega), decide_eq_true (by omega), Bool.true_and]
      exact congrArg _ (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right h4]
      exact congrArg _ (by omega)

/-! ## The constants, and steps -/

structure Cst (v : VReg → BitVec 128) : Prop where
  q : Lanes (v .v16) fun _ => 8380417
  r : Lanes (v .v17) fun _ => 4095
  h : ∀ e < 8, vhalf (v .v18) e = 4096#16
  o1 : ∀ i < 16, (vbyte (v .v19) i).toNat = ones.getD i 0
  o2 : ∀ i < 16, (vbyte (v .v20) i).toNat = ones.getD (4 + i) 0
  z1 : ∀ i < 16, (vbyte (v .v21) i).toNat = zeros.getD i 0
  z2 : ∀ i < 16, (vbyte (v .v22) i).toNat = zeros.getD (10 + i) 0

theorem Cst.chg {vs : List VReg} {t : State} (h : Cst s.v) (hc : VChg vs s t) (hv : ∀ r ∈ [VReg.v16, .v17, .v18, .v19, .v20, .v21, .v22], r ∉ vs := by decide) : Cst t.v :=
  ⟨by rw [hc.get _ (hv _ (by simp))]; exact h.q, by rw [hc.get _ (hv _ (by simp))]; exact h.r, by rw [hc.get _ (hv _ (by simp))]; exact h.h,
    by rw [hc.get _ (hv _ (by simp))]; exact h.o1, by rw [hc.get _ (hv _ (by simp))]; exact h.o2, by rw [hc.get _ (hv _ (by simp))]; exact h.z1,
    by rw [hc.get _ (hv _ (by simp))]; exact h.z2⟩

theorem add_ok {j : Nat} {d e : VReg} {a b : Addr} {A B : Nat → Nat} (hc : Cst s.v) (hd : d ≠ e ∧ d ≠ .v16 ∧ d ≠ .v17 ∧ e ≠ .v16 ∧ e ≠ .v17) (hj : j < 4)
    (ha : s.gpr .x0 + BitVec.ofNat 64 (16 * j) = a) (hb : s.gpr .x1 + BitVec.ofNat 64 (16 * j) = b)
    (ia : InRegions (s.rd ++ s.wr) a 16) (ib : InRegions (s.rd ++ s.wr) b 16)
    (hA : Lanes (s.mem.read a 16) A) (hB : Lanes (s.mem.read b 16) B) (lA : ∀ i < 4, A i < 8380417) (lB : ∀ i < 4, B i < 8380417)
    (k : ∀ t, VChg [d, e] s t → Lanes (t.v d) (fun i => (A i + B i) % 8380417) → Lanes (t.v e) (fun i => ((A i + B i) % 8380417 + 4095) / 8192) →
      WP isa (.block is) t Q) : WP isa (.block (Impl.MlDsa.AArch64.Optimized.RowPack.add j d e ++ is)) s Q := by
  obtain ⟨de, d16, d17, e16, e17⟩ := hd
  unfold Impl.MlDsa.AArch64.Optimized.RowPack.add
  refine wp_ldrq (by omega) ha ia fun s1 h1 => wp_ldrq (a := b) (by omega) (by rw [h1.gpr]; exact hb) (by rw [h1.rd, h1.wr]; exact ib) fun s2 h2 =>
    wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 => wp_vop rfl fun s5 h5 => wp_vop rfl fun s6 h6 => wp_vop rfl fun s7 h7 => k _ ?_ ?_ ?_
  · exact ((((((h1.chg.trans h2.chg).trans h3.chg).trans h4.chg).trans h5.chg).trans h6.chg).trans h7.chg).mono (by simp)
  all_goals
    have l3 : Lanes (s3.v d) fun i => A i + B i := by
      rw [h3.v, h2.other _ de, h1.v, h2.v, h1.mem]
      exact (lanes_add hA hB).congr fun i hi => Nat.mod_eq_of_lt (by have := lA i hi; have := lB i hi; omega)
    have l5 : Lanes (s5.v d) fun i => (A i + B i) % 8380417 := by
      rw [h5.v, h4.v, h4.other _ de]
      refine (lanes_umin l3 (lanes_sub l3 (g := fun _ => 8380417) ?_)).congr fun i hi => ?_
      · rw [h3.other _ (Ne.symm d16), h2.other _ (Ne.symm e16), h1.other _ (Ne.symm d16)]; exact hc.q
      · have := lA i hi; have := lB i hi; omega_arith
  · rw [h7.other _ de, h6.other _ de]; exact l5
  · intro i hi
    have l6 : Lanes (s6.v e) fun i => (A i + B i) % 8380417 + 4095 := by
      rw [h6.v]
      refine (lanes_add l5 (g := fun _ => 4095) ?_).congr fun i hi => Nat.mod_eq_of_lt (by omega)
      rw [h5.other _ (Ne.symm d17), h4.other _ (Ne.symm e17), h3.other _ (Ne.symm d17), h2.other _ (Ne.symm e17), h1.other _ (Ne.symm d17)]; exact hc.r
    rw [h7.v, VG.Proof.MlKem.AArch64.vword_map2 _ _ _ hi]
    simp only [VShiftOp.eval]
    rw [BitVec.toNat_ushiftRight, l6 i hi, Nat.shiftRight_eq_div_pow]

theorem table_look (v : VReg → BitVec 128) {n m : VReg} (hn : n.succ = m) {k : Nat} (hk : k < 32) : tableByte v n k = look (v n) (v m) k := by
  rw [tableByte, look]
  split
  · rw [Nat.div_eq_of_lt (by assumption), Nat.mod_eq_of_lt (by assumption)]; rfl
  · rw [show k / 16 = 1 by omega, show k % 16 = k - 16 by omega, ← hn]; rfl

theorem tbl_look {d n m c : VReg} (hn : n.succ = m) {i k : Nat} (hi : i < 16) (hk : (vbyte (s.v c) i).toNat = k) (h : k < 32) :
    vbyte (ofVBytes fun i => if (vbyte (s.v c) i).toNat < 16 * 2 then tableByte s.v n (vbyte (s.v c) i).toNat
      else if false then vbyte (s.v d) i else 0) i = look (s.v n) (s.v m) k := by
  rw [vbyte_ofVBytes _ hi, hk, ite_eq_left (by omega), table_look _ hn h]

/-- The low halfwords of words. -/
theorem half_low {x y : BitVec 128} {F G : Nat → Nat} (hx : Lanes x F) (hy : Lanes y G) {H : Nat → Nat} (h0 : ∀ e < 4, H e = F e) (h1 : ∀ e < 4, H (4 + e) = G e)
    {b : Nat} (hb : b ≤ 16) : Half b (VPermOp.eval .uzp1 .h8 x y) H := by
  intro e he q hq
  have lo {x : BitVec 128} {F : Nat → Nat} (hx : Lanes x F) {e : Nat} (he : e < 4) : (vhalf x (2 * e)).getLsbD q = (F e).testBit q := by
    rw [VG.Proof.MlKem.AArch64.Ntt16.getLsbD_vhalf _ _ (by omega), ← hx e he, ← BitVec.getLsbD, vword, BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]
    exact congrArg _ (by omega)
  rw [← VG.Proof.MlKem.AArch64.Ntt16.getLsbD_vhalf _ _ (by omega), VG.Proof.MlKem.AArch64.Ntt16.vhalf_perm_h8 _ _ _ he]
  by_cases h : e < 4
  · rw [h0 e h, ← lo hx h]; simp only [h, ite_true]
  · rw [show H e = G (e - 4) by rw [← h1 _ (by omega)]; exact congrArg _ (by omega), ← lo hy (by omega)]; simp only [h, ite_false]
    rw [show 2 * (e - 4) = 2 * e - 8 by omega]

theorem half_neg {x c : BitVec 128} {H : Nat → Nat} (hx : Half 16 x H) (hc : ∀ e < 8, vhalf c e = 4096#16) :
    Half 13 (VArr.h8.map2 (fun _ a b => a - b) c x) fun e => 8191 - (H e + 4095) % 8192 := by
  intro e he q hq
  have hv : (vhalf x e).toNat = H e % 2 ^ 16 := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 16
    · rw [decide_eq_true hi, Bool.true_and, ← hx e he i hi, ← BitVec.getLsbD, VG.Proof.MlKem.AArch64.Ntt16.getLsbD_vhalf _ _ hi]
    · rw [decide_eq_false hi, Bool.false_and, ← BitVec.getLsbD, BitVec.getLsbD_of_ge _ _ (by omega)]
  rw [← VG.Proof.MlKem.AArch64.Ntt16.getLsbD_vhalf _ _ (by omega), VG.Proof.MlKem.AArch64.Ntt16.vhalf_map2 _ _ _ he, hc e he, BitVec.getLsbD, BitVec.toNat_sub, hv]
  have e1 : (2 ^ 16 - H e % 2 ^ 16 + (4096#16).toNat) % 2 ^ 16 % 2 ^ 13 = 8191 - (H e + 4095) % 8192 := by
    rw [show (4096#16).toNat = 4096 from rfl]; omega_arith
  show _ = (8191 - (H e + 4095) % 8192).testBit q
  rw [← e1, Nat.testBit_mod_two_pow _ 13, decide_eq_true hq, Bool.true_and]

/-! ## The bytes written -/

theorem write_at (m : Mem) (a : Addr) (v : BitVec 128) {x : Addr} {i : Nat} (hx : x = a + BitVec.ofNat 64 i) (hi : i < 16) : (m.write a 16 v) x = vbyte v i := by
  have e : (x - a).toNat = i := by rw [hx, show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by grind, BitVec.toNat_ofNat]; omega
  rw [Mem.write, e, ite_eq_left hi]; rfl

theorem write_off (m : Mem) (p : Addr) (v : BitVec 128) {n i : Nat} (h : i < n) (hn : n < 2 ^ 32) :
    (m.write (p + BitVec.ofNat 64 n) 16 v) (p + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i) := by
  have e : p + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 n) = BitVec.ofNat 64 i - BitVec.ofNat 64 n := by grind
  rw [Mem.write, e, ite_eq_right (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)]

/-- Two overlapping stores extend what is written. -/
theorem two_stores {m : Mem} {p : Addr} {n δ : Nat} {u v : BitVec 128} {G : Nat → Byte} (hm : ∀ i < n, m (p + BitVec.ofNat 64 i) = G i) (hδ : δ ≤ 16) (hn : n < 2 ^ 16)
    (hu : ∀ i < 16, vbyte u i = G (n + i)) (hv : ∀ i < 16, vbyte v i = G (n + δ + i)) :
    ∀ i < n + δ + 16, ((m.write (p + BitVec.ofNat 64 n) 16 u).write (p + BitVec.ofNat 64 (n + δ)) 16 v) (p + BitVec.ofNat 64 i) = G i := by
  intro i hi
  by_cases h : i < n + δ
  · rw [write_off _ _ _ h (by omega)]
    by_cases h' : i < n
    · rw [write_off _ _ _ h' (by omega), hm i h']
    · rw [write_at _ _ _ (i := i - n) (by rw [Offset.add_add]; exact congrArg (p + BitVec.ofNat 64 ·) (by omega)) (by omega), hu _ (by omega)]
      exact congrArg _ (by omega)
  · rw [write_at _ _ _ (i := i - (n + δ)) (by rw [Offset.add_add]; exact congrArg (p + BitVec.ofNat 64 ·) (by omega)) (by omega), hv _ (by omega)]
    exact congrArg _ (by omega)

/-! ## The two encodings -/

/-- What a step changes but memory. -/
structure Ch (gs : List Reg) (vs : List VReg) (s t : State) : Prop where
  gpr : ∀ r, r ∉ gs → t.gpr r = s.gpr r
  v : ∀ r, r ∉ vs → t.v r = s.v r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem Ch.trans {gs gs' : List Reg} {vs vs' : List VReg} {t u : State} (h : Ch gs vs s t) (h' : Ch gs' vs' t u) : Ch (gs ++ gs') (vs ++ vs') s u :=
  ⟨fun r hr => by rw [List.mem_append, not_or] at hr; rw [h'.gpr r hr.2, h.gpr r hr.1],
    fun r hr => by rw [List.mem_append, not_or] at hr; rw [h'.v r hr.2, h.v r hr.1], h'.rd.trans h.rd, h'.wr.trans h.wr, h'.sp.trans h.sp⟩

theorem Ch.mono {gs gs' : List Reg} {vs vs' : List VReg} {t : State} (h : Ch gs vs s t) (hg : ∀ r ∈ gs, r ∈ gs' := by decide) (hv : ∀ r ∈ vs, r ∈ vs' := by decide) :
    Ch gs' vs' s t := ⟨fun r hr => h.gpr r fun h' => hr (hg r h'), fun r hr => h.v r fun h' => hr (hv r h'), h.rd, h.wr, h.sp⟩

theorem Ch.ofV {vs : List VReg} {t : State} (h : VChg vs s t) : Ch [] vs s t := ⟨fun r _ => by rw [h.gpr], h.v, h.rd, h.wr, h.sp⟩

theorem Ch.ofM {t : State} {m : Mem} (h : VG.Proof.MlKem.AArch64.VMem s t m) : Ch [] [] s t := ⟨fun r _ => by rw [h.gpr], fun r _ => by rw [h.v], h.rd, h.wr, h.sp⟩

theorem wp_adv {r : Reg} {n : Nat} (hn : n < 4096) (k : ∀ t, Ch [r] [] s t → t.gpr r = s.gpr r + BitVec.ofNat 64 n → t.mem = s.mem → WP isa (.block is) t Q) :
    WP isa (.block (.addImm .x r r n :: is)) s Q := by
  refine VG.Proof.MlKem.AArch64.WP.cons (s' := s.write .x r (s.gpr r + BitVec.ofNat 64 n)) (by simp [reduceExec, hn, State.read]) (k _ ⟨fun q hq => ?_, fun _ _ => rfl, rfl, rfl, rfl⟩ ?_ rfl)
  · exact RegUpd.gpr_write_of_ne (s := s) .x _ (by simpa using hq)
  · exact VG.Proof.MlKem.AArch64.write_x_gpr ..

theorem wp_back {r : Reg} {n : Nat} (hn : n < 4096) (k : ∀ t, Ch [r] [] s t → t.gpr r = s.gpr r - BitVec.ofNat 64 n → t.mem = s.mem → WP isa (.block is) t Q) :
    WP isa (.block (.subImm .x r r n :: is)) s Q := by
  refine VG.Proof.MlKem.AArch64.WP.cons (s' := s.write .x r (s.gpr r - BitVec.ofNat 64 n)) (by simp [reduceExec, hn, State.read]) (k _ ⟨fun q hq => ?_, fun _ _ => rfl, rfl, rfl, rfl⟩ ?_ rfl)
  · exact RegUpd.gpr_write_of_ne (s := s) .x _ (by simpa using hq)
  · exact VG.Proof.MlKem.AArch64.write_x_gpr ..

/-- Two vectors stored at `r`, `δ` bytes apart. -/
theorem stores_ok {r : Reg} {u v : VReg} {p : Addr} {n N δ : Nat} {G : Nat → Byte} (hδ : 0 < δ ∧ δ ≤ 16) (hn : n + δ + 16 ≤ N) (hN : N < 2 ^ 16)
    (hr : s.gpr r = p + BitVec.ofNat 64 n) (hw : InRegions s.wr p N) (hm : ∀ i < n, s.mem (p + BitVec.ofNat 64 i) = G i)
    (hu : ∀ i < 16, vbyte (s.v u) i = G (n + i)) (hv : ∀ i < 16, vbyte (s.v v) i = G (n + δ + i))
    (k : ∀ t, Ch [r] [] s t → t.gpr r = p + BitVec.ofNat 64 (n + δ + 16) → (∀ i < n + δ + 16, t.mem (p + BitVec.ofNat 64 i) = G i) →
      Frame [⟨p, N⟩] s.mem t.mem → WP isa (.block is) t Q) :
    WP isa (.block (.strq u r 0 :: .addImm .x r r δ :: .strq v r 0 :: .addImm .x r r 16 :: is)) s Q := by
  refine wp_strq (a := p + BitVec.ofNat 64 n) (by decide) (by rw [hr]; exact BitVec.add_zero _) (CallLay.inRegions_sub hw (by omega) (by omega)) fun a ha => wp_adv (by omega) fun b hb eb mb => ?_
  have eb' : b.gpr r = p + BitVec.ofNat 64 (n + δ) := by rw [eb, ha.gpr, hr, Offset.add_add]
  refine wp_strq (a := p + BitVec.ofNat 64 (n + δ)) (by decide) (by rw [eb']; exact BitVec.add_zero _) (by rw [hb.wr, ha.wr]; exact CallLay.inRegions_sub hw (by omega) (by omega))
    fun c hc => wp_adv (by omega) fun d hd ed md => k d ?_ ?_ ?_ ?_
  · exact ((((Ch.ofM ha).trans hb).trans (Ch.ofM hc)).trans hd).mono (by simp) (by simp)
  · rw [ed, hc.gpr, eb', Offset.add_add]
  · rw [md, hc.mem, mb, ha.mem, hb.v _ List.not_mem_nil, ha.v]
    exact two_stores hm hδ.2 (by omega) hu hv
  · rw [md, hc.mem, mb, ha.mem]
    exact ((Frame.refl _ _).write (List.mem_singleton_self _) _ (Offset.contains_base p (by omega) (by omega))).write (List.mem_singleton_self _) _ (Offset.contains_base p (by omega) (by omega))

theorem ones_eq : ∀ i < 20, ones.getD i 0 = 8 * (i / 5) + i % 5 := by decide
theorem zeros_eq : ∀ i < 26, zeros.getD i 0 = if i % 13 < 6 then 8 * (i / 13) + i % 13 else 10 + 8 * (i / 13) + i % 13 := by decide

/-- Bytes `n` and on of `G` are those of the fields `F`. -/
abbrev Grp (b nb : Nat) (G : Nat → Byte) (n : Nat) (F : Nat → Nat) : Prop := ∀ i < nb, ∀ j < 8, (G (n + i)).getLsbD j = fbit b F (8 * i + j)

theorem high_ok {p : Addr} {n : Nat} {G : Nat → Byte} {H : Nat → Nat} (hc : Cst s.v) (hn : n + 20 ≤ 320)
    (hr : s.gpr .x2 = p + BitVec.ofNat 64 n) (hw : InRegions s.wr p 320) (hm : ∀ i < n, s.mem (p + BitVec.ofNat 64 i) = G i)
    (h4 : Lanes (s.v .v4) fun e => H e) (h5 : Lanes (s.v .v5) fun e => H (4 + e)) (h6 : Lanes (s.v .v6) fun e => H (8 + e)) (h7 : Lanes (s.v .v7) fun e => H (12 + e))
    (hG : Grp 10 20 G n H)
    (k : ∀ t, Ch [.x2] [.v4, .v5, .v6, .v7] s t → t.gpr .x2 = p + BitVec.ofNat 64 (n + 20) → (∀ i < n + 20, t.mem (p + BitVec.ofNat 64 i) = G i) →
      Frame [⟨p, 320⟩] s.mem t.mem → WP isa (.block is) t Q) :
    WP isa (.block (Impl.MlDsa.AArch64.Optimized.RowPack.high ++ is)) s Q := by
  unfold Impl.MlDsa.AArch64.Optimized.RowPack.high
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_vop rfl fun a ha => wp_vop rfl fun b hb => join_ok 10 (by decide) (.inl rfl) fun c hc' ec => join_ok 10 (by decide) (.inl rfl) fun d hd ed =>
    wp_vop rfl fun e he => wp_vop rfl fun f hf => ?_
  have x4 : Half 10 (b.v .v4) H := by
    rw [hb.get .v4, ha.v]; exact half_low h4 h5 (fun _ _ => rfl) (fun _ _ => rfl) (by decide)
  have x5 : Half 10 (b.v .v5) fun e => H (8 + e) := by
    rw [hb.v, ha.get .v6, ha.get .v7]; exact half_low h6 h7 (fun _ _ => rfl) (fun e _ => congrArg H (by omega)) (by decide)
  have cd : VChg [.v4, .v5, .v6, .v7] s d := ((((ha.chg.trans hb.chg).trans hc').trans hd)).mono
  have d4 : d.v .v4 = joined 10 (b.v .v4) := by rw [hd.get .v4, ec]
  have d5 : d.v .v5 = joined 10 (b.v .v5) := by rw [ed, hc'.get .v5]
  have cf : VChg [.v4, .v5, .v6, .v7] s f := ((cd.trans he.chg).trans hf.chg).mono
  have kd := hc.chg cd
  have ke := hc.chg (cd.trans he.chg)
  have out {i : Nat} (hi : i < 20) : look (joined 10 (b.v .v4)) (joined 10 (b.v .v5)) (8 * (i / 5) + i % 5) = G (n + i) :=
    BitVec.eq_of_getLsbD_eq fun j hj => by rw [high_byte x4 x5 hi hj, hG i hi j hj]
  refine stores_ok (p := p) (n := n) (N := 320) (G := G) (by decide) (by omega) (by decide) (by rw [cf.gpr]; exact hr) (by rw [cf.wr]; exact hw) (by rw [cf.mem]; exact hm) (fun i hi => ?_) (fun i hi => ?_) fun t ht t2 mt ft => ?_
  · rw [hf.get .v6, he.v]
    refine (tbl_look (m := .v5) rfl hi ((kd.o1 i hi).trans (ones_eq i (by omega))) (by omega)).trans ?_
    rw [d4, d5]; exact out (by omega)
  · rw [hf.v]
    refine (tbl_look (m := .v5) rfl hi ((ke.o2 i hi).trans (ones_eq _ (by omega))) (by omega)).trans ?_
    rw [he.get .v4, he.get .v5, d4, d5, Nat.add_assoc]; exact out (by omega)
  · exact k t (((Ch.ofV cf).trans ht).mono) t2 mt (by rw [← cf.mem]; exact ft)

theorem low_ok {p : Addr} {n : Nat} {G : Nat → Byte} {H : Nat → Nat} (hc : Cst s.v) (hn : n + 26 ≤ 416)
    (hr : s.gpr .x3 = p + BitVec.ofNat 64 n) (hw : InRegions s.wr p 416) (hm : ∀ i < n, s.mem (p + BitVec.ofNat 64 i) = G i)
    (h0 : Lanes (s.v .v0) fun e => H e) (h1 : Lanes (s.v .v1) fun e => H (4 + e)) (h2 : Lanes (s.v .v2) fun e => H (8 + e)) (h3 : Lanes (s.v .v3) fun e => H (12 + e))
    (hG : Grp 13 26 G n fun e => 8191 - (H e + 4095) % 8192)
    (k : ∀ t, Ch [.x3] [.v0, .v1, .v2, .v3] s t → t.gpr .x3 = p + BitVec.ofNat 64 (n + 26) → (∀ i < n + 26, t.mem (p + BitVec.ofNat 64 i) = G i) →
      Frame [⟨p, 416⟩] s.mem t.mem → WP isa (.block is) t Q) :
    WP isa (.block (Impl.MlDsa.AArch64.Optimized.RowPack.low ++ is)) s Q := by
  unfold Impl.MlDsa.AArch64.Optimized.RowPack.low
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_vop rfl fun a ha => wp_vop rfl fun b hb => wp_vop rfl fun a' ha' => wp_vop rfl fun b' hb' => join_ok 13 (by decide) (.inr rfl) fun c hc' ec =>
    join_ok 13 (by decide) (.inr rfl) fun d hd ed => wp_vop rfl fun g hg => wp_vop rfl fun h hh => wp_vop rfl fun l hl => wp_vop rfl fun o ho => wp_vop rfl fun e he => wp_vop rfl fun f hf => ?_
  have cb : VChg [.v0, .v1] s b := (ha.chg.trans hb.chg).mono
  have kb := hc.chg cb
  have y0 : Half 16 (b.v .v0) H := by
    rw [hb.get .v0, ha.v]; exact half_low h0 h1 (fun _ _ => rfl) (fun _ _ => rfl) (by decide)
  have y1 : Half 16 (b.v .v1) fun e => H (8 + e) := by
    rw [hb.v, ha.get .v2, ha.get .v3]; exact half_low h2 h3 (fun _ _ => rfl) (fun e _ => congrArg H (by omega)) (by decide)
  have x0 := half_neg y0 kb.h
  have x1 := half_neg y1 kb.h
  have v0 : b'.v .v0 = VArr.h8.map2 (fun _ a b => a - b) (b.v .v18) (b.v .v0) := by rw [hb'.get .v0, ha'.v]
  have v1 : b'.v .v1 = VArr.h8.map2 (fun _ a b => a - b) (b.v .v18) (b.v .v1) := by rw [hb'.v, ha'.get .v18, ha'.get .v1]
  rw [← v0] at x0
  rw [← v1] at x1
  have cd : VChg [.v0, .v1, .v2, .v3] s d := (((((cb.trans ha'.chg).trans hb'.chg).trans hc').trans hd)).mono
  have d0 : d.v .v0 = joined 13 (b'.v .v0) := by rw [hd.get .v0, ec]
  have d1 : d.v .v1 = joined 13 (b'.v .v1) := by rw [ed, hc'.get .v1]
  have o2 : o.v .v2 = firsts (joined 13 (b'.v .v0)) (joined 13 (b'.v .v1)) := by rw [ho.get .v2, hl.get .v2, hh.get .v2, hg.v, d0, d1]
  have o3 : o.v .v3 = lasts (joined 13 (b'.v .v0)) (joined 13 (b'.v .v1)) (h.v .v3) := by
    rw [ho.v, hl.v, hl.get .v1, hh.v, hh.get .v2, hg.v, hg.get .v0, hg.get .v1, d0, d1]
  have co : VChg [.v0, .v1, .v2, .v3] s o := ((((cd.trans hg.chg).trans hh.chg).trans hl.chg).trans ho.chg).mono
  have cf : VChg [.v0, .v1, .v2, .v3] s f := ((co.trans he.chg).trans hf.chg).mono
  have ko := hc.chg co
  have ke := hc.chg (co.trans he.chg)
  have out {i : Nat} (hi : i < 26) : look (firsts (joined 13 (b'.v .v0)) (joined 13 (b'.v .v1))) (lasts (joined 13 (b'.v .v0)) (joined 13 (b'.v .v1)) (h.v .v3))
      (if i % 13 < 6 then 8 * (i / 13) + i % 13 else 10 + 8 * (i / 13) + i % 13) = G (n + i) :=
    BitVec.eq_of_getLsbD_eq fun j hj => by rw [low_byte x0 x1 hi hj, hG i hi j hj]
  refine stores_ok (p := p) (n := n) (N := 416) (G := G) (by decide) (by omega) (by decide) (by rw [cf.gpr]; exact hr) (by rw [cf.wr]; exact hw) (by rw [cf.mem]; exact hm) (fun i hi => ?_) (fun i hi => ?_) fun t ht t2 mt ft => ?_
  · rw [hf.get .v0, he.v]
    refine (tbl_look (m := .v3) rfl hi ((ko.z1 i hi).trans (zeros_eq i (by omega))) (by split <;> omega)).trans ?_
    rw [o2, o3]; exact out (by omega)
  · rw [hf.v]
    refine (tbl_look (m := .v3) rfl hi ((ke.z2 i hi).trans (zeros_eq _ (by omega))) (by split <;> omega)).trans ?_
    rw [he.get .v2, he.get .v3, o2, o3, show n + 10 + i = n + (10 + i) by omega]; exact out (by omega)
  · exact k t (((Ch.ofV cf).trans ht).mono) t2 mt (by rw [← cf.mem]; exact ft)

/-! ## The loop -/

/-- What the function needs: `T` are the sum's coefficients, and `P` and `S` the bytes to write. -/
structure Env (a b pk sk : Addr) (T : Nat → Nat) (P S : Nat → Byte) (r : State) : Prop where
  ra : InRegions (r.rd ++ r.wr) a 1024
  rb : InRegions (r.rd ++ r.wr) b 1024
  wp : InRegions r.wr pk 320
  ws : InRegions r.wr sk 416
  ap : (Region.mk a 1024).Disjoint ⟨pk, 320⟩
  as : (Region.mk a 1024).Disjoint ⟨sk, 416⟩
  bp : (Region.mk b 1024).Disjoint ⟨pk, 320⟩
  bs : (Region.mk b 1024).Disjoint ⟨sk, 416⟩
  ps : (Region.mk pk 320).Disjoint ⟨sk, 416⟩
  la : Reduced r.mem a
  lb : Reduced r.mem b
  t : ∀ i < 256, T i = ((coeffAt r.mem a i).toNat + (coeffAt r.mem b i).toNat) % 8380417
  one : ∀ i < 320, ∀ j < 8, (P i).getLsbD j = fbit 10 (fun c => (T c + 4095) / 8192) (8 * i + j)
  zero : ∀ i < 416, ∀ j < 8, (S i).getLsbD j = fbit 13 (fun c => 8191 - (T c + 4095) % 8192) (8 * i + j)

structure Inv (a b pk sk : Addr) (P S : Nat → Byte) (r : State) (k : Nat) (s : State) : Prop where
  cst : Cst s.v
  x0 : s.gpr .x0 = a + BitVec.ofNat 64 (64 * k)
  x1 : s.gpr .x1 = b + BitVec.ofNat 64 (64 * k)
  x2 : s.gpr .x2 = pk + BitVec.ofNat 64 (20 * k)
  x3 : s.gpr .x3 = sk + BitVec.ofNat 64 (26 * k)
  rd : s.rd = r.rd
  wr : s.wr = r.wr
  frame : Frame [⟨pk, 320⟩, ⟨sk, 416⟩] r.mem s.mem
  pk : ∀ i < 20 * k, s.mem (pk + BitVec.ofNat 64 i) = P i
  sk : ∀ i < 26 * k, s.mem (sk + BitVec.ofNat 64 i) = S i

/-- Bytes outside what was written. -/
theorem kept {m m' : Mem} {p q : Addr} {n k i : Nat} (hf : Frame [⟨q, k⟩] m m') (hd : (Region.mk p n).Disjoint ⟨q, k⟩) (hi : i < n) (hn : n < 2 ^ 32) :
    m' (p + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i) :=
  hf _ fun r hr => by rw [List.mem_singleton.mp hr]; exact hd _ (Offset.contains_base p (by omega) (by omega))

theorem body_ok {a b pk sk : Addr} {T : Nat → Nat} {P S : Nat → Byte} {r : State} (hE : Env a b pk sk T P S r) {k : Nat} (hk : k < 16)
    (hi : Inv a b pk sk P S r k s) : WP isa (.block Impl.MlDsa.AArch64.Optimized.RowPack.body) s fun t => Inv a b pk sk P S r (k + 1) t ∧ t.gpr .x10 = s.gpr .x10 - BitVec.ofNat 64 1 := by
  have rows {p : Addr} (hd1 : (Region.mk p 1024).Disjoint ⟨pk, 320⟩) (hd2 : (Region.mk p 1024).Disjoint ⟨sk, 416⟩) {j : Nat} (hj : j < 4) :
      Lanes (s.mem.read (p + BitVec.ofNat 64 (64 * k + 16 * j)) 16) fun e => (coeffAt r.mem p (16 * k + 4 * j + e)).toNat := fun e he => by
    show _ = (coeffAt r.mem p (16 * k + 4 * j + e)).toNat
    rw [Arith.Neon.vword_read16 _ _ he, Offset.add_add, ← Arith.coeffAt_frame hi.frame (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨hd1, hd2⟩) (by show _ < 256; omega), coeffAt,
      show 64 * k + 16 * j + 4 * e = 4 * (16 * k + 4 * j + e) by omega]
  have step {is : List Instr} {Q : State → Prop} {u : State} {vs : List VReg} (hu : VChg vs s u) {j : Nat} {d e : VReg} (hj : j < 4) (hd : d ≠ e ∧ d ≠ .v16 ∧ d ≠ .v17 ∧ e ≠ .v16 ∧ e ≠ .v17)
      (hv : ∀ r ∈ [VReg.v16, .v17, .v18, .v19, .v20, .v21, .v22], r ∉ vs)
      (k' : ∀ t, VChg [d, e] u t → Lanes (t.v d) (fun i => T (16 * k + (4 * j + i))) → Lanes (t.v e) (fun i => (T (16 * k + (4 * j + i)) + 4095) / 8192) →
        WP isa (.block is) t Q) : WP isa (.block (Impl.MlDsa.AArch64.Optimized.RowPack.add j d e ++ is)) u Q := by
    have eT (i : Nat) (h : i < 4) := hE.t (16 * k + (4 * j + i)) (by omega)
    refine add_ok (a := a + BitVec.ofNat 64 (64 * k + 16 * j)) (b := b + BitVec.ofNat 64 (64 * k + 16 * j)) (A := fun e => (coeffAt r.mem a (16 * k + 4 * j + e)).toNat) (B := fun e => (coeffAt r.mem b (16 * k + 4 * j + e)).toNat)
      (hi.cst.chg hu hv) hd hj (by rw [hu.gpr, hi.x0, Offset.add_add]) (by rw [hu.gpr, hi.x1, Offset.add_add])
      (by rw [hu.rd, hu.wr, hi.rd, hi.wr]; exact CallLay.inRegions_sub hE.ra (by omega) (by omega)) (by rw [hu.rd, hu.wr, hi.rd, hi.wr]; exact CallLay.inRegions_sub hE.rb (by omega) (by omega))
      (by rw [hu.mem]; exact rows hE.ap hE.as hj) (by rw [hu.mem]; exact rows hE.bp hE.bs hj) (fun i h => hE.la _ (by show _ < 256; omega)) (fun i h => hE.lb _ (by show _ < 256; omega))
      fun t ht l1 l2 => k' t ht (l1.congr fun i h => by rw [eT i h, Nat.add_assoc (16 * k)]) (l2.congr fun i h => by rw [eT i h, Nat.add_assoc (16 * k)])
  unfold Impl.MlDsa.AArch64.Optimized.RowPack.body
  simp only [List.append_assoc]
  refine step (VChg.refl [] s) (j := 0) (by decide) (by decide) (by simp) fun c hc c0 c4 => step hc (j := 1) (by decide) (by decide) (by decide) fun d hd d1 d5 =>
    step (hc.trans hd) (j := 2) (by decide) (by decide) (by decide) fun e he e2 e6 => step ((hc.trans hd).trans he) (j := 3) (by decide) (by decide) (by decide) fun f hf f3 f7 => ?_
  have cf : VChg [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7] s f := (((hc.trans hd).trans he).trans hf).mono
  have kf := hi.cst.chg cf
  rw [← he.get .v5, ← hf.get .v5] at d5
  rw [← hd.get .v4, ← he.get .v4, ← hf.get .v4] at c4
  rw [← hf.get .v6] at e6
  rw [← he.get .v1, ← hf.get .v1] at d1
  rw [← hd.get .v0, ← he.get .v0, ← hf.get .v0] at c0
  rw [← hf.get .v2] at e2
  refine high_ok (p := pk) (n := 20 * k) (G := P) (H := fun e => (T (16 * k + e) + 4095) / 8192) kf (by omega) (by rw [cf.gpr, hi.x2]) (by rw [cf.wr, hi.wr]; exact hE.wp) (by rw [cf.mem]; exact hi.pk)
    (c4.congr fun e _ => by rw [Nat.mul_zero, Nat.zero_add]) d5 (e6.congr fun _ _ => rfl) (f7.congr fun _ _ => rfl) (fun i h j hj => ?_) fun g hg g2 gm gf => ?_
  · rw [hE.one _ (by omega) j hj, fbit_add (.inl rfl) (16 * k) fun c => (T c + 4095) / 8192]; exact congrArg _ (by omega)
  have kg : Cst g.v := hi.cst.chg (t := { f with v := g.v }) (vs := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7])
    ⟨fun r hr => (hg.v r fun h => hr ((by decide : ∀ r ∈ [VReg.v4, .v5, .v6, .v7], r ∈ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7]) r h)).trans (cf.v r hr), cf.gpr, cf.mem, cf.rd, cf.wr, cf.sp⟩
  rw [← hg.v _ (by decide)] at c0 d1 e2 f3
  refine low_ok (p := sk) (n := 26 * k) (G := S) (H := fun e => T (16 * k + e)) kg (by omega) (by rw [hg.gpr _ (by decide), cf.gpr, hi.x3]) (by rw [hg.wr, cf.wr, hi.wr]; exact hE.ws)
    (fun i h => by rw [kept gf hE.ps.symm (by omega) (by decide), cf.mem]; exact hi.sk i h)
    (c0.congr fun e _ => by rw [Nat.mul_zero, Nat.zero_add]) d1 (e2.congr fun _ _ => rfl) (f3.congr fun _ _ => rfl) (fun i h j hj => ?_) fun l hl l3 lm lf => ?_
  · rw [hE.zero _ (by omega) j hj, fbit_add (.inr rfl) (16 * k) fun c => 8191 - (T c + 4095) % 8192]; exact congrArg _ (by omega)
  refine wp_adv (by decide) fun u hu u0 um => wp_adv (by decide) fun v hv v1 vm => wp_back (by decide) fun w hw w10 wm => VG.Proof.MlKem.AArch64.wp_nil ?_
  have c := ((((((Ch.ofV cf).trans hg).trans hl).trans hu).trans hv).trans hw).mono (gs' := [.x2, .x3, .x0, .x1, .x10]) (vs' := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7])
  have m5 : w.mem = l.mem := by rw [wm, vm, um]
  have fr : Frame [⟨pk, 320⟩, ⟨sk, 416⟩] s.mem l.mem := by
    rw [← cf.mem]
    exact (gf.mono (by simp)).trans (lf.mono (by simp))
  refine ⟨⟨hi.cst.chg (t := { s with v := w.v }) (vs := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7]) ⟨c.v, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, c.rd.trans hi.rd, c.wr.trans hi.wr,
    by rw [m5]; exact hi.frame.trans fr, fun i h => ?_, fun i h => by rw [m5]; exact lm i h⟩, ?_⟩
  · rw [hw.gpr _ (by decide), hv.gpr _ (by decide), u0, hl.gpr _ (by decide), hg.gpr _ (by decide), cf.gpr, hi.x0, Offset.add_add]; rfl
  · rw [hw.gpr _ (by decide), v1, hu.gpr _ (by decide), hl.gpr _ (by decide), hg.gpr _ (by decide), cf.gpr, hi.x1, Offset.add_add]; rfl
  · rw [hw.gpr _ (by decide), hv.gpr _ (by decide), hu.gpr _ (by decide), hl.gpr _ (by decide), g2]; rfl
  · rw [hw.gpr _ (by decide), hv.gpr _ (by decide), hu.gpr _ (by decide), l3]; rfl
  · rw [m5, kept lf hE.ps (by omega) (by decide)]; exact gm i h
  · rw [w10, hv.gpr _ (by decide), hu.gpr _ (by decide), hl.gpr _ (by decide), hg.gpr _ (by decide), cf.gpr]

/-! ## The standard's bytes -/

open VG.Proof.MlDsa.Pack (fieldBits pack_length pack_getElem)

theorem pack_bit {d : Nat} (hd : 0 < d) {L : List Nat} (hL : L.length = 256) (hF : ∀ a ∈ L, a < 2 ^ d) {k j : Nat} (hk : k < 32 * d) (hj : j < 8) :
    ((bitsToBytes (fieldBits d L))[k]!).getLsbD j = fbit d (fun c => L.getD c 0) (8 * k + j) := by
  rw [pack_getElem hd hL hF hk, BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, fbit, Nat.testBit_div_two_pow, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, ← VG.Proof.MlKem.digits_bit hd hF, Nat.add_comm j]

/-- A row's `t`. -/
abbrev row (m : Mem) (a b : Addr) : Poly := add (polyAt m a) (polyAt m b)

abbrev ones1 (t : Poly) : Vector Nat n := t.map fun c => (power2Round c).1.toNat
abbrev zeros0 (t : Poly) : IPoly := t.map fun c => (power2Round c).2

theorem one_bits (t : Poly) : ∀ i < 320, ∀ j < 8, ((simpleBitPack (ones1 t) 1023)[i]!).getLsbD j = fbit 10 (fun c => ((t[c]!).val + 4095) / 8192) (8 * i + j) := by
  intro i hi j hj
  have hF : ∀ a ∈ (ones1 t).toList, a < 2 ^ 10 := fun a ha => by
    rw [Vector.toList_map, List.mem_map] at ha
    obtain ⟨c, _, rfl⟩ := ha
    have := c.isLt
    rw [power2Round_eq]; simp only [Spec.MlDsa.q] at this; omega_arith
  rw [Pack.simpleBitPack_eq, show bitlen 1023 = 10 from by decide, pack_bit (by decide) (by simp [n]) hF hi hj, fbit, fbit]
  have hc : (8 * i + j) / 10 < 256 := by omega
  rw [Vector.toList_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simpa [n] using hc), getElem!_pos t _ hc, Option.map_some,
    Option.getD_some, power2Round_eq, Int.toNat_natCast, Vector.getElem_toList]

theorem zero_bits (t : Poly) : ∀ i < 416, ∀ j < 8, ((bitPack (zeros0 t) 4095 4096)[i]!).getLsbD j = fbit 13 (fun c => 8191 - ((t[c]!).val + 4095) % 8192) (8 * i + j) := by
  intro i hi j hj
  have e (c : Zq) : (((4096 : Nat) : Int) - (power2Round c).2).toNat = 8191 - (c.val + 4095) % 8192 := by
    rw [power2Round_eq]; omega_arith
  have hF : ∀ a ∈ (zeros0 t).toList.map fun c => (((4096 : Nat) : Int) - c).toNat, a < 2 ^ 13 := fun a ha => by
    rw [Vector.toList_map, List.map_map, List.mem_map] at ha
    obtain ⟨c, _, rfl⟩ := ha
    rw [Function.comp_apply, e]; omega
  rw [Pack.bitPack_eq, show bitlen (4095 + 4096) = 13 from by decide, pack_bit (by decide) (by simp [n]) hF hi hj, fbit, fbit]
  have hc : (8 * i + j) / 13 < 256 := by omega
  rw [Vector.toList_map, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simpa [n] using hc), getElem!_pos t _ hc, Option.map_some,
    Option.getD_some, Function.comp_apply, e, Vector.getElem_toList]

theorem bytes_eq {m : Mem} {p : Addr} {N : Nat} {L : List Byte} (hL : L.length = N) (h : ∀ i < N, m (p + BitVec.ofNat 64 i) = L[i]!) : Spec.Sha3.bytesAt m p N = L := by
  refine List.ext_getElem (by simp [Spec.Sha3.bytesAt, hL]) fun i h1 h2 => ?_
  simp only [Spec.Sha3.bytesAt, List.getElem_map, List.getElem_range]
  rw [h i (by omega), getElem!_pos L i h2]

/-! ## The function -/

/-- The register of constant `i`, and its value. -/
def creg (i : Nat) : VReg := (consts.getD i (.v0, fun _ => 0)).1
def cval (i : Nat) : BitVec 128 := words.getD (2 * i + 1) 0 ++ words.getD (2 * i) 0

theorem cvals : (∀ e < 4, (vword (cval 0) e).toNat = 8380417) ∧ (∀ e < 4, (vword (cval 1) e).toNat = 4095) ∧ (∀ e < 8, vhalf (cval 2) e = 4096#16) ∧
    (∀ i < 16, (vbyte (cval 3) i).toNat = ones.getD i 0) ∧ (∀ i < 16, (vbyte (cval 4) i).toNat = ones.getD (4 + i) 0) ∧
    (∀ i < 16, (vbyte (cval 5) i).toNat = zeros.getD i 0) ∧ ∀ i < 16, (vbyte (cval 6) i).toNat = zeros.getD (10 + i) 0 := by decide +kernel

theorem wp_const {i : Nat} (hi : i < 7) (h9 : s.gpr .x9 = s.syms name) (k : ∀ t, VUpd s t (creg i) (cval i) → t.syms = s.syms → WP isa (.block is) t Q) :
    WP isa (.block (.ldrqTbl (creg i) .x9 (16 * i) name words :: is)) s Q := by
  refine VG.Proof.MlKem.AArch64.WP.cons (s' := s.setV (creg i) (cval i)) ?_ (k _ (VG.Proof.MlKem.AArch64.vupd_setV ..) rfl)
  simp only [reduceExec]
  rw [ite_eq_left ⟨h9, by omega, by omega, by rw [show words.length = 14 by decide]; omega⟩, cval, show 16 * i / 8 = 2 * i by omega]

/-- The polynomials at `x0` and `x1`, and the outputs at `x2` and `x3`. -/
structure Pre (σ : State) : Prop where
  rd : σ.rd = [⟨σ.gpr .x0, 1024⟩, ⟨σ.gpr .x1, 1024⟩]
  wr : σ.wr = [⟨σ.gpr .x2, 320⟩, ⟨σ.gpr .x3, 416⟩]
  ap : (Region.mk (σ.gpr .x0) 1024).Disjoint ⟨σ.gpr .x2, 320⟩
  as : (Region.mk (σ.gpr .x0) 1024).Disjoint ⟨σ.gpr .x3, 416⟩
  bp : (Region.mk (σ.gpr .x1) 1024).Disjoint ⟨σ.gpr .x2, 320⟩
  bs : (Region.mk (σ.gpr .x1) 1024).Disjoint ⟨σ.gpr .x3, 416⟩
  ps : (Region.mk (σ.gpr .x2) 320).Disjoint ⟨σ.gpr .x3, 416⟩
  la : Reduced σ.mem (σ.gpr .x0)
  lb : Reduced σ.mem (σ.gpr .x1)

structure Post (σ t : State) : Prop where
  pk : Spec.Sha3.bytesAt t.mem (σ.gpr .x2) 320 = simpleBitPack (ones1 (row σ.mem (σ.gpr .x0) (σ.gpr .x1))) 1023
  sk : Spec.Sha3.bytesAt t.mem (σ.gpr .x3) 416 = bitPack (zeros0 (row σ.mem (σ.gpr .x0) (σ.gpr .x1))) 4095 4096

variable {σ : State}

theorem start_ok : WP isa (.block (([.adrSym .x9 name] : List Instr) ++ load ++ ([.movz .x .x10 16 0] : List Instr))) σ fun t =>
    Cst t.v ∧ t.mem = σ.mem ∧ t.rd = σ.rd ∧ t.wr = σ.wr ∧ (∀ r ∈ [Reg.x0, .x1, .x2, .x3], t.gpr r = σ.gpr r) ∧ t.gpr .x10 = 16#64 := by
  simp only [List.cons_append, List.nil_append]
  refine VG.Proof.MlKem.AArch64.WP.cons (s' := σ.write .x .x9 (σ.syms name)) rfl ?_
  have k1 : (σ.write .x .x9 (σ.syms name)).gpr .x9 = (σ.write .x .x9 (σ.syms name)).syms name := VG.Proof.MlKem.AArch64.write_x_gpr ..
  have k2 : ∀ r ∈ [Reg.x0, .x1, .x2, .x3], (σ.write .x .x9 (σ.syms name)).gpr r = σ.gpr r := fun r hr =>
    RegUpd.gpr_write_of_ne (s := σ) .x _ (by rintro rfl; revert hr; decide)
  have k3 : (σ.write .x .x9 (σ.syms name)).mem = σ.mem := rfl
  have k4 : (σ.write .x .x9 (σ.syms name)).rd = σ.rd := rfl
  have k5 : (σ.write .x .x9 (σ.syms name)).wr = σ.wr := rfl
  generalize σ.write .x .x9 (σ.syms name) = s at *
  rw [show load = (List.range 7).map fun i => Instr.ldrqTbl (creg i) .x9 (16 * i) name words from rfl]
  simp only [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  refine wp_const (by decide) k1 fun a ha ya => wp_const (by decide) (by rw [ha.gpr, ya]; exact k1) fun b hb yb => wp_const (by decide) (by rw [hb.gpr, ha.gpr, yb, ya]; exact k1) fun c hc yc =>
    wp_const (by decide) (by rw [hc.gpr, hb.gpr, ha.gpr, yc, yb, ya]; exact k1) fun d hd yd => wp_const (by decide) (by rw [hd.gpr, hc.gpr, hb.gpr, ha.gpr, yd, yc, yb, ya]; exact k1) fun e he ye =>
    wp_const (by decide) (by rw [he.gpr, hd.gpr, hc.gpr, hb.gpr, ha.gpr, ye, yd, yc, yb, ya]; exact k1) fun f hf yf =>
    wp_const (by decide) (by rw [hf.gpr, he.gpr, hd.gpr, hc.gpr, hb.gpr, ha.gpr, yf, ye, yd, yc, yb, ya]; exact k1) fun g hg yg => ?_
  have eg : g.gpr = s.gpr := by rw [hg.gpr, hf.gpr, he.gpr, hd.gpr, hc.gpr, hb.gpr, ha.gpr]
  have v (k : Nat) (hk : k < 7) : g.v (creg k) = cval k := by
    match k, hk with
    | 0, _ => rw [hg.get _, hf.get _, he.get _, hd.get _, hc.get _, hb.get _, ha.v]
    | 1, _ => rw [hg.get _, hf.get _, he.get _, hd.get _, hc.get _, hb.v]
    | 2, _ => rw [hg.get _, hf.get _, he.get _, hd.get _, hc.v]
    | 3, _ => rw [hg.get _, hf.get _, he.get _, hd.v]
    | 4, _ => rw [hg.get _, hf.get _, he.v]
    | 5, _ => rw [hg.get _, hf.v]
    | 6, _ => exact hg.v
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := cvals
  have kg : Cst g.v := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show VReg.v16 = creg 0 from rfl, v 0 (by decide)]; exact c0
    · rw [show VReg.v17 = creg 1 from rfl, v 1 (by decide)]; exact c1
    · rw [show VReg.v18 = creg 2 from rfl, v 2 (by decide)]; exact c2
    · rw [show VReg.v19 = creg 3 from rfl, v 3 (by decide)]; exact c3
    · rw [show VReg.v20 = creg 4 from rfl, v 4 (by decide)]; exact c4
    · rw [show VReg.v21 = creg 5 from rfl, v 5 (by decide)]; exact c5
    · rw [show VReg.v22 = creg 6 from rfl, v 6 (by decide)]; exact c6
  refine VG.Proof.MlKem.AArch64.WP.cons (s' := g.write .x .x10 16#64) (by simp [reduceExec]; rfl) (VG.Proof.MlKem.AArch64.wp_nil ⟨kg, ?_, ?_, ?_, fun r hr => ?_, VG.Proof.MlKem.AArch64.write_x_gpr ..⟩)
  · exact (show g.mem = s.mem by rw [hg.mem, hf.mem, he.mem, hd.mem, hc.mem, hb.mem, ha.mem]).trans k3
  · exact (show g.rd = s.rd by rw [hg.rd, hf.rd, he.rd, hd.rd, hc.rd, hb.rd, ha.rd]).trans k4
  · exact (show g.wr = s.wr by rw [hg.wr, hf.wr, he.wr, hd.wr, hc.wr, hb.wr, ha.wr]).trans k5
  · exact (RegUpd.gpr_write_of_ne (s := g) .x _ (fun h => by subst h; revert hr; decide)).trans ((congrFun eg r).trans (k2 r hr))

theorem sum_val {m : Mem} {a b : Addr} (la : Reduced m a) (lb : Reduced m b) {i : Nat} (hi : i < 256) :
    ((row m a b)[i]!).val = ((coeffAt m a i).toNat + (coeffAt m b i).toNat) % 8380417 := by
  rw [row, VG.Proof.MlDsa.Arith.add_get _ _ hi, Fin.val_add, Arith.polyAt_val la hi, Arith.polyAt_val lb hi]

theorem code_ok (hp : Pre σ) : WP isa code σ (Post σ) := by
  refine WP.seq (WP.mono start_ok fun s ⟨kc, hm, hr, hw, hx, h10⟩ => ?_)
  have hE : Env (σ.gpr .x0) (σ.gpr .x1) (σ.gpr .x2) (σ.gpr .x3) (fun c => ((row σ.mem (σ.gpr .x0) (σ.gpr .x1))[c]!).val)
      (fun i => (simpleBitPack (ones1 (row σ.mem (σ.gpr .x0) (σ.gpr .x1))) 1023)[i]!) (fun i => (bitPack (zeros0 (row σ.mem (σ.gpr .x0) (σ.gpr .x1))) 4095 4096)[i]!) s :=
    { ra := by rw [hr, hw, hp.rd]; exact ⟨_, by simp, Region.contains_self _ _⟩
      rb := by rw [hr, hw, hp.rd]; exact ⟨⟨σ.gpr .x1, 1024⟩, by simp, Region.contains_self _ _⟩
      wp := by rw [hw, hp.wr]; exact ⟨_, List.mem_cons_self .., Region.contains_self _ _⟩
      ws := by rw [hw, hp.wr]; exact ⟨⟨σ.gpr .x3, 416⟩, by simp, Region.contains_self _ _⟩
      ap := hp.ap, as := hp.as, bp := hp.bp, bs := hp.bs, ps := hp.ps
      la := by rw [hm]; exact hp.la
      lb := by rw [hm]; exact hp.lb
      t := fun i hi => by rw [hm]; exact sum_val hp.la hp.lb hi
      one := one_bits _
      zero := zero_bits _ }
  have z (x : Addr) : x = x + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  refine WP.mono (Arith.wp_countdown (N := 16) (by decide) (by decide) (Inv _ _ _ _ _ _ s) (fun k hk u hi _ => body_ok hE hk hi)
    ⟨kc, (hx _ (by simp)).trans (z _), (hx _ (by simp)).trans (z _), (hx _ (by simp)).trans (z _), (hx _ (by simp)).trans (z _), rfl, rfl, Frame.refl _ _,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩ h10) fun t ht => ⟨bytes_eq ?_ ht.pk, bytes_eq ?_ ht.sk⟩
  · rw [Pack.simpleBitPack_eq, pack_length _ _ (by simp [n])]; decide
  · rw [Pack.bitPack_eq, pack_length _ _ (by simp [n])]; decide

/-- Only the pointers are public. -/
def Pub (σ τ : State) : Prop := (∀ r ∈ [Reg.x0, .x1, .x2, .x3], σ.gpr r = τ.gpr r) ∧ σ.sp = τ.sp

theorem code_ct : ConstantTime isa Pre Pub code := ct_of fun σ τ _ _ ⟨pr, psp⟩ => by
  exact rel_taint [.x0, .x1, .x2, .x3] psp pr ⟨_, by taint_decide⟩

/-- Its contract. -/
def K : Contract isa where
  pre := Pre
  post := Post
  pub := Pub

theorem callee (S : Nat) : CalleeOk S code K :=
  CalleeOk.of_ct (fun _ h => by
      obtain ⟨t, s', he, hr⟩ := code_ok h
      exact ⟨t, s', he, VG.Proof.MlKem.AArch64.abi_of (by lit_decide) (by lit_decide) he (by lit_decide), hr⟩) code_ct (by lit_decide)
    (fun _ _ h => ⟨h.rd, h.wr, h.ap, h.as, h.bp, h.bs, h.ps, h.la, h.lb⟩)
    (by rw [show code.aarch64Depth = 0 by lit_decide]; omega)

/-! ## Calls -/

section
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt)
open VG.Proof.MlDsa.AArch64.KeyGen (LayOk SameB)

/-- The polynomials at `a` and `b`, and the outputs at `pk` and `sk`. -/
def callChk (rbs wbs : List (Reg × Nat)) (a b pk sk : Ptr) : Bool :=
  sepB rbs wbs a 1024 pk 320 && sepB rbs wbs a 1024 sk 416 && sepB rbs wbs b 1024 pk 320 && sepB rbs wbs b 1024 sk 416 && sepB rbs wbs pk 320 sk 416 &&
    inB (rbs ++ wbs) a 1024 && inB (rbs ++ wbs) b 1024 && inB (rbs ++ wbs) pk 320 && inB (rbs ++ wbs) sk 416 && inB wbs pk 320 && inB wbs sk 416

abbrev callArgs (a b pk sk : Ptr) : List (Reg × Arg) := [(.x0, .ptr a), (.x1, .ptr b), (.x2, .ptr pk), (.x3, .ptr sk)]

abbrev callReads (s : State) (a b : Ptr) : List Region := [⟨pa s a, 1024⟩, ⟨pa s b, 1024⟩]
abbrev callOuts (s : State) (pk sk : Ptr) : List Region := [⟨pa s pk, 320⟩, ⟨pa s sk, 416⟩]

variable {N : Nat} {rbs wbs : List (Reg × Nat)} {s s1 : State} {a b pk sk : Ptr}

theorem callArgs_ok {B : List Reg} {bs : List (Reg × Nat)} (L : LayIn B bs) (ha : inB bs a 1024 = true) (hb : inB bs b 1024 = true)
    (hp : inB bs pk 320 = true) (hs : inB bs sk 416 = true) : ∀ x ∈ callArgs a b pk sk, x.2.Ok ∧ x.1 ∈ argRegs := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨ptr_ok (ptr_kept L ha), by decide⟩, ⟨ptr_ok (ptr_kept L hb), by decide⟩, ⟨ptr_ok (ptr_kept L hp), by decide⟩, ptr_ok (ptr_kept L hs), by decide⟩

theorem call_pre (L : Lay N rbs wbs s) (hc : callChk rbs wbs a b pk sk = true) (la : Reduced s.mem (pa s a)) (lb : Reduced s.mem (pa s b))
    (h : Args (callArgs a b pk sk) s s1) : Pre (s1.callEntry.withRegions (callReads s a b) (callOuts s pk sk)) := by
  simp only [callChk, Bool.and_eq_true, and_assoc] at hc
  obtain ⟨d1, d2, d3, d4, d5, _⟩ := hc
  have e0 : (s1.callEntry.withRegions (callReads s a b) (callOuts s pk sk)).gpr .x0 = pa s a := Args.r0 h
  have e1 : (s1.callEntry.withRegions (callReads s a b) (callOuts s pk sk)).gpr .x1 = pa s b := Args.r1 h
  have e2 : (s1.callEntry.withRegions (callReads s a b) (callOuts s pk sk)).gpr .x2 = pa s pk := Args.r2 h
  have e3 : (s1.callEntry.withRegions (callReads s a b) (callOuts s pk sk)).gpr .x3 = pa s sk := Args.r3 h
  have em : (s1.callEntry.withRegions (callReads s a b) (callOuts s pk sk)).mem = s.mem := show s1.mem = s.mem from Args.mem h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0, e1]; rfl
  · rw [e2, e3]; rfl
  · rw [e0, e2]; exact L.disj d1
  · rw [e0, e3]; exact L.disj d2
  · rw [e1, e2]; exact L.disj d3
  · rw [e1, e3]; exact L.disj d4
  · rw [e2, e3]; exact L.disj d5
  · rw [e0, em]; exact la
  · rw [e1, em]; exact lb

theorem call_cov (L : Lay N rbs wbs s) (hc : callChk rbs wbs a b pk sk = true) :
    Covers (callReads s a b ++ callOuts s pk sk) (s.rd ++ s.wr) ∧ Covers (callOuts s pk sk) s.wr := by
  simp only [callChk, Bool.and_eq_true, and_assoc] at hc
  obtain ⟨_, _, _, _, _, i1, i2, _, _, w1, w2⟩ := hc
  have hW : Covers (callOuts s pk sk) s.wr := Covers.cons (L.cW w1) (L.cW w2)
  exact ⟨Covers.append_left (Covers.cons (L.cR i1) (L.cR i2)) (Covers.right hW), hW⟩

theorem call_ok (L : Lay N rbs wbs s) (hc : callChk rbs wbs a b pk sk = true) (nm : String) (la : Reduced s.mem (pa s a)) (lb : Reduced s.mem (pa s b)) :
    WP isa (callAt nm code (callArgs a b pk sk)) s fun u => PPostB N s u [(pk, 320), (sk, 416)] ∧ u.gpr .x24 = s.gpr .x24 ∧
      Spec.Sha3.bytesAt u.mem (pa s pk) 320 = simpleBitPack (ones1 (row s.mem (pa s a) (pa s b))) 1023 ∧
      Spec.Sha3.bytesAt u.mem (pa s sk) 416 = bitPack (zeros0 (row s.mem (pa s a) (pa s b))) 4095 4096 := by
  have cv := call_cov L hc
  have hc' := hc
  simp only [callChk, Bool.and_eq_true, and_assoc] at hc'
  obtain ⟨_, _, _, _, _, i1, i2, i3, i4, _⟩ := hc'
  refine WP.mono (callAt_ok L.s64 (callee N) (callArgs_ok L.ok i1 i2 i3 i4) (by simp only [List.map_cons, List.map_nil]; decide)
    (fun s1 h1 => call_pre L hc la lb h1) cv.1 cv.2) fun u ⟨hP, s1, h1, hq⟩ => ⟨hP.b, hP.cs .x24 (by decide) (by decide), ?_⟩
  obtain ⟨q1, q2⟩ := hq
  have e0 : (s1.callEntry.withRegions (callReads s a b) (callOuts s pk sk)).gpr .x0 = pa s a := Args.r0 h1
  have e1 : (s1.callEntry.withRegions (callReads s a b) (callOuts s pk sk)).gpr .x1 = pa s b := Args.r1 h1
  have e2 : (s1.callEntry.withRegions (callReads s a b) (callOuts s pk sk)).gpr .x2 = pa s pk := Args.r2 h1
  have e3 : (s1.callEntry.withRegions (callReads s a b) (callOuts s pk sk)).gpr .x3 = pa s sk := Args.r3 h1
  have em : (s1.callEntry.withRegions (callReads s a b) (callOuts s pk sk)).mem = s.mem := show s1.mem = s.mem from Args.mem h1
  rw [e0, e1, em, e2] at q1
  rw [e0, e1, em, e3] at q2
  exact ⟨q1, q2⟩

theorem call_tr (hB : LayOk (rbs ++ wbs)) (hc : callChk rbs wbs a b pk sk = true) (nm : String) {Q : State → State → Prop}
    (hQ : ∀ x y, Q x y → Lay N rbs wbs x ∧ Lay N rbs wbs y ∧ (Reduced x.mem (pa x a) ∧ Reduced x.mem (pa x b)) ∧
      (Reduced y.mem (pa y a) ∧ Reduced y.mem (pa y b)) ∧ SameB x y) :
    RelCT isa Q (callAt nm code (callArgs a b pk sk)) fun _ _ => True := by
  have hc' := hc
  simp only [callChk, Bool.and_eq_true, and_assoc] at hc'
  obtain ⟨_, _, _, _, _, i1, i2, i3, i4, _⟩ := hc'
  refine callAt_tr (callee N) (callArgs_ok hB i1 i2 i3 i4) (by simp only [List.map_cons, List.map_nil]; decide) fun x y x1 y1 q h1 h2 => ?_
  obtain ⟨Lx, Ly, rx, ry, e⟩ := hQ x y q
  have ka := e.pa (ptr_bs hB i1)
  have kb := e.pa (ptr_bs hB i2)
  have kp := e.pa (ptr_bs hB i3)
  have ks := e.pa (ptr_bs hB i4)
  have er : callReads x a b = callReads y a b := by simp only [callReads, ka, kb]
  have ew : callOuts x pk sk = callOuts y pk sk := by simp only [callOuts, kp, ks]
  refine ⟨callReads x a b, callOuts x pk sk, call_pre Lx hc rx.1 rx.2 h1, by rw [er, ew]; exact call_pre Ly hc ry.1 ry.2 h2, ⟨fun r hr => ?_, (Args.sp h1).trans (e.2.trans (Args.sp h2).symm)⟩,
    (call_cov Lx hc).1, (call_cov Lx hc).2, by rw [er, ew]; exact (call_cov Ly hc).1, by rw [ew]; exact (call_cov Ly hc).2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (Args.r0 h1).trans (ka.trans (Args.r0 h2).symm)
  · exact (Args.r1 h1).trans (kb.trans (Args.r1 h2).symm)
  · exact (Args.r2 h1).trans (kp.trans (Args.r2 h2).symm)
  · exact (Args.r3 h1).trans (ks.trans (Args.r3 h2).symm)

end

end VG.Proof.MlDsa.AArch64.Optimized.RowPack
