module

public import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Impl.MlKem.PPC64LE.Codec
public import VerifiedGarbage.Proof.MlKem.PolyContract
import VerifiedGarbage.Proof.MlKem.PPC64LE.Bytes
public import VerifiedGarbage.Proof.MlKem.Encode
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.Framework.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
public import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
import VerifiedGarbage.Proof.Framework.PPC64LE.VectorBytes
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.PPC64LE.Reduce
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
public import VerifiedGarbage.Proof.MlKem.PPC64LE.VRows
import all Init.Data.Nat.Bitwise.Basic

/-!
# ML-KEM on PPC64LE: `vg_mlkem_cbd2`

The lanes first: of the sixteen bytes `x` an iteration loads, halfword `t`
of group `k`'s lookup is `cbdC` of the nibble of coefficient
`8k + cbdTau t` (`look_hword`), and the products by 1 widen the halfwords to
the words `stxvd2x` stores (`row_word`). Then one symbolic execution of a
group (`group_ok`), of the loop body for any pointers (`body_ok`) and of
the constants (`head_ok`); the invariant says which coefficients of the
output are written (`Inv`).
-/

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE.Cbd2

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.PPC64LE.Bytes (vbyte_or' vperm_byte2)
open VG.PPC64LE.RegUpd (gpr_write_self gpr_write_of_ne mem_write rd_write wr_write sp_write lr_write)

/-! ## The constants -/

/-- Vector `i` of the table. -/
def tv (i : Nat) : BitVec 128 := cbdTbl.getD (2 * i) 0 ++ cbdTbl.getD (2 * i + 1) 0

/-- `1` and `4` in every halfword. -/
def oneV : BitVec 128 := ofVHwords fun _ => BitVec.ofInt 16 1
def s4V : BitVec 128 := ofVHwords fun _ => BitVec.ofInt 16 4

/-- `vsrh`, `vslh` and the products of halfwords `vmuleuh` / `vmulouh`. -/
def shrH (x y : BitVec 128) : BitVec 128 := ofVHwords fun i => vhword x i >>> ((vhword y i).toNat % 16)
def shlH (x y : BitVec 128) : BitVec 128 := ofVHwords fun i => vhword x i <<< ((vhword y i).toNat % 16)
def mulH (o : Bool) (x y : BitVec 128) : BitVec 128 := ofVWords fun i =>
  BitVec.ofNat 32 ((vhword x (2 * i + o.toNat)).toNat * (vhword y (2 * i + o.toNat)).toNat)

/-- `0x0010` in every halfword. -/
def k10V : BitVec 128 := shlH oneV s4V

theorem tv_hi : ∀ n < 16, vbyte (tv 0) n = BitVec.ofNat 8 (cbdC n / 256) := by decide
theorem tv_lo : ∀ n < 16, vbyte (tv 1) n = BitVec.ofNat 8 (cbdC n % 256) := by decide
theorem tv_mask : ∀ b < 16, vbyte (tv 2) b = (0x0f : BitVec 8) := by decide
theorem tv_cg : ∀ k < 4, ∀ b < 16, vbyte (tv (3 + k)) b = BitVec.ofNat 8 (cbdCg k b) := by decide
theorem k10_byte : ∀ b < 16, vbyte k10V b = if b % 2 = 1 then (0x10 : BitVec 8) else (0 : BitVec 8) := by decide
theorem or_zero8 (y : BitVec 8) : y ||| (0 : BitVec 8) = y := BitVec.or_zero
theorem one_hword : ∀ t < 8, vhword oneV t = 1 := by decide
theorem s4_hword : ∀ t < 8, vhword s4V t = 4 := by decide

/-- A coefficient's two bytes, from the tables. -/
theorem cbdC_bytes : ∀ n < 16,
    (BitVec.ofNat 8 (cbdC n / 256) ++ BitVec.ofNat 8 (cbdC n % 256)).toNat = cbdC n := by decide

/-- The gather's two bytes of a halfword are the same, a byte of `v10`
(below 16) or `v11`, the nibble's register by the coefficient's parity. -/
theorem cg_even : ∀ k < 4, ∀ t < 8, cbdCg k (2 * t) =
    (if cbdTau t % 2 = 0 then 0 else 16) + lxPos (4 * k + cbdTau t / 2) := by decide
theorem cg_odd : ∀ k < 4, ∀ t < 8, cbdCg k (2 * t + 1) =
    (if cbdTau t % 2 = 0 then 0 else 16) + lxPos (4 * k + cbdTau t / 2) := by decide
theorem tau_lt : ∀ t < 8, cbdTau t < 8 := by decide
/-- The halfwords of the products of rows `2k` and `2k + 1`, in the order
`stxvd2x` stores their words. -/
theorem tau_row : ∀ e < 4, ∀ o < 2, cbdTau (2 * e + o) = 4 * o + (e ^^^ 1) := by decide

/-! ## Bytes and halfwords -/

theorem hwTerm_bit (f : Nat → BitVec 16) {k j r : Nat} (hk : k < 8) (hj : j < 8) (hr : r < 16) :
    ((f k).setWidth 128 <<< (16 * (7 - k))).getLsbD (16 * j + r) =
      if j = 7 - k then (f k).getLsbD r else false := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h : j = 7 - k
  · subst j
    simp only [show ¬16 * (7 - k) + r < 16 * (7 - k) by omega, decide_false,
      Bool.not_false, Nat.add_sub_cancel_left, show 16 * (7 - k) + r < 128 by omega,
      show r < 128 by omega, decide_true, Bool.true_and, ite_true]
  · have h' : 16 * j + r < 16 * (7 - k) ∨ 16 ≤ 16 * j + r - 16 * (7 - k) := by omega
    rcases h' with h' | h' <;> simp [h, h']

theorem hword_bit (f : Nat → BitVec 16) {j r : Nat} (hj : j < 8) (hr : r < 16) :
    ∀ k, k ≤ 8 →
    ((List.range k).foldl (fun x i => x ||| ((f i).setWidth 128 <<< (16 * (7 - i)))) (0#128)).getLsbD (16 * j + r) =
      if 7 - j < k then (f (7 - j)).getLsbD r else false
  | 0, _ => by simp
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      BitVec.getLsbD_or, hword_bit f hj hr k (by omega_using [hk]), hwTerm_bit f (by omega_using [hk]) hj hr]
    by_cases h : 7 - j < k
    · simp [h, show 7 - j < k + 1 by omega_using [h], show j ≠ 7 - k by omega_using [hk, h]]
    · by_cases e : j = 7 - k
      · rw [ite_eq_right h, ite_eq_left e, ite_eq_left (show 7 - j < k + 1 by omega_using [e]), Bool.false_or]
        exact congrArg (fun i => (f i).getLsbD r) (by omega_using [hk, e])
      · simp [h, e, show ¬7 - j < k + 1 by omega_using [hj, h, e]]

/-- Bit `16 (7 - t) + r` of a vector of halfwords. -/
theorem getLsbD_ofVHwords (f : Nat → BitVec 16) {t r : Nat} (ht : t < 8) (hr : r < 16) :
    (ofVHwords f).getLsbD (16 * (7 - t) + r) = (f t).getLsbD r := by
  have := hword_bit f (j := 7 - t) (by omega_using []) hr 8 (by omega_using [])
  simp only [show 7 - (7 - t) = t by omega_using [ht], ht, ite_true] at this
  exact this

theorem vhword_ofVHwords (f : Nat → BitVec 16) {t : Nat} (ht : t < 8) : vhword (ofVHwords f) t = f t := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  simp only [vhword, BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and]
  exact getLsbD_ofVHwords f ht hr

/-- A halfword is its two bytes, the even one high. -/
theorem vhword_bytes (v : BitVec 128) {t : Nat} (ht : t < 8) :
    vhword v t = vbyte v (2 * t) ++ vbyte v (2 * t + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  simp only [vhword, vbyte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hr, decide_true, Bool.true_and]
  split
  · simp only [show r < 8 by omega, decide_true, Bool.true_and]
    rw [show 8 * (15 - (2 * t + 1)) + r = 16 * (7 - t) + r by omega]
  · simp only [show r - 8 < 8 by omega_using [hr], decide_true, Bool.true_and]
    rw [show 8 * (15 - 2 * t) + (r - 8) = 16 * (7 - t) + r by omega]

theorem vbyte_and' (a b : BitVec 128) (i : Nat) : vbyte (a &&& b) i = vbyte a i &&& vbyte b i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vbyte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hj, decide_true, Bool.true_and]

theorem mask_bit : ∀ j < 8, (0x0f : BitVec 8).getLsbD j = decide (j < 4) := by decide

/-- The halfwords shifted right by 4, each byte masked to its low nibble:
each byte's high nibble. -/
theorem vbyte_shr4 (x : BitVec 128) {b : Nat} (hb : b < 16) :
    vbyte (shrH x s4V) b &&& (0x0f : BitVec 8) = vbyte x b >>> 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, mask_bit j hj, BitVec.getLsbD_ushiftRight]
  simp only [vbyte, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  by_cases h4 : j < 4
  · have e : 8 * (15 - b) + j = 16 * (7 - b / 2) + (8 * (1 - b % 2) + j) := by omega_using [hb, h4]
    rw [e, shrH, getLsbD_ofVHwords _ (by omega_using [hb]) (by omega_using [h4]), BitVec.getLsbD_ushiftRight,
      s4_hword _ (by omega_using [hb])]
    simp only [vhword, BitVec.getLsbD_extractLsb', show 4 + j < 8 by omega_using [h4], decide_true,
      Bool.true_and, h4]
    rw [show BitVec.toNat (4 : BitVec 16) % 16 = 4 from rfl,
      decide_eq_true (show 4 + (8 * (1 - b % 2) + j) < 16 by omega_using [h4]), Bool.true_and, Bool.and_true,
      show 16 * (7 - b / 2) + (4 + (8 * (1 - b % 2) + j)) = 8 * (15 - b) + (4 + j) by omega_using [hb]]
  · simp only [h4, decide_false, Bool.and_false]
    simp only [show ¬4 + j < 8 by omega_using [h4], decide_false, Bool.false_and]

/-! ## A lookup -/

/-- The nibble of a byte, by the coefficient's parity. -/
def nib (y : BitVec 8) (par : Nat) : Nat := if par = 0 then y.toNat % 16 else y.toNat / 16

/-- Group `k`'s lookup of sixteen bytes `x`: the gather of their nibbles by
the control `tv (3 + k)`, bit 4 set in the odd bytes, then the tables. -/
def look (x : BitVec 128) (k : Nat) : BitVec 128 :=
  permV (tv 0) (tv 1) (permV (x &&& tv 2) (shrH x s4V &&& tv 2) (tv (3 + k)) ||| k10V)

theorem vbyte_permV (n m c : BitVec 128) {i : Nat} (hi : i < 16) :
    vbyte (permV n m c) i =
      if (vbyte c i).toNat % 32 < 16 then vbyte n ((vbyte c i).toNat % 32) else vbyte m ((vbyte c i).toNat % 32 - 16) :=
  vbyte_packed _ hi

/-- A byte of the gather: the nibble of byte `j` of `x`'s memory order
(`lxPos j`), of the parity `par`. -/
theorem toNat_and15 (y : BitVec 8) : (y &&& (0x0f : BitVec 8)).toNat = y.toNat % 16 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4

theorem gather_byte (x : BitVec 128) {k b : Nat} (hk : k < 4) (hb : b < 16) {j par : Nat} (hj : j < 16)
    (hp : par < 2) (hc : cbdCg k b = (if par = 0 then 0 else 16) + lxPos j) :
    (vbyte (permV (x &&& tv 2) (shrH x s4V &&& tv 2) (tv (3 + k))) b).toNat = nib (vbyte x (lxPos j)) par := by
  have pj := VRows.lxPos_lt j hj
  have m0 : vbyte (x &&& tv 2) (lxPos j) = vbyte x (lxPos j) &&& (0x0f : BitVec 8) := by
    rw [vbyte_and', tv_mask _ pj]
  have m1 : vbyte (shrH x s4V &&& tv 2) (lxPos j) = vbyte x (lxPos j) >>> 4 := by
    rw [vbyte_and', tv_mask _ pj]; exact vbyte_shr4 x pj
  rcases (by omega_using [hp] : par = 0 ∨ par = 1) with rfl | rfl
  · have ec : (vbyte (tv (3 + k)) b).toNat % 32 = lxPos j := by
      rw [tv_cg k hk b hb, BitVec.toNat_ofNat, hc, ite_eq_left rfl, Nat.zero_add]; omega_using [pj]
    rw [vbyte_permV _ _ _ hb, ec, ite_eq_left pj, m0, toNat_and15]; rfl
  · have ec : (vbyte (tv (3 + k)) b).toNat % 32 = 16 + lxPos j := by
      rw [tv_cg k hk b hb, BitVec.toNat_ofNat, hc, ite_eq_right (by decide)]; omega_using [pj]
    rw [vbyte_permV _ _ _ hb, ec, ite_eq_right (by omega_using []), Nat.add_sub_cancel_left, m1,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl

theorem nib_lt (y : BitVec 8) {par : Nat} : nib y par < 16 := by
  have := y.isLt; unfold nib; split <;> omega_using []

/-- Halfword `t` of group `k`'s lookup: `cbdC` of the nibble of
coefficient `8k + cbdTau t`. -/
theorem look_hword (x : BitVec 128) {k t : Nat} (hk : k < 4) (ht : t < 8) :
    (vhword (look x k) t).toNat = cbdC (nib (vbyte x (lxPos (4 * k + cbdTau t / 2))) (cbdTau t % 2)) := by
  have tl := tau_lt t ht
  have jl : 4 * k + cbdTau t / 2 < 16 := by omega_using [hk, tl]
  have g0 := gather_byte x hk (b := 2 * t) (by omega_using [ht]) jl (par := cbdTau t % 2) (by omega_using [])
    (cg_even k hk t ht)
  have g1 := gather_byte x hk (b := 2 * t + 1) (by omega_using [ht]) jl (par := cbdTau t % 2) (by omega_using [])
    (cg_odd k hk t ht)
  have n16 := nib_lt (vbyte x (lxPos (4 * k + cbdTau t / 2))) (par := cbdTau t % 2)
  generalize nib (vbyte x (lxPos (4 * k + cbdTau t / 2))) (cbdTau t % 2) = n at g0 g1 n16
  have e0 : (vbyte (permV (x &&& tv 2) (shrH x s4V &&& tv 2) (tv (3 + k)) ||| k10V) (2 * t)).toNat = n := by
    rw [vbyte_or', k10_byte _ (by omega_using [ht]), ite_eq_right (by omega_using []), or_zero8, g0]
  have e1 : (vbyte (permV (x &&& tv 2) (shrH x s4V &&& tv 2) (tv (3 + k)) ||| k10V) (2 * t + 1)).toNat =
      n + 16 := by
    rw [vbyte_or', k10_byte _ (by omega_using [ht]), ite_eq_left (by omega_using []),
      VG.PPC64LE.Bytes.toNat_or_16 (by rw [g1]; exact n16), g1]
  rw [look, vhword_bytes _ ht, vbyte_permV _ _ _ (by omega_using [ht]), vbyte_permV _ _ _ (by omega_using [ht]),
    e0, e1, Nat.mod_eq_of_lt (by omega_using [n16]), Nat.mod_eq_of_lt (by omega_using [n16]), ite_eq_left n16,
    ite_eq_right (by omega_using []), Nat.add_sub_cancel, tv_hi n n16, tv_lo n n16]
  exact cbdC_bytes n n16

/-! ## Rows -/

theorem cbdC_lt (n : Nat) : cbdC n < 3329 := by unfold cbdC; omega_using []

/-- Row `r` of the eight a group pair stores: group `r / 2`'s even or odd
halfwords, widened. -/
def rowV (x : BitVec 128) (r : Nat) : BitVec 128 := mulH (r % 2 == 1) (look x (r / 2)) oneV

theorem row_even (x : BitVec 128) (k : Nat) : rowV x (2 * k) = mulH false (look x k) oneV := by
  simp only [rowV, Nat.mul_mod_right, Nat.mul_div_cancel_left k (by decide : 0 < 2)]; rfl

theorem row_odd (x : BitVec 128) (k : Nat) : rowV x (2 * k + 1) = mulH true (look x k) oneV := by
  rw [rowV, show (2 * k + 1) % 2 = 1 by omega_using [], show (2 * k + 1) / 2 = k by omega_using []]; rfl

/-- Word `e` of row `r`: `cbdC` of the nibble of coefficient `4r + (e ^^^ 1)`
of the sixteen bytes' thirty-two. -/
theorem row_word (x : BitVec 128) {r e : Nat} (hr : r < 8) (he : e < 4) :
    (vword (rowV x r) e).toNat =
      cbdC (nib (vbyte x (lxPos ((4 * r + (e ^^^ 1)) / 2))) ((4 * r + (e ^^^ 1)) % 2)) := by
  have hu := xor1_lt he
  have ht := tau_row e he (r % 2) (by omega_using [])
  rw [rowV, mulH, vword_ofVWords _ he]
  have h1 : (2 * e + (r % 2 == 1).toNat) = 2 * e + r % 2 := by
    rcases (by omega_using [] : r % 2 = 0 ∨ r % 2 = 1) with h | h <;> rw [h] <;> rfl
  rw [h1, one_hword _ (by omega_using [he]), look_hword x (by omega_using [hr]) (by omega_using [he]), ht]
  have hc := cbdC_lt (nib (vbyte x (lxPos (4 * (r / 2) + (4 * (r % 2) + (e ^^^ 1)) / 2)))
    ((4 * (r % 2) + (e ^^^ 1)) % 2))
  rw [BitVec.toNat_ofNat, show (1 : BitVec 16).toNat = 1 from rfl, Nat.mul_one, Nat.mod_eq_of_lt (by omega_using [hc]),
    show 4 * (r / 2) + (4 * (r % 2) + (e ^^^ 1)) / 2 = (4 * r + (e ^^^ 1)) / 2 by omega_using [hu],
    show (4 * (r % 2) + (e ^^^ 1)) % 2 = (4 * r + (e ^^^ 1)) % 2 by omega_using [hu]]

/-- A coefficient from its byte: `cbdC` of the nibble is the spec's. -/
theorem cbdC_nib (y : BitVec 8) {par : Nat} (hp : par < 2) :
    cbdC (nib y par) = (cbdX (y.toNat / 16 ^ par) + q - cbdY (y.toNat / 16 ^ par)) % q := by
  have := y.isLt
  rw [q_eq]
  rcases (by omega_using [hp] : par = 0 ∨ par = 1) with rfl | rfl
  · rw [show nib y 0 = y.toNat % 16 from rfl, Nat.pow_zero, Nat.div_one, cbdC, cbdX, cbdY,
      show y.toNat % 16 % 2 = y.toNat % 2 by omega_using [], show y.toNat % 16 / 2 % 2 = y.toNat / 2 % 2 by omega_using [],
      show y.toNat % 16 / 4 % 2 = y.toNat / 4 % 2 by omega_using [],
      show y.toNat % 16 / 8 % 2 = y.toNat / 8 % 2 by omega_using []]
  · rw [show nib y 1 = y.toNat / 16 from rfl, Nat.pow_one, cbdC, cbdX, cbdY]

/-! ## A group and the loop body -/

def cgV (k : Nat) : BitVec 128 := tv (3 + k)

/-- The constants in their registers. -/
structure Consts (s : State) : Prop where
  v0 : s.vpr .v0 = tv 0
  v1 : s.vpr .v1 = tv 1
  v6 : s.vpr .v6 = tv 2
  v2 : s.vpr .v2 = cgV 0
  v3 : s.vpr .v3 = cgV 1
  v4 : s.vpr .v4 = cgV 2
  v5 : s.vpr .v5 = cgV 3
  v7 : s.vpr .v7 = oneV
  v8 : s.vpr .v8 = s4V
  v9 : s.vpr .v9 = k10V

theorem Consts.of_vpr {s s' : State} (h : Consts s)
    (e : ∀ r, r ≠ .v10 → r ≠ .v11 → r ≠ .v12 → r ≠ .v13 → r ≠ .v14 → s'.vpr r = s.vpr r) : Consts s' :=
  ⟨(e _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.v0,
   (e _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.v1,
   (e _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.v6,
   (e _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.v2,
   (e _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.v3,
   (e _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.v4,
   (e _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.v5,
   (e _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.v7,
   (e _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.v8,
   (e _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.v9⟩

theorem Consts.write {s : State} (h : Consts s) (r : Reg) (v : BitVec 64) : Consts (s.write r v) :=
  h.of_vpr fun _ _ _ _ _ _ => rfl

theorem eval_or (v : VReg → BitVec 128) (d n m : VReg) :
    VOp.eval v (.logic .or d n m) = some (d, v n ||| v m) := rfl
theorem eval_and (v : VReg → BitVec 128) (d n m : VReg) :
    VOp.eval v (.logic .and d n m) = some (d, v n &&& v m) := rfl
theorem eval_shr (v : VReg → BitVec 128) (d n m : VReg) :
    VOp.eval v (.shifth true d n m) = some (d, shrH (v n) (v m)) := rfl
theorem eval_mulH (v : VReg → BitVec 128) (o : Bool) (d n m : VReg) :
    VOp.eval v (.mulu o false d n m) = some (d, mulH o (v n) (v m)) := by cases o <;> rfl

/-- What a group does: two rows stored, `v12`–`v14` written. -/
structure GOut (s s' : State) (m : Mem) : Prop where
  mem : s'.mem = m
  gpr : s'.gpr = s.gpr
  vpr : ∀ r, r ≠ .v12 → r ≠ .v13 → r ≠ .v14 → s'.vpr r = s.vpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  lr : s'.lr = s.lr

theorem group_ok {s : State} {x : BitVec 128} {k : Nat} {c : VReg} {ra rb : Reg} (hv : Consts s)
    (h10 : s.vpr .v10 = x &&& tv 2) (h11 : s.vpr .v11 = shrH x s4V &&& tv 2) (hc : s.vpr c = cgV k)
    (oa : InRegions s.wr (s.gpr .r4 + s.gpr ra) 16) (ob : InRegions s.wr (s.gpr .r4 + s.gpr rb) 16) :
    WP isa (.block (cbdGroup c ra rb)) s fun s' => GOut s s'
      ((s.mem.write (s.gpr .r4 + s.gpr ra) 16 (swapDwords (rowV x (2 * k)))).write
        (s.gpr .r4 + s.gpr rb) 16 (swapDwords (rowV x (2 * k + 1)))) := by
  unfold cbdGroup
  refine wp_vop (eval_perm _ _ _ _ _) (wp_vop (eval_or _ _ _ _) (wp_vop (eval_perm _ _ _ _ _)
    (wp_vop (eval_mulH _ _ _ _ _) (wp_vop (eval_mulH _ _ _ _ _) ?_))))
  refine WP.block_cons_iff.2 ⟨_, exec_stxvd2x .v13 .r4 ra _ (by decide) (by simpa only [wr_writeV, gpr_writeV] using oa), ?_⟩
  refine WP.block_cons_iff.2 ⟨_, exec_stxvd2x .v14 .r4 rb _ (by decide) (by simpa only [wr_writeV, gpr_writeV] using ob), ?_⟩
  refine WP.block_nil ⟨?_, rfl, fun r a b c => ?_, rfl, rfl, rfl, rfl⟩
  · have hl : permV (s.vpr .v0) (s.vpr .v1) (permV (s.vpr .v10) (s.vpr .v11) (s.vpr c) ||| s.vpr .v9) = look x k := by
      rw [hv.v0, hv.v1, h10, h11, hc, hv.v9]; rfl
    simp only [vpr_writeV, gpr_writeV, mem_writeV, reduceCtorEq, ite_true, ite_false, hv.v7, hl,
      row_even, row_odd]
  · simp only [vpr_writeV, a, b, c, ite_false]

/-- A group, then the rest of a block. -/
theorem group_then {s : State} {x : BitVec 128} {k : Nat} {c : VReg} {ra rb : Reg} {a b : Addr}
    {rest : List Instr} {Q : State → Prop} (hv : Consts s)
    (h10 : s.vpr .v10 = x &&& tv 2) (h11 : s.vpr .v11 = shrH x s4V &&& tv 2) (hc : s.vpr c = cgV k)
    (ha : s.gpr .r4 + s.gpr ra = a) (hb : s.gpr .r4 + s.gpr rb = b)
    (oa : InRegions s.wr a 16) (ob : InRegions s.wr b 16)
    (hk : ∀ s', Consts s' → s'.vpr .v10 = x &&& tv 2 → s'.vpr .v11 = shrH x s4V &&& tv 2 →
      s'.mem = (s.mem.write a 16 (swapDwords (rowV x (2 * k)))).write b 16 (swapDwords (rowV x (2 * k + 1))) →
      s'.gpr = s.gpr → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → s'.lr = s.lr → WP isa (.block rest) s' Q) :
    WP isa (.block (cbdGroup c ra rb ++ rest)) s Q := by
  subst ha hb
  refine WP.block_append (WP.mono (group_ok hv h10 h11 hc oa ob) fun s' g => hk s'
    (hv.of_vpr fun r _ _ a b c => g.vpr r a b c) ((g.vpr _ (by decide) (by decide) (by decide)).trans h10)
    ((g.vpr _ (by decide) (by decide) (by decide)).trans h11) g.mem g.gpr g.rd g.wr g.sp g.lr)

/-- What the loop body does. -/
structure BOut (s s' : State) (a y : Addr) : Prop where
  cs : Consts s'
  mem : s'.mem = VRows.rows s.mem y (rowV (swapDwords (s.mem.read a 16))) 8
  r3 : s'.gpr .r3 = a + BitVec.ofNat 64 16
  r4 : s'.gpr .r4 = y + BitVec.ofNat 64 128
  r9 : s'.gpr .r9 = s.gpr .r9 - BitVec.ofNat 64 1
  gpr : ∀ r, r ≠ .r3 → r ≠ .r4 → r ≠ .r9 → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  lr : s'.lr = s.lr

theorem body_ok {s : State} {a y : Addr} (hv : Consts s) (h3 : s.gpr .r3 = a) (h4 : s.gpr .r4 = y)
    (h5 : s.gpr .r5 = BitVec.ofNat 64 0) (h6 : s.gpr .r6 = BitVec.ofNat 64 16)
    (h7 : s.gpr .r7 = BitVec.ofNat 64 32) (h8 : s.gpr .r8 = BitVec.ofNat 64 48)
    (hr : InRegions (s.rd ++ s.wr) a 16) (hw : ∀ r < 8, InRegions s.wr (y + BitVec.ofNat 64 (16 * r)) 16) :
    WP isa (.block cbd2Body) s fun s' => BOut s s' a y := by
  unfold cbd2Body
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have ex : s.gpr .r3 + s.gpr .r5 = a := by rw [h3, h5]; exact BitVec.add_zero a
  refine WP.block_cons_iff.2 ⟨_, exec_lxvd2x .v10 .r3 .r5 s (by decide) (by rw [ex]; exact hr), ?_⟩
  refine wp_vop (eval_shr _ _ _ _) (wp_vop (eval_and _ _ _ _) (wp_vop (eval_and _ _ _ _) ?_))
  rw [ex]
  generalize hx : swapDwords (s.mem.read a 16) = x
  refine group_then (k := 0) (x := x) (a := y + BitVec.ofNat 64 (16 * 0)) (b := y + BitVec.ofNat 64 (16 * 1))
    ?_ ?_ ?_ ?_ ?_ ?_ (hw 0 (by decide)) (hw 1 (by decide)) fun s1 c1 v10 v11 m1 g1 rd1 wr1 sp1 lr1 => ?_
  rotate_left 6
  refine group_then (k := 1) c1 v10 v11 c1.v3 (a := y + BitVec.ofNat 64 (16 * 2)) (b := y + BitVec.ofNat 64 (16 * 3))
    (by simp only [g1, gpr_writeV, h4, h7]) (by simp only [g1, gpr_writeV, h4, h8])
    (by rw [wr1]; exact hw 2 (by decide)) (by rw [wr1]; exact hw 3 (by decide))
    fun s2 c2 v10 v11 m2 g2 rd2 wr2 sp2 lr2 => ?_
  refine WP.block_cons_iff.2 ⟨_, exec_addi' (d := .r4) (n := .r4) (imm := 64) (by decide), ?_⟩
  have e4 : (s2.write .r4 (s2.gpr .r4 + BitVec.ofNat 64 64)).gpr .r4 = y + BitVec.ofNat 64 64 := by
    rw [gpr_write_self, g2, g1, gpr_writeV, gpr_writeV, gpr_writeV, gpr_writeV, h4]
  have gw : ∀ r, r ≠ .r4 → (s2.write .r4 (s2.gpr .r4 + BitVec.ofNat 64 64)).gpr r = s.gpr r := fun r hr => by
    rw [gpr_write_of_ne _ _ hr, g2, g1]; rfl
  refine group_then (k := 2) (c2.write _ _) v10 v11 c2.v4 (a := y + BitVec.ofNat 64 (16 * 4)) (b := y + BitVec.ofNat 64 (16 * 5))
    (by rw [e4, gw _ (by decide), h5, ptr_add]) (by rw [e4, gw _ (by decide), h6, ptr_add])
    (by rw [wr_write, wr2, wr1]; exact hw 4 (by decide)) (by rw [wr_write, wr2, wr1]; exact hw 5 (by decide))
    fun s3 c3 v10 v11 m3 g3 rd3 wr3 sp3 lr3 => ?_
  refine group_then (k := 3) c3 v10 v11 c3.v5 (a := y + BitVec.ofNat 64 (16 * 6)) (b := y + BitVec.ofNat 64 (16 * 7))
    (by rw [g3, e4, gw _ (by decide), h7, ptr_add]) (by rw [g3, e4, gw _ (by decide), h8, ptr_add])
    (by rw [wr3, wr_write, wr2, wr1]; exact hw 6 (by decide)) (by rw [wr3, wr_write, wr2, wr1]; exact hw 7 (by decide))
    fun s4 c4 _ _ m4 g4 rd4 wr4 sp4 lr4 => ?_
  refine WP.block_cons_iff.2 ⟨_, exec_addi' (d := .r4) (n := .r4) (imm := 64) (by decide), ?_⟩
  refine WP.block_cons_iff.2 ⟨_, exec_addi' (d := .r3) (n := .r3) (imm := 16) (by decide), ?_⟩
  refine WP.block_cons_iff.2 ⟨_, exec_subi' (d := .r9) (n := .r9) (imm := 1) (by decide), WP.block_nil ⟨((c4.write _ _).write _ _).write _ _, ?_, ?_, ?_, ?_,
    fun r a b c => ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [VRows.rows_eight, mem_write, mem_write, mem_write, m4, m3, mem_write, m2, m1]; simp only [mem_writeV, hx]
  · rw [gpr_write_of_ne _ _ (by decide), gpr_write_self, gpr_write_of_ne _ _ (by decide), g4, g3,
      gw _ (by decide), h3]
  · rw [gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide), gpr_write_self, g4, g3, e4, ptr_add]
  · rw [gpr_write_self, gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide), g4, g3, gw _ (by decide)]
  · rw [gpr_write_of_ne _ _ c, gpr_write_of_ne _ _ a, gpr_write_of_ne _ _ b, g4, g3, gw _ b]
  · simp only [rd_write, rd4, rd3, rd2, rd1, rd_writeV]
  · simp only [wr_write, wr4, wr3, wr2, wr1, wr_writeV]
  · simp only [sp_write, sp4, sp3, sp2, sp1, sp_writeV]
  · simp only [lr_write, lr4, lr3, lr2, lr1, lr_writeV]
  · exact hv.of_vpr fun r a b _ _ _ => by simp only [vpr_writeV, a, b, ite_false]
  · simp only [vpr_writeV, reduceCtorEq, ↓reduceIte, hv.v6]
  · simp only [vpr_writeV, reduceCtorEq, ↓reduceIte, hv.v6, hv.v8]
  · simp only [vpr_writeV, reduceCtorEq, ↓reduceIte, hv.v2]
  · simp only [gpr_writeV, h4, h5]
  · simp only [gpr_writeV, h4, h6]

/-! ## The loop -/

section
variable (s₀ : State)

abbrev B : Addr := s₀.gpr .r3
abbrev F : Addr := s₀.gpr .r4
abbrev inR : Region := ⟨B s₀, 128⟩
abbrev D : Poly := samplePolyCBD 2 (bytesAt s₀.mem (B s₀) 128)

/-- The value stored in coefficient `j`. -/
def out (j : Nat) : BitVec 32 := BitVec.ofNat 32 ((D s₀)[j]!).val

end

structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [inR s₀]
  wr : s₀.wr = [polyRegion (F s₀)]
  disj : (inR s₀).Disjoint (polyRegion (F s₀))
  fitB : (B s₀).toNat + 128 ≤ 2 ^ 64
  fitF : (F s₀).toNat + 1024 ≤ 2 ^ 64

structure Inv (s₀ : State) (i : Nat) (s : State) : Prop where
  r3 : s.gpr .r3 = B s₀ + BitVec.ofNat 64 (16 * i)
  r4 : s.gpr .r4 = F s₀ + BitVec.ofNat 64 (128 * i)
  r5 : s.gpr .r5 = BitVec.ofNat 64 0
  r6 : s.gpr .r6 = BitVec.ofNat 64 16
  r7 : s.gpr .r7 = BitVec.ofNat 64 32
  r8 : s.gpr .r8 = BitVec.ofNat 64 48
  r9 : s.gpr .r9 = BitVec.ofNat 64 (8 - i)
  cs : Consts s
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  lr : s.lr = s₀.lr
  pres : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  frame : Frame [polyRegion (F s₀)] s₀.mem s.mem
  coeff : ∀ j < 256, coeffAt s.mem (F s₀) j = if j < 32 * i then out s₀ j else coeffAt s₀.mem (F s₀) j

/-- A coefficient the body stores from sixteen bytes `x` of the input. -/
theorem row_val {s₀ : State} {x : BitVec 128} {i : Nat} (hi : i < 8)
    (hx : ∀ t < 16, vbyte x (lxPos t) = (bytesAt s₀.mem (B s₀) 128).getD (16 * i + t) 0) {u : Nat} (hu : u < 32) :
    vword (rowV x (u / 4)) ((u % 4) ^^^ 1) = out s₀ (32 * i + u) := by
  have hl := xor1_lt (e := u % 4) (by omega_using [])
  apply BitVec.eq_of_toNat_eq
  have hv := val_lt (D s₀)[32 * i + u]!
  rw [row_word x (by omega_using [hu]) hl, xor1_xor1, show 4 * (u / 4) + u % 4 = u by omega_using [],
    hx _ (by omega_using [hu]), cbdC_nib _ (by omega_using []), out, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := ((D s₀)[32 * i + u]!).val) (b := 2 ^ 32) (by omega_using [hv]), samplePolyCBD2_val _ (by rw [n_eq]; omega_using [hi, hu]), nibble,
    show (32 * i + u) / 2 = 16 * i + u / 2 by omega_using [], show (32 * i + u) % 2 = u % 2 by omega_using []]

theorem step {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < 8) {s : State} (h : Inv s₀ i s) :
    WP isa (.block cbd2Body) s fun s' => Inv s₀ (i + 1) s' ∧ (s'.gpr .r9 != 0) = decide (i + 1 ≠ 8) := by
  have fB := hp.fitB
  have fF := hp.fitF
  have hw : s.wr = [polyRegion (F s₀)] := by rw [h.wr, hp.wr]
  have cb : (inR s₀).Contains (B s₀ + BitVec.ofNat 64 (16 * i)) 16 :=
    Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])
  have cw : ∀ r < 8, (polyRegion (F s₀)).Contains (F s₀ + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 (16 * r)) 16 :=
    fun r hr => by rw [ptr_add]; exact Offset.contains_base _ (by omega_using [hi, hr]) (by omega_using [hi, hr])
  refine WP.mono (body_ok h.cs h.r3 h.r4 h.r5 h.r6 h.r7 h.r8 ?_ ?_) fun s' o => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, o.cs,
    o.rd.trans h.rd, o.wr.trans h.wr, o.sp.trans h.sp, o.lr.trans h.lr, fun r hr => ?_, ?_, ?_⟩, ?_⟩
  · rw [h.rd, h.wr, hp.rd, hp.wr]; exact ⟨_, by simp, cb⟩
  · intro r hr; rw [hw]; exact ⟨_, by simp, cw r hr⟩
  · rw [o.r3]; exact ptr_succ _ 16 i
  · rw [o.r4]; exact ptr_succ _ 128 i
  · rw [o.gpr _ (by decide) (by decide) (by decide), h.r5]
  · rw [o.gpr _ (by decide) (by decide) (by decide), h.r6]
  · rw [o.gpr _ (by decide) (by decide) (by decide), h.r7]
  · rw [o.gpr _ (by decide) (by decide) (by decide), h.r8]
  · rw [o.r9, h.r9, count_sub hi]
  · have : r ≠ .r3 ∧ r ≠ .r4 ∧ r ≠ .r9 := by revert r hr; decide
    rw [o.gpr _ this.1 this.2.1 this.2.2, h.pres r hr]
  · rw [o.mem]
    exact VRows.frame_rows h.frame (List.mem_singleton_self _) _ cw 8 (Nat.le_refl 8)
  · intro j hj
    have hx : ∀ t < 16, vbyte (swapDwords (s.mem.read (B s₀ + BitVec.ofNat 64 (16 * i)) 16)) (lxPos t) =
        (bytesAt s₀.mem (B s₀) 128).getD (16 * i + t) 0 := fun t ht => by
      rw [VRows.vbyte_load _ _ ht, ptr_add, bytesAt_getD _ _ (by omega_using [hi, ht])]
      exact h.frame.bytes (R := inR s₀) (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hp.disj)
        (by show 128 ≤ 2 ^ 64; decide) (show 16 * i + t < 128 by omega_using [hi, ht])
    have ey : F s₀ + BitVec.ofNat 64 (128 * i) = coeffAddr (F s₀) (32 * i) := by
      rw [coeffAddr, show 4 * (32 * i) = 128 * i by omega_using []]
    rw [o.mem, ey, VRows.coeffAt_rows _ _ _ hi hj 8 (Nat.le_refl 8)]
    by_cases h1 : 32 * i ≤ j ∧ j < 32 * i + 4 * 8
    · rw [ite_eq_left h1, ite_eq_left (by omega_using [h1]), row_val hi hx (by omega_using [h1]),
        Nat.add_sub_cancel' h1.1]
    · rw [ite_eq_right h1, h.coeff j hj]
      by_cases h2 : j < 32 * i
      · rw [ite_eq_left h2, ite_eq_left (by omega_using [h2])]
      · rw [ite_eq_right h2, ite_eq_right (by omega_using [h1, h2])]
  · rw [o.r9, h.r9, count_sub hi]; exact count_nz hi (by decide)

/-! ## The constants -/

theorem cbdTbl_length : cbdTbl.length = 14 := rfl

theorem exec_tbl {s : State} {d : VReg} {r : Reg} {i : Nat} (hi : i < 7) (hb : s.gpr .r12 = s.syms cbdSym)
    (hr : s.gpr r = BitVec.ofNat 64 (16 * i)) :
    exec (.lxvd2xTbl d .r12 r cbdSym cbdTbl) s = some (s.writeV d (tv i)) := by
  have hin : (s.gpr r).toNat = 16 * i := by
    rw [hr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [hi])
  simp only [reduceExec]
  rw [ite_eq_left ⟨by decide, hb, by rw [hin]; omega_using [], by rw [hin, cbdTbl_length]; omega_using [hi]⟩,
    hin, show 16 * i / 8 = 2 * i by omega_using []]
  rfl

theorem ld_then {s : State} {d : VReg} {r : Reg} {i : Nat} {rest : List Instr} {Q : State → Prop}
    (hi : i < 7) (hr : r ≠ .r12) (hb : s.gpr .r12 = s.syms cbdSym)
    (k : WP isa (.block rest) ((s.write r (BitVec.ofNat 64 (16 * i))).writeV d (tv i)) Q) :
    WP isa (.block (cbdLd d r i ++ rest)) s Q := by
  unfold cbdLd
  refine WP.block_cons_iff.2 ⟨_, exec_li (by omega_using [hi]), WP.block_cons_iff.2 ⟨_, exec_tbl hi ?_ ?_, k⟩⟩
  · rw [gpr_write_of_ne _ _ (Ne.symm hr)]; exact hb
  · rw [gpr_write_self]

theorem eval_splat (v : VReg → BitVec 128) (d : VReg) (k : Int) (hk : -16 ≤ k ∧ k < 16) :
    VOp.eval v (.splatImm false d k) = some (d, ofVHwords fun _ => BitVec.ofInt 16 k) := by
  rw [VOp.eval, ite_eq_left hk]; rfl

theorem vpr_write (s : State) (r : Reg) (v : BitVec 64) : (s.write r v).vpr = s.vpr := rfl

theorem eval_shl (v : VReg → BitVec 128) (d n m : VReg) :
    VOp.eval v (.shifth false d n m) = some (d, shlH (v n) (v m)) := rfl

theorem head_ok {s₀ : State} : WP isa (.block cbd2Head) s₀ fun s =>
    Consts s ∧ s.gpr .r5 = BitVec.ofNat 64 0 ∧ s.gpr .r6 = BitVec.ofNat 64 16 ∧ s.gpr .r7 = BitVec.ofNat 64 32 ∧
    s.gpr .r8 = BitVec.ofNat 64 48 ∧ s.gpr .r9 = BitVec.ofNat 64 8 ∧
    (∀ r, r ≠ .r0 → r ≠ .r5 → r ≠ .r6 → r ≠ .r7 → r ≠ .r8 → r ≠ .r9 → r ≠ .r12 → s.gpr r = s₀.gpr r) ∧
    s.mem = s₀.mem ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ s.sp = s₀.sp ∧ s.lr = s₀.lr := by
  unfold cbd2Head
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine WP.block_cons_iff.2 ⟨_, exec_mflr, WP.block_cons_iff.2 ⟨_, exec_adrSym (d := .r12) (by decide),
    WP.block_cons_iff.2 ⟨_, exec_mtlr, ?_⟩⟩⟩
  refine ld_then (by decide) (by decide) rfl (ld_then (by decide) (by decide) rfl (ld_then (by decide) (by decide) rfl
    (ld_then (by decide) (by decide) rfl (ld_then (by decide) (by decide) rfl (ld_then (by decide) (by decide) rfl
    (ld_then (by decide) (by decide) rfl ?_))))))
  refine wp_vop (eval_splat _ _ 1 (by decide)) (wp_vop (eval_splat _ _ 4 (by decide)) (wp_vop (eval_shl _ _ _ _) ?_))
  refine WP.block_cons_iff.2 ⟨_, exec_li (imm := 8) (by decide), WP.block_nil ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, fun r h0 h5 h6 h7 h8 h9 h12 => by
      simp only [gpr_writeV, RegUpd.gpr_write, h0, h5, h6, h7, h8, h9, h12, ↓reduceIte],
    rfl, rfl, rfl, rfl, rfl⟩⟩ <;>
    simp only [vpr_writeV, vpr_write, gpr_writeV, RegUpd.gpr_write, reduceCtorEq, ↓reduceIte, cgV, oneV, s4V, k10V]

theorem loop_ok {s₀ : State} (hp : Pre s₀) : WP isa cbd2 s₀ (Inv s₀ 8) := by
  refine WP.seq (WP.mono head_ok fun s ⟨cs, r5, r6, r7, r8, r9, g, m, rd, wr, sp, lr⟩ => ?_)
  refine wp_loop_nz (Inv s₀) (N := 8) (by decide) (fun i hi s h => step hp hi h) (fun _ h => h)
    ⟨?_, ?_, r5, r6, r7, r8, r9, cs, rd, wr, sp, lr, fun r hr => ?_, by rw [m]; exact Frame.refl _ _,
      fun j _ => by rw [m, ite_eq_right (by omega_using [])]⟩
  · rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (BitVec.add_zero _).symm
  · rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (BitVec.add_zero _).symm
  · have : r ≠ .r0 ∧ r ≠ .r5 ∧ r ≠ .r6 ∧ r ≠ .r7 ∧ r ≠ .r8 ∧ r ≠ .r9 ∧ r ≠ .r12 := by revert r hr; decide
    exact g r this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2.1 this.2.2.2.2.2.2

end VG.Proof.MlKem.PPC64LE.Cbd2
