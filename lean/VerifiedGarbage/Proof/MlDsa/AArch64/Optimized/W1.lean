module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.W1
public import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Arith
public import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Trace
public import VerifiedGarbage.Proof.MlDsa.Round.Decompose
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.MlKem.AArch64.Codec16.Lanes
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Basic
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
public import VerifiedGarbage.Proof.MlDsa.HighPackContract
public import VerifiedGarbage.Proof.Framework.AArch64.Taint
import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Contracts
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.W1
public import VerifiedGarbage.Proof.MlDsa.Pack.Bits
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.Framework.CallLay
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentUnpackConst
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.MlKem.AArch64.Cbd16.Lanes
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Proof.MlDsa.Round.Mem
import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.Framework.Block

/-!
# ML-DSA on AArch64: `w₁` rounded and packed

`HighBits` and `UseHint`, with `SimpleBitPack`, of 32 coefficients at a time. The code
(`Impl/MlDsa/AArch64/Optimized/W1.lean`) finds `t = ⌈a/γ₂⌉ - 1` of a coefficient `a`, a byte (`cell`), and
each field is `((t ⊕ h) + 1) >> 1` modulo the number of fields, `h` the hint (`uh`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.W1

open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.W1
open VG.Proof.MlDsa.Round VG.Proof.MlDsa.AArch64.Round
open VG.Proof.MlKem.AArch64.Ntt16 (sqr)

/-- TBL of two registers, from `n`, at the indices `idx`. -/
theorem vbyte_tbl2 {s : State} {n m d : VReg} {i : Nat} (hi : i < 16) {k : Nat} (hk : (vbyte (s.v m) i).toNat = k)
    (hk' : k < 32) :
    vbyte (ofVBytes fun i => if (vbyte (s.v m) i).toNat < 16 * 2 then tableByte s.v n (vbyte (s.v m) i).toNat
      else if false then vbyte (s.v d) i else 0) i =
      if k < 16 then vbyte (s.v n) k else vbyte (s.v n.succ) (k - 16) := by
  rw [vbyte_ofVBytes _ hi, hk, ite_eq_left hk', tableByte]
  by_cases h : k < 16
  · rw [ite_eq_left h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
  · rw [ite_eq_right h, show k / 16 = 1 by omega_using [hk', h], show k % 16 = k - 16 by omega_using [hk', h]]; rfl

private theorem narrowByte (b : BitVec 8) : (b.setWidth 128).setWidth 8 = b := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

/-- UZP selects alternating bytes across the concatenated source registers. -/
theorem uzp1_byte (x y : BitVec 128) {i : Nat} (hi : i < 16) :
    vbyte (VPermOp.eval .uzp1 .b16 x y) i =
      if i < 8 then vbyte x (2*i) else vbyte y (2*(i-8)) := by
  simp only [VPermOp.eval, VArr.lanes, VArr.ofLanes, List.length_map, List.length_range,
    vbyte_ofVBytes _ hi, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  split
  · rw [List.getElem?_append_left (by simp; omega_arith), List.getElem?_map, List.getElem?_range (by omega_arith),
      Option.map_some, Option.getD_some, narrowByte]
  · rw [List.getElem?_append_right (by simp; omega_arith), List.getElem?_map, List.length_map, List.length_range,
      List.getElem?_range (by omega_using [hi]), Option.map_some, Option.getD_some, narrowByte]
    congr 1; omega_using []

theorem uzp2_byte (x y : BitVec 128) {i : Nat} (hi : i < 16) :
    vbyte (VPermOp.eval .uzp2 .b16 x y) i =
      if i < 8 then vbyte x (2*i+1) else vbyte y (2*(i-8)+1) := by
  simp only [VPermOp.eval, VArr.lanes, VArr.ofLanes, List.length_map, List.length_range,
    vbyte_ofVBytes _ hi, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  split
  · rw [List.getElem?_append_left (by simp; omega_arith), List.getElem?_map, List.getElem?_range (by omega_arith),
      Option.map_some, Option.getD_some, narrowByte]
  · rw [List.getElem?_append_right (by simp; omega_arith), List.getElem?_map, List.length_map, List.length_range,
      List.getElem?_range (by omega_using [hi]), Option.map_some, Option.getD_some, narrowByte]
    congr 1; omega_arith

/-- `t` of a coefficient: `⌈a/γ₂⌉ - 1`. -/
def cell (g : Nat) (a : BitVec 32) : BitVec 8 :=
  (sqr ((a - BitVec.ofNat 32 (wK g)).extractLsb' 8 16) (BitVec.ofNat 16 (wM g))).extractLsb' 8 8

theorem mid_toInt {k : Nat} (hk : k ≤ 257) {a : BitVec 32} (ha : a.toNat < q) :
    ((a - BitVec.ofNat 32 k).extractLsb' 8 16).toInt = ((a.toNat : Int) - k) / 256 := by
  have hq : q = 8380417 := rfl
  rw [BitVec.toInt_eq_toNat_cond, BitVec.extractLsb'_toNat, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega_using [hk])]
  generalize a.toNat = x at *
  rw [hq] at ha
  by_cases h : k ≤ x
  · rw [show 2 ^ 32 - k + x = x - k + 2 ^ 32 by omega_using [h, hk], Nat.add_mod_right, Nat.mod_eq_of_lt (a := x - k) (by omega_using [ha]),
      ite_eq_left (by omega_using [ha])]
    omega_using [ha, h]
  · rw [Nat.mod_eq_of_lt (a := 2 ^ 32 - k + x) (by omega_arith), ite_eq_right (by omega_arith)]
    omega_arith

theorem cell_byte {A : Int} {T : Nat} (h : A / 16777216 = (T : Int) - 1) (hT : T ≤ 88) :
    (A / 65536 % 65536).toNat / 256 % 256 = (T + 255) % 256 ∧ T ≤ 88 := by omega_arith

theorem cell_toNat {g : Nat} (hg : IsG g) {a : BitVec 32} (ha : a.toNat < q) :
    (cell g a).toNat = ((a.toNat + g - 1) / g + 255) % 256 ∧ (a.toNat + g - 1) / g ≤ 88 := by
  have hq : q = 8380417 := rfl
  have e := mid_toInt (k := wK g) (by unfold wK; split <;> decide) ha
  rw [cell, BitVec.extractLsb'_toNat, sqr, e, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
  rw [hq] at ha
  generalize a.toNat = x at *
  rcases hg with rfl | rfl
  · show (((2 * (((x : Int) - 257) / 256) * 8200 + 32768) / 65536 % 65536).toNat / 256 % 256 = ((x + 261888 - 1) / 261888 + 255) % 256 ∧
      (x + 261888 - 1) / 261888 ≤ 88)
    generalize hT : (x + 261888 - 1) / 261888 = T
    generalize hA : ((x : Int) - 257) / 256 = m
    have h : (2 * m * 8200 + 32768) / 16777216 = (T : Int) - 1 := by omega_arith
    exact cell_byte h (by omega_arith)
  · show (((2 * (((x : Int) - 1) / 256) * 22550 + 32768) / 65536 % 65536).toNat / 256 % 256 = ((x + 95232 - 1) / 95232 + 255) % 256 ∧
      (x + 95232 - 1) / 95232 ≤ 88)
    generalize hT : (x + 95232 - 1) / 95232 = T
    generalize hA : ((x : Int) - 1) / 256 = m
    have h : (2 * m * 22550 + 32768) / 16777216 = (T : Int) - 1 := by omega_arith
    exact cell_byte h (by omega_arith)

/-- `UseHint`, from `T = ⌈a/γ₂⌉`. -/
def uhT (m : Nat) (b : Bool) (T : Nat) : Nat :=
  (if b then (if T % 2 = 1 then T / 2 + m + 1 else T / 2 + m - 1) else T / 2 + m) % m

theorem useHint_T {g : Nat} (hg : IsG g) (b : Bool) (r : Zq) :
    (useHint g b r).toNat = uhT (hbM g) b ((r.val + g - 1) / g) := by
  have hf : hbF g r.val = (r.val + g - 1) / g / 2 := by rw [hbF, Nat.div_div_eq_div_mul, Nat.mul_comm 2 g]
  have hc : hbF g r.val * (2 * g) < r.val ↔ (r.val + g - 1) / g % 2 = 1 := by
    rw [hf]
    rcases hg with rfl | rfl
    · change (r.val + 261888 - 1) / 261888 / 2 * (2 * 261888) < r.val ↔ (r.val + 261888 - 1) / 261888 % 2 = 1
      omega_arith
    · change (r.val + 95232 - 1) / 95232 / 2 * (2 * 95232) < r.val ↔ (r.val + 95232 - 1) / 95232 % 2 = 1
      omega_arith
  rw [useHint_eq (mem_of_isG hg), Int.toNat_natCast, uhT]
  simp only [hc]
  rw [hf]

theorem field_uhT : ∀ T < 89, ∀ b : Bool,
    (((BitVec.ofNat 8 (T + 255) ^^^ BitVec.ofNat 8 b.toNat) + 1#8) >>> 1).toNat % 16 = uhT 16 b T := by decide

theorem field_uhT' : ∀ T < 89, ∀ b : Bool,
    (((BitVec.ofNat 8 (T + 255) ^^^ BitVec.ofNat 8 b.toNat) + 3#8) >>> 1).toNat < 48 ∧
    ((mod44 0 ++ mod44 1 ++ mod44 2).getD (((BitVec.ofNat 8 (T + 255) ^^^ BitVec.ofNat 8 b.toNat) + 3#8) >>> 1).toNat 0) =
      uhT 44 b T := by decide

open VG.Proof.MlKem.AArch64 (wp_vop wp_ldrq wp_strq wp_strx VUpd VChg)
open VG.Proof.MlKem.AArch64.Ntt16 (vhalf_vword vhalf_ofVHalves vhalf_perm_h8 vhalf_map2)

theorem vbyte_word (x : BitVec 128) (j : Nat) : vbyte x j = (vword x (j / 4)).extractLsb' (8 * (j % 4)) 8 :=
  VG.Proof.MlKem.AArch64.Codec16.vbyte_word x j

theorem vbyte_half (x : BitVec 128) (j : Nat) : vbyte x j = (vhalf x (j / 2)).extractLsb' (8 * (j % 2)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [vbyte, vhalf, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    decide_eq_true (show 8 * (j % 2) + b < 16 by omega_using [hb])]
  exact congrArg _ (by omega_using [])

/-- The word of a coefficient, or of a hint. -/
abbrev W (s : State) (p : Reg) (o i : Nat) : BitVec 32 := s.mem.readW (s.gpr p + BitVec.ofNat 64 (o + 4 * i)) 32

theorem loads_ok {s : State} {p : Reg} {o : Nat} (ho : o % 16 = 0 ∧ o < 4096)
    (hin : ∀ j < 4, InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 (o + 16 * j)) 16) :
    WP isa (.block (loads p o)) s fun t => VChg [.v0, .v1, .v2, .v3] s t ∧ ∀ e < 4,
      vword (t.v .v0) e = W s p o e ∧ vword (t.v .v1) e = W s p o (4 + e) ∧
      vword (t.v .v2) e = W s p o (8 + e) ∧ vword (t.v .v3) e = W s p o (12 + e) := by
  unfold loads
  refine wp_ldrq (by omega_arith) rfl (hin 0 (by decide)) fun s1 u1 => ?_
  refine wp_ldrq (by omega_arith) rfl (by rw [u1.rd, u1.wr, u1.gpr]; exact hin 1 (by decide)) fun s2 u2 => ?_
  refine wp_ldrq (by omega_arith) rfl (by rw [u2.rd, u2.wr, u2.gpr, u1.rd, u1.wr, u1.gpr]; exact hin 2 (by decide)) fun s3 u3 => ?_
  refine wp_ldrq (by omega_arith) rfl
    (by rw [u3.rd, u3.wr, u3.gpr, u2.rd, u2.wr, u2.gpr, u1.rd, u1.wr, u1.gpr]; exact hin 3 (by decide)) fun s4 u4 => ?_
  refine WP.block_nil_iff.mpr ⟨(((u1.chg.trans u2.chg).trans u3.chg).trans u4.chg).mono, fun e he => ?_⟩
  have r (k : Nat) : vword (s.mem.read (s.gpr p + BitVec.ofNat 64 (o + 16 * k)) 16) e = W s p o (4 * k + e) := by
    rw [VG.AArch64.vword_read16 _ _ he, Offset.add_add, W, show o + 16 * k + 4 * e = o + 4 * (4 * k + e) by omega_using []]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [u4.get .v0, u3.get .v0, u2.get .v0, u1.v]; have := r 0; rwa [Nat.mul_zero, Nat.zero_add] at this
  · rw [u4.get .v1, u3.get .v1, u2.v, u1.mem, u1.gpr]; exact r 1
  · rw [u4.get .v2, u3.v, u2.mem, u2.gpr, u1.mem, u1.gpr]; exact r 2
  · rw [u4.v, u3.mem, u3.gpr, u2.mem, u2.gpr, u1.mem, u1.gpr]; exact r 3

/-- `tbl` of two registers at `midIdx`: bytes 1 and 2 of each of their words. -/
theorem mid_tbl {s : State} {n m d : VReg} (hm : ∀ i < 16, (vbyte (s.v m) i).toNat = 2 * i + 1 - i % 2) {e : Nat} (he : e < 8) :
    vhalf (ofVBytes fun i => if (vbyte (s.v m) i).toNat < 16 * 2 then tableByte s.v n (vbyte (s.v m) i).toNat
      else if false then vbyte (s.v d) i else 0) e =
      (if e < 4 then vword (s.v n) e else vword (s.v n.succ) (e - 4)).extractLsb' 8 16 := by
  rw [VG.Proof.MlKem.AArch64.Cbd16.half_bytes]
  rw [vbyte_tbl2 (by omega_using [he]) (hm (2 * e + 1) (by omega_using [he])) (by omega_using [he]),
    vbyte_tbl2 (by omega_using [he]) (hm (2 * e) (by omega_using [he])) (by omega_using [he])]
  have k (w : BitVec 32) : w.extractLsb' 16 8 ++ w.extractLsb' 8 8 = w.extractLsb' 8 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
    by_cases h : b < 8
    · simp only [h, ite_true, decide_true, Bool.true_and]
    · simp only [h, ite_false, decide_eq_true (show b - 8 < 8 by omega_using [hb, h]), Bool.true_and]
      exact congrArg _ (by omega_using [h])
  rw [← k]
  by_cases h : e < 4
  · simp only [ite_eq_left h, ite_eq_left (show 2 * (2 * e + 1) + 1 - (2 * e + 1) % 2 < 16 by omega_arith),
      ite_eq_left (show 2 * (2 * e) + 1 - (2 * e) % 2 < 16 by omega_arith)]
    rw [vbyte_word, vbyte_word]
    rw [show (2 * (2 * e + 1) + 1 - (2 * e + 1) % 2) / 4 = e by omega_arith, show (2 * (2 * e) + 1 - (2 * e) % 2) / 4 = e by omega_arith,
      show (2 * (2 * e + 1) + 1 - (2 * e + 1) % 2) % 4 = 2 by omega_arith, show (2 * (2 * e) + 1 - (2 * e) % 2) % 4 = 1 by omega_arith]
  · simp only [ite_eq_right h, ite_eq_right (show ¬ 2 * (2 * e + 1) + 1 - (2 * e + 1) % 2 < 16 by omega_arith),
      ite_eq_right (show ¬ 2 * (2 * e) + 1 - (2 * e) % 2 < 16 by omega_arith)]
    rw [vbyte_word, vbyte_word]
    rw [show (2 * (2 * e + 1) + 1 - (2 * e + 1) % 2 - 16) / 4 = e - 4 by omega_arith,
      show (2 * (2 * e) + 1 - (2 * e) % 2 - 16) / 4 = e - 4 by omega_arith,
      show (2 * (2 * e + 1) + 1 - (2 * e + 1) % 2 - 16) % 4 = 2 by omega_arith, show (2 * (2 * e) + 1 - (2 * e) % 2 - 16) % 4 = 1 by omega_arith]

/-- `sqrdmulh` by a constant. -/
theorem mulH_eval {s : State} {d n m : VReg} {c : BitVec 16} (hm : ∀ e < 8, vhalf (s.v m) e = c) (hc : c ≠ 0x8000#16) :
    (VOp.mulH .sqrdmulh d n m).eval s = some (d, ofVHalves fun e => sqr (vhalf (s.v n) e) (vhalf (s.v m) e)) := by
  have h (a b : BitVec 16) (hb : b ≠ 0x8000#16) : VMulHOp.sqrdmulh.lane 0 a b = some (sqr a b) := by
    simp only [VMulHOp.lane, sqdmulhHLane, hb, and_false, ite_false, ite_true, sqr]
  have h' : ∀ e < 8, VMulHOp.sqrdmulh.lane (vhalf (s.v d) e) (vhalf (s.v n) e) (vhalf (s.v m) e) =
      some (sqr (vhalf (s.v n) e) (vhalf (s.v m) e)) := fun e he => h _ _ (by rw [hm e he]; exact hc)
  simp only [VOp.eval]
  rw [ite_eq_left (List.all_eq_true.mpr fun e he => by rw [h' e (List.mem_range.mp he)]; rfl)]
  refine congrArg (fun x => some (d, x)) ?_
  apply VG.Proof.MlKem.AArch64.Ntt16.vhalf_ext
  intro e he
  rw [vhalf_ofVHalves _ he, vhalf_ofVHalves _ he, h' e he]
  rfl


/-- The constants. -/
structure C (g : Nat) (s : State) : Prop where
  k : ∀ e < 4, vword (s.v .v16) e = BitVec.ofNat 32 (wK g)
  mid : ∀ i < 16, (vbyte (s.v .v17) i).toNat = 2 * i + 1 - i % 2
  m : ∀ e < 8, vhalf (s.v .v18) e = BitVec.ofNat 16 (wM g)
  a : ∀ i < 16, vbyte (s.v .v19) i = BitVec.ofNat 8 (if g = VG.Impl.MlDsa.AArch64.Round.g32 then 1 else 3)
  t : g = 95232 → ∀ i < 48, (tableByte s.v .v20 i).toNat = (mod44 0 ++ mod44 1 ++ mod44 2).getD i 0
  low : g = 95232 → ∀ i < 16, (vbyte (s.v .v23) i).toNat = 4 * (i / 3) + i % 3
  rest : g = 95232 → ∀ i < 16, (vbyte (s.v .v24) i).toNat = if i < 8 then 4 * ((i + 4) / 3) + (i + 4) % 3 else 255

theorem C.of {g : Nat} {s s' : State} (h : C g s)
    (hv : ∀ r ∈ ([.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24] : List VReg), s'.v r = s.v r) : C g s' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨h16, h17, h18, h19, h20, h21, h22, h23, h24⟩ := hv
  refine ⟨by rw [h16]; exact h.k, by rw [h17]; exact h.mid, by rw [h18]; exact h.m, by rw [h19]; exact h.a, fun hg i hi => ?_,
    by rw [h23]; exact h.low, by rw [h24]; exact h.rest⟩
  rw [← h.t hg i hi]
  unfold tableByte
  rcases (show i / 16 = 0 ∨ i / 16 = 1 ∨ i / 16 = 2 by omega_using [hi]) with e | e | e <;> rw [e]
  · exact congrArg (fun x => (vbyte x (i % 16)).toNat) h20
  · exact congrArg (fun x => (vbyte x (i % 16)).toNat) h21
  · exact congrArg (fun x => (vbyte x (i % 16)).toNat) h22

theorem wM_ne {g : Nat} : BitVec.ofNat 16 (wM g) ≠ 0x8000#16 := by unfold wM; split <;> decide

theorem cells_ok {g : Nat} {s : State} (hc : C g s) (x : VReg) {o : Nat}
    (ho : o % 16 = 0 ∧ o < 4096) (hin : ∀ j < 4, InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (o + 16 * j)) 16) :
    WP isa (.block (cells x o)) s fun t => VChg [.v0, .v1, .v2, .v3, x] s t ∧
      ∀ i < 16, vbyte (t.v x) i = cell g (W s .x0 o i) := by
  unfold cells
  rw [WP.block_append_iff]
  refine WP.mono (loads_ok ho hin) fun a ⟨ca, ha⟩ => ?_
  have k16 := ca.get .v16
  have k17 := ca.get .v17
  have k18 := ca.get .v18
  refine wp_vop rfl fun s1 u1 => wp_vop rfl fun s2 u2 => wp_vop rfl fun s3 u3 => wp_vop rfl fun s4 u4 => ?_
  have sb (e : Nat) (he : e < 4) (y : BitVec 128) (w : BitVec 32) (hy : vword y e = w) (z : BitVec 128) (hz : z = s.v .v16) :
      vword (VArr.s4.map2 (fun _ x y => x - y) y z) e = w - BitVec.ofNat 32 (wK g) := by
    rw [vword_map2 _ _ _ he, hy, hz, hc.k e he]
  have V0 (e : Nat) (he : e < 4) : vword (s4.v .v0) e = W s .x0 o e - BitVec.ofNat 32 (wK g) := by
    rw [u4.get .v0, u3.get .v0, u2.get .v0, u1.v]; exact sb e he _ _ (ha e he).1 _ k16
  have V1 (e : Nat) (he : e < 4) : vword (s4.v .v1) e = W s .x0 o (4 + e) - BitVec.ofNat 32 (wK g) := by
    rw [u4.get .v1, u3.get .v1, u2.v, u1.get .v1, u1.get .v16]; exact sb e he _ _ (ha e he).2.1 _ k16
  have V2 (e : Nat) (he : e < 4) : vword (s4.v .v2) e = W s .x0 o (8 + e) - BitVec.ofNat 32 (wK g) := by
    rw [u4.get .v2, u3.v, u2.get .v2, u2.get .v16, u1.get .v2, u1.get .v16]; exact sb e he _ _ (ha e he).2.2.1 _ k16
  have V3 (e : Nat) (he : e < 4) : vword (s4.v .v3) e = W s .x0 o (12 + e) - BitVec.ofNat 32 (wK g) := by
    rw [u4.v, u3.get .v3, u3.get .v16, u2.get .v3, u2.get .v16, u1.get .v3, u1.get .v16]
    exact sb e he _ _ (ha e he).2.2.2 _ k16
  have m4 : ∀ i < 16, (vbyte (s4.v .v17) i).toNat = 2 * i + 1 - i % 2 := by
    rw [u4.get .v17, u3.get .v17, u2.get .v17, u1.get .v17, k17]; exact hc.mid
  refine wp_vop rfl fun s5 u5 => wp_vop rfl fun s6 u6 => ?_
  have m6 : ∀ e < 8, vhalf (s6.v .v18) e = BitVec.ofNat 16 (wM g) := by
    rw [u6.get .v18, u5.get .v18, u4.get .v18, u3.get .v18, u2.get .v18, u1.get .v18, k18]; exact hc.m
  refine wp_vop (mulH_eval m6 wM_ne) fun s7 u7 => ?_
  refine wp_vop (mulH_eval (by rw [u7.get .v18]; exact m6) wM_ne) fun s8 u8 => wp_vop rfl fun s9 u9 => ?_
  refine WP.block_nil_iff.mpr ⟨?_, fun i hi => ?_⟩
  · refine (ca.trans (u1.chg.trans (u2.chg.trans (u3.chg.trans (u4.chg.trans (u5.chg.trans (u6.chg.trans
      (u7.chg.trans (u8.chg.trans u9.chg))))))))).mono fun r hr => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  · have hh (e : Nat) (he : e < 8) : vhalf (s8.v .v0) e = sqr ((W s .x0 o e - BitVec.ofNat 32 (wK g)).extractLsb' 8 16) (BitVec.ofNat 16 (wM g)) ∧
        vhalf (s8.v .v2) e = sqr ((W s .x0 o (8 + e) - BitVec.ofNat 32 (wK g)).extractLsb' 8 16) (BitVec.ofNat 16 (wM g)) := by
      rw [u8.get .v0, u7.v, u8.v, vhalf_ofVHalves _ he, vhalf_ofVHalves _ he, u7.get .v2, u7.get .v18, m6 e he, u6.get .v0, u5.v, u6.v,
        mid_tbl m4 he, mid_tbl (by rw [u5.get .v17]; exact m4) he]
      refine ⟨congrArg (fun w => sqr (BitVec.extractLsb' 8 16 w) _) ?_, congrArg (fun w => sqr (BitVec.extractLsb' 8 16 w) _) ?_⟩
      · by_cases h : e < 4
        · rw [ite_eq_left h, V0 e h]
        · rw [ite_eq_right h]; refine (V1 (e - 4) (by omega_using [he, h])).trans ?_; rw [show 4 + (e - 4) = e by omega_using [h]]
      · rw [u5.get .v2]
        by_cases h : e < 4
        · rw [ite_eq_left h, V2 e h]
        · rw [ite_eq_right h]; refine (congrArg (vword · (e - 4)) (u5.get .v3)).trans ((V3 (e - 4) (by omega_using [he, h])).trans ?_)
          rw [show 12 + (e - 4) = 8 + e by omega_using [h]]
    rw [u9.v, uzp2_byte _ _ hi, cell]
    by_cases h : i < 8
    · rw [ite_eq_left h, vbyte_half, show (2 * i + 1) / 2 = i by omega_using [], show (2 * i + 1) % 2 = 1 by omega_using [], (hh i h).1]
    · rw [ite_eq_right h, vbyte_half, show (2 * (i - 8) + 1) / 2 = i - 8 by omega_using [], show (2 * (i - 8) + 1) % 2 = 1 by omega_using [],
        (hh (i - 8) (by omega_using [hi, h])).2, show 8 + (i - 8) = i by omega_using [h]]

/-- The hint of a coefficient: the low byte of its word. -/
theorem hints_ok {s : State} {x : VReg} (hx : x ∉ ([.v0, .v1, .v2, .v3] : List VReg)) {o : Nat}
    (ho : o % 16 = 0 ∧ o < 4096) (hin : ∀ j < 4, InRegions (s.rd ++ s.wr) (s.gpr .x4 + BitVec.ofNat 64 (o + 16 * j)) 16) :
    WP isa (.block (hints x o)) s fun t => VChg [.v0, .v1, .v2, .v3, x] s t ∧
      ∀ i < 16, vbyte (t.v x) i = vbyte (s.v x) i ^^^ (W s .x4 o i).setWidth 8 := by
  unfold hints
  rw [WP.block_append_iff]
  refine WP.mono (loads_ok ho hin) fun a ⟨ca, ha⟩ => ?_
  refine wp_vop rfl fun s1 u1 => wp_vop rfl fun s2 u2 => wp_vop rfl fun s3 u3 => wp_vop rfl fun s4 u4 => ?_
  refine WP.block_nil_iff.mpr ⟨?_, fun i hi => ?_⟩
  · refine (ca.trans (u1.chg.trans (u2.chg.trans (u3.chg.trans u4.chg)))).mono fun r hr => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h | h | h | h | h <;> simp [h]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    have lo (w : BitVec 128) (k : Nat) : vbyte w (4 * k) = (vword w k).setWidth 8 := by
      rw [vbyte_word, show 4 * k / 4 = k by omega_using [], show 4 * k % 4 = 0 by omega_using []]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]
    have ub (p q : BitVec 128) (k : Nat) (hk : k < 8) : vbyte (VPermOp.eval .uzp1 .h8 p q) (2 * k) =
        if k < 4 then (vword p k).setWidth 8 else (vword q (k - 4)).setWidth 8 := by
      rw [vbyte_half, show 2 * k / 2 = k by omega_using [], show 2 * k % 2 = 0 by omega_using [], vhalf_perm_h8 _ _ _ hk]
      by_cases h : k < 4
      · simp only [ite_eq_left h]
        rw [← lo, vbyte_half, show 4 * k / 2 = 2 * k by omega_using [], show 4 * k % 2 = 0 by omega_using []]
      · simp only [ite_eq_right h]
        rw [← lo, vbyte_half, show 4 * (k - 4) / 2 = 2 * k - 8 by omega_using [], show 4 * (k - 4) % 2 = 0 by omega_using []]
    rw [u4.v]
    have xo (p q : BitVec 128) : vbyte (p ^^^ q) i = vbyte p i ^^^ vbyte q i := by simp only [vbyte, BitVec.extractLsb'_xor]
    show vbyte (s3.v x ^^^ s3.v .v0) i = _
    rw [xo, u3.other _ hx.1, u2.other _ hx.2.2.1, u1.other _ hx.1, ca.v _ (by simp [hx]), u3.v]
    refine congrArg _ ?_
    rw [uzp1_byte _ _ hi, u2.get .v0, u1.v, u2.v, u1.get .v2, u1.get .v3]
    by_cases h : i < 8
    · rw [ite_eq_left h, ub _ _ _ h]
      by_cases h' : i < 4
      · rw [ite_eq_left h', (ha i h').1]
      · rw [ite_eq_right h', (ha (i - 4) (by omega_using [h, h'])).2.1, show 4 + (i - 4) = i by omega_using [h']]
    · rw [ite_eq_right h, ub _ _ _ (by omega_using [hi, h])]
      by_cases h' : i - 8 < 4
      · rw [ite_eq_left h', (ha (i - 8) h').2.2.1, show 8 + (i - 8) = i by omega_using [h]]
      · rw [ite_eq_right h', (ha (i - 8 - 4) (by omega_using [hi, h, h'])).2.2.2, show 12 + (i - 8 - 4) = i by omega_using [h']]

/-- `SLI`: the low bits of `a`, and `b` above them. -/
theorem sli_toNat {w k : Nat} (hk : k ≤ w) (a b : BitVec w) :
    (VShiftOp.sli.eval k w a b).toNat = a.toNat % 2 ^ k + 2 ^ k * (b.toNat % 2 ^ (w - k)) := by
  have h : a &&& ~~~(BitVec.allOnes w <<< k) = (a.setWidth k).setWidth w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_setWidth, hi,
      decide_true, Bool.true_and]
    by_cases h : i < k
    · simp [h]
    · simp [h, show i - k < w by omega_using [hi]]
  have hp : 2 ^ k * 2 ^ (w - k) = 2 ^ w := by rw [← Nat.pow_add, Nat.add_sub_cancel' hk]
  have hl : a.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hw : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hk
  simp only [VShiftOp.eval]
  rw [h, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (a := a.toNat % 2 ^ k) (Nat.lt_of_lt_of_le hl hw), Nat.mul_comm b.toNat, ← hp, Nat.mul_mod_mul_left, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt hl, Nat.add_comm]

theorem half_toNat (x : BitVec 128) (k : Nat) : (vhalf x k).toNat = (vbyte x (2 * k)).toNat + 256 * (vbyte x (2 * k + 1)).toNat := by
  have h := (vbyte x (2 * k)).isLt
  rw [VG.Proof.MlKem.AArch64.Cbd16.half_bytes, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 8),
    ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

theorem word_toNat (x : BitVec 128) (k : Nat) : (vword x k).toNat = (vhalf x (2 * k)).toNat + 65536 * (vhalf x (2 * k + 1)).toNat := by
  have h := (vhalf x (2 * k)).isLt
  rw [VG.Proof.MlKem.AArch64.Ntt16.vword_halves, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 16),
    ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

/-- `UseHint` of a coefficient. -/
abbrev uh (g : Nat) (b : Bool) (a : BitVec 32) : Nat := uhT (hbM g) b ((a.toNat + g - 1) / g)

theorem field32 (b : Bool) {a : BitVec 32} (ha : a.toNat < q) :
    (((cell 261888 a ^^^ BitVec.ofNat 8 b.toNat) + 1#8) >>> 1).toNat % 16 = uh 261888 b a := by
  obtain ⟨e, hT⟩ := cell_toNat (.inl rfl) ha
  rw [show cell 261888 a = BitVec.ofNat 8 ((a.toNat + 261888 - 1) / 261888 + 255) from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact e)]
  exact field_uhT _ (by exact Nat.lt_succ_of_le hT) b

theorem field88 (b : Bool) {a : BitVec 32} (ha : a.toNat < q) :
    (((cell 95232 a ^^^ BitVec.ofNat 8 b.toNat) + 3#8) >>> 1).toNat < 48 ∧
    (mod44 0 ++ mod44 1 ++ mod44 2).getD (((cell 95232 a ^^^ BitVec.ofNat 8 b.toNat) + 3#8) >>> 1).toNat 0 = uh 95232 b a := by
  obtain ⟨e, hT⟩ := cell_toNat (.inr rfl) ha
  rw [show cell 95232 a = BitVec.ofNat 8 ((a.toNat + 95232 - 1) / 95232 + 255) from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact e)]
  exact field_uhT' _ (by exact Nat.lt_succ_of_le hT) b

/-- What `join` leaves of 16 fields `Y`. -/
def Joined (g : Nat) (x : BitVec 128) (Y : Nat → Nat) : Prop :=
  if g = 261888 then ∀ i < 16, (vbyte x i).toNat % 16 = Y i
  else ∀ e < 4, (vword x e).toNat = Y (4 * e) + 2 ^ 6 * Y (4 * e + 1) + 2 ^ 12 * (Y (4 * e + 2) + 2 ^ 6 * Y (4 * e + 3))

theorem rnd_ok {g : Nat} {s : State} (hc : C g s) {x : VReg} {B : Nat → BitVec 8} (hB : ∀ i < 16, vbyte (s.v x) i = B i) {is : List Instr}
    {Q : State → Prop}
    (k : ∀ t, VChg [x] s t → (∀ i < 16, vbyte (t.v x) i = (B i + BitVec.ofNat 8 (if g = VG.Impl.MlDsa.AArch64.Round.g32 then 1 else 3)) >>> 1) →
      WP isa (.block is) t Q) :
    WP isa (.block ((([.vop (.add .b16 x x .v19), .vop (.shift .ushr .b16 x x 1)] : List Instr)) ++ is)) s Q := by
  refine wp_vop rfl fun s1 u1 => wp_vop rfl fun s2 u2 => k _ ((u1.chg.trans u2.chg).mono (by simp)) fun i hi => ?_
  rw [u2.v]
  simp only [VArr.map2]
  rw [vbyte_ofVBytes _ hi, u1.v]
  simp only [VArr.map2]
  rw [vbyte_ofVBytes _ hi, hB i hi, hc.a i hi]
  rfl

theorem uh_lt (b : Bool) (a : BitVec 32) : uh 95232 b a < 44 := Nat.mod_lt _ (by decide)

theorem join_arith {a b c d : Nat} (ha : a < 44) (hb : b < 44) (hc : c < 44) (hd : d < 44) :
    (a + 64 * b + 65536 * (c + 64 * d)) % 2 ^ 12 + 2 ^ 12 * ((c + 64 * d) % 2 ^ (32 - 12)) = a + 2 ^ 6 * b + 2 ^ 12 * (c + 2 ^ 6 * d) := by
  omega_arith

/-- The fields of 16 coefficients, from their cells and hints. -/
theorem join_ok {g : Nat} (hg : IsG g) {s : State} (hc : C g s) {x : VReg} (hx : x = .v4 ∨ x = .v5) {a : Nat → BitVec 32} {b : Nat → Bool}
    (ha : ∀ i < 16, (a i).toNat < q) (hB : ∀ i < 16, vbyte (s.v x) i = cell g (a i) ^^^ BitVec.ofNat 8 (b i).toNat) :
    WP isa (.block (join g x)) s fun t => VChg [.v0, x] s t ∧ Joined g (t.v x) fun i => uh g (b i) (a i) := by
  refine rnd_ok hc hB fun s1 u1 h1 => ?_
  rcases hg with rfl | rfl
  · exact WP.block_nil_iff.mpr ⟨u1.mono (by simp), fun i hi => by rw [h1 i hi]; exact field32 (b i) (ha i hi)⟩
  · have tb : C 95232 s1 := hc.of fun r hr => u1.v r (by rcases hx with rfl | rfl <;> revert hr <;> revert r <;> decide)
    refine wp_vop rfl fun s2 u2 => ?_
    have h2 (i : Nat) (hi : i < 16) : (vbyte (s2.v x) i).toNat = uh 95232 (b i) (a i) := by
      rw [u2.v, vbyte_ofVBytes _ hi, h1 i hi]
      obtain ⟨hl, he⟩ := field88 (b i) (ha i hi)
      exact (congrArg BitVec.toNat (ite_eq_left hl)).trans ((tb.t rfl _ hl).trans he)
    have Yl (i : Nat) : uh 95232 (b i) (a i) < 44 := uh_lt _ _
    refine wp_vop rfl fun s3 u3 => wp_vop rfl fun s4 u4 => wp_vop rfl fun s5 u5 => wp_vop rfl fun s6 u6 => ?_
    have x0 : x ≠ .v0 := by rcases hx with rfl | rfl <;> decide
    refine WP.block_nil_iff.mpr ⟨?_, fun e he => ?_⟩
    · refine (u1.trans (u2.chg.trans (u3.chg.trans (u4.chg.trans (u5.chg.trans u6.chg))))).mono fun r hr => ?_
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h | h | h | h | h | h <;> simp [h]
    · have h4 (k : Nat) (hk : k < 8) : (vhalf (s4.v x) k).toNat = uh 95232 (b (2 * k)) (a (2 * k)) + 64 * uh 95232 (b (2 * k + 1)) (a (2 * k + 1)) := by
        have e2 := half_toNat (s2.v x) k
        rw [h2 (2 * k) (by omega_using [hk]), h2 (2 * k + 1) (by omega_using [hk])] at e2
        have e3 : (vhalf (s3.v .v0) k).toNat = uh 95232 (b (2 * k + 1)) (a (2 * k + 1)) := by
          rw [u3.v, vhalf_map2 _ _ _ hk]
          simp only [VShiftOp.eval]
          rw [BitVec.toNat_ushiftRight, e2, Nat.shiftRight_eq_div_pow]
          have := Yl (2 * k)
          omega_arith
        have := Yl (2 * k + 1)
        have := Yl (2 * k)
        rw [u4.v, vhalf_map2 _ _ _ hk, sli_toNat (by decide), e3, u3.other _ x0, e2]
        omega_arith
      have l0 := Yl (4 * e)
      have l1 := Yl (4 * e + 1)
      have l2 := Yl (4 * e + 2)
      have l3 := Yl (4 * e + 3)
      have e4 := word_toNat (s4.v x) e
      rw [h4 (2 * e) (by omega_using [he]), h4 (2 * e + 1) (by omega_using [he]), show 2 * (2 * e) = 4 * e by omega_using [],
        show 2 * (2 * e + 1) = 4 * e + 2 by omega_using [], show 4 * e + 2 + 1 = 4 * e + 3 by omega_using []] at e4
      have e5 : (vword (s5.v .v0) e).toNat = uh 95232 (b (4 * e + 2)) (a (4 * e + 2)) + 64 * uh 95232 (b (4 * e + 3)) (a (4 * e + 3)) := by
        rw [u5.v, vword_map2 _ _ _ he]
        simp only [VShiftOp.eval]
        rw [BitVec.toNat_ushiftRight, e4, Nat.shiftRight_eq_div_pow]
        omega_arith
      rw [u6.v, vword_map2 _ _ _ he, sli_toNat (by decide), e5, u5.other _ x0, e4]
      exact (join_arith (uh_lt _ _) (uh_lt _ _) (uh_lt _ _) (uh_lt _ _))

/-- The fields of 16 coefficients at `x0 + o`, with their hints at `x4 + o`. -/
theorem half_ok {g : Nat} (hg : IsG g) {u : Bool} {s : State} (hc : C g s) {x : VReg} (hx : x = .v4 ∨ x = .v5) {o : Nat}
    (ho : o % 16 = 0 ∧ o < 4096) (hin : ∀ j < 4, InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (o + 16 * j)) 16)
    (hih : u = true → ∀ j < 4, InRegions (s.rd ++ s.wr) (s.gpr .x4 + BitVec.ofNat 64 (o + 16 * j)) 16) {b : Nat → Bool}
    (ha : ∀ i < 16, (W s .x0 o i).toNat < q)
    (hb : ∀ i < 16, if u then W s .x4 o i = BitVec.ofNat 32 (b i).toNat else b i = false) :
    WP isa (.block (half u g x o)) s fun t => VChg [.v0, .v1, .v2, .v3, x] s t ∧
      Joined g (t.v x) fun i => uh g (b i) (W s .x0 o i) := by
  have hx' : x ∉ ([.v0, .v1, .v2, .v3] : List VReg) := by rcases hx with rfl | rfl <;> decide
  have kc {s' : State} (h : VChg [.v0, .v1, .v2, .v3, x] s s') : C g s' := hc.of fun r hr => h.v r (by
    rcases hx with rfl | rfl <;> revert hr <;> revert r <;> decide)
  have sub {rs : List VReg} (h : ∀ r ∈ rs, r ∈ ([.v0, .v1, .v2, .v3, x] : List VReg)) : ∀ r ∈ ([.v0, .v1, .v2, .v3, x] : List VReg) ++ rs,
      r ∈ ([.v0, .v1, .v2, .v3, x] : List VReg) := fun r hr => (List.mem_append.mp hr).elim id (h r)
  unfold half
  rw [WP.block_append_iff]
  refine WP.mono (cells_ok hc x ho hin) fun s1 ⟨c1, h1⟩ => ?_
  rw [WP.block_append_iff]
  have mid : WP isa (.block (if u then hints x o else [])) s1 fun s2 => VChg [.v0, .v1, .v2, .v3, x] s s2 ∧
      ∀ i < 16, vbyte (s2.v x) i = cell g (W s .x0 o i) ^^^ BitVec.ofNat 8 (b i).toNat := by
    cases u with
    | false =>
      refine WP.block_nil_iff.mpr ⟨c1, fun i hi => ?_⟩
      rw [h1 i hi, show b i = false from hb i hi]
      exact (BitVec.xor_zero).symm
    | true =>
      refine WP.mono (hints_ok hx' ho (by rw [c1.gpr, c1.rd, c1.wr]; exact hih rfl)) fun s2 ⟨c2, h2⟩ =>
        ⟨(c1.trans c2).mono (sub fun _ h => h), fun i hi => ?_⟩
      rw [h2 i hi, h1 i hi]
      refine congrArg _ ?_
      have e : W s .x4 o i = BitVec.ofNat 32 (b i).toNat := hb i hi
      rw [W, c1.mem, c1.gpr]
      exact (congrArg _ e).trans (by cases b i <;> rfl)
  refine WP.mono mid fun s2 ⟨c2, h2⟩ => ?_
  exact WP.mono (join_ok hg (kc c2) hx ha h2) fun t ⟨c3, h3⟩ => ⟨(c2.trans c3).mono (sub (by simp)), h3⟩

/-- `w`: the bits of a field. -/
abbrev wd (g : Nat) : Nat := if g = 261888 then 4 else 6

/-- Byte `i` of the fields `Y`. -/
def outByte (g : Nat) (Y : Nat → Nat) (i : Nat) : Nat :=
  if g = 261888 then Y (2 * i) + 16 * Y (2 * i + 1)
  else (Y (4 * (i / 3)) + 2 ^ 6 * Y (4 * (i / 3) + 1) + 2 ^ 12 * (Y (4 * (i / 3) + 2) + 2 ^ 6 * Y (4 * (i / 3) + 3))) / 2 ^ (8 * (i % 3)) % 256

theorem write_at (m : Mem) (p : Addr) {n i : Nat} (v : BitVec (8 * n)) (hi : i < n) (hn : n < 2 ^ 64) :
    m.write p n v (p + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  have e : (p + BitVec.ofNat 64 i - p).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi hn)]
  simp only [Mem.write, e, hi, ite_true]

/-- What `put` changes. -/
structure Put (g : Nat) (Y : Nat → Nat) (s t : State) : Prop where
  gpr : ∀ r, r ≠ .x9 → t.gpr r = s.gpr r
  v : ∀ r, r ∉ ([.v0, .v1] : List VReg) → t.v r = s.v r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  frame : Frame [⟨s.gpr .x1, 4 * wd g⟩] s.mem t.mem
  out : ∀ i < 4 * wd g, t.mem (s.gpr .x1 + BitVec.ofNat 64 i) = BitVec.ofNat 8 (outByte g Y i)

theorem byte_toNat (x : BitVec 128) (k : Nat) : (vbyte x k).toNat = (vword x (k / 4)).toNat / 2 ^ (8 * (k % 4)) % 256 := by
  rw [vbyte_word, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem put_ok {g : Nat} (hg : IsG g) {s : State} (hc : C g s) {Y : Nat → Nat}
    (h4 : Joined g (s.v .v4) Y) (h5 : Joined g (s.v .v5) fun i => Y (16 + i)) (hw : InRegions s.wr (s.gpr .x1) 16)
    (hw' : g = 95232 → InRegions s.wr (s.gpr .x1 + BitVec.ofNat 64 16) 8) :
    WP isa (.block (put g)) s (Put g Y s) := by
  have hz : s.gpr .x1 + BitVec.ofNat 64 0 = s.gpr .x1 := BitVec.add_zero _
  rcases hg with rfl | rfl
  · refine wp_vop rfl fun s1 u1 => wp_vop rfl fun s2 u2 => wp_vop rfl fun s3 u3 => ?_
    refine wp_strq (a := s.gpr .x1) (by decide) (by rw [u3.gpr, u2.gpr, u1.gpr]; exact hz)
      (by rw [u3.wr, u2.wr, u1.wr]; exact hw) fun t ht => ?_
    refine WP.block_nil_iff.mpr ⟨fun r _ => by rw [ht.gpr, u3.gpr, u2.gpr, u1.gpr], fun r hr => ?_, by rw [ht.rd, u3.rd, u2.rd, u1.rd],
      by rw [ht.wr, u3.wr, u2.wr, u1.wr], ?_, fun i hi => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [ht.v, u3.other _ hr.1, u2.other _ hr.2, u1.other _ hr.1]
    · rw [ht.mem, u3.mem, u2.mem, u1.mem]
      exact (Frame.refl _ _).write (List.mem_singleton_self _) _ (Region.contains_self _ _)
    · have hi' : i < 16 := hi
      rw [ht.mem, u3.mem, u2.mem, u1.mem, write_at _ _ _ hi' (by decide)]
      apply BitVec.eq_of_toNat_eq
      show (vbyte (s3.v .v0) i).toNat = _
      rw [u3.v]
      simp only [VArr.map2]
      rw [vbyte_ofVBytes _ hi']
      rw [sli_toNat (by decide), u2.get .v0, u2.v, u1.v, u1.get .v4, u1.get .v5, uzp1_byte _ _ hi', uzp2_byte _ _ hi']
      have j4 : ∀ i < 16, (vbyte (s.v .v4) i).toNat % 16 = Y i := h4
      have j5 : ∀ i < 16, (vbyte (s.v .v5) i).toNat % 16 = Y (16 + i) := h5
      have fin (p r : Nat) (hp : p % 16 = Y (2 * i)) (hr : r % 16 = Y (2 * i + 1)) :
          p % 2 ^ 4 + 2 ^ 4 * (r % 2 ^ (8 - 4)) = (BitVec.ofNat 8 (outByte 261888 Y i)).toNat := by
        show _ = (Y (2 * i) + 16 * Y (2 * i + 1)) % 256
        omega_arith
      by_cases h : i < 8
      · rw [ite_eq_left h, ite_eq_left h]
        exact fin _ _ (j4 _ (by omega_using [h])) (j4 _ (by omega_using [h]))
      · rw [ite_eq_right h, ite_eq_right h]
        refine fin _ _ ((j5 _ (by omega_using [hi', h])).trans (congrArg Y (by omega_using [h])))
          ((j5 _ (by omega_using [hi', h])).trans (congrArg Y (by omega_using [h])))
  · have j4 : ∀ e < 4, (vword (s.v .v4) e).toNat = _ := h4
    have j5 : ∀ e < 4, (vword (s.v .v5) e).toNat = _ := h5
    -- byte `r` of word `e` of `v4` and `v5`
    have by4 (e r : Nat) (he : e < 8) (hr : r < 3) :
        (if 4 * e + r < 16 then vbyte (s.v .v4) (4 * e + r) else vbyte (s.v .v5) (4 * e + r - 16)) =
          BitVec.ofNat 8 (outByte 95232 Y (3 * e + r)) := by
      apply BitVec.eq_of_toNat_eq
      show _ = (_ / 2 ^ (8 * ((3 * e + r) % 3)) % 256) % 256
      rw [Nat.mod_mod, show (3 * e + r) / 3 = e by omega_using [hr], show (3 * e + r) % 3 = r by omega_using [hr]]
      by_cases h : e < 4
      · rw [ite_eq_left (by omega_using [h, hr]), byte_toNat, show (4 * e + r) / 4 = e by omega_using [hr],
          show (4 * e + r) % 4 = r by omega_using [hr], j4 e h]
      · rw [ite_eq_right (by omega_using [h]), byte_toNat, show (4 * e + r - 16) / 4 = e - 4 by omega_using [h, hr],
          show (4 * e + r - 16) % 4 = r by omega_using [h, hr], j5 (e - 4) (by omega_using [he, h])]
        show (Y (16 + 4 * (e - 4)) + 2 ^ 6 * Y (16 + (4 * (e - 4) + 1)) + 2 ^ 12 * (Y (16 + (4 * (e - 4) + 2)) +
          2 ^ 6 * Y (16 + (4 * (e - 4) + 3)))) / _ % _ = _
        rw [show 16 + 4 * (e - 4) = 4 * e by omega_using [h], show 16 + (4 * (e - 4) + 1) = 4 * e + 1 by omega_using [h],
          show 16 + (4 * (e - 4) + 2) = 4 * e + 2 by omega_using [h], show 16 + (4 * (e - 4) + 3) = 4 * e + 3 by omega_using [h]]
    refine wp_vop rfl fun s1 u1 => wp_vop rfl fun s2 u2 => ?_
    refine wp_strq (a := s.gpr .x1) (by decide) (by rw [u2.gpr, u1.gpr]; exact hz)
      (by rw [u2.wr, u1.wr]; exact hw) fun s3 u3 => ?_
    refine WP.mono (VG.Proof.MlKem.AArch64.WP.keepV (by rfl) (Q := fun t => VG.Proof.MlKem.AArch64.MemTo (s3.write .x .x9 (vdword (s3.v .v1) 0)) t
      (s3.mem.writeW (s.gpr .x1 + BitVec.ofNat 64 16) (vdword (s3.v .v1) 0))) ?_) fun t ⟨ht, hv⟩ => ?_
    · refine VG.Proof.MlKem.AArch64.WP.cons (s' := s3.write .x .x9 (vdword (s3.v .v1) 0)) rfl ?_
      refine wp_strx (by decide) (by show s3.gpr .x1 + _ = _; rw [u3.gpr, u2.gpr, u1.gpr]) (by
        show InRegions s3.wr _ _
        rw [u3.wr, u2.wr, u1.wr]; exact hw' rfl) fun t ht => WP.block_nil_iff.mpr ht
    have B0 (i : Nat) (hi : i < 16) : vbyte (s2.v .v0) i = BitVec.ofNat 8 (outByte 95232 Y i) := by
      have k := by4 (i / 3) (i % 3) (by omega_using [hi]) (by omega_using [])
      rw [show 3 * (i / 3) + i % 3 = i by omega_using []] at k
      rw [u2.get .v0, u1.v, vbyte_tbl2 hi (hc.low rfl i hi) (by omega_using [hi]), ← k]
      rfl
    have B1 (i : Nat) (hi : i < 8) : vbyte (s2.v .v1) i = BitVec.ofNat 8 (outByte 95232 Y (16 + i)) := by
      have k := by4 (4 + (i + 4) / 3) ((i + 4) % 3) (by omega_using [hi]) (by omega_using [])
      rw [show 3 * (4 + (i + 4) / 3) + (i + 4) % 3 = 16 + i by omega_using [], ite_eq_right (by omega_using []),
        show 4 * (4 + (i + 4) / 3) + (i + 4) % 3 - 16 = 4 * ((i + 4) / 3) + (i + 4) % 3 by omega_using []] at k
      have r := hc.rest rfl i (by omega_using [hi])
      rw [ite_eq_left hi] at r
      rw [u2.v, vbyte_ofVBytes _ (by omega_using [hi]), u1.get .v24, u1.get .v5, r, ite_eq_left (by omega_using [hi]), k]
    have hm : t.mem = (s.mem.write (s.gpr .x1) 16 (s2.v .v0)).writeW (s.gpr .x1 + BitVec.ofNat 64 16) (vdword (s2.v .v1) 0) := by
      rw [ht.mem, u3.mem, u2.mem, u1.mem, u3.v]
    refine ⟨fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_, fun i hi => ?_⟩
    · rw [ht.gpr, ← u1.gpr, ← u2.gpr, ← u3.gpr]
      exact ite_eq_right hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact (congrFun hv r).trans (by rw [u3.v, u2.other _ hr.2, u1.other _ hr.1])
    · exact ht.rd.trans (by show s3.rd = _; rw [u3.rd, u2.rd, u1.rd])
    · exact ht.wr.trans (by show s3.wr = _; rw [u3.wr, u2.wr, u1.wr])
    · rw [hm]
      exact ((Frame.refl _ _).write (List.mem_singleton_self _) _ 
        (by have := Offset.contains_base (s.gpr .x1) (d := 0) (n := 16) (k := 24) (by decide) (by decide); rwa [BitVec.add_zero] at this)).writeW
        (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))
    · have hi' : i < 24 := hi
      rw [hm]
      by_cases h : i < 16
      · rw [Mem.writeW, Mem.write_apply, write_at _ _ _ h (by decide)]
        · exact B0 i h
        · rw [Offset.sub_toNat' _ (by decide) (by omega_arith), ite_eq_right (by omega_arith)]
          omega_arith
      · rw [show s.gpr .x1 + BitVec.ofNat 64 i = s.gpr .x1 + BitVec.ofNat 64 16 + BitVec.ofNat 64 (i - 16) by
          rw [Offset.add_add, show 16 + (i - 16) = i by omega_using [h]], Mem.writeW, write_at _ _ _ (by omega_using [hi', h]) (by decide)]
        have k := B1 (i - 16) (by omega_using [hi', h])
        rw [show 16 + (i - 16) = i by omega_using [h]] at k
        refine Eq.trans ?_ k
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [vbyte, vdword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and,
          decide_eq_true (show 8 * (i - 16) + b < 64 by omega_using [hi', hb]), Nat.mul_zero, Nat.zero_add]

open VG.Proof.MlDsa.AArch64.Optimized.ResidentMask (ConstKeep byteIndices_ok splatConst_ok bytesValue)

theorem bytes_midIdx : ∀ i < 16, (vbyte (bytesValue midIdx) i).toNat = 2 * i + 1 - i % 2 := by decide
theorem bytes_lowIdx : ∀ i < 16, (vbyte (bytesValue lowIdx) i).toNat = 4 * (i / 3) + i % 3 := by decide
theorem bytes_restIdx : ∀ i < 16, (vbyte (bytesValue restIdx) i).toNat = if i < 8 then 4 * ((i + 4) / 3) + (i + 4) % 3 else 255 := by
  decide
theorem bytes_mod44 : ∀ k < 3, ∀ i < 16, (vbyte (bytesValue (mod44 k)) i).toNat =
    (mod44 0 ++ mod44 1 ++ mod44 2).getD (16 * k + i) 0 := by decide

/-- What building the constants keeps. -/
structure CK (s t : State) : Prop where
  gpr : ∀ r, r ≠ .x9 → t.gpr r = s.gpr r
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr

theorem CK.trans {s t u : State} {d : VReg} (h : CK s t) (k : ConstKeep d t u) : CK s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), k.mem.trans h.mem, k.rd.trans h.rd, k.wr.trans h.wr⟩

theorem splat_byte {x : BitVec 128} {v : Nat} {b : BitVec 8} (h : ∀ e < 4, vword x e = BitVec.ofNat 32 v)
    (hb : ∀ j < 4, (BitVec.ofNat 32 v).extractLsb' (8 * j) 8 = b) {i : Nat} (hi : i < 16) : vbyte x i = b := by
  rw [vbyte_word, h _ (by omega_using [hi]), hb _ (by omega_using [])]

theorem splat_half {x : BitVec 128} {v : Nat} {b : BitVec 16} (h : ∀ e < 4, vword x e = BitVec.ofNat 32 v)
    (hb : ∀ j < 2, (BitVec.ofNat 32 v).extractLsb' (16 * j) 16 = b) {i : Nat} (hi : i < 8) : vhalf x i = b := by
  rw [vhalf_vword, h _ (by omega_using [hi]), hb _ (by omega_using [])]

theorem constants_ok {g : Nat} (hg : IsG g) (s : State) : WP isa (.block (constants g)) s fun t => CK s t ∧ C g t := by
  unfold constants
  rw [WP.block_append_iff]
  refine WP.mono (splatConst_ok s _ _) fun s1 ⟨k1, h16⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (byteIndices_ok s1 _ _) fun s2 ⟨k2, h17⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (splatConst_ok s2 _ _) fun s3 ⟨k3, h18⟩ => ?_
  have c3 : CK s s3 := ((CK.mk k1.gpr k1.mem k1.rd k1.wr).trans k2).trans k3
  rcases hg with rfl | rfl
  · refine WP.mono (splatConst_ok s3 _ _) fun s4 ⟨k4, h19⟩ => ⟨c3.trans k4, ?_⟩
    exact ⟨by rw [k4.vec _ (by decide), k3.vec _ (by decide), k2.vec _ (by decide)]; exact h16,
      by rw [k4.vec _ (by decide), k3.vec _ (by decide), h17]; exact bytes_midIdx,
      by rw [k4.vec _ (by decide)]; exact fun e he => splat_half h18 (by decide) he,
      fun i hi => splat_byte h19 (by decide) hi, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · change WP isa (.block (_ ++ _)) s3 _
    rw [WP.block_append_iff]
    refine WP.mono (splatConst_ok s3 _ _) fun s4 ⟨k4, h19⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (byteIndices_ok s4 _ _) fun s5 ⟨k5, h20⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (byteIndices_ok s5 _ _) fun s6 ⟨k6, h21⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (byteIndices_ok s6 _ _) fun s7 ⟨k7, h22⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (byteIndices_ok s7 _ _) fun s8 ⟨k8, h23⟩ => ?_
    refine WP.mono (byteIndices_ok s8 _ _) fun s9 ⟨k9, h24⟩ => ⟨((((((c3.trans k4).trans k5).trans k6).trans k7).trans k8).trans k9), ?_⟩
    have b (r : VReg) (h : r ∉ ([.v19, .v20, .v21, .v22, .v23, .v24] : List VReg)) : s9.v r = s3.v r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      rw [k9.vec _ h.2.2.2.2.2, k8.vec _ h.2.2.2.2.1, k7.vec _ h.2.2.2.1, k6.vec _ h.2.2.1, k5.vec _ h.2.1, k4.vec _ h.1]
    refine ⟨by rw [b _ (by decide), k3.vec _ (by decide), k2.vec _ (by decide)]; exact h16,
      by rw [b _ (by decide), k3.vec _ (by decide), h17]; exact bytes_midIdx,
      by rw [b _ (by decide)]; exact fun e he => splat_half h18 (by decide) he, ?_, ?_, ?_, ?_⟩
    · rw [k9.vec _ (by decide), k8.vec _ (by decide), k7.vec _ (by decide), k6.vec _ (by decide), k5.vec _ (by decide)]
      exact fun i hi => splat_byte h19 (by decide) hi
    · intro _ i hi
      rw [tableByte]
      have w20 : s9.v .v20 = bytesValue (mod44 0) := by
        rw [k9.vec _ (by decide), k8.vec _ (by decide), k7.vec _ (by decide), k6.vec _ (by decide), h20]
      have w21 : s9.v .v21 = bytesValue (mod44 1) := by rw [k9.vec _ (by decide), k8.vec _ (by decide), k7.vec _ (by decide), h21]
      have w22 : s9.v .v22 = bytesValue (mod44 2) := by rw [k9.vec _ (by decide), k8.vec _ (by decide), h22]
      have e : s9.v (Nat.repeat VReg.succ (i / 16) .v20) = bytesValue (mod44 (i / 16)) := by
        rcases (show i / 16 = 0 ∨ i / 16 = 1 ∨ i / 16 = 2 by omega_using [hi]) with e | e | e <;> rw [e]
        exacts [w20, w21, w22]
      rw [e, bytes_mod44 _ (by omega_using [hi]) _ (by omega_using []), show 16 * (i / 16) + i % 16 = i by omega_using []]
    · rw [k9.vec _ (by decide), h23]; exact fun _ => bytes_lowIdx
    · rw [h24]; exact fun _ => bytes_restIdx

open VG.Proof.MlKem.AArch64 (wp_addImm wp_subImm Only)
open VG.Proof.MlDsa.Arith (polyRegion)

theorem advance_ok (u : Bool) {g : Nat} (hg : IsG g) (s : State) :
    WP isa (.block (advance u g)) s fun t => (t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.gpr .x0 = s.gpr .x0 + BitVec.ofNat 64 128 ∧ t.gpr .x1 = s.gpr .x1 + BitVec.ofNat 64 (4 * wd g) ∧
      (u = true → t.gpr .x4 = s.gpr .x4 + BitVec.ofNat 64 128) ∧ t.gpr .x11 = s.gpr .x11 - BitVec.ofNat 64 1) ∧ t.v = s.v := by
  have hn : (advance u g).all (fun i => !VG.Proof.MlKem.AArch64.writesV i) = true := by
    cases u <;> rcases hg with rfl | rfl <;> rfl
  refine VG.Proof.MlKem.AArch64.WP.keepV hn ?_
  have rest (s : State) : WP isa (.block [.addImm .x .x0 .x0 128, .addImm .x .x1 .x1 (if g = VG.Impl.MlDsa.AArch64.Round.g32 then 16 else 24),
      .subImm .x .x11 .x11 1]) s fun t => t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.gpr .x0 = s.gpr .x0 + BitVec.ofNat 64 128 ∧ t.gpr .x1 = s.gpr .x1 + BitVec.ofNat 64 (4 * wd g) ∧
      t.gpr .x4 = s.gpr .x4 ∧ t.gpr .x11 = s.gpr .x11 - BitVec.ofNat 64 1 := by
    refine wp_addImm (by decide) fun s1 k1 e1 => wp_addImm (by split <;> decide) fun s2 k2 e2 => wp_subImm (by decide) fun s3 k3 e3 =>
      WP.block_nil_iff.mpr ⟨by rw [k3.mem, k2.mem, k1.mem], by rw [k3.rd, k2.rd, k1.rd], by rw [k3.wr, k2.wr, k1.wr], ?_, ?_, ?_, ?_⟩
    · rw [k3.gpr _ (by decide), k2.gpr _ (by decide), e1]
    · rw [k3.gpr _ (by decide), e2, k1.gpr _ (by decide)]
      exact congrArg _ (by rcases hg with rfl | rfl <;> rfl)
    · rw [k3.gpr _ (by decide), k2.gpr _ (by decide), k1.gpr _ (by decide)]
    · rw [e3, k2.gpr _ (by decide), k1.gpr _ (by decide)]
  cases u with
  | false => exact WP.mono (rest s) fun t ⟨a, b, c, d, e, _, h⟩ => ⟨a, b, c, d, e, fun h => absurd h (by decide), h⟩
  | true =>
    refine wp_addImm (by decide) fun s1 k1 e1 => WP.mono (rest s1) fun t ⟨a, b, c, d, e, f, h⟩ =>
      ⟨a.trans k1.mem, b.trans k1.rd, c.trans k1.wr, ?_, ?_, fun _ => by rw [f, e1], ?_⟩
    · rw [d, k1.gpr _ (by decide)]
    · rw [e, k1.gpr _ (by decide)]
    · rw [h, k1.gpr _ (by decide)]

theorem outByte_shift {g : Nat} (hg : IsG g) (Y : Nat → Nat) (j i : Nat) :
    outByte g (fun i => Y (32 * j + i)) i = outByte g Y (4 * wd g * j + i) := by
  rcases hg with rfl | rfl
  · show Y (32 * j + 2 * i) + 16 * Y (32 * j + (2 * i + 1)) = Y (2 * (16 * j + i)) + 16 * Y (2 * (16 * j + i) + 1)
    rw [show 2 * (16 * j + i) = 32 * j + 2 * i by omega_using []]; rfl
  · show (Y (32 * j + 4 * (i / 3)) + 2 ^ 6 * Y (32 * j + (4 * (i / 3) + 1)) + 2 ^ 12 * (Y (32 * j + (4 * (i / 3) + 2)) +
      2 ^ 6 * Y (32 * j + (4 * (i / 3) + 3)))) / 2 ^ (8 * (i % 3)) % 256 =
      (Y (4 * ((24 * j + i) / 3)) + 2 ^ 6 * Y (4 * ((24 * j + i) / 3) + 1) + 2 ^ 12 * (Y (4 * ((24 * j + i) / 3) + 2) +
      2 ^ 6 * Y (4 * ((24 * j + i) / 3) + 3))) / 2 ^ (8 * ((24 * j + i) % 3)) % 256
    rw [show (24 * j + i) / 3 = 8 * j + i / 3 by omega_using [], show (24 * j + i) % 3 = i % 3 by omega_using [],
      show 4 * (8 * j + i / 3) = 32 * j + 4 * (i / 3) by omega_using []]; rfl

/-- What the function needs. -/
structure Pre (u : Bool) (g : Nat) (b : Nat → Bool) (s : State) : Prop where
  red : Reduced s.mem (s.gpr .x0)
  hint : ∀ i < n, if u then coeffAt s.mem (s.gpr .x4) i = BitVec.ofNat 32 (b i).toNat else b i = false
  inR : InRegions (s.rd ++ s.wr) (s.gpr .x0) 1024
  inH : u = true → InRegions (s.rd ++ s.wr) (s.gpr .x4) 1024
  outW : InRegions s.wr (s.gpr .x1) (32 * wd g)
  sepR : (polyRegion (s.gpr .x0)).Disjoint ⟨s.gpr .x1, 32 * wd g⟩
  sepH : u = true → (polyRegion (s.gpr .x4)).Disjoint ⟨s.gpr .x1, 32 * wd g⟩

/-- The field of coefficient `i`. -/
abbrev fldY (g : Nat) (b : Nat → Bool) (s : State) (i : Nat) : Nat := uh g (b i) (coeffAt s.mem (s.gpr .x0) i)

/-- After `j` blocks. -/
structure Inv (u : Bool) (g : Nat) (b : Nat → Bool) (s₀ : State) (j : Nat) (s : State) : Prop where
  c : C g s
  x0 : s.gpr .x0 = s₀.gpr .x0 + BitVec.ofNat 64 (128 * j)
  x1 : s.gpr .x1 = s₀.gpr .x1 + BitVec.ofNat 64 (4 * wd g * j)
  x4 : u = true → s.gpr .x4 = s₀.gpr .x4 + BitVec.ofNat 64 (128 * j)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [⟨s₀.gpr .x1, 32 * wd g⟩] s₀.mem s.mem
  out : ∀ i < 4 * wd g * j, s.mem (s₀.gpr .x1 + BitVec.ofNat 64 i) = BitVec.ofNat 8 (outByte g (fldY g b s₀) i)

theorem wd_le {g : Nat} (hg : IsG g) : 4 ≤ wd g ∧ wd g ≤ 6 := by rcases hg with rfl | rfl <;> decide

theorem Joined.congr {g : Nat} {x : BitVec 128} {Y Y' : Nat → Nat} (h : Joined g x Y) (e : ∀ i < 16, Y i = Y' i) : Joined g x Y' := by
  unfold Joined at h ⊢
  split at h
  · rename_i hg; rw [ite_eq_left hg]; exact fun i hi => (h i hi).trans (e i hi)
  · rename_i hg; rw [ite_eq_right hg]
    intro k hk
    rw [h k hk, e _ (by omega_using [hk]), e _ (by omega_using [hk]), e _ (by omega_using [hk]), e _ (by omega_using [hk])]

theorem body_ok {u : Bool} {g : Nat} (hg : IsG g) {b : Nat → Bool} {s₀ : State} (hp : Pre u g b s₀) {j : Nat} (hj : j < 8) {s : State}
    (hI : Inv u g b s₀ j s) :
    WP isa (.block (half u g .v4 0 ++ (half u g .v5 64 ++ (put g ++ advance u g)))) s fun t =>
      Inv u g b s₀ (j + 1) t ∧ t.gpr .x11 = s.gpr .x11 - BitVec.ofNat 64 1 := by
  have hw := wd_le hg
  have rs {s' : State} (hr : s'.rd = s₀.rd) (hw : s'.wr = s₀.wr) (h0 : s'.gpr = s.gpr) {o : Nat} (ho : o ≤ 64) : ∀ k < 4,
      InRegions (s'.rd ++ s'.wr) (s'.gpr .x0 + BitVec.ofNat 64 (o + 16 * k)) 16 := fun k hk => by
    rw [hr, hw, h0, hI.x0, Offset.add_add]; exact CallLay.inRegions_sub hp.inR (by omega_using [hj, hk, ho]) (by decide)
  have hs {s' : State} (hr : s'.rd = s₀.rd) (hw : s'.wr = s₀.wr) (h0 : s'.gpr = s.gpr) {o : Nat} (ho : o ≤ 64) (hu : u = true) : ∀ k < 4,
      InRegions (s'.rd ++ s'.wr) (s'.gpr .x4 + BitVec.ofNat 64 (o + 16 * k)) 16 := fun k hk => by
    rw [hr, hw, h0, hI.x4 hu, Offset.add_add]; exact CallLay.inRegions_sub (hp.inH hu) (by omega_using [hj, hk, ho]) (by decide)
  have wa {s' : State} (hm : s'.mem = s.mem) (h0 : s'.gpr = s.gpr) {o i : Nat} (hi : 32 * j + o + i < 256) :
      W s' .x0 (4 * o) i = coeffAt s₀.mem (s₀.gpr .x0) (32 * j + o + i) := by
    rw [W, hm, h0, hI.x0, Offset.add_add, show 128 * j + (4 * o + 4 * i) = 4 * (32 * j + o + i) by omega_using []]
    exact VG.Proof.MlDsa.Arith.coeffAt_frame hI.frame (by simpa using hp.sepR) hi
  have wh {s' : State} (hm : s'.mem = s.mem) (h0 : s'.gpr = s.gpr) {o i : Nat} (hi : 32 * j + o + i < 256) :
      if u then W s' .x4 (4 * o) i = BitVec.ofNat 32 (b (32 * j + o + i)).toNat else b (32 * j + o + i) = false := by
    have k := hp.hint _ hi
    cases u with
    | false => exact k
    | true =>
      rw [ite_eq_left rfl] at k ⊢
      rw [← k, W, hm, h0, hI.x4 rfl, Offset.add_add, show 128 * j + (4 * o + 4 * i) = 4 * (32 * j + o + i) by omega_using []]
      exact VG.Proof.MlDsa.Arith.coeffAt_frame hI.frame (by simpa using hp.sepH rfl) hi
  have hl : ∀ i < 16, 32 * j + 0 + i < 256 := fun i hi => by omega_using [hj, hi]
  have hh : ∀ i < 16, 32 * j + 16 + i < 256 := fun i hi => by omega_using [hj, hi]
  rw [WP.block_append_iff]
  refine WP.mono (half_ok hg hI.c (.inl rfl) (by decide) (rs hI.rd hI.wr rfl (by decide)) (hs hI.rd hI.wr rfl (by decide))
    (b := fun i => b (32 * j + 0 + i)) (fun i hi => by rw [show (0 : Nat) = 4 * 0 from rfl, wa rfl rfl (hl i hi)]; exact hp.red _ (hl i hi))
    fun i hi => wh (o := 0) rfl rfl (hl i hi)) fun s1 ⟨c1, h1⟩ => ?_
  have C1 : C g s1 := hI.c.of fun r hr => c1.v r (by revert hr; revert r; decide)
  rw [WP.block_append_iff]
  refine WP.mono (half_ok hg C1 (.inr rfl) (by decide) (rs (c1.rd.trans hI.rd) (c1.wr.trans hI.wr) c1.gpr (by decide))
    (hs (c1.rd.trans hI.rd) (c1.wr.trans hI.wr) c1.gpr (by decide))
    (b := fun i => b (32 * j + 16 + i)) (fun i hi => by
      rw [show (64 : Nat) = 4 * 16 from rfl, wa c1.mem c1.gpr (hh i hi)]; exact hp.red _ (hh i hi))
    fun i hi => wh (o := 16) c1.mem c1.gpr (hh i hi)) fun s2 ⟨c2, h2⟩ => ?_
  have C2 : C g s2 := C1.of fun r hr => c2.v r (by revert hr; revert r; decide)
  have J4 : Joined g (s2.v .v4) fun i => fldY g b s₀ (32 * j + i) := by
    rw [c2.get .v4]
    refine h1.congr fun i hi => ?_
    rw [show (0 : Nat) = 4 * 0 from rfl, wa rfl rfl (hl i hi)]; rfl
  have J5 : Joined g (s2.v .v5) fun i => fldY g b s₀ (32 * j + (16 + i)) := by
    refine h2.congr fun i hi => ?_
    rw [show (64 : Nat) = 4 * 16 from rfl, wa c1.mem c1.gpr (hh i hi), Nat.add_assoc]
  have g2 (r : Reg) : s2.gpr r = s.gpr r := by rw [c2.gpr, c1.gpr]
  have w2 : s2.wr = s₀.wr := by rw [c2.wr, c1.wr, hI.wr]
  have m2 : s2.mem = s.mem := c2.mem.trans c1.mem
  have hjw : 4 * wd g * j + 4 * wd g ≤ 32 * wd g := by
    rw [← Nat.mul_succ, show 32 * wd g = 4 * wd g * 8 by omega_using []]; exact Nat.mul_le_mul_left _ hj
  rw [WP.block_append_iff]
  refine WP.mono (put_ok hg C2 J4 J5 (by rw [w2, g2, hI.x1]; exact CallLay.inRegions_sub hp.outW (by omega_using [hjw, hw]) (by omega_using [hw]))
    (fun hg' => by rw [w2, g2, hI.x1, Offset.add_add]; subst hg'; exact CallLay.inRegions_sub hp.outW (by
      have : 4 * 6 * j + 4 * 6 ≤ 32 * 6 := hjw
      show 4 * 6 * j + 16 + 8 ≤ 32 * 6
      omega_using [this]) (by decide))) fun s3 p3 => ?_
  refine WP.mono (advance_ok u hg s3) fun t ⟨⟨tm, tr, tw, t0, t1, t4, t11⟩, tv⟩ => ?_
  have e1 : s2.gpr .x1 = s₀.gpr .x1 + BitVec.ofNat 64 (4 * wd g * j) := by rw [g2, hI.x1]
  refine ⟨⟨C2.of fun r hr => ?_, ?_, ?_, fun hu => ?_, ?_, ?_, ?_, fun i hi => ?_⟩, ?_⟩
  · rw [tv, p3.v r (by revert hr; revert r; decide)]
  · rw [t0, p3.gpr _ (by decide), g2, hI.x0, Offset.add_add]; rfl
  · rw [t1, p3.gpr _ (by decide), e1, Offset.add_add]; rfl
  · rw [t4 hu, p3.gpr _ (by decide), g2, hI.x4 hu, Offset.add_add]; rfl
  · rw [tr, p3.rd, c2.rd, c1.rd, hI.rd]
  · rw [tw, p3.wr, w2]
  · rw [tm]
    refine hI.frame.trans ?_
    rw [← m2]
    refine p3.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
    rw [List.mem_singleton.mp hr, e1]
    exact Offset.sub_base _ hjw
  · rw [tm]
    by_cases h : i < 4 * wd g * j
    · rw [← hI.out i h, ← m2]
      refine p3.frame _ fun r hr hc => ?_
      rw [List.mem_singleton.mp hr, e1] at hc
      have k : (_ : BitVec 64).toNat + 1 ≤ 4 * wd g := hc
      rw [Offset.sub_toNat' _ (by omega_arith) (by omega_arith), ite_eq_right (by omega_using [h])] at k
      omega_arith
    · have k := p3.out (i - 4 * wd g * j) (by rw [Nat.mul_succ] at hi; omega_using [hi, h])
      rw [e1, Offset.add_add, outByte_shift hg, Nat.add_sub_cancel' (Nat.le_of_not_lt h)] at k
      exact k
  · rw [t11, p3.gpr _ (by decide), g2]

theorem code_ok (u : Bool) {g : Nat} (hg : IsG g) {b : Nat → Bool} {s₀ : State} (hp : Pre u g b s₀) :
    WP isa (code u g) s₀ fun t => Frame [⟨s₀.gpr .x1, 32 * wd g⟩] s₀.mem t.mem ∧
      ∀ i < 32 * wd g, t.mem (s₀.gpr .x1 + BitVec.ofNat 64 i) = BitVec.ofNat 8 (outByte g (fldY g b s₀) i) := by
  unfold code
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono (constants_ok hg s₀) fun a ⟨ka, ca⟩ => ?_
  refine VG.Proof.MlKem.AArch64.WP.cons (s' := a.write .x .x11 8) rfl (WP.block_nil_iff.mpr ?_)
  have ne (r : Reg) (h : r ≠ .x9) (h' : r ≠ .x11) : (a.write .x .x11 8).gpr r = s₀.gpr r :=
    (show (a.write .x .x11 8).gpr r = a.gpr r from ite_eq_right h').trans (ka.gpr r h)
  refine WP.mono (VG.Proof.MlDsa.AArch64.Arith.wp_countdown (N := 8) (by decide) (by decide) (Inv u g b s₀)
    (fun j hj s hI _ => body_ok hg hp hj hI) ⟨ca.of fun _ _ => rfl, ?_, ?_, fun _ => ?_, ka.rd, ka.wr, ?_, fun i hi => absurd hi (by simp)⟩ rfl)
    fun t hI => ⟨hI.frame, fun i hi => hI.out i (by omega_arith)⟩
  · exact (ne .x0 (by decide) (by decide)).trans (BitVec.add_zero _).symm
  · exact (ne .x1 (by decide) (by decide)).trans (BitVec.add_zero _).symm
  · exact (ne .x4 (by decide) (by decide)).trans (BitVec.add_zero _).symm
  · exact (show (a.write .x .x11 8).mem = s₀.mem from ka.mem) ▸ Frame.refl _ _

open VG.Proof.MlDsa.Pack (fieldBits pack_group pack_length simpleBitPack_eq)
open VG.Proof.MlKem (digits take_drop_eq digits_cons digits_nil)

/-- The bytes are the encoding of the fields. -/
theorem out_pack {g : Nat} (hg : IsG g) {L : List Nat} (hL : L.length = 256) (hF : ∀ a ∈ L, a < 2 ^ wd g) {k : Nat} (hk : k < 32 * wd g) :
    (bitsToBytes (fieldBits (wd g) L))[k]! = BitVec.ofNat 8 (outByte g (fun i => L.getD i 0) k) := by
  rcases hg with rfl | rfl
  · have e := pack_group (d := 4) (c := 2) (nb := 1) (by decide) (by decide) hL hF (g := k) (t := 0) (by decide) (by rw [Nat.one_mul]; exact hk)
    rw [Nat.one_mul, Nat.add_zero, take_drop_eq L 0 (by rw [hL]; omega_using [(show k < 128 from hk)])] at e
    refine e.trans (congrArg _ ?_)
    show (L.getD (2 * k + 0) 0 + 2 ^ 4 * (L.getD (2 * k + 1) 0 + 2 ^ 4 * 0)) / 2 ^ 0 = L.getD (2 * k) 0 + 16 * L.getD (2 * k + 1) 0
    rw [Nat.add_zero]; omega_arith
  · have hk' : k < 192 := hk
    have e := pack_group (d := 6) (c := 4) (nb := 3) (by decide) (by decide) hL hF (g := k / 3) (t := k % 3) (by omega_arith)
      (by show _ < 192; omega_arith)
    rw [show 3 * (k / 3) + k % 3 = k by omega_using [], take_drop_eq L 0 (by rw [hL]; omega_using [hk'])] at e
    refine e.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    show (L.getD (4 * (k / 3) + 0) 0 + 2 ^ 6 * (L.getD (4 * (k / 3) + 1) 0 + 2 ^ 6 * (L.getD (4 * (k / 3) + 2) 0 +
      2 ^ 6 * (L.getD (4 * (k / 3) + 3) 0 + 2 ^ 6 * 0)))) / 2 ^ (8 * (k % 3)) % 256 = _ / 2 ^ (8 * (k % 3)) % 256 % 256
    rw [Nat.add_zero, Nat.mod_mod]
    refine congrArg (· / 2 ^ (8 * (k % 3)) % 256) ?_
    show _ = L.getD (4 * (k / 3)) 0 + 2 ^ 6 * L.getD (4 * (k / 3) + 1) 0 + 2 ^ 12 * (L.getD (4 * (k / 3) + 2) 0 +
      2 ^ 6 * L.getD (4 * (k / 3) + 3) 0)
    omega_arith

theorem pow_wd {g : Nat} (hg : IsG g) : hbM g ≤ 2 ^ wd g ∧ 0 < hbM g ∧ bitlen (hbM g - 1) = wd g := by
  rcases hg with rfl | rfl <;> decide

theorem bytes_pack {g : Nat} (hg : IsG g) {b : Nat → Bool} {s₀ : State} {m : Mem} {o : Addr}
    (h : ∀ i < 32 * wd g, m (o + BitVec.ofNat 64 i) = BitVec.ofNat 8 (outByte g (fldY g b s₀) i)) {v : Vector Nat n}
    (hv : ∀ i, (hi : i < n) → v[i] = fldY g b s₀ i) :
    Spec.Sha3.bytesAt m o (32 * wd g) = simpleBitPack v (hbM g - 1) := by
  have hL : v.toList.length = 256 := by simp [n]
  have hF : ∀ a ∈ v.toList, a < 2 ^ wd g := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [Vector.getElem_toList, hv i (by simpa using hi)]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (pow_wd hg).2.1) (pow_wd hg).1
  have hY (i : Nat) (hi : i < 256) : v.toList.getD i 0 = fldY g b s₀ i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hL]; exact hi), Option.getD_some, Vector.getElem_toList, hv i hi]
  rw [simpleBitPack_eq, (pow_wd hg).2.2]
  refine List.ext_getElem (by rw [pack_length _ _ hL]; simp [Spec.Sha3.bytesAt]) fun i h1 h2 => ?_
  have hi : i < 32 * wd g := by simpa [Spec.Sha3.bytesAt] using h1
  rw [← getElem!_pos (bitsToBytes (fieldBits (wd g) v.toList)) i h2, out_pack hg hL hF hi]
  simp only [Spec.Sha3.bytesAt, List.getElem_map, List.getElem_range]
  rw [h i hi]
  refine congrArg _ ?_
  rcases hg with rfl | rfl
  · have hi' : i < 128 := hi
    show _ + 16 * _ = v.toList.getD (2 * i) 0 + 16 * v.toList.getD (2 * i + 1) 0
    rw [hY _ (by omega_using [hi']), hY _ (by omega_using [hi'])]
  · have hi' : i < 192 := hi
    show _ = (v.toList.getD (4 * (i / 3)) 0 + 2 ^ 6 * v.toList.getD (4 * (i / 3) + 1) 0 + 2 ^ 12 * (v.toList.getD (4 * (i / 3) + 2) 0 +
      2 ^ 6 * v.toList.getD (4 * (i / 3) + 3) 0)) / 2 ^ (8 * (i % 3)) % 256
    rw [hY _ (by omega_using [hi']), hY _ (by omega_using [hi']), hY _ (by omega_using [hi']), hY _ (by omega_using [hi'])]
    rfl

def highPackK (g : Nat) : Contract isa where
  pre s := s.rd = [polyRegion (s.gpr .x0)] ∧ s.wr = [⟨s.gpr .x1, 32 * wd g⟩] ∧
    (polyRegion (s.gpr .x0)).Disjoint ⟨s.gpr .x1, 32 * wd g⟩ ∧ Reduced s.mem (s.gpr .x0)
  post s t := Spec.Sha3.bytesAt t.mem (s.gpr .x1) (32 * wd g) =
    simpleBitPack ((polyAt s.mem (s.gpr .x0)).map fun c => (highBits g c).toNat) (hbM g - 1)
  pub s t := s.gpr .x0 = t.gpr .x0 ∧ s.gpr .x1 = t.gpr .x1 ∧ s.sp = t.sp

theorem highBits_uh {g : Nat} (hg : IsG g) (r : Zq) : (highBits g r).toNat = (useHint g false r).toNat := by
  rw [highBits_eq (mem_of_isG hg), useHint_eq (mem_of_isG hg), ite_eq_right (by decide), Nat.add_mod_right]

theorem polyAt_elem {m : Mem} {p : Addr} (hr : Reduced m p) {i : Nat} (hi : i < n) :
    ((polyAt m p)[i]).val = (coeffAt m p i).toNat := by
  rw [← VG.Proof.MlDsa.Arith.polyAt_val hr hi]; exact congrArg Fin.val (VG.Proof.MlDsa.Round.getElem!_eq _ hi).symm

theorem highPack_correct {g : Nat} (hg : IsG g) (s : State) (hp : (highPackK g).pre s) :
    ∃ tr t, Exec isa (highPack g) s tr t ∧ abiPreserved s t ∧ (highPackK g).post s t := by
  obtain ⟨rd, wr, hd, hr⟩ := hp
  obtain ⟨tr, t, he, -, ht⟩ := code_ok false hg (b := fun _ => false) (s₀ := s) ⟨hr, fun _ _ => rfl, by
    rw [rd]; exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), Region.contains_self _ _⟩, fun h => absurd h (by decide), by
    rw [wr]; exact ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩, hd, fun h => absurd h (by decide)⟩
  refine ⟨tr, t, he, VG.Proof.MlKem.AArch64.abi_of (by rcases hg with rfl | rfl <;> rfl) (by rcases hg with rfl | rfl <;> decide +kernel) he
    (by rcases hg with rfl | rfl <;> decide +kernel),
    bytes_pack hg ht fun i hi => ?_⟩
  rw [Vector.getElem_map, highBits_uh hg, useHint_T hg, polyAt_elem hr hi]
theorem highPack_ct {g : Nat} (hg : IsG g) : ConstantTime isa (highPackK g).pre (highPackK g).pub (highPack g) := by
  have hτ : ∀ s t, (highPackK g).pre s → (highPackK g).pre t → (highPackK g).pub s t →
      AArch64.Taint.Agree (AArch64.Taint.ofRegs [.x0, .x1]) s t := fun s t _ _ hp =>
    VG.Proof.MlKem.AArch64.agree_of hp.2.2 (by simp [hp.1, hp.2.1])
  rcases hg with rfl | rfl
  · exact VG.Taint.constantTime (A := taint) (AArch64.Taint.ofRegs [.x0, .x1]) hτ (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) (AArch64.Taint.ofRegs [.x0, .x1]) hτ (by taint_decide)

/-- A state the contract allows. -/
def highPackSat (g : Nat) : State where
  gpr r := match r with | .x0 => 0x1000 | .x1 => 0x2000 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x1000, 1024⟩]
  wr := [⟨0x2000, 32 * wd g⟩]

theorem highPack_verified {g : Nat} (hg : IsG g) : Verified AArch64.target (highPack g) (highPackContract g AArch64.abi) := by
  refine Verified.of_correct (highPack_correct hg) (highPack_ct hg) { pre := ?_, post := ?_, pub := ?_, sat := ⟨highPackSat g, ?_⟩ }
  · rcases hg with rfl | rfl <;>
      (intro s h
       sig_pre [highPackContract, highPackSig, highPackK, wd, AArch64.abi, AArch64.argRegs] at h
       sig_split h
       sig_reduce [highPackContract, highPackSig, highPackK, wd, AArch64.abi, AArch64.argRegs]
       exact ⟨by assumption, by assumption, by assumption, h⟩)
  · rcases hg with rfl | rfl <;>
      sig_implies_post [highPackContract, highPackSig, highPackK, wd, hbM, AArch64.abi, AArch64.argRegs]
  · rcases hg with rfl | rfl <;> sig_implies_pub [highPackContract, highPackSig, highPackK, AArch64.abi, AArch64.argRegs]
  · rcases hg with rfl | rfl <;> sig_pre [highPackContract, highPackSig, AArch64.abi, AArch64.argRegs] <;> sig_and_intros
    all_goals first
      | rfl
      | exact Region.disjoint_of_sep (by decide)
      | exact fun i _ => by rw [VG.Proof.MlDsa.AArch64.Pack.coeffAt_zero]; decide
      | decide

open VG.Impl.MlDsa.AArch64.Round (zext onGamma)

/-- The hint's polynomial, as `UseHint` takes it. -/
abbrev hintVec (m : Mem) (h : Addr) : Vector Bool n := (hintAt m h 1).headD (Vector.replicate n false)

theorem hintVec_elem (m : Mem) (h : Addr) {i : Nat} (hi : i < n) : (hintVec m h)[i] = decide (coeffAt m h i ≠ 0) := by
  simp only [hintVec, hintAt, List.range_one, List.map_cons, List.headD_cons, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add]

def useHintPackK (g : Nat) : Contract isa where
  pre s := s.rd = [polyRegion (s.gpr .x1), polyRegion (s.gpr .x2)] ∧ s.wr = [⟨s.gpr .x0, 32 * wd g⟩] ∧
    (polyRegion (s.gpr .x1)).Disjoint ⟨s.gpr .x0, 32 * wd g⟩ ∧ (polyRegion (s.gpr .x2)).Disjoint ⟨s.gpr .x0, 32 * wd g⟩ ∧
    arg32 s .x3 = g ∧ Reduced s.mem (s.gpr .x2) ∧ ∀ i < n, (coeffAt s.mem (s.gpr .x1) i).toNat ≤ 1
  post s t := Spec.Sha3.bytesAt t.mem (s.gpr .x0) (32 * wd g) =
    simpleBitPack (Vector.zipWith (fun hj wj => (useHint g hj wj).toNat) (hintVec s.mem (s.gpr .x1)) (polyAt s.mem (s.gpr .x2))) (hbM g - 1)
  pub s t := s.gpr .x0 = t.gpr .x0 ∧ s.gpr .x1 = t.gpr .x1 ∧ s.gpr .x2 = t.gpr .x2 ∧
    (s.gpr .x3).setWidth 32 = (t.gpr .x3).setWidth 32 ∧ s.sp = t.sp

theorem useHintPack_correct {g : Nat} (hg : IsG g) (s : State) (hp : (useHintPackK g).pre s) :
    ∃ tr t, Exec isa useHintPack s tr t ∧ abiPreserved s t ∧ (useHintPackK g).post s t := by
  obtain ⟨rd, wr, dh, dw, gm, hr, hb⟩ := hp
  suffices h : WP isa useHintPack s ((useHintPackK g).post s) by
    obtain ⟨tr, t, he, hq⟩ := h
    exact ⟨tr, t, he, VG.Proof.MlKem.AArch64.abi_of rfl (by decide +kernel) he, hq⟩
  unfold useHintPack
  apply WP.seq
  refine WP.mono (VG.Proof.MlDsa.AArch64.Arith.WP.keep [.x4, .x1, .x0]
    (Q := fun a => a.gpr .x4 = s.gpr .x1 ∧ a.gpr .x1 = s.gpr .x0 ∧ a.gpr .x0 = s.gpr .x2 ∧ a.mem = s.mem)
    (by arun) (by decide +kernel) (hv := rfl)) fun a ⟨⟨a4, a1, a0, am⟩, ak⟩ => ?_
  have hga : arg32 a .x3 = g := by unfold arg32; rw [ak.get .x3 (by decide)]; exact gm
  refine zext_ok (onGamma_ok (by decide) (by rw [zextS_toNat, hga]; exact hg) fun g' e b bk bm => ?_)
  obtain rfl : g' = g := by rw [← e, zextS_toNat, hga]
  have bmem : b.mem = s.mem := bm.trans am
  have b4 : b.gpr .x4 = s.gpr .x1 := by rw [bk.get .x4 (by decide), zextS_other _ (by decide), a4]
  have b1 : b.gpr .x1 = s.gpr .x0 := by rw [bk.get .x1 (by decide), zextS_other _ (by decide), a1]
  have b0 : b.gpr .x0 = s.gpr .x2 := by rw [bk.get .x0 (by decide), zextS_other _ (by decide), a0]
  have brd : b.rd = s.rd := bk.rd.trans ak.rd
  have bwr : b.wr = s.wr := bk.wr.trans ak.wr
  refine WP.mono (code_ok true hg (b := fun i => decide (coeffAt s.mem (s.gpr .x1) i ≠ 0)) (s₀ := b)
    ⟨by rw [bmem, b0]; exact hr, fun i hi => ?_, ?_, fun _ => ?_, ?_, by rw [b0, b1]; exact dw, fun _ => by rw [b4, b1]; exact dh⟩)
    fun t ⟨_, ht⟩ => ?_
  · rw [ite_eq_left rfl, bmem, b4]
    have h1 := hb i hi
    generalize coeffAt s.mem (s.gpr .x1) i = x at h1 ⊢
    rcases (by omega_using [h1] : x.toNat = 0 ∨ x.toNat = 1) with h | h
    · obtain rfl : x = 0 := BitVec.eq_of_toNat_eq h
      decide
    · obtain rfl : x = 1 := BitVec.eq_of_toNat_eq h
      decide
  · rw [brd, bwr, rd, b0]; exact ⟨polyRegion (s.gpr .x2), by simp, Region.contains_self _ _⟩
  · rw [brd, bwr, rd, b4]; exact ⟨polyRegion (s.gpr .x1), by simp, Region.contains_self _ _⟩
  · rw [bwr, wr, b1]; exact ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  · rw [b1] at ht
    refine bytes_pack hg ht fun i hi => ?_
    rw [Vector.getElem_zipWith, useHint_T hg, polyAt_elem hr hi, hintVec_elem _ _ hi]
    show uh _ _ _ = uh _ _ (coeffAt b.mem (b.gpr .x0) i)
    rw [bmem, b0]

theorem useHintPack_ct {g : Nat} : ConstantTime isa (useHintPackK g).pre (useHintPackK g).pub useHintPack := by
  let sh (s : State) : State := ((s.write .x .x4 (s.gpr .x1)).write .x .x1 (s.gpr .x0)).write .x .x0 (s.gpr .x2)
  have hx (s : State) : Exec isa (.block [.addImm .x .x4 .x1 0, .addImm .x .x1 .x0 0, .addImm .x .x0 .x2 0]) s [] (sh s) := by
    apply Exec.block
    simp [sh, execBlock, isa, exec, addrs, State.read, State.write]
  have hb : ConstantTime isa (fun _ => True) (fun s t => s.sp = t.sp ∧ s.gpr .x0 = t.gpr .x0 ∧ s.gpr .x1 = t.gpr .x1 ∧
      s.gpr .x4 = t.gpr .x4 ∧ (s.gpr .x3).setWidth 32 = (t.gpr .x3).setWidth 32) (zext .x3 (onGamma .x3 .x6 (code true))) :=
    zext_ct (τ := AArch64.Taint.ofRegs [.x3, .x0, .x1, .x4])
      (fun s t h => agree_zext h.1 h.2.2.2.2 (by simp [h.2.1, h.2.2.1, h.2.2.2.1])) (by taint_decide)
  intro s t l r s' t' _ _ hp hs ht
  cases hs with | seq a b =>
    cases ht with | seq c d =>
      obtain ⟨rfl, rfl⟩ := Exec.det a (hx s)
      obtain ⟨rfl, rfl⟩ := Exec.det c (hx t)
      refine hb _ _ _ _ _ _ trivial trivial ?_ b d
      obtain ⟨h0, h1, h2, h3, hsp⟩ := hp
      exact ⟨hsp, h2, h0, h1, h3⟩

/-- A state the contract allows. -/
def useHintPackSat (g : Nat) : State where
  gpr r := match r with | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x3000 | .x3 => BitVec.ofNat 64 g | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x2000, 1024⟩, ⟨0x3000, 1024⟩]
  wr := [⟨0x1000, 32 * wd g⟩]

theorem useHintPack_verified {g : Nat} (hg : IsG g) :
    Verified AArch64.target useHintPack (useHintPackContract g AArch64.abi) := by
  refine Verified.of_correct (useHintPack_correct hg) useHintPack_ct { pre := ?_, post := ?_, pub := ?_, sat := ⟨useHintPackSat g, ?_⟩ }
  · rcases hg with rfl | rfl <;>
      (intro s h
       sig_pre [useHintPackContract, useHintPackSig, useHintPackK, wd, AArch64.abi, AArch64.argRegs] at h
       sig_split h
       sig_reduce [useHintPackK, wd, arg32]
       exact ⟨by assumption, by assumption, Region.Disjoint.symm (by assumption), Region.Disjoint.symm (by assumption), by assumption, by assumption, h⟩)
  · rcases hg with rfl | rfl <;>
      sig_implies_post [useHintPackContract, useHintPackSig, useHintPackK, wd, hbM, AArch64.abi, AArch64.argRegs]
  · rcases hg with rfl | rfl <;> sig_implies_pub [useHintPackContract, useHintPackSig, useHintPackK, AArch64.abi, AArch64.argRegs]
  · rcases hg with rfl | rfl <;> sig_pre [useHintPackContract, useHintPackSig, AArch64.abi, AArch64.argRegs] <;> sig_and_intros
    all_goals first
      | rfl
      | exact Region.disjoint_of_sep (by decide)
      | exact fun i _ => by rw [VG.Proof.MlDsa.AArch64.Pack.coeffAt_zero]; decide
      | decide

end VG.Proof.MlDsa.AArch64.Optimized.W1
