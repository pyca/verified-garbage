module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.EtaParse
public import VerifiedGarbage.Proof.MlDsa.Sample.RejBounded
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
public import VerifiedGarbage.Proof.MlDsa.KeyGen.Masked
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.Tbl
import VerifiedGarbage.Proof.MlKem.AArch64.Codec16.Lanes
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejGuard
import VerifiedGarbage.Proof.Blowfish.AArch64.Lanes
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.MlKem.AArch64.Cbd16.Lanes
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Small
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
public meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.EtaParse
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# ML-DSA on AArch64: the secrets' coefficients from three SHAKE256 streams, verified

`code` writes the polynomials that `RejBoundedPoly` samples from the three
streams, and small ones where a stream has too few accepted half-bytes
(`Result`), and leaks only which half-bytes are accepted.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.EtaParse

open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.EtaParse
open VG.Proof.MlDsa.Sample
open VG.Proof.MlKem.AArch64 (VUpd Only Keep wp_vop wp_strw wp_lsr wp_and wp_add wp_nil only_write wp_ldrq wp_scalar
  wp_addImm wp_subImm wp_movz vupd_setV)
open VG.Proof.MlKem.AArch64.Codec16 (vbyte_word)

/-! ## The accepted half-bytes -/

/-- The half-bytes of `L`. -/
def halves (L : List Byte) : List Nat := L.flatMap fun z => [z.toNat % 16, z.toNat / 16]

/-- Those that are accepted. -/
def accepted (η : Nat) (xs : List Nat) : List Nat := xs.filter (· < bound η)

/-- The coefficient of a half-byte, as the standard has it. -/
def coeffZ (η x : Nat) : Zq := Fin.ofNat _ (coeff η x)

theorem accepted_append (η : Nat) (xs ys : List Nat) : accepted η (xs ++ ys) = accepted η xs ++ accepted η ys :=
  List.filter_append ..

theorem hbTry_eq {η : Nat} (hη : η = 2 ∨ η = 4) (a : List Zq) {b : Nat} (hb : b < 16) :
    hbTry η a b = a ++ (accepted η [b]).map (coeffZ η) := by
  have h : ∀ η ∈ [2, 4], ∀ b < 16, (match coeffFromHalfByte η b with | some c => [ofInt c] | none => []) =
    (accepted η [b]).map (coeffZ η) := by decide +kernel
  rw [← h η (by simpa using hη) b hb, hbTry]
  split <;> simp_all

theorem rbStep_eq {η : Nat} (hη : η = 2 ∨ η = 4) {a : List Zq} (ha : a.length ≤ 256) (z : Byte) :
    rbStep η a z = (a ++ (accepted η (halves [z])).map (coeffZ η)).take 256 := by
  have hz := z.isLt
  have e : halves [z] = [z.toNat % 16] ++ [z.toNat / 16] := rfl
  rw [rbStep, hbTry_eq hη _ (b := z.toNat % 16) (by omega), hbTry_eq hη _ (b := z.toNat / 16) (by omega), e, accepted_append, List.map_append,
    ← List.append_assoc]
  generalize hx : (accepted η [z.toNat % 16]).map (coeffZ η) = x
  generalize hy : (accepted η [z.toNat / 16]).map (coeffZ η) = y
  have l1 : x.length ≤ 1 := by rw [← hx, List.length_map]; exact List.length_filter_le _ _
  have l2 : y.length ≤ 1 := by rw [← hy, List.length_map]; exact List.length_filter_le _ _
  change (if a.length < 256 then if (a ++ x).length < 256 then _ else _ else _) = _
  have la : (a ++ x).length = a.length + x.length := List.length_append
  split
  · split
    · rw [List.take_of_length_le (by rw [List.length_append]; omega)]
    · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- The loop's coefficients are those of the first 256 accepted half-bytes. -/
theorem rbFold_eq {η : Nat} (hη : η = 2 ∨ η = 4) : ∀ {a : List Zq} (_ : a.length ≤ 256) (L : List Byte),
    rbFold η a L = (a ++ (accepted η (halves L)).map (coeffZ η)).take 256
  | a, ha, [] => by rw [rbFold]; exact ((congrArg _ (List.append_nil a)).trans (List.take_of_length_le ha)).symm
  | a, ha, z :: L => by
    rw [rbFold, rbFold_eq hη (rbStep_length_le ha z), rbStep_eq hη ha,
      show halves (z :: L) = halves [z] ++ halves L from rfl, accepted_append, List.map_append, ← List.append_assoc]
    generalize a ++ _ = b
    rw [List.take_append, List.take_append (l₁ := b), List.take_take, Nat.min_self]
    by_cases h : b.length ≤ 256
    · rw [List.take_of_length_le h]
    · rw [List.length_take, Nat.min_eq_left (by omega), Nat.sub_self, Nat.sub_eq_zero_of_le (by omega)]

theorem rbFold_length {η : Nat} (hη : η = 2 ∨ η = 4) (L : List Byte) :
    (rbFold η [] L).length = min 256 (accepted η (halves L)).length := by
  rw [rbFold_eq hη (Nat.zero_le _), List.length_take, List.nil_append, List.length_map]
theorem getD_lt {l : List Nat} {k : Nat} (h : k < l.length) : l.getD k 0 = l[k] := by
  simp [List.getD_eq_getElem?_getD, h]

/-! ## Which of four half-bytes are accepted -/

/-- The number with the bits `p`. -/
def m4 (p : Nat → Bool) : Nat := (p 0).toNat + 2 * (p 1).toNat + 4 * (p 2).toNat + 8 * (p 3).toNat

theorem m4_lt (p : Nat → Bool) : m4 p < 16 := by
  unfold m4; cases p 0 <;> cases p 1 <;> cases p 2 <;> cases p 3 <;> decide

/-- Where the `k`th one is. -/
def sel (m k : Nat) : Nat := if k < 3 then (bits m).getD k 0 else 3

theorem word_eq (y : BitVec 32) : y = BitVec.ofNat 32 ((y.extractLsb' (8 * 0) 8).toNat + 256 * (y.extractLsb' (8 * 1) 8).toNat +
      65536 * (y.extractLsb' (8 * 2) 8).toNat + 16777216 * (y.extractLsb' (8 * 3) 8).toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := y.isLt
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem word_byte (x : BitVec 128) (e : Nat) {k : Nat} (hk : k < 4) :
    (vword x e).extractLsb' (8 * k) 8 = vbyte x (4 * e + k) := by
  rw [vbyte_word, show (4 * e + k) / 4 = e by omega, show (4 * e + k) % 4 = k by omega]

theorem mask_word {y : BitVec 32} {p : Nat → Bool}
    (h : ∀ k < 4, y.extractLsb' (8 * k) 8 = if p k then BitVec.ofNat 8 (2 ^ k) else 0) :
    (y * 0x01010101#32) >>> 24 = BitVec.ofNat 32 (m4 p) := by
  rw [word_eq y, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  unfold m4
  cases p 0 <;> cases p 1 <;> cases p 2 <;> cases p 3 <;> decide +kernel

theorem accepted_four (η a b c d : Nat) : accepted η [a, b, c, d] =
    (bits (m4 fun k => decide ([a, b, c, d].getD k 0 < bound η))).map fun i => [a, b, c, d].getD i 0 := by
  simp only [m4, List.getD_cons_zero, List.getD_cons_succ, accepted, List.filter_cons, List.filter_nil]
  cases decide (a < bound η) <;> cases decide (b < bound η) <;> cases decide (c < bound η) <;>
    cases decide (d < bound η) <;> rfl

theorem sel_bits : ∀ m < 16, (bits m).length ≤ 4 ∧ ∀ k < (bits m).length, sel m k = (bits m).getD k 0 ∧ sel m k < 4 := by decide +kernel

/-- The constants, in a vector file. -/
structure Tabs (η : Nat) (V : VReg → BitVec 128) : Prop where
  tab : ∀ t ∈ tables ++ etaTables η, ∀ i < 16, (vbyte (V t.1) i).toNat = t.2 i
  zero : V .v22 = 0

theorem Tabs.keep {η : Nat} {V W : VReg → BitVec 128} (h : Tabs η V)
    (hv : ∀ r ∈ [VReg.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v25, .v26, .v27, .v28, .v29, .v30], W r = V r) : Tabs η W := by
  refine ⟨fun t ht i hi => ?_, (hv _ (by decide)).trans h.zero⟩
  rw [hv t.1 ?_, h.tab t ht i hi]
  revert ht
  simp only [tables, etaTables, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

/-- The half-bytes of word `w` of `x`. -/
def four (x : BitVec 128) (w : Nat) : List Nat := (List.range 4).map fun k => (vbyte x (4 * w + k)).toNat

/-- The mask of the accepted ones. -/
def mask (η : Nat) (x : BitVec 128) (w : Nat) : Nat := m4 fun k => decide ((vbyte x (4 * w + k)).toNat < bound η)

theorem accepted_word (η : Nat) (x : BitVec 128) (w : Nat) :
    accepted η (four x w) = (bits (mask η x w)).map fun i => (four x w).getD i 0 := accepted_four η _ _ _ _

variable {is : List Instr} {s : State} {Q : State → Prop}

/-- The vector instructions of `pick`. -/
abbrev pickV (v : VReg) : List Instr := (pick v).take 10

theorem ones_word {η : Nat} {V : VReg → BitVec 128} (h : Tabs η V) {e : Nat} (he : e < 4) : vword (V .v23) e = 0x01010101#32 := by
  have hb (k : Nat) (hk : k < 4) : ((vword (V .v23) e).extractLsb' (8 * k) 8).toNat = 1 := by
    rw [word_byte _ _ hk]; exact h.tab (.v23, fun _ => 1) (by simp [tables]) _ (by omega)
  rw [word_eq (vword (V .v23) e), hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]

theorem vbyte_and (a b : BitVec 128) (e : Nat) : vbyte (a &&& b) e = vbyte a e &&& vbyte b e := by
  simp only [vbyte, BitVec.extractLsb'_and]

theorem vbyte_orr (a b : BitVec 128) (e : Nat) : vbyte (a ||| b) e = vbyte a e ||| vbyte b e := by
  simp only [vbyte, BitVec.extractLsb'_or]

theorem spread : ∀ m < 16, ∀ k < 4, ((BitVec.ofNat 32 m * 0x01010101#32).extractLsb' (8 * k) 8).toNat = m := by decide +kernel

theorem hi_byte (x y : BitVec 128) {i : Nat} (hi : i < 16) :
    vbyte (VArr.b16.map2 (fun w x y => if VCmpOp.hi.test x y then BitVec.allOnes w else 0) x y) i =
      if decide ((vbyte y i).toNat < (vbyte x i).toNat) then BitVec.allOnes 8 else 0 := by
  simp only [VArr.map2, vbyte_ofVBytes _ hi, VCmpOp.test]
  rfl

theorem tbl_byte {T x : BitVec 128} {i j : Nat} (hi : i < 16) (hj : (vbyte x i).toNat = j) (h : j < 16) :
    vbyte (ofVBytes fun i => let idx := (vbyte x i).toNat; if idx < 16 then vbyte T idx else 0) i = vbyte T j := by
  rw [vbyte_ofVBytes _ hi, hj]; exact ite_eq_left h

theorem small_byte : ∀ m < 16, ∀ k < 4, ((BitVec.ofNat 32 m).extractLsb' (8 * k) 8).toNat = if k = 0 then m else 0 := by
  decide +kernel

theorem or_row : ∀ m < 16, ∀ k < 4, m ||| 16 * k = m + 16 * k := by decide
theorem or_word : ∀ m < 4, ∀ k < 4, m ||| 4 * k = 4 * k + m := by decide

theorem bits_lt : ∀ m < 16, ∀ k < 3, (bits m).getD k 0 < 4 := by decide +kernel

theorem pickV_ok {η : Nat} {v : VReg} (hv : v ∉ [VReg.v5, .v6]) (h : Tabs η s.v)
    (k : ∀ t, t.gpr = s.gpr → t.mem = s.mem → t.rd = s.rd → t.wr = s.wr → t.sp = s.sp →
      (∀ r, r ≠ .v5 → r ≠ .v6 → t.v r = s.v r) →
      (∀ w < 4, vword (t.v .v6) w = BitVec.ofNat 32 (accepted η (four (s.v v) w)).length) →
      (∀ w < 4, ∀ k < (accepted η (four (s.v v) w)).length, (vbyte (t.v .v5) (4 * w + k)).toNat = (accepted η (four (s.v v) w)).getD k 0) →
      WP isa (.block is) t Q) : WP isa (.block (pickV v ++ is)) s Q := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  change WP isa (.block ([.vop (.cmp .hi .b16 .v5 .v17 v), .vop (.logic .and .v5 .v5 .v18), .vop (.mul .v5 .v5 .v23),
    .vop (.shift .ushr .s4 .v5 .v5 24), .vop (.tbl .v6 .v27 .v5), .vop (.mul .v5 .v5 .v23),
    .vop (.logic .orr .v5 .v5 .v25), .vop (.tblN false 3 .v5 .v28 .v5), .vop (.logic .orr .v5 .v5 .v26),
    .vop (.tbl .v5 v .v5)] ++ is)) s Q
  refine wp_vop (d := .v5) rfl fun a ha => wp_vop (d := .v5) rfl fun b hb => wp_vop (d := .v5) rfl fun c hc =>
    wp_vop (d := .v5) rfl fun d hd => ?_
  have m1 : ∀ w < 4, vword (d.v .v5) w = BitVec.ofNat 32 (mask η (s.v v) w) := fun w hw => by
    rw [hd.v, vword_map2 _ _ _ hw, hc.v, vword_map2 _ _ _ hw, hb.get .v23, ha.get .v23, ones_word h hw]
    refine mask_word fun k hk => ?_
    have hi : 4 * w + k < 16 := by omega
    rw [word_byte _ _ hk, hb.v, vbyte_and, ha.v, ha.get .v18]
    have h17 := h.tab (.v17, fun _ => bound η) (by simp [tables, etaTables]) (4 * w + k) hi
    have h18 := h.tab (.v18, fun i => 2 ^ (i % 4)) (by simp [tables]) (4 * w + k) hi
    simp only [show (4 * w + k) % 4 = k by omega] at h17 h18
    rw [hi_byte _ _ hi, h17]
    split
    · rw [BitVec.allOnes_and]; exact BitVec.eq_of_toNat_eq (by rw [h18, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide)])
    · exact BitVec.zero_and
  have hm (w : Nat) : mask η (s.v v) w < 16 := m4_lt _
  have v5 (r : VReg) (h5 : r ≠ .v5) : d.v r = s.v r := by rw [hd.get r h5, hc.get r h5, hb.get r h5, ha.get r h5]
  refine wp_vop (d := .v6) rfl fun e he => wp_vop (d := .v5) rfl fun f hf => wp_vop (d := .v5) rfl fun g hg => ?_
  have m2 : ∀ w < 4, ∀ k < 4, (vbyte (g.v .v5) (4 * w + k)).toNat = mask η (s.v v) w + 16 * k := fun w hw k hk => by
    have h25 := h.tab (.v25, fun i => 16 * (i % 4)) (by simp [tables]) (4 * w + k) (by omega)
    simp only [show (4 * w + k) % 4 = k by omega] at h25
    rw [hg.v, vbyte_orr, BitVec.toNat_or, hf.get .v25, he.get .v25, v5 .v25 (by decide), h25, ← word_byte _ _ hk, hf.v,
      vword_map2 _ _ _ hw, he.get .v5, m1 w hw, he.get .v23, v5 .v23 (by decide), ones_word h hw, spread _ (hm w) k hk,
      or_row _ (hm w) k hk]
  have g6 (r : VReg) (h5 : r ≠ .v5) : g.v r = e.v r := by rw [hg.get r h5, hf.get r h5]
  have gs (r : VReg) (h5 : r ≠ .v5) (h6 : r ≠ .v6) : g.v r = s.v r := by rw [g6 r h5, he.get r h6, v5 r h5]
  refine wp_vop (d := .v5) rfl fun i hi => wp_vop (d := .v5) rfl fun j hj => wp_vop (d := .v5) rfl fun t ht => ?_
  have m3 : ∀ w < 4, ∀ k < 4, (vbyte (i.v .v5) (4 * w + k)).toNat = if k < 3 then (bits (mask η (s.v v) w)).getD k 0 else 0 :=
    fun w hw k hk => by
    have hb := m2 w hw k hk
    have hm := hm w
    have q1 : (mask η (s.v v) w + 16 * k) / 16 = k := by omega
    have q2 : (mask η (s.v v) w + 16 * k) % 16 = mask η (s.v v) w := by omega
    rw [hi.v, vbyte_ofVBytes _ (by omega)]
    simp only [hb]
    by_cases h3 : k < 3
    · rw [ite_eq_left (by omega), ite_eq_left h3, tableByte, q1, q2]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact (congrArg (fun x => (vbyte x _).toNat) (gs .v28 (by decide) (by decide))).trans
          (h.tab (.v28, fun i => (bits i).getD 0 0) (by simp [tables]) _ hm)
      · exact (congrArg (fun x => (vbyte x _).toNat) (gs .v29 (by decide) (by decide))).trans
          (h.tab (.v29, fun i => (bits i).getD 1 0) (by simp [tables]) _ hm)
      · exact (congrArg (fun x => (vbyte x _).toNat) (gs .v30 (by decide) (by decide))).trans
          (h.tab (.v30, fun i => (bits i).getD 2 0) (by simp [tables]) _ hm)
    · rw [ite_eq_right (by omega), ite_eq_right h3]; rfl
  have m4 : ∀ w < 4, ∀ k < 4, (vbyte (j.v .v5) (4 * w + k)).toNat = 4 * w + sel (mask η (s.v v) w) k := fun w hw k hk => by
    have h26 := h.tab (.v26, fun i => i / 4 * 4 + i % 4 / 3 * 3) (by simp [tables]) (4 * w + k) (by omega)
    simp only [show (4 * w + k) % 4 = k by omega, show (4 * w + k) / 4 = w by omega] at h26
    rw [hj.v, vbyte_orr, BitVec.toNat_or, m3 w hw k hk, hi.get .v26, gs .v26 (by decide) (by decide), h26, sel]
    by_cases h3 : k < 3
    · rw [ite_eq_left h3, ite_eq_left h3, show w * 4 + k / 3 * 3 = 4 * w by omega]
      exact or_word _ (bits_lt _ (hm w) k h3) w hw
    · rw [ite_eq_right h3, ite_eq_right h3, Nat.zero_or]; omega
  refine k t ?_ ?_ ?_ ?_ ?_ (fun r h5 h6 => ?_) (fun w hw => ?_) fun w hw k hk => ?_
  · rw [ht.gpr, hj.gpr, hi.gpr, hg.gpr, hf.gpr, he.gpr, hd.gpr, hc.gpr, hb.gpr, ha.gpr]
  · rw [ht.mem, hj.mem, hi.mem, hg.mem, hf.mem, he.mem, hd.mem, hc.mem, hb.mem, ha.mem]
  · rw [ht.rd, hj.rd, hi.rd, hg.rd, hf.rd, he.rd, hd.rd, hc.rd, hb.rd, ha.rd]
  · rw [ht.wr, hj.wr, hi.wr, hg.wr, hf.wr, he.wr, hd.wr, hc.wr, hb.wr, ha.wr]
  · rw [ht.sp, hj.sp, hi.sp, hg.sp, hf.sp, he.sp, hd.sp, hc.sp, hb.sp, ha.sp]
  · rw [ht.get r h5, hj.get r h5, hi.get r h5, gs r h5 h6]
  · have hl := hm w
    have hb (k : Nat) (hk : k < 4) : ((vword (t.v .v6) w).extractLsb' (8 * k) 8).toNat = if k = 0 then (bits (mask η (s.v v) w)).length else 0 := by
      have hx : (vbyte (d.v .v5) (4 * w + k)).toNat = if k = 0 then mask η (s.v v) w else 0 := by
        rw [← word_byte _ _ hk, m1 w hw, small_byte _ hl k hk]
      have hj' : (if k = 0 then mask η (s.v v) w else 0) < 16 := by split <;> omega
      rw [word_byte _ _ hk, ht.get .v6, hj.get .v6, hi.get .v6, g6 .v6 (by decide), he.v, tbl_byte (by omega) hx hj',
        v5 .v27 (by decide), h.tab (.v27, fun i => (bits i).length) (by simp [tables]) _ hj']
      split <;> rfl
    rw [word_eq (vword (t.v .v6) w), hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), accepted_word,
      List.length_map]
    rfl
  · rw [accepted_word, List.length_map] at hk
    have hs := sel_bits _ (hm w)
    have hk4 : k < 4 := by omega
    rw [ht.v, tbl_byte (by omega) (m4 w hw k hk4) (by have := (hs.2 k hk).2; omega), accepted_word]
    rw [getD_lt (by rw [List.length_map]; exact hk), List.getElem_map, ← getD_lt hk,
      ← (hs.2 k hk).1, four, getD_lt (by rw [List.length_map, List.length_range]; exact (hs.2 k hk).2),
      List.getElem_map, List.getElem_range, hj.get v hv.1, hi.get v hv.1, gs v hv.1 hv.2]

/-! ## The buffer -/

/-- The buffer at `p` starts with `A`. -/
def Buf (m : Mem) (p : Addr) (A : List Nat) : Prop := ∀ i < A.length, (m (p + BitVec.ofNat 64 i)).toNat = A.getD i 0

theorem Buf.put {m : Mem} {p : Addr} {A F : List Nat} {w : BitVec 32} (h : Buf m p A) (hA : A.length ≤ 4096) (hF : F.length ≤ 4)
    (hw : ∀ k < F.length, (w.extractLsb' (8 * k) 8).toNat = F.getD k 0) :
    Buf (m.writeW (p + BitVec.ofNat 64 A.length) w) p (A ++ F) := by
  intro i hi
  rw [List.length_append] at hi
  have e : p + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 A.length) = BitVec.ofNat 64 i - BitVec.ofNat 64 A.length := by
    grind
  change ((m.write (p + BitVec.ofNat 64 A.length) 4 w) _).toNat = _
  simp only [Mem.write]
  by_cases hl : i < A.length
  · have hn : ¬ (p + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 A.length)).toNat < 4 := by
      rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    simp only [hn, ite_false]
    rw [h i hl, getD_lt hl, getD_lt (by rw [List.length_append]; omega), List.getElem_append_left hl]
  · have hn : (p + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 A.length)).toNat = i - A.length := by
      rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    simp only [hn, show i - A.length < 4 by omega, ite_true]
    rw [getD_lt (by rw [List.length_append]; omega), List.getElem_append_right (by omega), ← getD_lt]
    exact hw _ (by omega)

theorem counts : ∀ a < 5, ∀ b < 5, BitVec.ofNat 64 (a + 2 ^ 32 * b) &&& 7#64 = BitVec.ofNat 64 a ∧
    BitVec.ofNat 64 (a + 2 ^ 32 * b) >>> 32 = BitVec.ofNat 64 b := by decide +kernel

/-- What `put` writes. -/
structure Put (p : Addr) (A : List Nat) (d c : Reg) (s t : State) : Prop where
  buf : Buf t.mem p A
  x6 : t.gpr .x6 = p + BitVec.ofNat 64 A.length
  keep : Keep [d, c, .x6, .x17] s t
  frame : Frame [⟨p, 288⟩] s.mem t.mem

theorem put_ok {p : Addr} {A F G : List Nat} {d c : Reg} (hr : d ≠ c ∧ d ∉ [Reg.x6, .x17, .x11] ∧ c ∉ [Reg.x6, .x17, .x11])
    (hb' : Buf s.mem p A) (h6 : s.gpr .x6 = p + BitVec.ofNat 64 A.length) (h11 : s.gpr .x11 = 7#64)
    (hA : A.length ≤ 280) (hF : F.length ≤ 4) (hG : G.length ≤ 4) (hw : InRegions s.wr p 288)
    (hc : s.gpr c = BitVec.ofNat 64 (F.length + 2 ^ 32 * G.length))
    (h0 : ∀ k < F.length, (((s.gpr d).extractLsb' 0 32).extractLsb' (8 * k) 8).toNat = F.getD k 0)
    (h1 : ∀ k < G.length, (((s.gpr d).extractLsb' 32 32).extractLsb' (8 * k) 8).toNat = G.getD k 0) :
    WP isa (.block (put d c)) s (Put p (A ++ F ++ G) d c s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨hdc, ⟨d6, d17, d11⟩, c6, c17, c11⟩ := hr
  have hk := counts _ (by omega : F.length < 5) _ (by omega : G.length < 5)
  have hin {n : Nat} (hn : n ≤ 284) : InRegions s.wr (p + BitVec.ofNat 64 n) 4 := CallLay.inRegions_sub hw (by omega) (by omega)
  have hf' {m m' : Mem} {n : Nat} {v : BitVec 32} (hn : n ≤ 284) (hf : Frame [⟨p, 288⟩] m m') :
      Frame [⟨p, 288⟩] m (m'.writeW (p + BitVec.ofNat 64 n) v) :=
    hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega) (by omega))
  unfold put
  refine wp_strw (a := p + BitVec.ofNat 64 A.length) (by decide) (by rw [h6]; exact BitVec.add_zero _) (hin (by omega)) fun a ha => ?_
  refine wp_lsr (by decide) fun b hb eb => wp_and fun e he ee => wp_lsr (by decide) fun f hf ef => wp_add fun g hg eg => ?_
  have b1 := hb.gpr
  have e1 := he.gpr
  have f1 := hf.gpr
  have g1 := hg.gpr
  simp only [List.mem_singleton] at b1 e1 f1 g1
  have x17 : f.gpr .x17 = BitVec.ofNat 64 F.length := by
    rw [f1 _ (Ne.symm c17), ee, b1 _ (Ne.symm hdc), b1 _ (Ne.symm d11), ha.gpr, hc, h11, hk.1]
  have g6 : g.gpr .x6 = p + BitVec.ofNat 64 (A ++ F).length := by
    rw [eg, x17, f1 _ (Ne.symm c6), e1 _ (by decide), b1 _ (Ne.symm d6), ha.gpr, h6, Offset.add_add, List.length_append]
  have gd : g.gpr d = s.gpr d >>> 32 := by
    rw [g1 _ d6, f1 _ hdc, e1 _ d17, eb, ha.gpr]
  have gc : g.gpr c = BitVec.ofNat 64 G.length := by
    rw [g1 _ c6, ef, e1 _ c17, b1 _ (Ne.symm hdc), ha.gpr, hc, hk.2]
  have gm : g.mem = s.mem.writeW (p + BitVec.ofNat 64 A.length) ((s.gpr d).setWidth 32) := by
    rw [hg.mem, hf.mem, he.mem, hb.mem, ha.mem]
  have l2 : (A ++ F).length ≤ 284 := by rw [List.length_append]; omega
  refine wp_strw (a := p + BitVec.ofNat 64 (A ++ F).length) (by decide) (by rw [g6]; exact BitVec.add_zero _)
    (by rw [hg.wr, hf.wr, he.wr, hb.wr, ha.wr]; exact hin l2) fun i hi => wp_add fun t ht et => wp_nil ?_
  have k1 : Keep [d, c, .x6, .x17] s t := by
    refine Keep.mono ((((((ha.keep.trans hb.keep).trans he.keep).trans hf.keep).trans hg.keep).trans hi.keep).trans ht.keep) ?_
    simp
  refine ⟨?_, ?_, k1, ?_⟩
  · rw [ht.mem, hi.mem, gm]
    refine Buf.put (Buf.put hb' (by omega) hF ?_) (by omega) hG ?_
    · exact h0
    · rw [gd]; exact h1
  · rw [et, hi.gpr, g6, gc, Offset.add_add, List.length_append (as := A ++ F)]
  · rw [ht.mem, hi.mem, gm]; exact hf' l2 (hf' (by omega) (Frame.refl _ _))

/-- The bytes of `x`. -/
def nibs (x : BitVec 128) : List Nat := (List.range 16).map fun i => (vbyte x i).toNat

theorem nibs_eq (x : BitVec 128) : nibs x = four x 0 ++ four x 1 ++ (four x 2 ++ four x 3) := rfl

theorem wp_umovx {d : Reg} {n : VReg} {i : Nat} (hi : i < 2)
    (k : ∀ t, Only [d] s t → t.v = s.v → t.gpr d = vdword (s.v n) i → WP isa (.block is) t Q) :
    WP isa (.block (.umov .x d n i :: is)) s Q :=
  VG.Proof.MlKem.AArch64.WP.cons (s' := s.write .x d ((s.v n).extractLsb' (64 * i) 64))
    (by simp [reduceExec, Size.bits, show i * 64 < 128 by omega]) (k _ (only_write _ _ _ _) rfl (by simp [State.write, vdword, Size.bits]))

theorem dword_word (x : BitVec 128) {i j : Nat} (hj : j < 2) : (vdword x i).extractLsb' (32 * j) 32 = vword x (2 * i + j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [vdword, vword, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, show 32 * j + b < 64 by omega]
  exact congrArg _ (by omega)

theorem dword_words (x : BitVec 64) : x = BitVec.ofNat 64 ((x.extractLsb' (32 * 0) 32).toNat + 2 ^ 32 * (x.extractLsb' (32 * 1) 32).toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- What `pick` leaves of the half-bytes `F i` of the four words. -/
structure Picked (F : Nat → List Nat) (s t : State) : Prop where
  keep : Keep [.x13, .x14, .x15, .x16] s t
  v : ∀ r, r ≠ .v5 → r ≠ .v6 → t.v r = s.v r
  mem : t.mem = s.mem
  x15 : t.gpr .x15 = BitVec.ofNat 64 ((F 0).length + 2 ^ 32 * (F 1).length)
  x16 : t.gpr .x16 = BitVec.ofNat 64 ((F 2).length + 2 ^ 32 * (F 3).length)
  b0 : ∀ k < (F 0).length, (((t.gpr .x13).extractLsb' 0 32).extractLsb' (8 * k) 8).toNat = (F 0).getD k 0
  b1 : ∀ k < (F 1).length, (((t.gpr .x13).extractLsb' 32 32).extractLsb' (8 * k) 8).toNat = (F 1).getD k 0
  b2 : ∀ k < (F 2).length, (((t.gpr .x14).extractLsb' 0 32).extractLsb' (8 * k) 8).toNat = (F 2).getD k 0
  b3 : ∀ k < (F 3).length, (((t.gpr .x14).extractLsb' 32 32).extractLsb' (8 * k) 8).toNat = (F 3).getD k 0

theorem accepted_four_le (η : Nat) (x : BitVec 128) (w : Nat) : (accepted η (four x w)).length ≤ 4 :=
  Nat.le_trans (List.length_filter_le _ _) (by simp [four])

theorem pick_ok {η : Nat} {v : VReg} (hv : v ∉ [VReg.v5, .v6]) (h : Tabs η s.v) :
    WP isa (.block (pick v)) s (Picked (fun w => accepted η (four (s.v v) w)) s) := by
  change WP isa (.block (pickV v ++ _)) s _
  refine pickV_ok hv h fun a hg hm hr hw hs hv h6 h5 => ?_
  refine wp_umovx (by decide) fun b hb vb eb => wp_umovx (by decide) fun c hc vc ec => wp_umovx (by decide) fun d hd vd ed =>
    wp_umovx (by decide) fun t ht vt et => wp_nil ?_
  have l := accepted_four_le η (s.v v)
  have hk : Keep [.x13, .x14, .x15, .x16] a t := (((hb.keep.trans hc.keep).trans hd.keep).trans ht.keep).mono (by simp)
  have g13 : t.gpr .x13 = vdword (a.v .v5) 0 := by
    rw [ht.gpr _ (by decide), hd.gpr _ (by decide), hc.gpr _ (by decide), eb]
  have g14 : t.gpr .x14 = vdword (a.v .v5) 1 := by rw [ht.gpr _ (by decide), hd.gpr _ (by decide), ec, vb]
  have by5 {w : Nat} (hw : w < 4) {k : Nat} (hk : k < (accepted η (four (s.v v) w)).length) :
      ((vword (a.v .v5) w).extractLsb' (8 * k) 8).toNat = (accepted η (four (s.v v) w)).getD k 0 := by
    rw [word_byte _ _ (by have := l w; omega)]; exact h5 w hw k hk
  have cnt {i : Nat} (hi : i < 2) : vdword (a.v .v6) i =
      BitVec.ofNat 64 ((accepted η (four (s.v v) (2 * i))).length + 2 ^ 32 * (accepted η (four (s.v v) (2 * i + 1))).length) := by
    have l0 := l (2 * i + 0)
    have l1 := l (2 * i + 1)
    rw [dword_words (vdword (a.v .v6) i), dword_word _ (by decide), dword_word _ (by decide), h6 _ (by omega), h6 _ (by omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rfl
  refine ⟨⟨fun r h => by rw [hk.gpr r h, hg], by rw [hk.rd, hr], by rw [hk.wr, hw], by rw [hk.sp, hs], fun r h => ?_⟩,
    fun r h5 h6 => by rw [vt, vd, vc, vb]; exact hv r h5 h6, by rw [ht.mem, hd.mem, hc.mem, hb.mem, hm], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vt, vd, vc, vb, hv r (by rintro rfl; revert h; decide) (by rintro rfl; revert h; decide)]
  · rw [ht.gpr _ (by decide), ed, vc, vb]; exact cnt (i := 0) (by decide)
  · rw [et, vd, vc, vb]; exact cnt (i := 1) (by decide)
  · rw [g13]; intro k hk; rw [show (0 : Nat) = 32 * 0 from rfl, dword_word _ (by decide)]; exact by5 (by decide) hk
  · rw [g13]; intro k hk; rw [show (vdword (a.v .v5) 0).extractLsb' 32 32 = (vdword (a.v .v5) 0).extractLsb' (32 * 1) 32 from rfl, dword_word _ (by decide)]; exact by5 (by decide) hk
  · rw [g14]; intro k hk; rw [show (0 : Nat) = 32 * 0 from rfl, dword_word _ (by decide)]; exact by5 (by decide) hk
  · rw [g14]; intro k hk; rw [show (vdword (a.v .v5) 1).extractLsb' 32 32 = (vdword (a.v .v5) 1).extractLsb' (32 * 1) 32 from rfl, dword_word _ (by decide)]; exact by5 (by decide) hk

/-- What the puts of a vector leave. -/
structure Puts (p : Addr) (A : List Nat) (s t : State) : Prop where
  buf : Buf t.mem p A
  x6 : t.gpr .x6 = p + BitVec.ofNat 64 A.length
  keep : Keep [.x13, .x14, .x15, .x16, .x6, .x17] s t
  frame : Frame [⟨p, 288⟩] s.mem t.mem
  v : t.v = s.v

theorem puts_ok {η : Nat} {p : Addr} {A : List Nat} {x : BitVec 128} {r : State}
    (hb : Buf r.mem p A) (h6 : r.gpr .x6 = p + BitVec.ofNat 64 A.length) (h11 : r.gpr .x11 = 7#64)
    (hA : A.length ≤ 272) (hw : InRegions r.wr p 288) (hp : Picked (fun w => accepted η (four x w)) r s) :
    WP isa (.block puts) s (Puts p (A ++ accepted η (nibs x)) s) := by
  have l := accepted_four_le η x
  refine WP.mono (VG.Proof.MlKem.AArch64.WP.keepV (by rfl) (?_ : WP isa (.block puts) s fun t =>
    Buf t.mem p (A ++ accepted η (nibs x)) ∧ t.gpr .x6 = p + BitVec.ofNat 64 (A ++ accepted η (nibs x)).length ∧
      Keep [.x13, .x14, .x15, .x16, .x6, .x17] s t ∧ Frame [⟨p, 288⟩] s.mem t.mem)) fun t ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩
  unfold puts
  rw [WP.block_append_iff]
  refine WP.mono (put_ok (by decide) (hp.mem ▸ hb) (by rw [hp.keep.gpr _ (by decide), h6]) (by rw [hp.keep.gpr _ (by decide), h11])
    (by omega) (l 0) (l 1) (by rw [hp.keep.wr]; exact hw) hp.x15 hp.b0 hp.b1) fun a ha => ?_
  have hl : (A ++ accepted η (four x 0) ++ accepted η (four x 1)).length ≤ 280 := by
    have := l 0
    have := l 1
    rw [List.length_append, List.length_append]; omega
  refine WP.mono (put_ok (F := accepted η (four x 2)) (G := accepted η (four x 3)) (by decide) ha.buf ha.x6
    (by rw [ha.keep.gpr _ (by decide), hp.keep.gpr _ (by decide), h11])
    hl (l 2) (l 3) (by rw [ha.keep.wr, hp.keep.wr]; exact hw) (by rw [ha.keep.gpr _ (by decide)]; exact hp.x16)
    (by rw [ha.keep.gpr _ (by decide)]; exact hp.b2) (by rw [ha.keep.gpr _ (by decide)]; exact hp.b3)) fun b hb => ?_
  have e : A ++ accepted η (four x 0) ++ accepted η (four x 1) ++ accepted η (four x 2) ++ accepted η (four x 3) =
      A ++ accepted η (nibs x) := by
    rw [nibs_eq, accepted_append, accepted_append, accepted_append]; simp only [List.append_assoc]
  exact ⟨e ▸ hb.buf, e ▸ hb.x6, (ha.keep.trans hb.keep).mono (by simp), ha.frame.trans hb.frame⟩

/-! ## The half-bytes of sixteen bytes -/

theorem halves_bytes (m : Mem) (a : Addr) (n : Nat) : halves (Spec.Sha3.bytesAt m a n) =
    (List.range n).flatMap fun i => [(m (a + BitVec.ofNat 64 i)).toNat % 16, (m (a + BitVec.ofNat 64 i)).toNat / 16] := by
  rw [halves, Spec.Sha3.bytesAt, List.flatMap_map]

theorem zip_nibs (f g : Nat → Nat) : (List.range 16).map (fun e => if e % 2 = 0 then f (e / 2) else g (e / 2)) ++
    (List.range 16).map (fun e => if e % 2 = 0 then f (8 + e / 2) else g (8 + e / 2)) =
      (List.range 16).flatMap fun i => [f i, g i] := rfl

theorem and15 : ∀ b < 256, b &&& 15 = b % 16 := by decide +kernel

theorem ushr_byte (x y : BitVec 128) {i : Nat} (hi : i < 16) :
    vbyte (VArr.b16.map2 (fun _ _ y => y >>> 4) x y) i = vbyte y i >>> 4 := by
  simp only [VArr.map2, vbyte_ofVBytes _ hi]

theorem split_ok {η : Nat} {a : Addr} (h : Tabs η s.v) (h5 : s.gpr .x5 = a) (hr : InRegions (s.rd ++ s.wr) a 16) :
    WP isa (.block split) s fun t => Keep [.x5] s t ∧ t.mem = s.mem ∧ t.gpr .x5 = a + 16#64 ∧ Tabs η t.v ∧
      nibs (t.v .v3) ++ nibs (t.v .v4) = halves (Spec.Sha3.bytesAt s.mem a 16) := by
  unfold split
  refine wp_ldrq (a := a) (by decide) (by rw [h5]; exact BitVec.add_zero _) hr fun b hb => ?_
  refine wp_scalar (is := [.addImm .x .x5 .x5 16]) (by rfl) (P := fun t => Only [.x5] b t ∧ t.gpr .x5 = b.gpr .x5 + 16#64)
    (wp_addImm (by decide) fun s1 o1 e1 => wp_nil ⟨o1, e1⟩) fun c ⟨hc, ec⟩ vc => ?_
  refine wp_vop (d := .v1) rfl fun d hd => wp_vop (d := .v2) (x := VArr.b16.map2 (fun _ _ y => y >>> 4) (d.v .v2) (d.v .v0)) rfl fun e he =>
    wp_vop (d := .v3) rfl fun f hf => wp_vop (d := .v4) rfl fun t ht => wp_nil ?_
  have vs (r : VReg) (h0 : r ≠ .v0) (h1 : r ≠ .v1) (h2 : r ≠ .v2) (h3 : r ≠ .v3) (h4 : r ≠ .v4) : t.v r = s.v r := by
    rw [ht.get r h4, hf.get r h3, he.get r h2, hd.get r h1, vc, hb.get r h0]
  have kp : Keep [.x5] s t := (((((hb.keep.trans hc.keep).trans hd.keep).trans he.keep).trans hf.keep).trans ht.keep).mono (by simp)
  have v0 : c.v .v0 = s.mem.read a 16 := by rw [vc, hb.v]
  have mb {i : Nat} (hi : i < 16) : vbyte (s.mem.read a 16) i = s.mem (a + BitVec.ofNat 64 i) := Mem.extractLsb'_read s.mem a hi
  have h16 : c.v .v16 = s.v .v16 := by rw [vc, hb.get .v16]
  have lo {i : Nat} (hi : i < 16) : (vbyte (e.v .v1) i).toNat = (s.mem (a + BitVec.ofNat 64 i)).toNat % 16 := by
    have h15 := h.tab (.v16, fun _ => 15) (by simp [tables]) i hi
    rw [he.get .v1, hd.v, vbyte_and, BitVec.toNat_and, v0, mb hi, h16, h15]
    exact and15 _ (BitVec.isLt _)
  have hi' {i : Nat} (hi : i < 16) : (vbyte (e.v .v2) i).toNat = (s.mem (a + BitVec.ofNat 64 i)).toNat / 16 := by
    rw [he.v, hd.get .v0, v0, ushr_byte _ _ hi, BitVec.toNat_ushiftRight, mb hi, Nat.shiftRight_eq_div_pow]
  refine ⟨kp, by rw [ht.mem, hf.mem, he.mem, hd.mem, hc.mem, hb.mem], by rw [ht.gpr, hf.gpr, he.gpr, hd.gpr, ec, hb.gpr, h5],
    h.keep fun r hr => vs r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)
      (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide), ?_⟩
  rw [halves_bytes, ← zip_nibs]
  refine congr (congrArg _ (List.map_congr_left fun i hi => ?_)) (List.map_congr_left fun i hi => ?_)
  · have hi := List.mem_range.mp hi
    rw [ht.get .v3, hf.v, VG.Proof.Blowfish.AArch64.vbyte_zip1 _ _ hi, ← lo (by omega), ← hi' (by omega)]
    split <;> rfl
  · have hi := List.mem_range.mp hi
    rw [ht.v, VG.Proof.Blowfish.AArch64.vbyte_zip2 _ _ hi, hf.get .v1, hf.get .v2, ← lo (by omega), ← hi' (by omega)]
    split <;> rfl

/-! ## The accepted half-bytes of a stream -/

/-- The registers the first loop writes. -/
abbrev cRegs : List Reg := [.x5, .x6, .x7, .x13, .x14, .x15, .x16, .x17]

/-- What the first loop needs of the stream at `a`, of `16N` bytes, and the buffer at `p`. -/
structure CEnv (η : Nat) (a p : Addr) (N : Nat) (r : State) : Prop where
  n1 : 1 ≤ N
  n2 : N ≤ 42
  ri : InRegions (r.rd ++ r.wr) a 680
  rb : InRegions r.wr p 288
  dj : (Region.mk a 680).Disjoint ⟨p, 288⟩
  nw : p.toNat + 288 ≤ 2 ^ 64
  x8 : r.gpr .x8 = p + 256#64
  x9 : r.gpr .x9 = 0#64
  x11 : r.gpr .x11 = 7#64

/-- What is accepted of the first `16k` bytes. -/
def acc (η : Nat) (m : Mem) (a : Addr) (k : Nat) : List Nat := accepted η (halves (Spec.Sha3.bytesAt m a (16 * k)))

/-- After `k` iterations. -/
structure CInv (η : Nat) (a p : Addr) (N : Nat) (r : State) (k : Nat) (s : State) : Prop where
  tabs : Tabs η s.v
  buf : Buf s.mem p (acc η r.mem a k)
  x5 : s.gpr .x5 = a + BitVec.ofNat 64 (16 * k)
  x6 : s.gpr .x6 = p + BitVec.ofNat 64 (acc η r.mem a k).length
  x7 : s.gpr .x7 = BitVec.ofNat 64 (N - k)
  keep : Keep cRegs r s
  frame : Frame [⟨p, 288⟩] r.mem s.mem

theorem acc_succ (η : Nat) (m : Mem) (a : Addr) (k : Nat) : acc η m a (k + 1) =
    acc η m a k ++ accepted η (halves (Spec.Sha3.bytesAt m (a + BitVec.ofNat 64 (16 * k)) 16)) := by
  rw [acc, Nat.mul_succ, VG.Proof.MlKem.bytesAt_add, halves, List.flatMap_append, accepted_append]; rfl

theorem acc_add_le (η : Nat) (m : Mem) (a : Addr) (k : Nat) : (acc η m a (k + 1)).length ≤ (acc η m a k).length + 32 := by
  rw [acc_succ, List.length_append, halves_bytes]
  exact Nat.add_le_add_left (List.length_filter_le _ _) _

theorem compact_ok {η : Nat} {a p : Addr} {N k : Nat} {r : State} (hE : CEnv η a p N r) (h : CInv η a p N r k s) (hk : k < N)
    (hl : (acc η r.mem a k).length < 256) : WP isa compact s fun t => CInv η a p N r (k + 1) t ∧
      t.gpr .x13 = if 256 ≤ (acc η r.mem a (k + 1)).length then 0#64 else BitVec.ofNat 64 (N - (k + 1)) := by
  have n2 := hE.n2
  have hwr : InRegions s.wr p 288 := by rw [h.keep.wr]; exact hE.rb
  unfold compact
  refine WP.seq (WP.mono (split_ok (a := a + BitVec.ofNat 64 (16 * k)) h.tabs h.x5
    (by rw [h.keep.rd, h.keep.wr]; exact CallLay.inRegions_sub hE.ri (by omega) (by omega))) fun b ⟨kb, mb, x5, tb, nb⟩ => ?_)
  refine WP.seq (WP.mono (pick_ok (v := .v3) (by decide) tb) fun c hc => ?_)
  refine WP.seq (WP.mono (puts_ok (A := acc η r.mem a k) (mb ▸ h.buf) (by rw [kb.gpr _ (by decide), h.x6])
    (by rw [kb.gpr _ (by decide), h.keep.gpr _ (by decide), hE.x11]) (by omega) (by rw [kb.wr]; exact hwr) hc) fun d hd => ?_)
  have nl (x : BitVec 128) : (accepted η (nibs x)).length ≤ 16 := Nat.le_trans (List.length_filter_le _ _) (by simp [nibs])
  have td : Tabs η d.v := hd.v ▸ tb.keep fun r hr => hc.v r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)
  have kd := ((kb.trans hc.keep).trans hd.keep)
  refine WP.seq (WP.mono (pick_ok (v := .v4) (by decide) td) fun e he => ?_)
  refine WP.seq (WP.mono (puts_ok (A := acc η r.mem a k ++ accepted η (nibs (b.v .v3))) hd.buf hd.x6
    (by rw [kd.gpr _ (by decide), h.keep.gpr _ (by decide), hE.x11]) (by have := nl (b.v .v3); rw [List.length_append]; omega)
    (by rw [kd.wr]; exact hwr) he) fun f hf => ?_)
  have kf : Keep cRegs s f := ((kd.trans he.keep).trans hf.keep).mono (by simp)
  have mem : Frame [⟨p, 288⟩] s.mem f.mem := by
    have h1 := hd.frame
    have h2 := hf.frame
    rw [hc.mem, mb] at h1
    rw [he.mem] at h2
    exact h1.trans h2
  have ea : acc η r.mem a k ++ accepted η (nibs (b.v .v3)) ++ accepted η (nibs (d.v .v4)) = acc η r.mem a (k + 1) := by
    rw [List.append_assoc, ← accepted_append, hd.v, hc.v .v4 (by decide) (by decide), nb, acc_succ,
      VG.Proof.MlKem.bytesAt_frame h.frame (fun q hq => by rw [List.mem_singleton.mp hq]; exact hE.dj.sub_left (Offset.sub_base _ (by omega))) (by decide)]
  rw [ea] at hf
  have tf : Tabs η f.v := hf.v ▸ td.keep fun r hr => he.v r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)
  have hlen := acc_add_le η r.mem a k
  have ff := h.frame.trans mem
  have x7 : f.gpr .x7 = BitVec.ofNat 64 (N - k) := by
    rw [hf.keep.gpr _ (by decide), he.keep.gpr _ (by decide), kd.gpr _ (by decide), h.x7]
  have x5' : f.gpr .x5 = a + BitVec.ofNat 64 (16 * (k + 1)) := by
    rw [hf.keep.gpr _ (by decide), he.keep.gpr _ (by decide), hd.keep.gpr _ (by decide), hc.keep.gpr _ (by decide), x5, Nat.mul_succ]
    exact Offset.add_add ..
  have kr := h.keep.trans kf
  unfold more
  refine wp_scalar (is := [.subImm .x .x7 .x7 1]) (by rfl) (P := fun t => Only [.x7] f t ∧ t.gpr .x7 = f.gpr .x7 - 1#64)
    (wp_subImm (by decide) fun s1 o1 e1 => wp_nil ⟨o1, e1⟩) fun g ⟨hg, eg⟩ vg => ?_
  refine WP.mono (VG.Proof.MlDsa.AArch64.Optimized.ResidentRej.compareChooseReg_ok .x13 .x6 .x8 .x9 .x7 (by decide) (by decide)) fun t ⟨ht, vt, et⟩ => ?_
  have g7 : g.gpr .x7 = BitVec.ofNat 64 (N - (k + 1)) := by
    rw [eg, x7]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  refine ⟨⟨by rw [vt, vg]; exact tf, by rw [ht.mem, hg.mem]; exact hf.buf, by rw [ht.gpr _ (by decide), hg.gpr _ (by decide), x5'],
    by rw [ht.gpr _ (by decide), hg.gpr _ (by decide), hf.x6], by rw [ht.gpr _ (by decide), g7],
    ((kr.trans hg.keep).trans ht.keep).mono (by simp), by rw [ht.mem, hg.mem]; exact ff⟩, ?_⟩
  rw [et, g7, hg.gpr .x8 (by decide), hg.gpr .x6 (by decide), hg.gpr .x9 (by decide), hf.x6, kr.gpr .x8 (by decide), kr.gpr .x9 (by decide), hE.x8, hE.x9]
  have nw := hE.nw
  have e1 : (p + 256#64).toNat = p.toNat + 256 := by
    rw [BitVec.toNat_add, show (256#64).toNat = 256 from rfl]; omega
  have e2 : (p + BitVec.ofNat 64 (acc η r.mem a (k + 1)).length).toNat = p.toNat + (acc η r.mem a (k + 1)).length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e1, e2]
  by_cases hc : 256 ≤ (acc η r.mem a (k + 1)).length
  · rw [ite_eq_left hc, ite_eq_left (by omega)]
  · rw [ite_eq_right hc, ite_eq_right (by omega)]

open VG.Proof.MlDsa (coeffAt)
/-- The first `n` coefficients at `o` are `F`'s. -/
def Cf (m : Mem) (o : Addr) (F : Nat → Nat) (n : Nat) : Prop := ∀ i < n, (coeffAt m o i).toNat = F i

theorem Cf.four {m : Mem} {o : Addr} {F : Nat → Nat} {n : Nat} {v : BitVec 128} (h : Cf m o F n) (hn : n + 4 ≤ 256)
    (hv : ∀ e < 4, (vword v e).toNat = F (n + e)) : Cf (m.write (Arith.coeffAddr o n) 16 v) o F (n + 4) := fun i hi => by
  rw [Arith.Neon.coeffAt_write16 m o hn v (by omega)]
  by_cases hl : i < n
  · rw [ite_eq_right (by omega)]; exact h i hl
  · rw [ite_eq_left (by omega), hv _ (by omega), show n + (i - n) = i by omega]

theorem toNat_app {m n : Nat} (x : BitVec m) (y : BitVec n) : (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- A word of two zips is the value its three bytes are of. -/
theorem zips_word {l m h z : BitVec 128} {C : Nat → Nat} (hC : ∀ i < 16, C i < 2 ^ 24) (hz : z = 0)
    (hl : ∀ i < 16, (vbyte l i).toNat = C i % 256) (hm : ∀ i < 16, (vbyte m i).toNat = C i / 256 % 256)
    (hh : ∀ i < 16, (vbyte h i).toNat = C i / 65536) {e : Nat} (he : e < 4) :
    (vword (VPermOp.eval .zip1 .h8 (VPermOp.eval .zip1 .b16 l m) (VPermOp.eval .zip1 .b16 h z)) e).toNat = C e ∧
    (vword (VPermOp.eval .zip2 .h8 (VPermOp.eval .zip1 .b16 l m) (VPermOp.eval .zip1 .b16 h z)) e).toNat = C (4 + e) ∧
    (vword (VPermOp.eval .zip1 .h8 (VPermOp.eval .zip2 .b16 l m) (VPermOp.eval .zip2 .b16 h z)) e).toNat = C (8 + e) ∧
    (vword (VPermOp.eval .zip2 .h8 (VPermOp.eval .zip2 .b16 l m) (VPermOp.eval .zip2 .b16 h z)) e).toNat = C (12 + e) := by
  have z1 {x y : BitVec 128} {i : Nat} (hi : i < 8) : vhalf (VPermOp.eval .zip1 .b16 x y) i = vbyte y i ++ vbyte x i := by
    rw [VG.Proof.MlKem.AArch64.Cbd16.half_bytes, VG.Proof.Blowfish.AArch64.vbyte_zip1 _ _ (by omega), VG.Proof.Blowfish.AArch64.vbyte_zip1 _ _ (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), show (2 * i + 1) / 2 = i by omega, show 2 * i / 2 = i by omega]
  have z2 {x y : BitVec 128} {i : Nat} (hi : i < 8) : vhalf (VPermOp.eval .zip2 .b16 x y) i = vbyte y (8 + i) ++ vbyte x (8 + i) := by
    rw [VG.Proof.MlKem.AArch64.Cbd16.half_bytes, VG.Proof.Blowfish.AArch64.vbyte_zip2 _ _ (by omega), VG.Proof.Blowfish.AArch64.vbyte_zip2 _ _ (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), show (2 * i + 1) / 2 = i by omega, show 2 * i / 2 = i by omega]
  have val {i : Nat} (hi : i < 16) : ((vbyte z i ++ vbyte h i) ++ (vbyte m i ++ vbyte l i)).toNat = C i := by
    have h0 : vbyte z i = 0 := by subst hz; simp [vbyte]
    have hc := hC i hi
    rw [h0, toNat_app, toNat_app, toNat_app, hl i hi, hm i hi, hh i hi, show (0 : BitVec 8).toNat = 0 from rfl]
    omega
  have hw (op : VPermOp) (x y : BitVec 128) {e : Nat} (he : e < 8) := VG.Proof.MlKem.AArch64.Ntt16.vhalf_perm_h8 op x y he
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [VG.Proof.MlKem.AArch64.Ntt16.vword_halves, hw _ _ _ (by omega), hw _ _ _ (by omega)] <;>
    simp only [show (2 * e + 1) % 2 = 1 by omega, show 2 * e % 2 = 0 by omega, show (2 * e + 1) / 2 = e by omega,
      show 2 * e / 2 = e by omega, ite_true, ite_false, show ¬ (1 : Nat) = 0 by decide]
  · rw [z1 (by omega), z1 (by omega)]; exact val (by omega)
  · rw [z1 (by omega), z1 (by omega)]; exact val (by omega)
  · rw [z2 (by omega), z2 (by omega)]; exact val (by omega)
  · rw [z2 (by omega), z2 (by omega), show 8 + (4 + e) = 12 + e by omega]; exact val (by omega)

/-- What the second loop needs of the buffer at `p` and the polynomial at `o`. -/
structure XEnv (p o : Addr) (r : State) : Prop where
  rb : InRegions (r.rd ++ r.wr) p 288
  ro : InRegions r.wr o 1024
  dj : (Region.mk p 288).Disjoint ⟨o, 1024⟩

/-- Coefficient `i` of the polynomial. -/
abbrev cf (η : Nat) (m : Mem) (p : Addr) (i : Nat) : Nat := coeff η (m (p + BitVec.ofNat 64 i)).toNat

/-- After `j` iterations. -/
structure XInv (η : Nat) (p o : Addr) (r : State) (j : Nat) (s : State) : Prop where
  tabs : Tabs η s.v
  cf : Cf s.mem o (cf η r.mem p) (16 * j)
  x6 : s.gpr .x6 = p + BitVec.ofNat 64 (16 * j)
  x1 : s.gpr .x1 = o + BitVec.ofNat 64 (64 * j)
  x7 : s.gpr .x7 = BitVec.ofNat 64 (16 - j)
  keep : Keep [.x1, .x6, .x7] r s
  frame : Frame [⟨o, 1024⟩] r.mem s.mem

theorem coeff_lt {η : Nat} (hη : η = 2 ∨ η = 4) (x : Nat) : coeff η x < 8380417 := by
  by_cases h : x < 16
  · have e : ∀ η ∈ [2, 4], ∀ x < 16, coeff η x < 8380417 := by decide +kernel
    exact e η (by simpa using hη) x h
  · have : ¬ x < bound η := by unfold bound; split <;> omega
    rw [coeff, ite_eq_right this]; decide

/-- A byte of a coefficient, from its table. -/
theorem tab_byte {η : Nat} {T x : BitVec 128} {f : Nat → Nat} (hf : f 0 = 0) {i : Nat} (hi : i < 16)
    (hT : ∀ j < 16, (vbyte T j).toNat = f (coeff η j)) :
    (vbyte (ofVBytes fun i => let idx := (vbyte x i).toNat; if idx < 16 then vbyte T idx else 0) i).toNat =
      f (coeff η (vbyte x i).toNat) := by
  rw [vbyte_ofVBytes _ hi]
  by_cases h : (vbyte x i).toNat < 16
  · exact (congrArg _ (ite_eq_left h)).trans (hT _ h)
  · refine (congrArg _ (ite_eq_right h)).trans ?_
    have : ¬ (vbyte x i).toNat < bound η := by unfold bound; split <;> omega
    rw [coeff, ite_eq_right this, hf]; rfl

theorem expand_ok {η : Nat} (hη : η = 2 ∨ η = 4) {p o : Addr} {j : Nat} {r : State} (hE : XEnv p o r) (h : XInv η p o r j s) (hj : j < 16) :
    WP isa (.block expand) s (XInv η p o r (j + 1)) := by
  unfold expand
  refine wp_ldrq (a := p + BitVec.ofNat 64 (16 * j)) (by decide) (by rw [h.x6]; exact BitVec.add_zero _)
    (by rw [h.keep.rd, h.keep.wr]; exact CallLay.inRegions_sub hE.rb (by omega) (by omega)) fun a ha => ?_
  refine wp_scalar (is := [.addImm .x .x6 .x6 16]) (by rfl) (P := fun t => Only [.x6] a t ∧ t.gpr .x6 = a.gpr .x6 + 16#64)
    (wp_addImm (by decide) fun s1 o1 e1 => wp_nil ⟨o1, e1⟩) fun b ⟨hb, eb⟩ vb => ?_
  refine wp_vop (d := .v1) rfl fun c hc => wp_vop (d := .v2) rfl fun d hd => wp_vop (d := .v3) rfl fun e he => ?_
  refine wp_vop (d := .v4) rfl fun f hf => wp_vop (d := .v5) rfl fun g hg => wp_vop (d := .v6) rfl fun i hi => wp_vop (d := .v7) rfl fun k hk => ?_
  refine wp_vop (d := .v0) rfl fun l hl => wp_vop (d := .v1) rfl fun m hm => wp_vop (d := .v2) rfl fun n hn => wp_vop (d := .v3) rfl fun q hq => ?_
  have e0 : c.v .v0 = s.mem.read (p + BitVec.ofNat 64 (16 * j)) 16 := by rw [hc.get .v0, vb, ha.v]
  have vs (r : VReg) (h0 : r ≠ .v0) : b.v r = s.v r := by rw [vb, ha.get r h0]
  let C (i : Nat) : Nat := coeff η (vbyte (b.v .v0) i).toNat
  have cb {i : Nat} (hi : i < 16) : C i = cf η r.mem p (16 * j + i) := by
    have e : b.v .v0 = r.mem.read (p + BitVec.ofNat 64 (16 * j)) 16 := by
      rw [vb, ha.v]
      exact h.frame.read (Offset.contains_base (k := 288) p (by omega) (by omega)) (by simpa using hE.dj) (by decide)
    change coeff η _ = coeff η _
    rw [e, vbyte, Mem.extractLsb'_read _ _ hi, Offset.add_add]
  have t1 : ∀ i < 16, (vbyte (c.v .v1) i).toNat = C i % 256 := fun i hi => by
    rw [hc.v]; exact tab_byte (f := (· % 256)) rfl hi fun x hx => by
      rw [vs .v19 (by decide)]; exact h.tabs.tab (.v19, fun i => coeff η i % 256) (by simp [etaTables]) x hx
  have t2 : ∀ i < 16, (vbyte (d.v .v2) i).toNat = C i / 256 % 256 := fun i hi => by
    rw [hd.v, hc.get .v0]; exact tab_byte (f := (· / 256 % 256)) rfl hi fun x hx => by
      rw [hc.get .v20, vs .v20 (by decide)]; exact h.tabs.tab (.v20, fun i => coeff η i / 256 % 256) (by simp [etaTables]) x hx
  have t3 : ∀ i < 16, (vbyte (e.v .v3) i).toNat = C i / 65536 := fun i hi => by
    rw [he.v, hd.get .v0, hc.get .v0]; exact tab_byte (f := (· / 65536)) rfl hi fun x hx => by
      rw [hd.get .v21, hc.get .v21, vs .v21 (by decide)]; exact h.tabs.tab (.v21, fun i => coeff η i / 65536) (by simp [etaTables]) x hx
  have z0 : e.v .v22 = 0 := by rw [he.get .v22, hd.get .v22, hc.get .v22, vs .v22 (by decide), h.tabs.zero]
  have hZ {x : Nat} (hx : x < 4) := zips_word (C := C) (fun i _ => Nat.lt_trans (coeff_lt hη _) (by decide)) z0
    (l := e.v .v1) (by rw [he.get .v1, hd.get .v1]; exact t1) (m := e.v .v2) (by rw [he.get .v2]; exact t2) t3 hx
  have k4 : k.v .v4 = VPermOp.eval .zip1 .b16 (e.v .v1) (e.v .v2) := by rw [hk.get .v4, hi.get .v4, hg.get .v4, hf.v]
  have k5 : k.v .v5 = VPermOp.eval .zip2 .b16 (e.v .v1) (e.v .v2) := by rw [hk.get .v5, hi.get .v5, hg.v, hf.get .v1, hf.get .v2]
  have k6 : k.v .v6 = VPermOp.eval .zip1 .b16 (e.v .v3) (e.v .v22) := by
    rw [hk.get .v6, hi.v, hg.get .v3, hg.get .v22, hf.get .v3, hf.get .v22]
  have k7 : k.v .v7 = VPermOp.eval .zip2 .b16 (e.v .v3) (e.v .v22) := by
    rw [hk.v, hi.get .v3, hi.get .v22, hg.get .v3, hg.get .v22, hf.get .v3, hf.get .v22]
  have q0 : q.v .v0 = VPermOp.eval .zip1 .h8 (k.v .v4) (k.v .v6) := by rw [hq.get .v0, hn.get .v0, hm.get .v0, hl.v]
  have q1 : q.v .v1 = VPermOp.eval .zip2 .h8 (k.v .v4) (k.v .v6) := by rw [hq.get .v1, hn.get .v1, hm.v, hl.get .v4, hl.get .v6]
  have q2 : q.v .v2 = VPermOp.eval .zip1 .h8 (k.v .v5) (k.v .v7) := by
    rw [hq.get .v2, hn.v, hm.get .v5, hm.get .v7, hl.get .v5, hl.get .v7]
  have q3 : q.v .v3 = VPermOp.eval .zip2 .h8 (k.v .v5) (k.v .v7) := by
    rw [hq.v, hn.get .v5, hn.get .v7, hm.get .v5, hm.get .v7, hl.get .v5, hl.get .v7]
  have kq : Keep [.x6] s q := (((((((((((((ha.keep.trans hb.keep).trans hc.keep).trans hd.keep).trans he.keep).trans hf.keep).trans hg.keep).trans
    hi.keep).trans hk.keep).trans hl.keep).trans hm.keep).trans hn.keep).trans hq.keep)).mono (by simp)
  have mq : q.mem = s.mem := by
    rw [hq.mem, hn.mem, hm.mem, hl.mem, hk.mem, hi.mem, hg.mem, hf.mem, he.mem, hd.mem, hc.mem, hb.mem, ha.mem]
  have x6 : q.gpr .x6 = p + BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [hq.gpr, hn.gpr, hm.gpr, hl.gpr, hk.gpr, hi.gpr, hg.gpr, hf.gpr, he.gpr, hd.gpr, hc.gpr, eb, ha.gpr, h.x6, Nat.mul_succ]
    exact Offset.add_add ..
  have x1 : q.gpr .x1 = o + BitVec.ofNat 64 (64 * j) := by rw [kq.gpr _ (by decide), h.x1]
  have wq : q.wr = r.wr := by rw [kq.wr, h.keep.wr]
  have ad {i : Nat} : o + BitVec.ofNat 64 (64 * j) + BitVec.ofNat 64 (16 * i) = Arith.coeffAddr o (16 * j + 4 * i) := by
    rw [Offset.add_add]; exact congrArg (fun n => o + BitVec.ofNat 64 n) (by omega)
  have iw {i : Nat} (hi : i < 4) : InRegions r.wr (Arith.coeffAddr o (16 * j + 4 * i)) 16 :=
    CallLay.inRegions_sub hE.ro (by omega) (by omega)
  have tq : Tabs η q.v := h.tabs.keep fun r hr => by
    have nr {w : VReg} (hw : w ∉ [VReg.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v25, .v26, .v27, .v28, .v29, .v30]) : r ≠ w :=
      fun e => hw (e ▸ hr)
    rw [hq.get r (nr (by decide)), hn.get r (nr (by decide)), hm.get r (nr (by decide)), hl.get r (nr (by decide)),
      hk.get r (nr (by decide)), hi.get r (nr (by decide)), hg.get r (nr (by decide)), hf.get r (nr (by decide)),
      he.get r (nr (by decide)), hd.get r (nr (by decide)), hc.get r (nr (by decide)), vs r (nr (by decide))]
  have a1 (i : Nat) : Arith.coeffAddr o (16 * j + 4 * i) + BitVec.ofNat 64 16 = Arith.coeffAddr o (16 * j + 4 * (i + 1)) := by
    rw [← ad, ← ad, Offset.add_add _ (16 * i)]; rfl
  refine VG.Proof.MlDsa.AArch64.Optimized.Small.wp_stpq (a := Arith.coeffAddr o (16 * j + 4 * 0)) (by decide) (by rw [x1]; exact ad (i := 0)) (by rw [wq]; exact iw (by decide))
    (by rw [wq, a1]; exact iw (by decide)) fun u hu => ?_
  refine VG.Proof.MlDsa.AArch64.Optimized.Small.wp_stpq (a := Arith.coeffAddr o (16 * j + 4 * 2)) (by decide) (by rw [hu.gpr, x1]; exact ad (i := 2)) (by rw [hu.wr, wq]; exact iw (by decide))
    (by rw [hu.wr, wq, a1]; exact iw (by decide)) fun v hv => ?_
  have mv := hv.mem
  rw [hu.mem, hu.v, a1, a1, mq] at mv
  have fw {m m' : Mem} {i : Nat} (hi : i < 4) (x : BitVec 128) (hf : Frame [⟨o, 1024⟩] m m') :
      Frame [⟨o, 1024⟩] m (m'.write (Arith.coeffAddr o (16 * j + 4 * i)) 16 x) :=
    hf.write (List.mem_singleton_self _) x (Arith.Neon.vector_contains o (by omega))
  refine WP.mono (VG.Proof.MlKem.AArch64.WP.keepV (by rfl) (wp_addImm (by decide) fun w hw ew => wp_subImm (by decide) fun t ht et => wp_nil
    (Q := fun t => Only [.x1, .x7] v t ∧ t.gpr .x1 = v.gpr .x1 + 64#64 ∧ t.gpr .x7 = v.gpr .x7 - 1#64)
    ⟨(hw.trans ht).mono (by simp), by rw [ht.gpr _ (by decide), ew], by rw [et, hw.gpr _ (by decide)]⟩)) fun t ⟨⟨ht, e1, e7⟩, vt⟩ => ?_
  refine ⟨by rw [vt, hv.v, hu.v]; exact tq, ?_, by rw [ht.gpr _ (by decide), hv.gpr, hu.gpr, x6],
    by rw [e1, hv.gpr, hu.gpr, x1, Nat.mul_succ]; exact Offset.add_add .., ?_,
    (((h.keep.trans kq).trans (hu.keep.trans hv.keep)).trans ht.keep).mono (by simp), ?_⟩
  · rw [ht.mem, mv, q0, q1, q2, q3, k4, k5, k6, k7]
    have c0 : Cf s.mem o (cf η r.mem p) (16 * j + 4 * 0) := h.cf
    refine Cf.four (n := 16 * j + 4 * 3) (Cf.four (n := 16 * j + 4 * 2) (Cf.four (n := 16 * j + 4 * 1) (Cf.four (n := 16 * j + 4 * 0) c0
      (by omega) fun e he => ?_) (by omega) fun e he => ?_) (by omega) fun e he => ?_) (by omega) fun e he => ?_
    · rw [(hZ he).1, cb (by omega)]; rfl
    · rw [(hZ he).2.1, cb (by omega)]; exact congrArg _ (by omega)
    · rw [(hZ he).2.2.1, cb (by omega)]; exact congrArg _ (by omega)
    · rw [(hZ he).2.2.2, cb (by omega)]; exact congrArg _ (by omega)
  · rw [e7, hv.gpr, hu.gpr, kq.gpr _ (by decide), h.x7]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [ht.mem, mv]
    exact fw (by decide) _ (fw (by decide) _ (fw (by decide) _ (fw (by decide) _ h.frame)))

/-! ## The loops -/

/-- The first loop has ended after `k` iterations. -/
def CDone (η : Nat) (a p : Addr) (N : Nat) (r s : State) : Prop :=
  ∃ k, (acc η r.mem a k).length ≤ 287 ∧ k ≤ N ∧ CInv η a p N r k s ∧ (k = N ∨ 256 ≤ (acc η r.mem a k).length)

theorem compact_next {η : Nat} {a p : Addr} {N k : Nat} {r t : State} (hE : CEnv η a p N r) (hk : k < N)
    (hx : t.gpr .x13 = if 256 ≤ (acc η r.mem a (k + 1)).length then 0#64 else BitVec.ofNat 64 (N - (k + 1))) :
    isa.eval (.nonzero .x .x13) t = some (decide (k + 1 < N ∧ (acc η r.mem a (k + 1)).length < 256)) := by
  have n2 := hE.n2
  change some (t.gpr .x13 != 0) = _
  rw [hx]
  refine congrArg some ?_
  by_cases h : 256 ≤ (acc η r.mem a (k + 1)).length
  · rw [ite_eq_left h]; simp; omega
  · rw [ite_eq_right h]
    have e : N - (k + 1) < 64 := by omega
    rw [(by decide : ∀ n < 64, (BitVec.ofNat 64 n != 0) = decide (n ≠ 0)) _ e]
    exact decide_eq_decide.mpr (by omega)

theorem compactLoop_ok {η : Nat} {a p : Addr} {N : Nat} {r : State} (hE : CEnv η a p N r) (h : CInv η a p N r 0 s) :
    WP isa (.loop compact (.nonzero .x .x13)) s (CDone η a p N r) := by
  refine WP.loop (M := isa) (fun m t => ∃ k, k < N ∧ m = N - k ∧ CInv η a p N r k t ∧ (acc η r.mem a k).length < 256)
    (fun m t ⟨k, hk, hm, hi, hl⟩ => ?_) N s ⟨0, hE.n1, rfl, h, show 0 < 256 by decide⟩
  subst hm
  refine WP.mono (compact_ok hE hi hk hl) fun u ⟨hu, hx⟩ => ?_
  rw [compact_next hE hk hx]
  by_cases hc : k + 1 < N ∧ (acc η r.mem a (k + 1)).length < 256
  · right; exact ⟨congrArg some (decide_eq_true hc), N - (k + 1), by omega, k + 1, hc.1, rfl, hu, hc.2⟩
  · left; exact ⟨congrArg some (decide_eq_false hc), k + 1, by have := acc_add_le η r.mem a k; omega, hk, hu, by omega⟩

theorem expandLoop_ok {η : Nat} (hη : η = 2 ∨ η = 4) {p o : Addr} {r : State} (hE : XEnv p o r) (h : XInv η p o r 0 s) :
    WP isa (.loop (.block expand) (.nonzero .x .x7)) s (XInv η p o r 16) := by
  refine WP.loop (M := isa) (fun m t => ∃ k, k < 16 ∧ m = 16 - k ∧ XInv η p o r k t)
    (fun m t ⟨k, hk, hm, hi⟩ => ?_) 16 s ⟨0, by decide, rfl, h⟩
  subst hm
  refine WP.mono (expand_ok hη hE hi hk) fun u hu => ?_
  have e : isa.eval (.nonzero .x .x7) u = some (decide (16 - (k + 1) ≠ 0)) := by
    change some (u.gpr .x7 != 0) = _
    rw [hu.x7]
    exact congrArg some ((by decide : ∀ n < 17, (BitVec.ofNat 64 n != 0) = decide (n ≠ 0)) _ (by omega))
  rw [e]
  by_cases hc : k + 1 = 16
  · left; rw [hc] at hu ⊢; exact ⟨rfl, hu⟩
  · right; exact ⟨congrArg some (decide_eq_true (by omega)), 16 - (k + 1), by omega, k + 1, by omega, rfl, hu⟩

/-- What is accepted of the first blocks starts what is accepted of all. -/
theorem acc_prefix (η : Nat) (m : Mem) (a : Addr) {k n : Nat} (h : k ≤ n) : ∃ r, acc η m a n = acc η m a k ++ r := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  refine ⟨accepted η (halves (Spec.Sha3.bytesAt m (a + BitVec.ofNat 64 (16 * k)) (16 * d))), ?_⟩
  rw [acc, Nat.mul_add, VG.Proof.MlKem.bytesAt_add, halves, List.flatMap_append, accepted_append]; rfl

theorem acc_full {η : Nat} {a : Addr} {N : Nat} {r : State} {k : Nat} (hk : k ≤ N)
    (h : k = N ∨ 256 ≤ (acc η r.mem a k).length) : (256 ≤ (acc η r.mem a k).length ↔ 256 ≤ (acc η r.mem a N).length) ∧
      (256 ≤ (acc η r.mem a N).length → ∀ i < 256, (acc η r.mem a k).getD i 0 = (acc η r.mem a N).getD i 0) := by
  obtain ⟨t, e⟩ := acc_prefix η r.mem a hk
  rcases h with rfl | h
  · exact ⟨Iff.rfl, fun _ _ _ => rfl⟩
  · refine ⟨⟨fun _ => by rw [e, List.length_append]; omega, fun _ => h⟩, fun _ i hi => ?_⟩
    rw [e, getD_lt (by omega), getD_lt (by rw [List.length_append]; omega), List.getElem_append_left (by omega)]

/-! ## A stream -/

/-- The half-bytes at `p` give the polynomial at `o`, and are those that the bytes of a stream give, if these are
enough. -/
def Out (η : Nat) (m : Mem) (o p : Addr) (L : List Byte) : Prop :=
  Cf m o (cf η m p) 256 ∧
    (256 ≤ (accepted η (halves L)).length → ∀ i < 256, (m (p + BitVec.ofNat 64 i)).toNat = (accepted η (halves L)).getD i 0)

/-- Whether they are enough. -/
def enough (η : Nat) (L : List Byte) : Bool := decide (256 ≤ (accepted η (halves L)).length)

/-- The registers that `stream` writes before the step to the next one. -/
abbrev tRegs : List Reg := [.x0, .x1, .x5, .x6, .x7, .x10, .x12, .x13, .x14, .x15, .x16, .x17]

/-- The registers that `stream` writes. -/
abbrev sRegs : List Reg := .x2 :: .x8 :: tRegs

/-- What a stream at `a` needs. -/
structure SEnv (η : Nat) (a o p : Addr) (N : Nat) (s : State) : Prop where
  n1 : 1 ≤ N
  n2 : N ≤ 42
  ri : InRegions (s.rd ++ s.wr) a 680
  rb : InRegions s.wr p 288
  ro : InRegions s.wr o 1024
  ap : (Region.mk a 680).Disjoint ⟨p, 288⟩
  po : (Region.mk p 288).Disjoint ⟨o, 1024⟩
  nw : p.toNat + 288 ≤ 2 ^ 64
  tabs : Tabs η s.v
  x0 : s.gpr .x0 = a
  x1 : s.gpr .x1 = o
  x2 : s.gpr .x2 = p
  x3 : s.gpr .x3 = BitVec.ofNat 64 N
  x8 : s.gpr .x8 = p + 256#64
  x9 : s.gpr .x9 = 0#64
  x11 : s.gpr .x11 = 7#64

theorem stream_ok {η : Nat} (hη : η = 2 ∨ η = 4) {a o p : Addr} {N : Nat} (hE : SEnv η a o p N s) :
    WP isa stream s fun t => Keep sRegs s t ∧ Tabs η t.v ∧ Frame [⟨o, 1024⟩, ⟨p, 288⟩] s.mem t.mem ∧
      t.gpr .x0 = a + 680#64 ∧ t.gpr .x1 = o + 1024#64 ∧ t.gpr .x2 = p + 256#64 ∧ t.gpr .x8 = p + 256#64 + 256#64 ∧
      t.gpr .x10 = s.gpr .x10 - 1#64 ∧
      t.gpr .x12 = (if enough η (Spec.Sha3.bytesAt s.mem a (16 * N)) then s.gpr .x12 else 0#64) ∧
      Out η t.mem o p (Spec.Sha3.bytesAt s.mem a (16 * N)) := by
  unfold stream
  have h1 : WP isa (.block start) s fun t => Only [.x5, .x6, .x7] s t ∧ t.gpr .x5 = a ∧ t.gpr .x6 = p ∧ t.gpr .x7 = BitVec.ofNat 64 N := by
    unfold start
    refine wp_addImm (by decide) fun b hb eb => wp_addImm (by decide) fun c hc ec => wp_addImm (by decide) fun d hd ed => wp_nil
      ⟨((hb.trans hc).trans hd).mono (by simp), ?_, ?_, ?_⟩
    · rw [hd.gpr _ (by decide), hc.gpr _ (by decide), eb, hE.x0]; exact BitVec.add_zero _
    · rw [hd.gpr _ (by decide), ec, hb.gpr _ (by decide), hE.x2]; exact BitVec.add_zero _
    · rw [ed, hc.gpr _ (by decide), hb.gpr _ (by decide), hE.x3]; exact BitVec.add_zero _
  refine WP.seq (WP.mono (VG.Proof.MlKem.AArch64.WP.keepV (by rfl) h1) fun b ⟨⟨hb, b5, b6, b7⟩, vb⟩ => ?_)
  have hC : CEnv η a p N b := ⟨hE.n1, hE.n2, by rw [hb.rd, hb.wr]; exact hE.ri, by rw [hb.wr]; exact hE.rb, hE.ap, hE.nw,
    by rw [hb.gpr _ (by decide), hE.x8], by rw [hb.gpr _ (by decide), hE.x9], by rw [hb.gpr _ (by decide), hE.x11]⟩
  refine WP.seq (WP.mono (compactLoop_ok hC (s := b) ⟨by rw [vb]; exact hE.tabs, fun i hi => absurd hi (Nat.not_lt_zero _),
    by rw [b5]; exact (BitVec.add_zero _).symm, by rw [b6]; exact (BitVec.add_zero _).symm, b7, Keep.refl _ _, Frame.refl _ _⟩) fun c ⟨k, hl, hk, hc, hd⟩ => ?_)
  have kc : Keep tRegs s c := (hb.keep.trans hc.keep).mono (by simp)
  have hf := acc_full (η := η) (a := a) (r := b) hk hd
  rw [hb.mem] at hf
  have hbuf := hc.buf
  have h6 := hc.x6
  rw [hb.mem] at hbuf h6 hl
  have nw := hE.nw
  have h2 : WP isa (.block full) c fun t => Only [.x13, .x12, .x6, .x7] c t ∧ t.v = c.v ∧
      t.gpr .x12 = (if enough η (Spec.Sha3.bytesAt s.mem a (16 * N)) then s.gpr .x12 else 0#64) ∧ t.gpr .x6 = p ∧ t.gpr .x7 = 16#64 := by
    unfold full
    change WP isa (.block ([.subs .x .x13 .x6 .x8, .cselc .x .x13 .x12 .x9 .hs] ++
      ([.addImm .x .x12 .x13 0, .addImm .x .x6 .x2 0, .movz .x .x7 16 0] : List Instr))) c _
    rw [WP.block_append_iff]
    refine WP.mono (VG.Proof.MlDsa.AArch64.Optimized.ResidentRej.compareChooseReg_ok .x13 .x6 .x8 .x12 .x9 (by decide) (by decide)) fun u ⟨hu, vu, eu⟩ => ?_
    refine WP.mono (VG.Proof.MlKem.AArch64.WP.keepV (by rfl) (wp_addImm (by decide) fun v hv ev => wp_addImm (by decide) fun w hw ew => wp_movz fun x hx ex => wp_nil
      (Q := fun t => Only [.x12, .x6, .x7] u t ∧ t.gpr .x12 = u.gpr .x13 ∧ t.gpr .x6 = u.gpr .x2 ∧ t.gpr .x7 = 16#64)
      ⟨((hv.trans hw).trans hx).mono (by simp), ?_, ?_, ex⟩)) fun t ⟨⟨ht, t12, t6, t7⟩, vt⟩ => ⟨(hu.trans ht).mono (by simp), vt.trans vu, ?_, ?_, t7⟩
    · rw [hx.gpr _ (by decide), hw.gpr _ (by decide), ev]; exact BitVec.add_zero _
    · rw [hx.gpr _ (by decide), ew, hv.gpr _ (by decide)]; exact BitVec.add_zero _
    · have e1 : (p + 256#64).toNat = p.toNat + 256 := by
        rw [BitVec.toNat_add, show (256#64).toNat = 256 from rfl]; omega
      have e2 : (p + BitVec.ofNat 64 (acc η s.mem a k).length).toNat = p.toNat + (acc η s.mem a k).length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [t12, eu, kc.gpr .x8 (by decide), hE.x8, kc.gpr .x9 (by decide), hE.x9, h6, e1, e2, hc.keep.gpr .x12 (by decide), hb.gpr .x12 (by decide)]
      have hq : enough η (Spec.Sha3.bytesAt s.mem a (16 * N)) = decide (256 ≤ (acc η s.mem a k).length) := decide_eq_decide.mpr hf.1.symm
      rw [hq]
      by_cases h : 256 ≤ (acc η s.mem a k).length
      · rw [ite_eq_left (by omega), decide_eq_true h]; rfl
      · rw [ite_eq_right (by omega), decide_eq_false h]; rfl
    · rw [t6, hu.gpr _ (by decide), kc.gpr _ (by decide), hE.x2]
  refine WP.seq (WP.mono h2 fun d ⟨hd', vd, d12, d6, d7⟩ => ?_)
  have kd := kc.trans hd'.keep
  have hX : XEnv p o d := ⟨by rw [kd.rd, kd.wr]; obtain ⟨r, hr, hc⟩ := hE.rb; exact ⟨r, List.mem_append_right _ hr, hc⟩,
    by rw [kd.wr]; exact hE.ro, hE.po⟩
  refine WP.seq (WP.mono (expandLoop_ok hη hX (s := d) ⟨by rw [vd]; exact hc.tabs, fun i hi => absurd hi (Nat.not_lt_zero _),
    by rw [d6]; exact (BitVec.add_zero _).symm, by rw [hd'.gpr _ (by decide), hc.keep.gpr _ (by decide), hb.gpr _ (by decide), hE.x1]; exact (BitVec.add_zero _).symm, d7, Keep.refl _ _, Frame.refl _ _⟩) fun e he => ?_)
  have ke := kd.trans he.keep
  have e1 := he.x1
  have fe : Frame [⟨o, 1024⟩, ⟨p, 288⟩] s.mem e.mem := by
    have f1 := hc.frame
    have f2 := he.frame
    rw [hb.mem] at f1
    rw [hd'.mem] at f2
    exact (f1.mono (by simp)).trans (f2.mono (by simp))
  have hcf := he.cf
  refine WP.mono (VG.Proof.MlKem.AArch64.WP.keepV (by rfl) (wp_addImm (by decide) fun v hv ev => wp_addImm (by decide) fun x hx ex =>
    wp_addImm (by decide) fun y hy ey => wp_subImm (by decide) fun w hw ew => wp_nil
    (Q := fun t => Only [.x0, .x2, .x8, .x10] e t ∧ t.gpr .x0 = e.gpr .x0 + 680#64 ∧ t.gpr .x2 = e.gpr .x2 + 256#64 ∧
      t.gpr .x8 = e.gpr .x8 + 256#64 ∧ t.gpr .x10 = e.gpr .x10 - 1#64)
    ⟨(((hv.trans hx).trans hy).trans hw).mono (by simp), by rw [hw.gpr _ (by decide), hy.gpr _ (by decide), hx.gpr _ (by decide), ev],
      by rw [hw.gpr _ (by decide), hy.gpr _ (by decide), ex, hv.gpr _ (by decide)], by rw [hw.gpr _ (by decide), ey, hx.gpr _ (by decide), hv.gpr _ (by decide)],
      by rw [ew, hy.gpr _ (by decide), hx.gpr _ (by decide), hv.gpr _ (by decide)]⟩)) fun t ⟨⟨ht, t0, t2, t8, t10⟩, vt⟩ => ?_
  refine ⟨(ke.trans ht.keep).mono (by simp), by rw [vt]; exact he.tabs, by rw [ht.mem]; exact fe, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [t0, he.keep.gpr _ (by decide), hd'.gpr _ (by decide), hc.keep.gpr _ (by decide), hb.gpr _ (by decide), hE.x0]
  · rw [ht.gpr _ (by decide), e1]
  · rw [t2, ke.gpr _ (by decide), hE.x2]
  · rw [t8, ke.gpr _ (by decide), hE.x8]
  · rw [t10, he.keep.gpr _ (by decide), hd'.gpr _ (by decide), hc.keep.gpr _ (by decide), hb.gpr _ (by decide)]
  · rw [ht.gpr _ (by decide), he.keep.gpr _ (by decide), d12]
  · have hp : ∀ i < 256, e.mem (p + BitVec.ofNat 64 i) = d.mem (p + BitVec.ofNat 64 i) := fun i hi =>
      he.frame _ fun r hr => by
        obtain rfl := List.mem_singleton.mp hr
        exact hE.po _ (Offset.contains_base _ (n := 1) (by omega) (by omega))
    rw [ht.mem]
    refine ⟨fun i hi => ?_, fun h i hi => ?_⟩
    · rw [cf, hp i hi]; exact hcf i hi
    · have hl' := hf.1.mpr h
      rw [hp i hi, hd'.mem, hbuf i (by omega)]
      exact hf.2 h i hi

/-! ## The constants -/

/-- The register of table `k`, and its value. -/
def treg (k : Nat) : VReg := (all.getD k (.v0, fun _ => 0)).1
def tval (k : Nat) : BitVec 128 := words.getD (2 * k + 1) 0 ++ words.getD (2 * k) 0

theorem tval_byte : ∀ k < 17, ∀ i < 16, (vbyte (tval k) i).toNat = (all.getD k (.v0, fun _ => 0)).2 i := by decide +kernel

theorem words_length : words.length = 34 := by decide +kernel

/-- The vectors after the loads. -/
def loadV (k : Nat) : Nat → (VReg → BitVec 128) → VReg → BitVec 128
  | 0, V => V
  | n + 1, V => fun r => if r = treg (k + n) then tval (k + n) else loadV k n V r

/-- Only vector registers that a function may change. -/
structure VOnly16 (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  keep : Keep [] s t
  syms : t.syms = s.syms

theorem treg_free : ∀ k < 17, treg k ∉ preservedV := by decide +kernel

theorem load_ok {k n : Nat} (hk : k + n ≤ 17) (h5 : s.gpr .x5 = s.syms name)
    (hQ : ∀ t, VOnly16 s t → t.v = loadV k n s.v → WP isa (.block is) t Q) : WP isa (.block (load k n ++ is)) s Q := by
  induction n generalizing is with
  | zero => exact hQ s ⟨rfl, rfl, Keep.refl _ _, rfl⟩ rfl
  | succ n ih =>
    rw [load, List.range_succ, List.map_append, List.append_assoc]
    refine ih (by omega) fun t ht hv => ?_
    have hx : exec (.ldrqTbl (treg (k + n)) .x5 (16 * (k + n)) name words) t = some (t.setV (treg (k + n)) (tval (k + n))) := by
      simp only [reduceExec]
      rw [ite_eq_left ⟨by rw [ht.gpr, ht.syms, h5], by omega, by omega, by rw [words_length]; omega⟩, tval,
        show 16 * (k + n) / 8 = 2 * (k + n) by omega]
    refine VG.Proof.MlKem.AArch64.WP.cons hx (hQ _ ⟨ht.gpr, ht.mem, ⟨fun r h => congrFun ht.gpr r, ht.keep.rd, ht.keep.wr, ht.keep.sp, fun r hr => ?_⟩, ht.syms⟩ ?_)
    · rw [RegUpd.v_setV, ite_eq_right (by rintro rfl; exact treg_free _ (by omega) hr)]; exact ht.keep.vcs r hr
    · funext r; rw [RegUpd.v_setV, loadV, hv]

theorem tabs_load {V : VReg → BitVec 128} {η : Nat} (hη : η = 2 ∨ η = 4) (h0 : V .v22 = 0) :
    Tabs η (loadV (if η = 2 then 9 else 13) 4 (loadV 0 9 V)) := by
  have hk : ∀ t ∈ tables ++ etaTables η, ∀ i < 16, ∃ k < 17, loadV (if η = 2 then 9 else 13) 4 (loadV 0 9 V) t.1 = tval k ∧ (all.getD k (.v0, fun _ => 0)).2 i = t.2 i := by
    intro t ht i hi
    rcases hη with rfl | rfl
    all_goals
      simp only [tables, etaTables, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, rfl, rfl⟩
    · exact ⟨1, by decide, rfl, rfl⟩
    · exact ⟨2, by decide, rfl, rfl⟩
    · exact ⟨3, by decide, rfl, rfl⟩
    · exact ⟨4, by decide, rfl, rfl⟩
    · exact ⟨5, by decide, rfl, rfl⟩
    · exact ⟨6, by decide, rfl, rfl⟩
    · exact ⟨7, by decide, rfl, rfl⟩
    · exact ⟨8, by decide, rfl, rfl⟩
    · exact ⟨9, by decide, rfl, rfl⟩
    · exact ⟨10, by decide, rfl, rfl⟩
    · exact ⟨11, by decide, rfl, rfl⟩
    · exact ⟨12, by decide, rfl, rfl⟩
    · exact ⟨0, by decide, rfl, rfl⟩
    · exact ⟨1, by decide, rfl, rfl⟩
    · exact ⟨2, by decide, rfl, rfl⟩
    · exact ⟨3, by decide, rfl, rfl⟩
    · exact ⟨4, by decide, rfl, rfl⟩
    · exact ⟨5, by decide, rfl, rfl⟩
    · exact ⟨6, by decide, rfl, rfl⟩
    · exact ⟨7, by decide, rfl, rfl⟩
    · exact ⟨8, by decide, rfl, rfl⟩
    · exact ⟨13, by decide, rfl, rfl⟩
    · exact ⟨14, by decide, rfl, rfl⟩
    · exact ⟨15, by decide, rfl, rfl⟩
    · exact ⟨16, by decide, rfl, rfl⟩
  refine ⟨fun t ht i hi => ?_, ?_⟩
  · obtain ⟨k, hk, e, e'⟩ := hk t ht i hi
    rw [e, tval_byte k hk i hi, e']
  · rcases hη with rfl | rfl <;> exact h0

/-- The registers of the constants. -/
abbrev iRegs : List Reg := [.x5, .x8, .x9, .x10, .x11, .x12]

theorem init_ok {η : Nat} (hη : η = 2 ∨ η = 4) (h4 : s.gpr .x4 = BitVec.ofNat 64 (η - 2)) :
    WP isa init s fun t => Keep iRegs s t ∧ Tabs η t.v ∧ t.mem = s.mem ∧ t.gpr .x8 = s.gpr .x2 + 256#64 ∧ t.gpr .x9 = 0#64 ∧
      t.gpr .x10 = 3#64 ∧ t.gpr .x11 = 7#64 ∧ t.gpr .x12 = 1#64 := by
  unfold init
  simp only [List.cons_append, List.nil_append]
  refine WP.seq (VG.Proof.MlKem.AArch64.WP.cons (s' := s.write .x .x5 (s.syms name)) rfl ?_)
  refine VG.Proof.MlKem.AArch64.WP.cons (s' := (s.write .x .x5 (s.syms name)).setV .v22 0) rfl ?_
  have k0 : Keep [.x5] s ((s.write .x .x5 (s.syms name)).setV .v22 0) :=
    ⟨fun r h => (congrFun (RegUpd.gpr_setV ..) r).trans (RegUpd.gpr_write_of_ne (s := s) .x _ (by simpa using h)), rfl, rfl, rfl, fun r hr => by
      rw [RegUpd.v_setV, ite_eq_right (by rintro rfl; exact absurd hr (by decide))]; rfl⟩
  have k1 : ((s.write .x .x5 (s.syms name)).setV .v22 0).gpr .x5 = ((s.write .x .x5 (s.syms name)).setV .v22 0).syms name :=
    (congrFun (RegUpd.gpr_setV ..) _).trans (VG.Proof.MlKem.AArch64.write_x_gpr ..)
  have k2 : ((s.write .x .x5 (s.syms name)).setV .v22 0).v .v22 = 0 := by rw [RegUpd.v_setV, ite_eq_left rfl]
  have k3 : ((s.write .x .x5 (s.syms name)).setV .v22 0).mem = s.mem := rfl
  generalize (s.write .x .x5 (s.syms name)).setV .v22 0 = b at *
  refine load_ok (by decide) k1 fun c hc vc => ?_
  refine WP.mono_syms (VG.Proof.MlKem.AArch64.WP.keepV (by rfl) (wp_movz fun d hd ed => wp_movz fun e he ee => wp_movz fun f hf ef => wp_movz fun g hg eg =>
    wp_addImm (by decide) fun i hi ei => wp_nil (Q := fun t => Only [.x8, .x9, .x10, .x11, .x12] c t ∧ t.gpr .x8 = c.gpr .x2 + 256#64 ∧ t.gpr .x9 = 0#64 ∧
      t.gpr .x10 = 3#64 ∧ t.gpr .x11 = 7#64 ∧ t.gpr .x12 = 1#64) ⟨((((hd.trans he).trans hf).trans hg).trans hi).mono (by simp), ?_, ?_, ?_, ?_, ?_⟩)) fun t ⟨⟨ht, t8, t9, t10, t11, t12⟩, vt⟩ st => ?_
  · rw [ei, hg.gpr _ (by decide), hf.gpr _ (by decide), he.gpr _ (by decide), hd.gpr _ (by decide)]
  · rw [hi.gpr _ (by decide), hg.gpr _ (by decide), hf.gpr _ (by decide), ee]; rfl
  · rw [hi.gpr _ (by decide), hg.gpr _ (by decide), ef]; rfl
  · rw [hi.gpr _ (by decide), hg.gpr _ (by decide), hf.gpr _ (by decide), he.gpr _ (by decide), ed]; rfl
  · rw [hi.gpr _ (by decide), eg]; rfl
  have h5 : t.gpr .x5 = t.syms name := by rw [ht.gpr _ (by decide), hc.gpr, k1, st, hc.syms]
  have e4 : t.gpr .x4 = BitVec.ofNat 64 (η - 2) := by rw [ht.gpr _ (by decide), hc.gpr, k0.gpr _ (by decide), h4]
  have h2 : t.gpr .x2 = s.gpr .x2 := by rw [ht.gpr _ (by decide), hc.gpr, k0.gpr _ (by decide)]
  have kt : Keep iRegs s t := ((k0.trans hc.keep).trans ht.keep).mono (by simp)
  have h22 : b.v .v22 = 0 := k2
  have fin {k : Nat} (hk : k + 4 ≤ 17) (hk' : k = if η = 2 then 9 else 13) : WP isa (.block (load k 4)) t fun t => Keep iRegs s t ∧ Tabs η t.v ∧ t.mem = s.mem ∧
      t.gpr .x8 = s.gpr .x2 + 256#64 ∧ t.gpr .x9 = 0#64 ∧ t.gpr .x10 = 3#64 ∧ t.gpr .x11 = 7#64 ∧ t.gpr .x12 = 1#64 := by
    rw [← List.append_nil (load k 4)]
    refine load_ok hk h5 fun u hu vu => wp_nil ⟨(kt.trans hu.keep).mono (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [vu, vt, vc, hk']; exact tabs_load hη h22
    · rw [hu.mem, ht.mem, hc.mem, k3]
    · rw [hu.gpr, t8, hc.gpr, k0.gpr _ (by decide)]
    all_goals rw [hu.gpr]; assumption
  rcases hη with rfl | rfl
  · exact WP.ite (M := isa) (c := .zero .x .x4) (b := true) (congrArg some (by rw [State.read, e4]; rfl)) (fun _ => fin (by decide) rfl) (fun h => Bool.noConfusion h)
  · exact WP.ite (M := isa) (c := .zero .x .x4) (b := false) (congrArg some (by rw [State.read, e4]; rfl)) (fun h => Bool.noConfusion h) (fun _ => fin (by decide) rfl)

/-! ## The three streams -/

/-- Stream `i`. -/
abbrev sbytes (m : Mem) (a : Addr) (N i : Nat) : List Byte := Spec.Sha3.bytesAt m (a + BitVec.ofNat 64 (680 * i)) (16 * N)

/-- What the three streams at `a` need. -/
structure Env (a o p : Addr) (N : Nat) (s : State) : Prop where
  n1 : 1 ≤ N
  n2 : N ≤ 42
  ri : InRegions (s.rd ++ s.wr) a 2040
  rb : InRegions s.wr p 800
  ro : InRegions s.wr o 3072
  ap : (Region.mk a 2040).Disjoint ⟨p, 800⟩
  ao : (Region.mk a 2040).Disjoint ⟨o, 3072⟩
  po : (Region.mk p 800).Disjoint ⟨o, 3072⟩
  nw : p.toNat + 800 ≤ 2 ^ 64
  x3 : s.gpr .x3 = BitVec.ofNat 64 N
  x9 : s.gpr .x9 = 0#64
  x11 : s.gpr .x11 = 7#64

/-- After `j` streams. -/
structure SInv (η : Nat) (a o p : Addr) (N : Nat) (r : State) (j : Nat) (s : State) : Prop where
  tabs : Tabs η s.v
  out : ∀ i < j, Out η s.mem (o + BitVec.ofNat 64 (1024 * i)) (p + BitVec.ofNat 64 (256 * i)) (sbytes r.mem a N i)
  x0 : s.gpr .x0 = a + BitVec.ofNat 64 (680 * j)
  x1 : s.gpr .x1 = o + BitVec.ofNat 64 (1024 * j)
  x2 : s.gpr .x2 = p + BitVec.ofNat 64 (256 * j)
  x8 : s.gpr .x8 = p + BitVec.ofNat 64 (256 * j) + 256#64
  x12 : s.gpr .x12 = if (List.range j).all fun i => enough η (sbytes r.mem a N i) then 1#64 else 0#64
  keep : Keep sRegs r s
  frame : Frame [⟨o, 3072⟩, ⟨p, 800⟩] r.mem s.mem

theorem Out.frame {η : Nat} {m m' : Mem} {o p : Addr} {L : List Byte} {rs : List Region} (h : Out η m o p L) (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, (Region.mk o 1024).Disjoint r) (hd' : ∀ r ∈ rs, (Region.mk p 256).Disjoint r) : Out η m' o p L := by
  have hp : ∀ i < 256, m' (p + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i) := fun i hi =>
    hf _ fun r hr => hd' r hr _ (Offset.contains_base _ (n := 1) (by omega) (by omega))
  exact ⟨fun i hi => by rw [cf, hp i hi, Arith.coeffAt_frame hf hd hi]; exact h.1 i hi, fun e i hi => by rw [hp i hi]; exact h.2 e i hi⟩

/-- The bytes of stream `j` are what they were. -/
theorem SInv.bytes {η : Nat} {a o p : Addr} {N : Nat} {r : State} {j : Nat} (hE : Env a o p N r) (hi : SInv η a o p N r j s) (hj : j < 3) :
    Spec.Sha3.bytesAt s.mem (a + BitVec.ofNat 64 (680 * j)) (16 * N) = sbytes r.mem a N j :=
  have sa : Region.Sub ⟨a + BitVec.ofNat 64 (680 * j), 680⟩ ⟨a, 2040⟩ := Offset.sub_base a (d := 680 * j) (n := 680) (k := 2040) (by omega)
  VG.Proof.MlKem.bytesAt_frame hi.frame (fun r hr => by
    have d := (Region.sub_prefix (base := a + BitVec.ofNat 64 (680 * j)) (len := 16 * N) (len' := 680) (by have := hE.n2; omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hE.ao.sub_left sa).sub_left d
    · exact (hE.ap.sub_left sa).sub_left d) (by have := hE.n2; omega)

theorem SInv.env {η : Nat} {a o p : Addr} {N : Nat} {r : State} {j : Nat} (hE : Env a o p N r) (hi : SInv η a o p N r j s) (hj : j < 3) :
    SEnv η (a + BitVec.ofNat 64 (680 * j)) (o + BitVec.ofNat 64 (1024 * j)) (p + BitVec.ofNat 64 (256 * j)) N s where
  n1 := hE.n1
  n2 := hE.n2
  ri := by rw [hi.keep.rd, hi.keep.wr]; exact CallLay.inRegions_sub (off := 680 * j) (l := 680) hE.ri (by omega) (by decide)
  rb := by rw [hi.keep.wr]; exact CallLay.inRegions_sub (off := 256 * j) (l := 288) hE.rb (by omega) (by decide)
  ro := by rw [hi.keep.wr]; exact CallLay.inRegions_sub (off := 1024 * j) (l := 1024) hE.ro (by omega) (by decide)
  ap := (hE.ap.sub_left (Offset.sub_base a (d := 680 * j) (n := 680) (k := 2040) (by omega))).sub_right
    (Offset.sub_base p (d := 256 * j) (n := 288) (k := 800) (by omega))
  po := (hE.po.sub_right (Offset.sub_base o (d := 1024 * j) (n := 1024) (k := 3072) (by omega))).sub_left
    (Offset.sub_base p (d := 256 * j) (n := 288) (k := 800) (by omega))
  nw := by
    have := hE.nw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  tabs := hi.tabs
  x0 := hi.x0
  x1 := hi.x1
  x2 := hi.x2
  x3 := by rw [hi.keep.gpr _ (by decide), hE.x3]
  x8 := hi.x8
  x9 := by rw [hi.keep.gpr _ (by decide), hE.x9]
  x11 := by rw [hi.keep.gpr _ (by decide), hE.x11]

theorem streamStep_ok {η : Nat} (hη : η = 2 ∨ η = 4) {a o p : Addr} {N : Nat} {r : State} {j : Nat} (hE : Env a o p N r)
    (hi : SInv η a o p N r j s) (hj : j < 3) : WP isa stream s fun t => SInv η a o p N r (j + 1) t ∧ t.gpr .x10 = s.gpr .x10 - BitVec.ofNat 64 1 := by
  have so : Region.Sub ⟨o + BitVec.ofNat 64 (1024 * j), 1024⟩ ⟨o, 3072⟩ := Offset.sub_base o (d := 1024 * j) (n := 1024) (k := 3072) (by omega)
  have sp : Region.Sub ⟨p + BitVec.ofNat 64 (256 * j), 288⟩ ⟨p, 800⟩ := Offset.sub_base p (d := 256 * j) (n := 288) (k := 800) (by omega)
  refine WP.mono (stream_ok hη (hi.env hE hj)) fun t ⟨kt, vt, ft, t0, t1, t2, t8, t10, t12, ot⟩ => ?_
  rw [hi.bytes hE hj] at t12 ot
  refine ⟨⟨vt, fun i hi' => ?_, ?_, ?_, ?_, ?_, ?_, (hi.keep.trans kt).mono (by simp), ?_⟩, t10⟩
  · by_cases e : i = j
    · subst e; exact ot
    · refine (hi.out i (by omega)).frame ft (fun r hr => ?_) fun r hr => ?_ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rcases hr with rfl | rfl
      · exact Offset.disjoint o (by omega) (by omega) (by omega)
      · exact ((hE.po.sub_right (Offset.sub_base o (d := 1024 * i) (n := 1024) (k := 3072) (by omega))).sub_left sp).symm
      · exact (hE.po.sub_right so).sub_left (Offset.sub_base p (d := 256 * i) (n := 256) (k := 800) (by omega))
      · exact Offset.disjoint p (by omega) (by omega) (by omega)
  · rw [t0, Offset.add_add_eq _ (show 680 * j + 680 = 680 * (j + 1) by omega)]
  · rw [t1, Offset.add_add_eq _ (show 1024 * j + 1024 = 1024 * (j + 1) by omega)]
  · rw [t2, Offset.add_add_eq _ (show 256 * j + 256 = 256 * (j + 1) by omega)]
  · rw [t8, Offset.add_add_eq _ (show 256 * j + 256 = 256 * (j + 1) by omega)]
  · rw [t12, hi.x12, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    cases enough η (sbytes r.mem a N j) <;> cases (List.range j).all fun i => enough η (sbytes r.mem a N i) <;> rfl
  · refine hi.frame.trans (ft.sub fun r hr => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., so⟩
    · exact ⟨⟨p, 800⟩, by simp, sp⟩

open VG.Proof.AesGcm.AArch64 (rel_seq rel_taint rel_ite ct_of Eq2 TT)

theorem streams_ok {η : Nat} (hη : η = 2 ∨ η = 4) {a o p : Addr} {N : Nat} {r : State} (hE : Env a o p N r)
    (h : SInv η a o p N r 0 s) (h10 : s.gpr .x10 = 3#64) : WP isa (.loop stream (.nonzero .x .x10)) s (SInv η a o p N r 3) :=
  Arith.wp_countdown (N := 3) (by decide) (by decide) (SInv η a o p N r) (fun _ hj _ hi _ => streamStep_ok hη hE hi hj) h h10

/-! ## Constant time: only which half-bytes are accepted -/

variable {t : State}

/-- Which of `xs` are accepted. -/
def oks (η : Nat) (xs : List Nat) : List Bool := xs.map fun x => decide (x < bound η)

theorem oks_append (η : Nat) (xs ys : List Nat) : oks η (xs ++ ys) = oks η xs ++ oks η ys := List.map_append ..

theorem oks_length (η : Nat) (xs : List Nat) : (oks η xs).length = xs.length := List.length_map ..

theorem accepted_length (η : Nat) (xs : List Nat) : (accepted η xs).length = (oks η xs).count true := by
  rw [accepted, ← List.countP_eq_length_filter, oks, List.count, List.countP_map]
  congr 1

theorem accepted_congr {η : Nat} {xs ys : List Nat} (h : oks η xs = oks η ys) : (accepted η xs).length = (accepted η ys).length := by
  rw [accepted_length, h, accepted_length]

theorem four_congr {η : Nat} {x y : BitVec 128} (h : oks η (nibs x) = oks η (nibs y)) :
    ∀ w < 4, (accepted η (four x w)).length = (accepted η (four y w)).length := by
  have hf (x : BitVec 128) (w : Nat) : (four x w).length = 4 := by simp [four]
  simp only [nibs_eq, oks_append] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [oks_length, hf])
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp [oks_length, hf])
  obtain ⟨h5, h6⟩ := List.append_inj h2 (by simp [oks_length, hf])
  intro w hw
  match w, hw with
  | 0, _ => exact accepted_congr h3
  | 1, _ => exact accepted_congr h4
  | 2, _ => exact accepted_congr h5
  | 3, _ => exact accepted_congr h6

/-- The same half-bytes are accepted of the `n` bytes at `a` in two memories. -/
abbrev Same (η : Nat) (m m' : Mem) (a : Addr) (n : Nat) : Prop :=
  oks η (halves (Spec.Sha3.bytesAt m a n)) = oks η (halves (Spec.Sha3.bytesAt m' a n))

theorem halves_length (L : List Byte) : (halves L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons z L ih => rw [halves, List.flatMap_cons, List.length_append, ← halves, ih, List.length_cons, List.length_cons, List.length_cons, List.length_nil]; omega

theorem halves_append (L M : List Byte) : halves (L ++ M) = halves L ++ halves M := List.flatMap_append ..

theorem Same.split {η : Nat} {m m' : Mem} {a : Addr} {n k : Nat} (h : Same η m m' a (n + k)) :
    Same η m m' a n ∧ Same η m m' (a + BitVec.ofNat 64 n) k := by
  simp only [Same, VG.Proof.MlKem.bytesAt_add, halves_append, oks_append] at h
  exact List.append_inj h (by rw [oks_length, oks_length, halves_length, halves_length]; simp [Spec.Sha3.bytesAt])

theorem Same.acc {η : Nat} {m m' : Mem} {a : Addr} {N k : Nat} (h : Same η m m' a (16 * N)) (hk : k ≤ N) :
    (acc η m a k).length = (acc η m' a k).length := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hk
  rw [Nat.mul_add] at h
  exact accepted_congr h.split.1

/-- Between the parts of `compact`. -/
structure Hs (η : Nat) (p S : Addr) (A : List Nat) (b : State) : Prop where
  buf : Buf b.mem p A
  x6 : b.gpr .x6 = p + BitVec.ofNat 64 A.length
  x11 : b.gpr .x11 = 7#64
  wr : InRegions b.wr p 288
  tabs : Tabs η b.v
  sp : b.sp = S

theorem half_rel {η : Nat} {p S : Addr} {A B : List Nat} {v : VReg} {rest : Prog isa} (hv : v ∉ [VReg.v5, .v6]) (hs : Hs η p S A s) (ht : Hs η p S B t)
    (hA : A.length ≤ 272) (e : A.length = B.length) (ho : oks η (nibs (s.v v)) = oks η (nibs (t.v v)))
    (hc : ∃ h, (taint.check (AArch64.Taint.ofRegs []) (.block (pick v)) h).isSome = true)
    (k : ∀ c d, Hs η p S (A ++ accepted η (nibs (s.v v))) c → Hs η p S (B ++ accepted η (nibs (t.v v))) d → c.v .v4 = s.v .v4 → d.v .v4 = t.v .v4 →
      RelCT isa (Eq2 c d) rest TT) :
    RelCT isa (Eq2 s t) (.seq (.block (pick v)) (.seq (.block puts) rest)) TT := by
  have two {A : List Nat} {s c : State} (hA : A.length ≤ 272) (hs : Hs η p S A s) (hc : Picked (fun w => accepted η (four (s.v v) w)) s c) :
      WP isa (.block puts) c fun d => Hs η p S (A ++ accepted η (nibs (s.v v))) d ∧ d.v .v4 = s.v .v4 :=
    WP.mono (puts_ok hs.buf hs.x6 hs.x11 hA hs.wr hc) fun d hd =>
      ⟨⟨hd.buf, hd.x6, by rw [hd.keep.gpr _ (by decide), hc.keep.gpr _ (by decide), hs.x11], by rw [hd.keep.wr, hc.keep.wr]; exact hs.wr,
        hd.v ▸ hs.tabs.keep fun r hr => hc.v r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide),
        by rw [hd.keep.sp, hc.keep.sp, hs.sp]⟩, by rw [hd.v, hc.v _ (by decide) (by decide)]⟩
  have hp : ∃ h, (taint.check (AArch64.Taint.ofRegs [.x6, .x11, .x15, .x16]) (.block puts) h).isSome = true := ⟨_, by taint_decide⟩
  refine rel_seq (rel_taint [] (hs.sp.trans ht.sp.symm) (fun r hr => absurd hr List.not_mem_nil) hc) (pick_ok hv hs.tabs) (pick_ok hv ht.tabs)
    fun a b ha hb => rel_seq (rel_taint [.x6, .x11, .x15, .x16] (by rw [ha.keep.sp, hb.keep.sp, hs.sp, ht.sp]) (fun r hr => ?_) hp)
      (two hA hs ha) (two (e ▸ hA) ht hb) fun c d hc hd => k c d hc.1 hd.1 hc.2 hd.2
  have h4 := four_congr ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [ha.keep.gpr _ (by decide), hb.keep.gpr _ (by decide), hs.x6, ht.x6, e]
  · rw [ha.keep.gpr _ (by decide), hb.keep.gpr _ (by decide), hs.x11, ht.x11]
  · rw [ha.x15, hb.x15, h4 0 (by decide), h4 1 (by decide)]
  · rw [ha.x16, hb.x16, h4 2 (by decide), h4 3 (by decide)]

theorem compact_rel {η : Nat} {a p : Addr} {N k : Nat} {r r' : State} (hE : CEnv η a p N r) (hF : CEnv η a p N r') (sp : r.sp = r'.sp)
    (hs : CInv η a p N r k s) (ht : CInv η a p N r' k t) (hk : k < N) (hl : (acc η r.mem a k).length < 256)
    (ho : Same η r.mem r'.mem a (16 * N)) : RelCT isa (Eq2 s t) compact TT := by
  have n2 := hE.n2
  have one {r s : State} (hE : CEnv η a p N r) (h : CInv η a p N r k s) : WP isa (.block split) s fun b => Hs η p r.sp (acc η r.mem a k) b ∧
      nibs (b.v .v3) ++ nibs (b.v .v4) = halves (Spec.Sha3.bytesAt r.mem (a + BitVec.ofNat 64 (16 * k)) 16) :=
    WP.mono (split_ok (a := a + BitVec.ofNat 64 (16 * k)) h.tabs h.x5
      (by rw [h.keep.rd, h.keep.wr]; exact CallLay.inRegions_sub hE.ri (by omega) (by omega))) fun b ⟨kb, mb, x5, tb, nb⟩ =>
      ⟨⟨mb ▸ h.buf, by rw [kb.gpr _ (by decide), h.x6], by rw [kb.gpr _ (by decide), h.keep.gpr _ (by decide), hE.x11],
        by rw [kb.wr, h.keep.wr]; exact hE.rb, tb, kb.sp.trans h.keep.sp⟩,
        nb.trans (by rw [VG.Proof.MlKem.bytesAt_frame h.frame (fun q hq => by rw [List.mem_singleton.mp hq]; exact hE.dj.sub_left (Offset.sub_base _ (by omega))) (by decide)])⟩
  have e := ho.acc (Nat.le_of_lt hk)
  have o2 : Same η r.mem r'.mem (a + BitVec.ofNat 64 (16 * k)) 16 := by
    obtain ⟨d, rfl⟩ := Nat.le.dest hk
    rw [show 16 * (k + 1 + d) = 16 * k + 16 + 16 * d by omega] at ho
    exact ho.split.1.split.2
  unfold compact
  refine rel_seq (rel_taint [.x5] (hs.keep.sp.trans (sp.trans ht.keep.sp.symm)) (fun r hr => ?_) ⟨_, by taint_decide⟩) (one hE hs) (one hF ht)
    fun b c ⟨hb, nb⟩ ⟨hc, nc⟩ => ?_
  · rw [List.mem_singleton.mp hr, hs.x5, ht.x5]
  rw [← sp] at hc
  rw [Same, ← nb, ← nc, oks_append, oks_append] at o2
  obtain ⟨h3, h4⟩ := List.append_inj o2 (by simp [oks_length, nibs])
  have nl (x : BitVec 128) : (accepted η (nibs x)).length ≤ 16 := Nat.le_trans (List.length_filter_le _ _) (by simp [nibs])
  refine half_rel (by decide) hb hc (by omega) e h3 ⟨_, by taint_decide⟩ fun d f hd hf d4 f4 => ?_
  refine half_rel (by decide) hd hf (by rw [List.length_append]; have := nl (b.v .v3); omega) (by rw [List.length_append, List.length_append, e, accepted_congr h3])
    (by rw [d4, f4]; exact h4) ⟨_, by taint_decide⟩ fun g h hg hh _ _ => ?_
  exact rel_taint [] (hg.sp.trans hh.sp.symm) (fun r hr => absurd hr List.not_mem_nil) ⟨_, by taint_decide⟩

theorem compactLoop_rel {η : Nat} {a p : Addr} {N : Nat} {r r' : State} (hE : CEnv η a p N r) (hF : CEnv η a p N r') (sp : r.sp = r'.sp)
    (hs : CInv η a p N r 0 s) (ht : CInv η a p N r' 0 t) (ho : Same η r.mem r'.mem a (16 * N)) :
    RelCT isa (Eq2 s t) (.loop compact (.nonzero .x .x13)) TT := by
  refine (RelCT.loop (M := isa) (Q := TT) (fun m s t => ∃ k, k < N ∧ m = N - k ∧ CInv η a p N r k s ∧ CInv η a p N r' k t ∧
      (acc η r.mem a k).length < 256) (fun m => ?_) N).mono
    (fun _ _ h => ⟨0, hE.n1, rfl, by rw [h.1]; exact hs, by rw [h.2]; exact ht, show 0 < 256 by decide⟩) (fun _ _ _ => trivial)
  rintro s t tr ur s' t' ⟨k, hk, hm, hs, ht, hl⟩ es et
  have el := (compact_rel hE hF sp hs ht hk hl ho _ _ _ _ _ _ ⟨rfl, rfl⟩ es et).1
  obtain ⟨_, u, eu, hu, xu⟩ := compact_ok hE hs hk hl
  obtain ⟨_, v, ev, hv, xv⟩ := compact_ok hF ht hk (ho.acc (Nat.le_of_lt hk) ▸ hl)
  obtain ⟨_, rfl⟩ := Exec.det es eu
  obtain ⟨_, rfl⟩ := Exec.det et ev
  have e1 := compact_next hE hk xu
  have e2 := compact_next hF hk xv
  rw [← ho.acc hk] at e2
  refine ⟨el, e1.trans e2.symm, fun _ => trivial, fun he => ?_⟩
  rw [e1] at he
  have hc := of_decide_eq_true (Option.some.inj he)
  exact ⟨N - (k + 1), by omega, k + 1, hc.1, rfl, hu, hv, hc.2⟩

theorem stream_rel {η : Nat} {a o p : Addr} {N : Nat} (hs : SEnv η a o p N s) (ht : SEnv η a o p N t) (sp : s.sp = t.sp)
    (ho : Same η s.mem t.mem a (16 * N)) : RelCT isa (Eq2 s t) stream TT := by
  have one {s : State} (hE : SEnv η a o p N s) : WP isa (.block start) s fun b => CEnv η a p N b ∧ CInv η a p N b 0 b ∧ b.mem = s.mem ∧ b.sp = s.sp ∧
      b.gpr .x1 = o ∧ b.gpr .x2 = p := by
    unfold start
    refine WP.mono (VG.Proof.MlKem.AArch64.WP.keepV (by rfl) (wp_addImm (by decide) fun b hb eb => wp_addImm (by decide) fun c hc ec => wp_addImm (by decide) fun d hd ed => wp_nil
      (Q := fun t => Only [.x5, .x6, .x7] s t ∧ t.gpr .x5 = a ∧ t.gpr .x6 = p ∧ t.gpr .x7 = BitVec.ofNat 64 N)
      ⟨((hb.trans hc).trans hd).mono (by simp), ?_, ?_, ?_⟩)) fun b ⟨⟨hb, b5, b6, b7⟩, vb⟩ => ?_
    · rw [hd.gpr _ (by decide), hc.gpr _ (by decide), eb, hE.x0]; exact BitVec.add_zero _
    · rw [hd.gpr _ (by decide), ec, hb.gpr _ (by decide), hE.x2]; exact BitVec.add_zero _
    · rw [ed, hc.gpr _ (by decide), hb.gpr _ (by decide), hE.x3]; exact BitVec.add_zero _
    exact ⟨⟨hE.n1, hE.n2, by rw [hb.rd, hb.wr]; exact hE.ri, by rw [hb.wr]; exact hE.rb, hE.ap, hE.nw,
        by rw [hb.gpr _ (by decide), hE.x8], by rw [hb.gpr _ (by decide), hE.x9], by rw [hb.gpr _ (by decide), hE.x11]⟩,
      ⟨by rw [vb]; exact hE.tabs, fun i hi => absurd hi (Nat.not_lt_zero _), by rw [b5]; exact (BitVec.add_zero _).symm,
        by rw [b6]; exact (BitVec.add_zero _).symm, b7, Keep.refl _ _, Frame.refl _ _⟩, hb.mem, hb.sp,
      by rw [hb.gpr _ (by decide), hE.x1], by rw [hb.gpr _ (by decide), hE.x2]⟩
  have check : ∃ h, (taint.check (AArch64.Taint.ofRegs [.x1, .x2])
      (.seq (.block full) (.seq (.loop (.block expand) (.nonzero .x .x7)) (.block next))) h).isSome = true := ⟨_, by taint_decide⟩
  unfold stream
  refine rel_seq (rel_taint [] sp (fun r hr => absurd hr List.not_mem_nil) ⟨_, by taint_decide⟩) (one hs) (one ht)
    fun b c ⟨hb, ib, mb, sb, b1, b2⟩ ⟨hc, ic, mc, sc, c1, c2⟩ => ?_
  have e : b.sp = c.sp := sb.trans (sp.trans sc.symm)
  refine rel_seq (compactLoop_rel hb hc e ib ic (by rw [mb, mc]; exact ho)) (compactLoop_ok hb ib) (compactLoop_ok hc ic)
    fun d f ⟨_, _, _, hd, _⟩ ⟨_, _, _, hf, _⟩ => rel_taint [.x1, .x2] (hd.keep.sp.trans (e.trans hf.keep.sp.symm)) (fun r hr => ?_) check
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [hd.keep.gpr _ (by decide), hf.keep.gpr _ (by decide), b1, c1]
  · rw [hd.keep.gpr _ (by decide), hf.keep.gpr _ (by decide), b2, c2]

/-! ## The function -/

abbrev et (σ : State) : Nat := (σ.gpr .x4).toNat + 2
abbrev ct (σ : State) : Nat := (σ.gpr .x3).toNat

/-- The streams, the polynomials and the buffer may not overlap. -/
structure Pre (σ : State) : Prop where
  rd : σ.rd = [⟨σ.gpr .x0, 2040⟩]
  wr : σ.wr = [⟨σ.gpr .x1, 3072⟩, ⟨σ.gpr .x2, 800⟩]
  ao : (Region.mk (σ.gpr .x0) 2040).Disjoint ⟨σ.gpr .x1, 3072⟩
  ap : (Region.mk (σ.gpr .x0) 2040).Disjoint ⟨σ.gpr .x2, 800⟩
  po : (Region.mk (σ.gpr .x2) 800).Disjoint ⟨σ.gpr .x1, 3072⟩
  nw : (σ.gpr .x2).toNat + 800 ≤ 2 ^ 64
  n1 : 1 ≤ ct σ
  n2 : ct σ ≤ 42
  eta : et σ = 2 ∨ et σ = 4

/-- Every stream gives a polynomial, and the result says whether all were enough. -/
structure Result (σ t : State) : Prop where
  out : ∀ i < 3, Out (et σ) t.mem (σ.gpr .x1 + BitVec.ofNat 64 (1024 * i)) (σ.gpr .x2 + BitVec.ofNat 64 (256 * i))
    (sbytes σ.mem (σ.gpr .x0) (ct σ) i)
  x0 : t.gpr .x0 = if (List.range 3).all fun i => enough (et σ) (sbytes σ.mem (σ.gpr .x0) (ct σ) i) then 1#64 else 0#64

variable {σ τ : State}

theorem start_ok (hp : Pre σ) : WP isa init σ fun t => Env (σ.gpr .x0) (σ.gpr .x1) (σ.gpr .x2) (ct σ) t ∧
    SInv (et σ) (σ.gpr .x0) (σ.gpr .x1) (σ.gpr .x2) (ct σ) t 0 t ∧ t.mem = σ.mem ∧ t.sp = σ.sp ∧ t.gpr .x10 = 3#64 := by
  refine WP.mono (init_ok hp.eta (by simp [et])) fun t ⟨kt, vt, mt, t8, t9, t10, t11, t12⟩ => ⟨⟨hp.n1, hp.n2, ?_, ?_, ?_, hp.ap, hp.ao, hp.po, hp.nw,
    ?_, t9, t11⟩, ⟨vt, fun _ h => absurd h (Nat.not_lt_zero _), ?_, ?_, ?_, ?_, ?_, Keep.refl _ _, Frame.refl _ _⟩, mt, kt.sp, t10⟩
  · rw [kt.rd, kt.wr, hp.rd]; exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), Region.contains_self _ _⟩
  · rw [kt.wr, hp.wr]; exact ⟨⟨σ.gpr .x2, 800⟩, by simp, Region.contains_self _ _⟩
  · rw [kt.wr, hp.wr]; exact ⟨_, List.mem_cons_self .., Region.contains_self _ _⟩
  · rw [kt.gpr _ (by decide), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [kt.gpr _ (by decide)]; exact (BitVec.add_zero _).symm
  · rw [kt.gpr _ (by decide)]; exact (BitVec.add_zero _).symm
  · rw [kt.gpr _ (by decide)]; exact (BitVec.add_zero _).symm
  · rw [t8]; exact congrArg (· + 256#64) (BitVec.add_zero _).symm
  · rw [t12]; rfl

theorem code_ok (hp : Pre σ) : WP isa code σ (Result σ) := by
  refine WP.seq (WP.mono (start_ok hp) fun a ⟨hE, hi, ma, sa, a10⟩ => WP.seq (WP.mono (streams_ok hp.eta hE hi a10) fun b hb => ?_))
  refine wp_addImm (by decide) fun c hc ec => wp_nil ⟨fun i hi => ?_, ?_⟩
  · rw [hc.mem, ← ma]; exact hb.out i hi
  · rw [ec, hb.x12, ma]; exact BitVec.add_zero _

/-- Which half-bytes are accepted is public. -/
def Pub (σ τ : State) : Prop := (∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4], σ.gpr r = τ.gpr r) ∧ σ.sp = τ.sp ∧
  ∀ i < 3, Same (et σ) σ.mem τ.mem (σ.gpr .x0 + BitVec.ofNat 64 (680 * i)) (16 * ct σ)

theorem code_ct : ConstantTime isa Pre Pub code := ct_of fun σ τ hp hq ⟨pr, psp, po⟩ => by
  have hb := start_ok hq
  have e0 := pr .x0 (by simp)
  have e1 := pr .x1 (by simp)
  have e2 := pr .x2 (by simp)
  have e3 : ct σ = ct τ := congrArg BitVec.toNat (pr .x3 (by simp))
  have e4 : et σ = et τ := congrArg (fun x => BitVec.toNat x + 2) (pr .x4 (by simp))
  rw [← e0, ← e1, ← e2, ← e3, ← e4] at hb
  have last : ∃ h, (taint.check (AArch64.Taint.ofRegs []) (.block [.addImm .x .x0 .x12 0]) h).isSome = true := ⟨_, by taint_decide⟩
  refine rel_seq (rel_taint [.x0, .x1, .x2, .x3, .x4] psp pr ⟨_, by taint_decide⟩) (start_ok hp) hb
    fun a b ⟨hE, ha, ma, sa, a10⟩ ⟨hF, hb, mb, sb, b10⟩ => ?_
  refine rel_seq ?_ (streams_ok hp.eta hE ha a10) (streams_ok hp.eta hF hb b10) fun c d hc hd =>
    rel_taint [] (by rw [hc.keep.sp, hd.keep.sp, sa, sb, psp]) (fun r hr => absurd hr List.not_mem_nil) last
  refine (RelCT.loop (M := isa) (Q := TT) (fun m s t => ∃ k, k < 3 ∧ m = 3 - k ∧ SInv (et σ) (σ.gpr .x0) (σ.gpr .x1) (σ.gpr .x2) (ct σ) a k s ∧
      SInv (et σ) (σ.gpr .x0) (σ.gpr .x1) (σ.gpr .x2) (ct σ) b k t ∧ s.gpr .x10 = BitVec.ofNat 64 (3 - k) ∧ t.gpr .x10 = BitVec.ofNat 64 (3 - k)) (fun m => ?_) 3).mono
    (fun _ _ h => ⟨0, by decide, rfl, by rw [h.1]; exact ha, by rw [h.2]; exact hb, by rw [h.1]; exact a10, by rw [h.2]; exact b10⟩) (fun _ _ _ => trivial)
  rintro s t tr ur s' t' ⟨k, hk, hm, hs, ht, hs', ht'⟩ es et'
  have el := (stream_rel (hs.env hE hk) (ht.env hF hk) (by rw [hs.keep.sp, ht.keep.sp, sa, sb, psp])
    (by rw [Same, hs.bytes hE hk, ht.bytes hF hk, ma, mb]; exact po k hk) _ _ _ _ _ _ ⟨rfl, rfl⟩ es et').1
  obtain ⟨_, u, eu, hu, xu⟩ := streamStep_ok hp.eta hE hs hk
  obtain ⟨_, v, ev, hv, xv⟩ := streamStep_ok hp.eta hF ht hk
  obtain ⟨_, rfl⟩ := Exec.det es eu
  obtain ⟨_, rfl⟩ := Exec.det et' ev
  have n {x : BitVec 64} (h : x = BitVec.ofNat 64 (3 - k)) : x - BitVec.ofNat 64 1 = BitVec.ofNat 64 (3 - (k + 1)) := by
    rw [h]; exact (by decide : ∀ k < 3, BitVec.ofNat 64 (3 - k) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (3 - (k + 1))) k hk
  rw [n hs'] at xu
  rw [n ht'] at xv
  have ev1 {x : State} (h : x.gpr .x10 = BitVec.ofNat 64 (3 - (k + 1))) : isa.eval (.nonzero .x .x10) x = some (decide (k + 1 < 3)) := by
    change some (x.gpr .x10 != 0) = _
    rw [h]; exact congrArg some ((by decide : ∀ k < 3, (BitVec.ofNat 64 (3 - (k + 1)) != 0) = decide (k + 1 < 3)) k hk)
  refine ⟨el, (ev1 xu).trans (ev1 xv).symm, fun _ => trivial, fun he => ?_⟩
  rw [ev1 xu] at he
  have hc := of_decide_eq_true (Option.some.inj he)
  exact ⟨3 - (k + 1), by omega, k + 1, hc, rfl, hu, hv, xu, xv⟩

/-- Its contract. -/
def K : Contract isa where
  pre := Pre
  post := Result
  pub := Pub

theorem callee (S : Nat) : CalleeOk S code K :=
  CalleeOk.of_ct (fun _ h => by
      obtain ⟨t, s', he, hr⟩ := code_ok h
      exact ⟨t, s', he, VG.Proof.MlKem.AArch64.abi_of (by lit_decide) (by lit_decide) he (by lit_decide), hr⟩) code_ct (by lit_decide)
    (fun _ _ h => ⟨h.rd, h.wr, h.ao, h.ap, h.po, h.nw, h.n1, h.n2, h.eta⟩)
    (by rw [show code.aarch64Depth = 0 by lit_decide]; omega)

/-! ## The polynomials of `RejBoundedPoly` -/

/-- The coefficient of the half-byte `x`; 0 if it is rejected. -/
def coeffI (η x : Nat) : Int := if x < bound η then (η : Int) - (if η = 2 then x % 5 else x) else 0

theorem coeffI_ok {η : Nat} (hη : η = 2 ∨ η = 4) (x : Nat) :
    (ofInt (coeffI η x)).val = coeff η x ∧ -(η : Int) ≤ coeffI η x ∧ coeffI η x ≤ η := by
  have h : ∀ η ∈ [2, 4], ∀ x < 15, (ofInt (coeffI η x)).val = coeff η x ∧ -(η : Int) ≤ coeffI η x ∧ coeffI η x ≤ η := by
    decide +kernel
  by_cases hx : x < bound η
  · exact h η (by simpa using hη) x (Nat.lt_of_lt_of_le hx (by unfold bound; split <;> decide))
  · rw [coeffI, coeff, ite_eq_right hx, ite_eq_right hx]
    exact ⟨by decide, by omega_using [], by omega_using []⟩

theorem small_inj {η : Nat} (hη : η ≤ 4) {a b : IPoly} (ha : KeyGen.Small η a) (hb : KeyGen.Small η b)
    (he : toRq a = toRq b) : a = b := by
  have ea := KeyGen.modPm_toRq (f := a) (fun c hc => by have := ha c hc; omega_arith)
  have eb := KeyGen.modPm_toRq (f := b) (fun c hc => by have := hb c hc; omega_arith)
  rw [← ea, ← eb, he]

/-- A stream's polynomial is small, and is that of the seed if the stream was enough; if not, `RejBoundedPoly`
fails within it. -/
theorem Out.poly {η : Nat} (hη : η = 2 ∨ η = 4) {m : Mem} {o p : Addr} {ρ : List Byte} {B : Nat} (h : Out η m o p (H ρ B)) :
    ∃ x : IPoly, PolyIs m o (toRq x) ∧ KeyGen.Small η x ∧ (∀ i : Fin 256, x[i] = coeffI η (m (p + BitVec.ofNat 64 i)).toNat) ∧
      (enough η (H ρ B) = true → rejBoundedPoly η B ρ = some x) ∧
      (enough η (H ρ B) = false → ∀ B' ≤ B, rejBoundedPoly η B' ρ = none) := by
  obtain ⟨hb, he⟩ := h
  unfold cf at hb
  generalize hbe : (fun i => (m (p + BitVec.ofNat 64 i)).toNat) = b
  have hbi (i : Nat) : (m (p + BitVec.ofNat 64 i)).toNat = b i := congrFun hbe i
  simp only [hbi] at hb he ⊢
  have hs : KeyGen.Small η (Vector.ofFn fun i : Fin 256 => coeffI η (b i)) := fun c hc => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    rw [Vector.getElem_toList, Vector.getElem_ofFn]
    exact (coeffI_ok hη _).2
  have hg : ∀ i < 256, (toRq (Vector.ofFn fun i : Fin 256 => coeffI η (b i)))[i]! = ofInt (coeffI η (b i)) := fun i hi => by
    rw [toRq, getElem!_pos (Vector.map ofInt _) i hi, Vector.getElem_map, Vector.getElem_ofFn]
  refine ⟨_, Arith.polyIs_of_toNat fun i hi => ?_, hs, fun i => Vector.getElem_ofFn i.isLt, fun hf => ?_, fun hf B' hB => rejBounded_none η hB ?_⟩
  · rw [hg i hi, (coeffI_ok hη _).1]; exact hb i hi
  · have hl := of_decide_eq_true hf
    have e := rejBounded_some η (ρ := ρ) (B := B) (by rw [rbFold_length hη]; omega_using [hl])
    obtain ⟨x, hx, hr⟩ := Option.map_eq_some_iff.mp e
    rw [hx, small_inj (by omega_using [hη]) (KeyGen.rejBoundedPoly_range hx) hs (hr.trans ?_)]
    refine Arith.ext_getElem! fun i hi => ?_
    rw [hg i hi, rbFold_eq hη (Nat.zero_le _), he hl i hi]
    generalize accepted η (halves (H ρ B)) = A at hl
    have hi' : i < A.length := Nat.lt_of_lt_of_le hi hl
    have hz : ofInt (coeffI η A[i]) = coeffZ η A[i] := Fin.ext ((coeffI_ok hη _).1.trans (Nat.mod_eq_of_lt (coeff_lt hη _)).symm)
    rw [getD_lt hi', hz, getElem!_pos (toPoly _) i hi, Vector.getElem_ofFn, List.nil_append, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hi, List.getElem?_map, List.getElem?_eq_getElem hi']
    rfl
  · have := of_decide_eq_false hf
    rw [rbFold_length hη]; omega_using [this]

/-- `RejBoundedPoly` may leak which half-bytes it accepts. -/
theorem oks_of_leak {η : Nat} (hη : η = 2 ∨ η = 4) {n : Nat} {ρ ρ' : List Byte}
    (h : rejBoundedLeak η ρ = rejBoundedLeak η ρ') (hn : n ≤ 1088) : oks η (halves (H ρ n)) = oks η (halves (H ρ' n)) := by
  have hb : ∀ η ∈ [2, 4], ∀ b < 16, decide (b < bound η) = (halfByteOk η b == 1) := by decide +kernel
  have hm : ∀ L : List Byte, oks η (halves L) = (L.map (hbOks η)).flatMap fun p => [p.1 == 1, p.2 == 1] := fun L => by
    induction L with
    | nil => rfl
    | cons z L ih =>
      rw [show halves (z :: L) = [z.toNat % 16, z.toNat / 16] ++ halves L from rfl, oks_append, ih]
      have hz := z.isLt
      exact congrArg (· ++ _) (by
        rw [oks, List.map_cons, List.map_cons, List.map_nil, hb η (by simpa using hη) _ (by omega_using []),
          hb η (by simpa using hη) _ (by omega_using [hz])]; rfl)
  rw [hm, hm, leak_hbOks h hn]

/-- So two runs' streams are the same to the parser. -/
theorem same_of_leak {η : Nat} (hη : η = 2 ∨ η = 4) {m m' : Mem} {a : Addr} {n : Nat} {ρ ρ' : List Byte}
    (h : rejBoundedLeak η ρ = rejBoundedLeak η ρ') (hn : n ≤ 1088)
    (e : Spec.Sha3.bytesAt m a n = H ρ n) (e' : Spec.Sha3.bytesAt m' a n = H ρ' n) : Same η m m' a n := by
  rw [Same, e, e', oks_of_leak hη h hn]

theorem enough_of_leak {η : Nat} (hη : η = 2 ∨ η = 4) {n : Nat} {ρ ρ' : List Byte}
    (h : rejBoundedLeak η ρ = rejBoundedLeak η ρ') (hn : n ≤ 1088) : enough η (H ρ n) = enough η (H ρ' n) := by
  rw [enough, enough, accepted_congr (oks_of_leak hη h hn)]

/-! ## Calls, with everything at offsets from `x26` -/

section
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg sc callAt)

/-- The streams at `a`, the polynomials at `o` and the buffer at `w`. -/
def callChk (rbs wbs : List (Reg × Nat)) (a o w : Nat) : Bool :=
  inB (rbs ++ wbs) (sc a) 2040 && inB wbs (sc o) 3072 && inB wbs (sc w) 800 &&
  sepB rbs wbs (sc a) 2040 (sc o) 3072 && sepB rbs wbs (sc a) 2040 (sc w) 800 && sepB rbs wbs (sc w) 800 (sc o) 3072

abbrev callArgs (a o w n η : Nat) : List (Reg × Arg) :=
  [(.x0, .ptr (sc a)), (.x1, .ptr (sc o)), (.x2, .ptr (sc w)), (.x3, .imm n), (.x4, .imm (η - 2))]

abbrev callReads (s : State) (a : Nat) : List Region := [⟨pa s (sc a), 2040⟩]
abbrev callOuts (s : State) (o w : Nat) : List Region := [⟨pa s (sc o), 3072⟩, ⟨pa s (sc w), 800⟩]

variable {a o w n η : Nat}

theorem callArgs_ok : ∀ x ∈ callArgs a o w n η, x.2.Ok ∧ x.1 ∈ argRegs := by
  have h (o : Nat) : (Arg.ptr (sc o)).Ok := by show Reg.x26 ∉ argRegs; decide
  simp only [callArgs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨h _, by decide⟩, ⟨h _, by decide⟩, ⟨h _, by decide⟩, ⟨trivial, by decide⟩, trivial, by decide⟩

/-- The arguments' values, and the memory. -/
structure CallIn (s σ : State) (a o w n η : Nat) : Prop where
  x0 : σ.gpr .x0 = pa s (sc a)
  x1 : σ.gpr .x1 = pa s (sc o)
  x2 : σ.gpr .x2 = pa s (sc w)
  ct : ct σ = n
  et : et σ = η
  mem : σ.mem = s.mem

variable {S : Nat} {rbs wbs : List (Reg × Nat)} {s s1 : State}

theorem callIn (hn : n ≤ 42) (hη : η = 2 ∨ η = 4) (h : Args (callArgs a o w n η) s s1) (rd wr : List Region) :
    CallIn s (s1.callEntry.withRegions rd wr) a o w n η :=
  ⟨h.1.1 (.x0, .ptr (sc a)) (by simp), h.1.1 (.x1, .ptr (sc o)) (by simp), h.1.1 (.x2, .ptr (sc w)) (by simp),
    (congrArg BitVec.toNat (h.1.1 (.x3, .imm n) (by simp))).trans (Nat.mod_eq_of_lt (by omega_using [hn] : n < 2 ^ 64)),
    (congrArg (fun x => BitVec.toNat x + 2) (h.1.1 (.x4, .imm (η - 2)) (by simp))).trans (by rcases hη with rfl | rfl <;> rfl),
    show s1.mem = s.mem from Args.mem h⟩

theorem call_pre (L : Lay S rbs wbs s) (hc : callChk rbs wbs a o w = true) (h1n : 1 ≤ n) (hn : n ≤ 42) (hη : η = 2 ∨ η = 4)
    (h : Args (callArgs a o w n η) s s1) : Pre (s1.callEntry.withRegions (callReads s a) (callOuts s o w)) := by
  simp only [callChk, Bool.and_eq_true, and_assoc] at hc
  obtain ⟨_, _, _, d1, d2, d3⟩ := hc
  have I := callIn hn hη h (callReads s a) (callOuts s o w)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [I.x0]; rfl
  · rw [I.x1, I.x2]; rfl
  · rw [I.x0, I.x1]; exact L.disj d1
  · rw [I.x0, I.x2]; exact L.disj d2
  · rw [I.x1, I.x2]; exact L.disj d3
  · rw [I.x2]; exact L.nwp (sepB_spec d3).1
  · rw [I.ct]; exact h1n
  · rw [I.ct]; exact hn
  · rw [I.et]; exact hη

theorem call_cov (L : Lay S rbs wbs s) (hc : callChk rbs wbs a o w = true) :
    Covers (callReads s a ++ callOuts s o w) (s.rd ++ s.wr) ∧ Covers (callOuts s o w) s.wr := by
  simp only [callChk, Bool.and_eq_true, and_assoc] at hc
  obtain ⟨i1, w1, w2, _⟩ := hc
  have hW : Covers (callOuts s o w) s.wr := Covers.cons (L.cW w1) (L.cW w2)
  exact ⟨Covers.append_left (L.cR i1) (Covers.right hW), hW⟩

/-- The bytes of stream `i`. -/
abbrev inBytes (s : State) (a n i : Nat) : List Byte := Spec.Sha3.bytesAt s.mem (pa s (sc (a + 680 * i))) (16 * n)

theorem call_ok (L : Lay S rbs wbs s) (hc : callChk rbs wbs a o w = true) (nm : String) (h1n : 1 ≤ n) (hn : n ≤ 42)
    (hη : η = 2 ∨ η = 4) :
    WP isa (callAt nm code (callArgs a o w n η)) s fun u =>
      PPostB S s u [(sc o, 3072), (sc w, 800)] ∧ (∀ i < 3, Out η u.mem (pa u (sc (o + 1024 * i))) (pa u (sc (w + 256 * i))) (inBytes s a n i)) ∧
      u.gpr .x0 = (if (List.range 3).all fun i => enough η (inBytes s a n i) then 1#64 else 0#64) ∧
      u.gpr .x24 = s.gpr .x24 := by
  have cv := call_cov L hc
  refine WP.mono (callAt_ok L.s64 (callee S) callArgs_ok (by simp [callArgs])
    (fun s1 h1 => call_pre L hc h1n hn hη h1) cv.1 cv.2) fun u ⟨hP, s1, h1, hq⟩ => ?_
  have hu : PPostB S s u [(sc o, 3072), (sc w, 800)] := hP.b
  have I := callIn hn hη h1 (callReads s a) (callOuts s o w)
  obtain ⟨o1, o0⟩ := hq
  have e (i : Nat) : pa s (sc a) + BitVec.ofNat 64 (680 * i) = pa s (sc (a + 680 * i)) := by
    rw [pa, pa, BitVec.add_assoc, ← BitVec.ofNat_add]
  have e' (i : Nat) : pa s (sc o) + BitVec.ofNat 64 (1024 * i) = pa s (sc (o + 1024 * i)) := by
    rw [pa, pa, BitVec.add_assoc, ← BitVec.ofNat_add]
  have e'' (i : Nat) : pa s (sc w) + BitVec.ofNat 64 (256 * i) = pa s (sc (w + 256 * i)) := by
    rw [pa, pa, BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [I.ct, I.et, I.x0, I.x1, I.x2, I.mem, sbytes, e, e', e''] at o1 o0
  refine ⟨hu, fun i hi => ?_, o0, hP.cs .x24 (by decide) (by decide)⟩
  rw [hu.pa (by simp [keptRegs]), hu.pa (by simp [keptRegs])]
  exact o1 i hi

theorem call_tr (hc : callChk rbs wbs a o w = true) (nm : String) (h1n : 1 ≤ n) (hn : n ≤ 42) (hη : η = 2 ∨ η = 4)
    {Q : State → State → Prop} (hQ : ∀ x y, Q x y → Lay S rbs wbs x ∧ Lay S rbs wbs y ∧ x.gpr .x26 = y.gpr .x26 ∧ x.sp = y.sp ∧
      ∀ i < 3, Same η x.mem y.mem (pa x (sc (a + 680 * i))) (16 * n)) :
    RelCT isa Q (callAt nm code (callArgs a o w n η)) fun _ _ => True := by
  refine callAt_tr (callee S) callArgs_ok (by simp [callArgs]) fun x y x1 y1 q h1 h2 => ?_
  obtain ⟨Lx, Ly, e28, esp, hs⟩ := hQ x y q
  have k (o : Nat) : pa x (sc o) = pa y (sc o) := congrArg (· + _) e28
  have er : callReads x a = callReads y a := by simp only [callReads, k]
  have ew : callOuts x o w = callOuts y o w := by simp only [callOuts, k]
  refine ⟨callReads x a, callOuts x o w, call_pre Lx hc h1n hn hη h1, by rw [er, ew]; exact call_pre Ly hc h1n hn hη h2, ?_,
    (call_cov Lx hc).1, (call_cov Lx hc).2, by rw [er, ew]; exact (call_cov Ly hc).1, by rw [ew]; exact (call_cov Ly hc).2⟩
  have I := callIn hn hη h1 (callReads x a) (callOuts x o w)
  refine ⟨fun r hr => ?_, (Args.sp h1).trans (esp.trans (Args.sp h2).symm), fun i hi => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (Args.r0 h1).trans ((k _).trans (Args.r0 h2).symm)
    · exact (Args.r1 h1).trans ((k _).trans (Args.r1 h2).symm)
    · exact (Args.r2 h1).trans ((k _).trans (Args.r2 h2).symm)
    · exact (Args.r3 h1).trans (Args.r3 h2).symm
    · exact (Args.r4 h1).trans (Args.r4 h2).symm
  · have em : (y1.callEntry.withRegions (callReads x a) (callOuts x o w)).mem = y.mem := show y1.mem = y.mem from Args.mem h2
    have e : pa x (sc a) + BitVec.ofNat 64 (680 * i) = pa x (sc (a + 680 * i)) := by
      rw [pa, pa, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [I.et, I.mem, I.x0, I.ct, em, e]
    exact hs i hi

end

end VG.Proof.MlDsa.AArch64.Optimized.EtaParse
