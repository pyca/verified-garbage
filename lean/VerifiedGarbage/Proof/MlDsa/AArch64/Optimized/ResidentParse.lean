module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentUnpackConst
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentMask
public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Proof.MlKem.Bits
public import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentUnpackWord
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.Pack.Arith
import VerifiedGarbage.Proof.MlDsa.Pack.Bits
import VerifiedGarbage.Proof.MlDsa.Pack.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Loop
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Lit

/-!
# ML-DSA on AArch64: polynomials of 13-, 18- or 20-bit fields, in vector registers

`group_ok` proves one group of four fields, for every width and group: what `tbl` gathers for a field
has its bits (`gather_bit`), the multiplication and the shift move them to the bottom of the word
(`field_word`), and the rest subtracts it modulo `q` (`unpackWord`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentMask
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.ResidentMask
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa (coeffAt)
open VG.Proof.MlKem (digits digits_bit bytesAt_getD map_bytes_lt)
open VG.Proof.MlKem.AArch64 (Only wp_vop wp_ldrq wp_strq wp_scalar wp_addImm wp_subImm wp_movz wp_mov wp_nil)

/-- The widths of the fields. -/
abbrev Wide (d : Nat) : Prop := d = 13 ∨ d = 18 ∨ d = 20

theorem Wide.mem {d : Nat} (h : Wide d) : d ∈ [13, 18, 20] := by simpa using h

/-- Field `i` of the polynomial encoded at `a`. -/
def fieldValue (m : Mem) (a : Addr) (d i : Nat) : Nat :=
  digits 8 ((bytesAt m a (32 * d)).map (·.toNat)) / 2 ^ (d * i) % 2 ^ d

theorem fieldValue_keep {m m' : Mem} {a : Addr} {d i : Nat} {rs : List Region} (hd : Wide d)
    (hf : Frame rs m m') (hs : ∀ r ∈ rs, (Region.mk a (32 * d)).Disjoint r) : fieldValue m' a d i = fieldValue m a d i := by
  unfold fieldValue
  rw [VG.Proof.MlKem.bytesAt_frame hf hs (by omega_using [hd])]

theorem field_lt {m : Mem} {a : Addr} {d i : Nat} (hd : Wide d) : fieldValue m a d i < 8380417 := by
  have hh := Nat.mod_lt (digits 8 ((bytesAt m a (32 * d)).map (·.toNat)) / 2 ^ (d * i)) (Nat.two_pow_pos d)
  unfold fieldValue
  rcases hd with rfl | rfl | rfl <;> omega_using [hh]

/-- The first `n` coefficients of `o` are those of the fields at `a`. -/
def Parsed (m : Mem) (o : Addr) (input : Mem) (a : Addr) (d n : Nat) : Prop :=
  ∀ i < n, (coeffAt m o i).toNat = (2 ^ (d - 1) + 8380417 - fieldValue input a d i) % 8380417

theorem Parsed.keep {m m' input : Mem} {o a : Addr} {d n : Nat} {rs : List Region} (h : Parsed m o input a d n)
    (hn : n ≤ 256) (hf : Frame rs m m') (hs : ∀ r ∈ rs, (Region.mk o 1024).Disjoint r) : Parsed m' o input a d n := by
  intro i hi
  rw [Arith.coeffAt_frame hf hs (Nat.lt_of_lt_of_le hi hn)]
  exact h i hi

/-- The polynomial is `BitUnpack`'s. -/
theorem Parsed.poly {m input : Mem} {o a : Addr} {d : Nat} (hd : Wide d) (h : Parsed m o input a d 256) :
    Proof.MlDsa.PolyIs m o (Spec.MlDsa.toRq (Spec.MlDsa.bitUnpack
      (bytesAt input a (32 * d)) (2 ^ (d - 1) - 1) (2 ^ (d - 1)))) := by
  apply VG.Proof.MlDsa.Pack.polyIs_of_toNat
  intro i hi
  have hl : Spec.MlDsa.bitlen (2 ^ (d - 1) - 1 + 2 ^ (d - 1)) = d := by rcases hd with rfl | rfl | rfl <;> decide
  rw [h i hi, Spec.MlDsa.toRq, Vector.getElem_map, VG.Proof.MlDsa.Pack.bitUnpack_get _ _ _ hi, hl]
  exact (VG.Proof.MlDsa.Pack.ofInt_sub (field_lt hd)).symm

/-! ## A group of four fields -/

theorem vword_and (a b : BitVec 128) (e : Nat) : vword (a &&& b) e = vword a e &&& vword b e := by
  simp only [vword, BitVec.extractLsb'_and]

/-- What `tbl` gathers from `x`. -/
def gather (x t : BitVec 128) : BitVec 128 :=
  ofVBytes fun i => if (vbyte t i).toNat < 16 then vbyte x (vbyte t i).toNat else 0

/-- The table of group `g` gathers the bytes of its fields. -/
theorem idx_byte : ∀ d ∈ [13, 18, 20], ∀ g < 4, Unpack.off d g + 16 ≤ 2 * d ∧ ∀ i < 16,
    i % 4 < 3 → d * (4 * g + i / 4) / 8 + i % 4 < 2 * d →
      (vbyte (bytesValue (Unpack.idx d g)) i).toNat < 16 ∧
      Unpack.off d g + (vbyte (bytesValue (Unpack.idx d g)) i).toNat = d * (4 * g + i / 4) / 8 + i % 4 := by
  decide +kernel

theorem fac_word : ∀ d ∈ [13, 18, 20], ∀ g < 4, ∀ e < 4, vword (vectorValue (Unpack.fac d (if d = 13 then g % 2 else 0))) e =
    BitVec.ofNat 32 (2 ^ (32 - d - d * (4 * g + e) % 8)) := by
  decide +kernel

/-- Bit `b` of field `e` of a group, in the word gathered for it. -/
theorem gather_bit {m : Mem} {A : Addr} {d g e b : Nat} (hd : Wide d) (hg : g < 4) (he : e < 4) (hb : b < d) :
    (vword (gather (m.read (A + BitVec.ofNat 64 (Unpack.off d g)) 16) (bytesValue (Unpack.idx d g))) e).getLsbD
      (d * (4 * g + e) % 8 + b) = (m (A + BitVec.ofNat 64 ((d * (4 * g + e) + b) / 8))).getLsbD ((d * (4 * g + e) + b) % 8) := by
  have hp : d * (4 * g + e) % 8 + b < 24 := by rcases hd with rfl | rfl | rfl <;> omega_using [hb, he]
  have ho : (d * (4 * g + e) + b) / 8 < 2 * d := by rcases hd with rfl | rfl | rfl <;> omega_using [hb, he, hg]
  generalize hc : d * (4 * g + e) = c at *
  have hi := (idx_byte d hd.mem g hg).2 (4 * e + (c % 8 + b) / 8) (by omega_using [he, hp])
  rw [show (4 * e + (c % 8 + b) / 8) / 4 = e by omega_using [hp], show (4 * e + (c % 8 + b) / 8) % 4 = (c % 8 + b) / 8 by omega_using [hp],
    hc, show c / 8 + (c % 8 + b) / 8 = (c + b) / 8 by omega_using []] at hi
  have hi := hi (by omega_using [hp]) ho
  simp only [vword, BitVec.getLsbD_extractLsb', gather]
  rw [decide_eq_true (by omega_using [hp]), Bool.true_and,
    show 32 * e + (c % 8 + b) = 8 * (4 * e + (c % 8 + b) / 8) + (c + b) % 8 by omega_using [],
    getLsbD_ofVBytes _ (by omega_using [he, hp]) (by omega_using []), ite_eq_left hi.1, vbyte,
    Mem.extractLsb'_read m _ hi.1, Offset.add_add, hi.2]

/-- The multiplication moves the field to the top of its word, and the shift to the bottom. -/
theorem field_word {m : Mem} {a : Addr} {w : BitVec 32} {d i : Nat} (hd : Wide d) (hi : i < 256)
    (h : ∀ b < d, w.getLsbD (d * i % 8 + b) = (m (a + BitVec.ofNat 64 ((d * i + b) / 8))).getLsbD ((d * i + b) % 8)) :
    ((w * BitVec.ofNat 32 (2 ^ (32 - d - d * i % 8))) >>> (32 - d)).toNat = fieldValue m a d i := by
  have hp : d * i % 8 + d ≤ 32 ∧ d * i + d ≤ 256 * d := by rcases hd with rfl | rfl | rfl <;> omega_using [hi]
  have hd' : 0 < d ∧ d ≤ 20 := by omega_using [hd]
  rw [show BitVec.ofNat 32 (2 ^ (32 - d - d * i % 8)) = BitVec.twoPow 32 (32 - d - d * i % 8) by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_twoPow], ← BitVec.shiftLeft_eq_mul_twoPow]
  have hw : (w <<< (32 - d - d * i % 8)) >>> (32 - d) =
      (BitVec.ofNat d (digits 8 ((bytesAt m a (32 * d)).map (·.toNat)) / 2 ^ (d * i))).setWidth 32 := by
    generalize d * i = c at *
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
    by_cases hl : j < d
    · simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.not_false, Nat.testBit_div_two_pow]
      rw [show 32 - d + j - (32 - d - c % 8) = c % 8 + j by omega_using [hp, hl], h j hl]
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      rw [digits_bit (by decide) (map_bytes_lt _), Pack.getD_map_toNat, bytesAt_getD _ _ (by omega_using [hp, hl]),
        Nat.add_comm j c]
    · simp (disch := omega) only [decide_eq_false, Bool.false_and, Bool.and_false]
  rw [hw, BitVec.toNat_setWidth_of_le (by omega_using [hd']), BitVec.toNat_ofNat, fieldValue]

/-- The tables, the factors, `q` and `b`. -/
structure ParseReady (d : Nat) (s : State) : Prop where
  tab : ∀ g < 4, s.v (Unpack.tabReg d g) = bytesValue (Unpack.idx d g)
  fac : ∀ g < 4, ∀ e < 4, vword (s.v (Unpack.facReg d g)) e = BitVec.ofNat 32 (2 ^ (32 - d - d * (4 * g + e) % 8))
  q : ∀ e < 4, vword (s.v .v20) e = 8380417#32
  b : ∀ e < 4, vword (s.v .v21) e = BitVec.ofNat 32 (2 ^ (d - 1))

def initVectors : List VReg := [.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23]

def bodyTemps : List VReg := [.v0, .v4, .v5]

theorem regs_init : ∀ d ∈ [13, 18, 20], ∀ g < 4, Unpack.tabReg d g ∈ initVectors ∧ Unpack.facReg d g ∈ initVectors := by
  decide +kernel

theorem ParseReady.keep {d : Nat} {s t : State} (hd : Wide d) (h : ParseReady d s)
    (hv : ∀ v ∈ initVectors, t.v v = s.v v) : ParseReady d t :=
  ⟨fun g hg => by rw [hv _ (regs_init d hd.mem g hg).1, h.tab g hg],
    fun g hg => by rw [hv _ (regs_init d hd.mem g hg).2]; exact h.fac g hg,
    by rw [hv _ (by decide)]; exact h.q, by rw [hv _ (by decide)]; exact h.b⟩

/-- After `j` iterations and `n` groups. -/
structure ParserState (s₀ : State) (a o : Addr) (d j n : Nat) (s : State) : Prop where
  ready : ParseReady d s
  values : Parsed s.mem o s₀.mem a d (16 * j + 4 * n)
  frame : Frame [⟨o, 1024⟩] s₀.mem s.mem
  input : s.gpr .x0 = a + BitVec.ofNat 64 (2 * d * j)
  output : s.gpr .x4 = o + BitVec.ofNat 64 (64 * j)
  count : s.gpr .x11 = BitVec.ofNat 64 (16 - j)
  gpr : ∀ r, r ≠ .x0 → r ≠ .x4 → r ≠ .x9 → r ≠ .x11 → s.gpr r = s₀.gpr r
  vec : ∀ v, v ∉ bodyTemps → s.v v = s₀.v v
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp

theorem group_ok {s₀ s : State} {a o : Addr} {d j g : Nat} (hd : Wide d) (hj : j < 16) (hg : g < 4)
    (hsep : (Region.mk a (32 * d)).Disjoint ⟨o, 1024⟩) (hr : InRegions (s₀.rd ++ s₀.wr) a (32 * d))
    (hw : InRegions s₀.wr o 1024) (h : ParserState s₀ a o d j g s) :
    WP isa (.block (Unpack.group d g)) s (ParserState s₀ a o d j (g + 1)) := by
  have hoff := (idx_byte d hd.mem g hg).1
  have hb : 2 * d * j + 2 * d ≤ 32 * d ∧ d ≤ 20 := by rcases hd with rfl | rfl | rfl <;> omega_using [hj]
  have hin : (Region.mk a (32 * d)).Contains (a + BitVec.ofNat 64 (2 * d * j + Unpack.off d g)) 16 :=
    Offset.contains_base a (by omega_using [hb, hoff]) (by omega_using [hb, hoff])
  have hout : (Region.mk o 1024).Contains (Arith.coeffAddr o (16 * j + 4 * g)) 16 :=
    Arith.Neon.vector_contains o (by omega_using [hj, hg])
  refine wp_scalar (is := [.addImm .x .x9 .x0 (Unpack.off d g)]) (by rfl)
    (P := fun t => Only [.x9] s t ∧ t.gpr .x9 = s.gpr .x0 + BitVec.ofNat 64 (Unpack.off d g))
    (wp_addImm (by omega_using [hb, hoff]) fun s1 o1 e1 => wp_nil ⟨o1, e1⟩) fun s1 ⟨o1, e1⟩ v1 => ?_
  refine wp_ldrq (by decide) (a := a + BitVec.ofNat 64 (2 * d * j + Unpack.off d g))
    (by rw [BitVec.add_zero, e1, h.input, Offset.add_add])
    (by rw [o1.rd, o1.wr, h.rd, h.wr]; exact CallLay.inRegions_sub hr (by omega_using [hb, hoff]) (by omega_using [hb])) fun s2 u2 => ?_
  refine wp_vop (d := .v4) (x := gather (s2.v .v0) (s2.v (Unpack.tabReg d g))) rfl fun s3 u3 => wp_vop (d := .v4) rfl fun s4 u4 => ?_
  refine wp_vop (d := .v4) (x := VArr.s4.map2 (fun _ _ y => y >>> (32 - d)) (s4.v .v4) (s4.v .v4)) (by
    simp only [reduceVOpEval, VArr.esize,
      show VShiftOp.ok .ushr 32 (32 - d) = true by rcases hd with rfl | rfl | rfl <;> rfl, ite_true, VShiftOp.eval]) fun s5 u5 => ?_
  refine wp_vop (d := .v4) rfl fun s6 u6 => wp_vop (d := .v5) rfl fun s7 u7 => wp_vop (d := .v4) rfl fun s8 u8 => ?_
  have g8 (r : Reg) (hr : r ≠ .x9) : s8.gpr r = s.gpr r := by
    rw [u8.gpr, u7.gpr, u6.gpr, u5.gpr, u4.gpr, u3.gpr, u2.gpr, o1.gpr r (by simpa using hr)]
  refine wp_strq ⟨by omega_using [], by omega_using [hg]⟩ (a := Arith.coeffAddr o (16 * j + 4 * g)) (by
      rw [g8 _ (by decide), h.output, Offset.add_add, Arith.coeffAddr]; congr 2; omega_using [])
    (by rw [u8.wr, u7.wr, u6.wr, u5.wr, u4.wr, u3.wr, u2.wr, o1.wr, h.wr]
        exact CallLay.inRegions_sub hw (by omega_using [hj, hg]) (by decide)) fun s9 u9 => wp_nil ?_
  have v9 (x : VReg) (hx : x ∉ bodyTemps) : s9.v x = s.v x := by
    simp only [bodyTemps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    rw [u9.v, u8.other _ hx.2.1, u7.other _ hx.2.2, u6.other _ hx.2.1, u5.other _ hx.2.1, u4.other _ hx.2.1,
      u3.other _ hx.2.1, u2.other _ hx.1, v1]
  have m9 : s9.mem = s.mem.write (Arith.coeffAddr o (16 * j + 4 * g)) 16 (s8.v .v4) := by
    rw [u9.mem, u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, o1.mem]
  have hc (x : VReg) (hx : x ∈ initVectors) : s2.v x = s.v x ∧ s3.v x = s.v x ∧ s5.v x = s.v x ∧ s6.v x = s.v x := by
    obtain ⟨h0, h4⟩ := (by decide : ∀ x ∈ initVectors, x ≠ .v0 ∧ x ≠ .v4) x hx
    have h2 : s2.v x = s.v x := by rw [u2.other _ h0, v1]
    exact ⟨h2, by rw [u3.other _ h4, h2], by rw [u5.other _ h4, u4.other _ h4, u3.other _ h4, h2],
      by rw [u6.other _ h4, u5.other _ h4, u4.other _ h4, u3.other _ h4, h2]⟩
  have hi := regs_init d hd.mem g hg
  refine ⟨h.ready.keep hd fun v hv => v9 v ((by decide : ∀ v ∈ initVectors, v ∉ bodyTemps) v hv), ?_,
    m9 ▸ h.frame.write (List.mem_singleton_self _) _ hout, ?_, ?_, ?_, ?_, fun v hv => (v9 v hv).trans (h.vec v hv), ?_, ?_, ?_⟩
  · intro i hi'
    have hi' : i < 16 * j + 4 * (g + 1) := hi'
    rw [m9, Arith.Neon.coeffAt_write16 _ _ (by omega_using [hj, hg]) _ (by omega_using [hi', hj, hg])]
    split
    · rename_i hl
      obtain ⟨e, he, rfl⟩ : ∃ e < 4, i = 16 * j + 4 * g + e := ⟨i - (16 * j + 4 * g), by omega_using [hl], by omega_using [hl]⟩
      have hm : d * (4 * g + e) % 8 = d * (16 * j + 4 * g + e) % 8 := by
        rcases hd with rfl | rfl | rfl <;> omega_using []
      have hf : (vword (s5.v .v4) e).toNat = fieldValue s₀.mem a d (16 * j + 4 * g + e) := by
        rw [u5.v, VG.AArch64.vword_map2 _ _ _ he, u4.v, VG.AArch64.vword_map2 _ _ _ he, (hc _ hi.2).2.1, h.ready.fac g hg e he, hm]
        refine field_word hd (by omega_using [hj, hg, he]) fun b hb' => ?_
        rw [← hm, u3.v, (hc _ hi.1).1, h.ready.tab g hg, u2.v, o1.mem, h.frame.read hin (by simpa using hsep) (by decide),
          ← Offset.add_add, gather_bit hd hg he hb', Offset.add_add]
        have e1 : d * (16 * j + 4 * g + e) = 8 * (2 * d * j) + d * (4 * g + e) := by grind
        rw [e1, show (8 * (2 * d * j) + d * (4 * g + e) + b) / 8 = 2 * d * j + (d * (4 * g + e) + b) / 8 by omega_using [],
          show (8 * (2 * d * j) + d * (4 * g + e) + b) % 8 = (d * (4 * g + e) + b) % 8 by omega_using []]
      have hlt : fieldValue s₀.mem a d (16 * j + 4 * g + e) < 8380417 := field_lt hd
      have hB : (BitVec.ofNat 32 (2 ^ (d - 1))).toNat = 2 ^ (d - 1) ∧ 2 ^ (d - 1) < 8380417 := by
        rcases hd with rfl | rfl | rfl <;> decide
      have hx : vword (s8.v .v4) e = unpackWord (BitVec.ofNat 32 (2 ^ (d - 1))) (vword (s5.v .v4) e) := by
        rw [u8.v, VG.AArch64.vword_map2 _ _ _ he, u7.v, u7.other _ (by decide), VG.AArch64.vword_map2 _ _ _ he, u6.v,
          VG.AArch64.vword_map2 _ _ _ he, (hc .v20 (by decide)).2.2.2, (hc .v21 (by decide)).2.2.1, h.ready.q e he, h.ready.b e he]
        rfl
      rw [Nat.add_sub_cancel_left, hx, unpackWord_toNat (by omega_using [hB]) (by omega_using [hf, hlt]), hf, hB.1]
    · exact h.values i (by omega)
  · rw [u9.gpr, g8 _ (by decide), h.input]
  · rw [u9.gpr, g8 _ (by decide), h.output]
  · rw [u9.gpr, g8 _ (by decide), h.count]
  · intro r h0 h4 h9 h11
    rw [u9.gpr, g8 _ h9, h.gpr r h0 h4 h9 h11]
  · rw [u9.rd, u8.rd, u7.rd, u6.rd, u5.rd, u4.rd, u3.rd, u2.rd, o1.rd, h.rd]
  · rw [u9.wr, u8.wr, u7.wr, u6.wr, u5.wr, u4.wr, u3.wr, u2.wr, o1.wr, h.wr]
  · rw [u9.sp, u8.sp, u7.sp, u6.sp, u5.sp, u4.sp, u3.sp, u2.sp, o1.sp, h.sp]

theorem body_ok {s₀ s : State} {a o : Addr} {d j : Nat} (hd : Wide d) (hj : j < 16)
    (hsep : (Region.mk a (32 * d)).Disjoint ⟨o, 1024⟩) (hr : InRegions (s₀.rd ++ s₀.wr) a (32 * d))
    (hw : InRegions s₀.wr o 1024) (h : ParserState s₀ a o d j 0 s) :
    WP isa (.block (Unpack.body d)) s (ParserState s₀ a o d (j + 1) 0) := by
  unfold Unpack.body
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (group_ok hd hj (g := 0) (by decide) hsep hr hw h) fun t ht => ?_
  rw [WP.block_append_iff]
  refine WP.mono (group_ok hd hj (g := 1) (by decide) hsep hr hw ht) fun t ht => ?_
  rw [WP.block_append_iff]
  refine WP.mono (group_ok hd hj (g := 2) (by decide) hsep hr hw ht) fun t ht => ?_
  rw [WP.block_append_iff]
  refine WP.mono (group_ok hd hj (g := 3) (by decide) hsep hr hw ht) fun t ht => ?_
  refine WP.mono (VG.Proof.MlKem.AArch64.WP.keepV (by rfl) (wp_addImm (by omega_using [hd]) fun s1 o1 e1 =>
    wp_addImm (by decide) fun s2 o2 e2 => wp_subImm (by decide) fun s3 o3 e3 =>
    wp_nil (Q := fun u => Only [.x0, .x4, .x11] t u ∧ u.gpr .x0 = t.gpr .x0 + BitVec.ofNat 64 (2 * d) ∧
      u.gpr .x4 = t.gpr .x4 + BitVec.ofNat 64 64 ∧ u.gpr .x11 = t.gpr .x11 - 1)
      ⟨((o1.trans o2).trans o3).mono (by simp), by rw [o3.get .x0, o2.get .x0, e1], by rw [o3.get .x4, e2, o1.get .x4],
        by rw [e3, o2.get .x11, o1.get .x11]; rfl⟩)) fun u ⟨⟨k, x0, x4, x11⟩, v⟩ => ?_
  refine ⟨ht.ready.keep hd fun x _ => by rw [v], fun i hi => k.mem ▸ ht.values i (by omega_using [hi]), k.mem ▸ ht.frame, ?_, ?_, ?_,
    ?_, fun x hx => by rw [v, ht.vec x hx], k.rd.trans ht.rd, k.wr.trans ht.wr, k.sp.trans ht.sp⟩
  · rw [x0, ht.input, Offset.add_add, Nat.mul_succ]
  · rw [x4, ht.output, Offset.add_add, Nat.mul_succ]
  · rw [x11, ht.count]; bv_omega
  · intro r h0 h4 h9 h11
    rw [k.gpr r (by simp [h0, h4, h11]), ht.gpr r h0 h4 h9 h11]

/-- The loop's sixteen iterations. -/
theorem parser_loop_ok {s₀ s : State} {a o : Addr} {d : Nat} (hd : Wide d)
    (hsep : (Region.mk a (32 * d)).Disjoint ⟨o, 1024⟩) (hr : InRegions (s₀.rd ++ s₀.wr) a (32 * d))
    (hw : InRegions s₀.wr o 1024) (h : ParserState s₀ a o d 0 0 s) :
    WP isa (.loop (.block (Unpack.body d)) (.nonzero .x .x11)) s (ParserState s₀ a o d 16 0) := by
  refine WP.loop (M := isa) (fun l t => ∃ j, j < 16 ∧ l = 16 - j ∧ ParserState s₀ a o d j 0 t)
    (fun l t ⟨j, hj, hl, ht⟩ => ?_) 16 s ⟨0, by decide, rfl, h⟩
  refine WP.mono (body_ok hd hj hsep hr hw ht) fun u hu => ?_
  by_cases he : j + 1 = 16
  · refine .inl ⟨?_, he ▸ hu⟩
    simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, hu.count, he, Nat.sub_self]; rfl
  · refine .inr ⟨?_, 16 - (j + 1), by omega_using [hl, hj], j + 1, by omega_using [hj, he], rfl, hu⟩
    simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, hu.count, Option.some.injEq, bne_iff_ne]
    bv_omega

/-- What `init` leaves. -/
structure InitPost (d : Nat) (s t : State) : Prop where
  ready : ParseReady d t
  count : t.gpr .x11 = 16
  gpr : ∀ r, r ≠ .x9 → r ≠ .x11 → t.gpr r = s.gpr r
  vec : ∀ v, v ∉ initVectors → t.v v = s.v v
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

/-- Constants set so far: only vector registers of `initVectors` change, and `x9`. -/
structure InitKeep (s t : State) : Prop where
  gpr : ∀ r, r ≠ .x9 → t.gpr r = s.gpr r
  vec : ∀ v, v ∉ initVectors → t.v v = s.v v
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem InitKeep.refl (s : State) : InitKeep s s := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem InitKeep.step {s t u : State} {r : VReg} (h : InitKeep s t) (k : ConstKeep r t u) (hr : r ∈ initVectors) : InitKeep s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), fun v hv => (k.vec v fun e => hv (e ▸ hr)).trans (h.vec v hv),
    k.mem.trans h.mem, k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp⟩

theorem init_tail {s s₀ : State} {d : Nat} (h : InitKeep s₀ s)
    (htab : ∀ g < 4, s.v (Unpack.tabReg d g) = bytesValue (Unpack.idx d g))
    (hfac : ∀ g < 4, s.v (Unpack.facReg d g) = vectorValue (Unpack.fac d (if d = 13 then g % 2 else 0))) (hd : Wide d) :
    WP isa (.block (Unpack.splat .v20 Impl.MlDsa.AArch64.Pack.qNat ++ (Unpack.splat .v21 (2 ^ (d - 1)) ++
      ([.movz .x .x11 16 0] : List Instr)))) s (InitPost d s₀) := by
  have hr : ∀ d ∈ [13, 18, 20], ∀ g < 4, (Unpack.tabReg d g ≠ .v20 ∧ Unpack.tabReg d g ≠ .v21) ∧
      Unpack.facReg d g ≠ .v20 ∧ Unpack.facReg d g ≠ .v21 := by decide +kernel
  have hr := hr d hd.mem
  rw [WP.block_append_iff]
  refine WP.mono (splatConst_ok _ _ _) fun s1 ⟨k1, v1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (splatConst_ok _ _ _) fun s2 ⟨k2, v2⟩ => ?_
  refine WP.mono (VG.Proof.MlKem.AArch64.WP.keepV (by decide) (wp_movz fun s3 o3 e3 =>
    wp_nil (Q := fun u => Only [.x11] s2 u ∧ u.gpr .x11 = 16) ⟨o3, e3⟩)) fun t ⟨⟨o, e⟩, v⟩ => ?_
  have k := (h.step k1 (by decide)).step k2 (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, e, fun r h9 h11 => (o.gpr r (by simpa using h11)).trans (k.gpr r h9),
    fun x hx => by rw [v, k.vec x hx], o.mem.trans k.mem, o.rd.trans k.rd, o.wr.trans k.wr, o.sp.trans k.sp⟩
  · intro g hg; rw [v, k2.vec _ (hr g hg).1.2, k1.vec _ (hr g hg).1.1, htab g hg]
  · intro g hg e he; rw [v, k2.vec _ (hr g hg).2.2, k1.vec _ (hr g hg).2.1, hfac g hg]; exact fac_word d hd.mem g hg e he
  · rw [v, k2.vec _ (by decide)]; exact v1
  · rw [v]; exact v2

theorem four {p : Nat → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) : ∀ g < 4, p g := by
  intro g hg
  rcases (show g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 by omega_using [hg]) with rfl | rfl | rfl | rfl <;> with_reducible assumption

theorem init_ok (s : State) {d : Nat} (hd : Wide d) : WP isa (.block (Unpack.init d)) s (InitPost d s) := by
  unfold Unpack.init
  by_cases h13 : d = 13
  · subst h13
    simp only [ite_true, List.append_assoc]
    rw [WP.block_append_iff]
    refine WP.mono (byteIndices_ok _ _ _) fun s1 ⟨k1, v1⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (byteIndices_ok _ _ _) fun s2 ⟨k2, v2⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (byteIndices_ok _ _ _) fun s3 ⟨k3, v3⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (byteIndices_ok _ _ _) fun s4 ⟨k4, v4⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (vectorConst_ok _ _ _) fun s5 ⟨k5, v5⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (vectorConst_ok _ _ _) fun s6 ⟨k6, v6⟩ => ?_
    have f0 : s6.v .v22 = vectorValue (Unpack.fac 13 0) := by rw [k6.vec _ (by decide), v5]
    refine init_tail (((((((InitKeep.refl s).step k1 (by decide)).step k2 (by decide)).step k3 (by decide)).step k4 (by decide)).step
      k5 (by decide)).step k6 (by decide)) (four ?_ ?_ ?_ ?_) (four f0 v6 f0 v6) hd
    · show s6.v .v16 = _
      rw [k6.vec _ (by decide), k5.vec _ (by decide), k4.vec _ (by decide), k3.vec _ (by decide), k2.vec _ (by decide), v1]
    · show s6.v .v17 = _
      rw [k6.vec _ (by decide), k5.vec _ (by decide), k4.vec _ (by decide), k3.vec _ (by decide), v2]
    · show s6.v .v18 = _
      rw [k6.vec _ (by decide), k5.vec _ (by decide), k4.vec _ (by decide), v3]
    · show s6.v .v19 = _
      rw [k6.vec _ (by decide), k5.vec _ (by decide), v4]
  · simp only [ite_eq_right h13, List.append_assoc]
    rw [WP.block_append_iff]
    refine WP.mono (byteIndices_ok _ _ _) fun s1 ⟨k1, v1⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (byteIndices_ok _ _ _) fun s2 ⟨k2, v2⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (vectorConst_ok _ _ _) fun s3 ⟨k3, v3⟩ => ?_
    have h01 : ∀ d ∈ [18, 20], Unpack.idx d 1 = Unpack.idx d 0 ∧ Unpack.idx d 2 = Unpack.idx d 0 := by decide +kernel
    have h01 := h01 d (by simpa using hd.resolve_left h13)
    have t0 : s3.v .v16 = bytesValue (Unpack.idx d 0) := by rw [k3.vec _ (by decide), k2.vec _ (by decide), v1]
    have t3 : s3.v .v17 = bytesValue (Unpack.idx d 3) := by rw [k3.vec _ (by decide), v2]
    have hr (g : Nat) : Unpack.tabReg d g = (if g = 3 then .v17 else .v16) ∧ Unpack.facReg d g = .v22 := by
      simp [Unpack.tabReg, Unpack.facReg, h13]
    refine init_tail ((((InitKeep.refl s).step k1 (by decide)).step k2 (by decide)).step k3 (by decide)) (four ?_ ?_ ?_ ?_)
      (fun g _ => by rw [(hr g).2, ite_eq_right h13, v3]) hd
    · rw [(hr 0).1]; exact t0
    · rw [(hr 1).1, h01.1]; exact t0
    · rw [(hr 2).1, h01.2]; exact t0
    · rw [(hr 3).1]; exact t3

/-! ## One of the sampler's two streams -/

theorem parse_ok (s : State) {d off : Nat} {p : Reg} (hd : Wide d) (hoff : off < 4096) (hp : p ≠ .x0) (hr : ParseReady d s)
    (hsep : (Region.mk (s.gpr .x19 + BitVec.ofNat 64 off) (32 * d)).Disjoint ⟨s.gpr p, 1024⟩)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .x19 + BitVec.ofNat 64 off) (32 * d)) (hw : InRegions s.wr (s.gpr p) 1024) :
    WP isa (parse d p off) s (ParserState s (s.gpr .x19 + BitVec.ofNat 64 off) (s.gpr p) d 16 0) := by
  unfold parse
  refine WP.seq (WP.mono (VG.Proof.MlKem.AArch64.WP.keepV (by rfl) (wp_addImm hoff fun s1 o1 e1 => wp_mov fun s2 o2 e2 =>
    wp_movz fun s3 o3 e3 => wp_nil (Q := fun u => Only [.x0, .x4, .x11] s u ∧ u.gpr .x0 = s.gpr .x19 + BitVec.ofNat 64 off ∧
      u.gpr .x4 = s.gpr p ∧ u.gpr .x11 = 16)
      ⟨((o1.trans o2).trans o3).mono (by simp), by rw [o3.get .x0, o2.get .x0, e1],
        by rw [o3.get .x4, e2, o1.gpr p (by simpa using hp)], e3⟩)) fun t ⟨⟨k, x0, x4, x11⟩, v⟩ => ?_)
  exact parser_loop_ok hd hsep hin hw ⟨hr.keep hd fun x _ => by rw [v], fun i hi => absurd hi (by omega_using []),
    k.mem ▸ Frame.refl _ _, by rw [x0, Nat.mul_zero, BitVec.add_zero], by rw [x4, Nat.mul_zero, BitVec.add_zero], x11,
    fun r h0 h4 _ h11 => k.gpr r (by simp [h0, h4, h11]), fun x _ => by rw [v], k.rd, k.wr, k.sp⟩

end VG.Proof.MlDsa.AArch64.Optimized.ResidentMask
