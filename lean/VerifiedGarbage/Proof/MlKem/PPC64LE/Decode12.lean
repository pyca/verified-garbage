module

public import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Impl.MlKem.PPC64LE.Codec
public import VerifiedGarbage.Proof.MlKem.PolyContract
public import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
public import VerifiedGarbage.Proof.MlKem.PPC64LE.VRows
import VerifiedGarbage.Proof.MlKem.Encode
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.Framework.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.PPC64LE.Reduce
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import all Init.Data.Nat.Bitwise.Basic

/-!
# ML-KEM on PPC64LE: `vg_mlkem_decode12`

The lanes first: of the forty-eight bytes an iteration loads, word `e` of
group `k`'s gather holds the two bytes of coefficient `4k + (e ^^^ 1)`
(`gather_word`), and rotated, masked and reduced it is the coefficient
(`row_word`). Then one symbolic execution of a group (`group_ok`), of the
loop body for any pointers (`body_ok`) and of the constants (`head_ok`); the
invariant says which coefficients of the output are written (`Inv`).
-/

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE.Decode12

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.PPC64LE.RegUpd (gpr_write_self gpr_write_of_ne mem_write rd_write wr_write sp_write lr_write)

/-! ## The constants -/

/-- Vector `i` of the table. -/
def tv (i : Nat) : BitVec 128 := d12Tbl.getD (2 * i) 0 ++ d12Tbl.getD (2 * i + 1) 0

theorem tv_ctl : ∀ k < 8, ∀ b < 16, (vbyte (tv k) b).toNat = d12Ctl k b := by decide
theorem tv_rot : ∀ e < 4, (vword (tv 8) e).toNat % 32 = if e % 2 = 0 then 28 else 0 := by decide
theorem tv_mask : ∀ e < 4, vword (tv 9) e = 0xfff#32 := by decide
theorem tv_q : ∀ e < 4, vword (tv 10) e = 3329#32 := by decide

/-- The byte of the forty-eight that holds the low bits of coefficient `u`
of the thirty-two. -/
def lowB (u : Nat) : Nat := 3 * (u / 2) + u % 2

/-- Byte `t` of word `e` of group `k`'s gather is the low byte of its
coefficient, at `t = 3`, and the next one otherwise; both are in the
group's two registers. -/
theorem ctl_word : ∀ k < 8, ∀ e < 4, ∀ t < 4,
    d12Off k ≤ lowB (4 * k + (e ^^^ 1)) ∧ lowB (4 * k + (e ^^^ 1)) + 1 < d12Off k + 32 ∧
    d12Ctl k (4 * e + t) =
      d12Idx ((if t = 3 then lowB (4 * k + (e ^^^ 1)) else lowB (4 * k + (e ^^^ 1)) + 1) - d12Off k) := by
  decide

theorem off_lt : ∀ k < 8, d12Off k = if k < 3 then 0 else 16 := fun _ _ => rfl

/-! ## Bytes and words -/

/-- A word is its four bytes, the first the most significant. -/
theorem vword_bytes (v : BitVec 128) {e : Nat} (he : e < 4) :
    vword v e = vbyte v (4 * e) ++ vbyte v (4 * e + 1) ++ vbyte v (4 * e + 2) ++ vbyte v (4 * e + 3) := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  simp only [vword, vbyte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hr, decide_true, Bool.true_and]
  rcases (by omega_using [hr] : r < 8 ∨ (8 ≤ r ∧ r < 16) ∨ (16 ≤ r ∧ r < 24) ∨ 24 ≤ r) with h | h | h | h
  · rw [ite_eq_left h, decide_eq_true h, Bool.true_and,
      show 8 * (15 - (4 * e + 3)) + r = 32 * (3 - e) + r by omega_using [he]]
  · rw [ite_eq_right (by omega_using [h]), ite_eq_left (by omega_using [h]),
      decide_eq_true (show r - 8 < 8 by omega_using [h]), Bool.true_and,
      show 8 * (15 - (4 * e + 2)) + (r - 8) = 32 * (3 - e) + r by omega_using [he, h]]
  · rw [ite_eq_right (by omega_using [h]), ite_eq_right (by omega_using [h]), ite_eq_left (by omega_using [h]),
      decide_eq_true (show r - 8 - 8 < 8 by omega_using [h]), Bool.true_and,
      show 8 * (15 - (4 * e + 1)) + (r - 8 - 8) = 32 * (3 - e) + r by omega_using [he, h]]
  · rw [ite_eq_right (by omega_using [h]), ite_eq_right (by omega_using [h]), ite_eq_right (by omega_using [h]),
      decide_eq_true (show r - 8 - 8 - 8 < 8 by omega_using [hr, h]), Bool.true_and,
      show 8 * (15 - 4 * e) + (r - 8 - 8 - 8) = 32 * (3 - e) + r by omega_using [he, h]]

theorem vbyte_permV (n m c : BitVec 128) {i : Nat} (hi : i < 16) :
    vbyte (permV n m c) i =
      if (vbyte c i).toNat % 32 < 16 then vbyte n ((vbyte c i).toNat % 32) else vbyte m ((vbyte c i).toNat % 32 - 16) :=
  vbyte_packed _ hi

/-- A byte of the pair of registers `P`, `Q` holding bytes `off …` of the
forty-eight. -/
theorem idx_byte {P Q : BitVec 128} {off : Nat} {x : Nat → BitVec 8}
    (hP : ∀ t < 16, vbyte P (lxPos t) = x (off + t)) (hQ : ∀ t < 16, vbyte Q (lxPos t) = x (off + 16 + t))
    {t : Nat} (ht : t < 32) :
    (if d12Idx t % 32 < 16 then vbyte P (d12Idx t % 32) else vbyte Q (d12Idx t % 32 - 16)) = x (off + t) := by
  by_cases h : t < 16
  · have p := VRows.lxPos_lt t h
    rw [d12Idx, ite_eq_left h, Nat.mod_eq_of_lt (by omega_using [p]), ite_eq_left p, hP t h]
  · have p := VRows.lxPos_lt (t - 16) (by omega_using [ht])
    rw [d12Idx, ite_eq_right h, Nat.mod_eq_of_lt (by omega_using [p]), ite_eq_right (by omega_using []),
      Nat.add_sub_cancel_left, hQ _ (by omega_using [ht]), show off + 16 + (t - 16) = off + t by omega_using [h]]

/-- The registers group `k` gathers from. -/
def srcP (A B : BitVec 128) (k : Nat) : BitVec 128 := if k < 3 then A else B

/-- Word `e` of group `k`'s gather: the byte after the low byte of its
coefficient `u`, three times, then the low byte. -/
theorem gather_word {A B C : BitVec 128} {x : Nat → BitVec 8}
    (hA : ∀ t < 16, vbyte A (lxPos t) = x t) (hB : ∀ t < 16, vbyte B (lxPos t) = x (16 + t))
    (hC : ∀ t < 16, vbyte C (lxPos t) = x (32 + t)) {k e : Nat} (hk : k < 8) (he : e < 4) :
    vword (permV (srcP A B k) (srcP B C k) (tv k)) e =
      x (lowB (4 * k + (e ^^^ 1)) + 1) ++ x (lowB (4 * k + (e ^^^ 1)) + 1) ++ x (lowB (4 * k + (e ^^^ 1)) + 1) ++
        x (lowB (4 * k + (e ^^^ 1))) := by
  have hP : ∀ t < 16, vbyte (srcP A B k) (lxPos t) = x (d12Off k + t) := fun t ht => by
    rw [srcP, off_lt k hk]; split
    · rw [hA t ht, Nat.zero_add]
    · rw [hB t ht]
  have hQ : ∀ t < 16, vbyte (srcP B C k) (lxPos t) = x (d12Off k + 16 + t) := fun t ht => by
    rw [srcP, off_lt k hk]; split
    · rw [hB t ht, Nat.zero_add]
    · rw [hC t ht]
  have w : ∀ t < 4, vbyte (permV (srcP A B k) (srcP B C k) (tv k)) (4 * e + t) =
      x (if t = 3 then lowB (4 * k + (e ^^^ 1)) else lowB (4 * k + (e ^^^ 1)) + 1) := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := ctl_word k hk e he t ht
    rw [vbyte_permV _ _ _ (by omega_using [he, ht]), tv_ctl k hk _ (by omega_using [he, ht]), h3,
      idx_byte hP hQ (by split <;> omega_using [h1, h2]), Nat.add_sub_cancel' (by split <;> omega_using [h1])]
  rw [vword_bytes _ he, show 4 * e = 4 * e + 0 from rfl, w 0 (by decide), w 1 (by decide), w 2 (by decide),
    w 3 (by decide)]
  rfl

/-! ## The fields -/

theorem word_toNat (H L : BitVec 8) :
    (H ++ H ++ H ++ L).toNat = H.toNat * 2 ^ 24 + H.toNat * 2 ^ 16 + H.toNat * 2 ^ 8 + L.toNat := by
  simp only [BitVec.toNat_append_eq_mul_add]
  omega_using []

theorem toNat_fff (x : BitVec 32) : (x &&& 0xfff#32).toNat = x.toNat % 4096 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 12

/-- An even coefficient: the word not rotated, masked. -/
theorem field_even (H L : BitVec 8) :
    ((H ++ H ++ H ++ L).rotateLeft 0 &&& 0xfff#32).toNat = L.toNat + 256 * (H.toNat % 16) := by
  have := H.isLt; have := L.isLt
  rw [toNat_fff, BitVec.toNat_rotateLeft_eq_add, show 0 % 32 = 0 from rfl, Nat.pow_zero, Nat.mul_one,
    Nat.sub_zero, Nat.div_eq_of_lt (BitVec.isLt _), Nat.add_zero, Nat.mod_eq_of_lt (BitVec.isLt _), word_toNat]
  omega_using []

/-- An odd coefficient: the word rotated right by 4, masked. -/
theorem field_odd (H L : BitVec 8) :
    ((H ++ H ++ H ++ L).rotateLeft 28 &&& 0xfff#32).toNat = L.toNat / 16 + 16 * H.toNat := by
  have := H.isLt; have := L.isLt
  rw [toNat_fff, BitVec.toNat_rotateLeft_eq_add, word_toNat]
  omega_using []

/-- `min(g, g - q)`, of `g` below `2q`. -/
theorem minq_toNat {g : BitVec 32} (hg : g.toNat < 4096) : (minu32 g (g - 3329#32)).toNat = g.toNat % 3329 := by
  have hq : (3329#32).toNat = 3329 := rfl
  unfold minu32
  by_cases h : g.toNat < 3329
  · rw [ite_eq_left (by rw [BitVec.toNat_sub, hq]; omega_using [h]), Nat.mod_eq_of_lt h]
  · rw [ite_eq_right (by rw [BitVec.toNat_sub, hq]; omega_using [h, hg]), BitVec.toNat_sub, hq]
    omega_using [h, hg]

def rotV (x y : BitVec 128) : BitVec 128 := ofVWords fun i => (vword x i).rotateLeft ((vword y i).toNat % 32)

/-- The fields of a gather, masked and reduced. -/
def red (y : BitVec 128) : BitVec 128 := minV (rotV y (tv 8) &&& tv 9) (subV (rotV y (tv 8) &&& tv 9) (tv 10))

/-- Row `k` of the eight an iteration stores, of the forty-eight bytes in
`A`, `B` and `C`. -/
def rowV (A B C : BitVec 128) (k : Nat) : BitVec 128 := red (permV (srcP A B k) (srcP B C k) (tv k))

theorem vword_and (x y : BitVec 128) (e : Nat) : vword (x &&& y) e = vword x e &&& vword y e := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hj, decide_true, Bool.true_and]

theorem xor1_mod2 : ∀ e < 4, (e ^^^ 1) % 2 = 1 - e % 2 := by decide

/-- The coefficient of the bytes `x` of its pair, of its parity. -/
def coef (x : Nat → BitVec 8) (u : Nat) : Nat :=
  if u % 2 = 0 then ((x (lowB u)).toNat + 256 * ((x (lowB u + 1)).toNat % 16)) % 3329
  else ((x (lowB u)).toNat / 16 + 16 * (x (lowB u + 1)).toNat) % 3329

/-- Word `e` of row `k`: coefficient `4k + (e ^^^ 1)` of the thirty-two. -/
theorem row_word {A B C : BitVec 128} {x : Nat → BitVec 8}
    (hA : ∀ t < 16, vbyte A (lxPos t) = x t) (hB : ∀ t < 16, vbyte B (lxPos t) = x (16 + t))
    (hC : ∀ t < 16, vbyte C (lxPos t) = x (32 + t)) {k e : Nat} (hk : k < 8) (he : e < 4) :
    (vword (rowV A B C k) e).toNat = coef x (4 * k + (e ^^^ 1)) := by
  have hr := tv_rot e he
  have hx := xor1_mod2 e he
  rw [rowV, red, vword_minV _ _ he, vword_subV _ _ he, vword_and, rotV, vword_ofVWords _ he, tv_mask e he,
    tv_q e he, gather_word hA hB hC hk he, hr, coef]
  generalize lowB (4 * k + (e ^^^ 1)) = l
  by_cases h : e % 2 = 0
  · rw [ite_eq_left h, ite_eq_right (by omega_using [hx, h])]
    have f := field_odd (x (l + 1)) (x l)
    rw [minq_toNat (by rw [f]; have := (x l).isLt; have := (x (l + 1)).isLt; omega_using []), f]
  · rw [ite_eq_right h, ite_eq_left (by omega_using [hx, h])]
    have f := field_even (x (l + 1)) (x l)
    rw [minq_toNat (by rw [f]; have := (x l).isLt; have := (x (l + 1)).isLt; omega_using []), f]

/-! ## A group and the loop body -/

/-- The constants in their registers, and the forty-eight bytes in `v11`–`v13`. -/
structure Regs (s : State) (A B C : BitVec 128) : Prop where
  v0 : s.vpr .v0 = tv 0
  v1 : s.vpr .v1 = tv 1
  v2 : s.vpr .v2 = tv 2
  v3 : s.vpr .v3 = tv 3
  v4 : s.vpr .v4 = tv 4
  v5 : s.vpr .v5 = tv 5
  v6 : s.vpr .v6 = tv 6
  v7 : s.vpr .v7 = tv 7
  v8 : s.vpr .v8 = tv 8
  v9 : s.vpr .v9 = tv 9
  v10 : s.vpr .v10 = tv 10
  v11 : s.vpr .v11 = A
  v12 : s.vpr .v12 = B
  v13 : s.vpr .v13 = C

theorem Regs.of_vpr {s s' : State} {A B C : BitVec 128} (h : Regs s A B C)
    (e : ∀ r, r ≠ .v14 → r ≠ .v15 → s'.vpr r = s.vpr r) : Regs s' A B C :=
  ⟨(e _ (by decide) (by decide)).trans h.v0, (e _ (by decide) (by decide)).trans h.v1,
   (e _ (by decide) (by decide)).trans h.v2, (e _ (by decide) (by decide)).trans h.v3,
   (e _ (by decide) (by decide)).trans h.v4, (e _ (by decide) (by decide)).trans h.v5,
   (e _ (by decide) (by decide)).trans h.v6, (e _ (by decide) (by decide)).trans h.v7,
   (e _ (by decide) (by decide)).trans h.v8, (e _ (by decide) (by decide)).trans h.v9,
   (e _ (by decide) (by decide)).trans h.v10, (e _ (by decide) (by decide)).trans h.v11,
   (e _ (by decide) (by decide)).trans h.v12, (e _ (by decide) (by decide)).trans h.v13⟩

theorem Regs.write {s : State} {A B C : BitVec 128} (h : Regs s A B C) (r : Reg) (v : BitVec 64) :
    Regs (s.write r v) A B C :=
  h.of_vpr fun _ _ _ => rfl

theorem eval_rlw (v : VReg → BitVec 128) (d n m : VReg) :
    VOp.eval v (.rlw d n m) = some (d, rotV (v n) (v m)) := rfl
theorem eval_and (v : VReg → BitVec 128) (d n m : VReg) :
    VOp.eval v (.logic .and d n m) = some (d, v n &&& v m) := rfl

/-- What a group does: a row stored, `v14` and `v15` written. -/
structure GOut (s s' : State) (m : Mem) : Prop where
  mem : s'.mem = m
  gpr : s'.gpr = s.gpr
  vpr : ∀ r, r ≠ .v14 → r ≠ .v15 → s'.vpr r = s.vpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  lr : s'.lr = s.lr

theorem group_ok {s : State} {A B C : BitVec 128} {k : Nat} {n m c : VReg} {r : Reg} (hv : Regs s A B C)
    (hn : s.vpr n = srcP A B k) (hm : s.vpr m = srcP B C k) (hc : s.vpr c = tv k)
    (o : InRegions s.wr (s.gpr .r4 + s.gpr r) 16) :
    WP isa (.block (d12Group n m c r)) s fun s' => GOut s s'
      (s.mem.write (s.gpr .r4 + s.gpr r) 16 (swapDwords (rowV A B C k))) := by
  unfold d12Group
  refine wp_vop (eval_perm _ _ _ _ _) (wp_vop (eval_rlw _ _ _ _) (wp_vop (eval_and _ _ _ _)
    (wp_vop (eval_sub _ _ _ _) (wp_vop (eval_min _ _ _ _) ?_))))
  refine WP.block_cons_iff.2 ⟨_, exec_stxvd2x .v14 .r4 r _ (by decide) (by simpa only [wr_writeV, gpr_writeV] using o), ?_⟩
  refine WP.block_nil ⟨?_, rfl, fun r a b => ?_, rfl, rfl, rfl, rfl⟩
  · simp only [vpr_writeV, gpr_writeV, mem_writeV, reduceCtorEq, ite_true, ite_false, hv.v8, hv.v9, hv.v10, hn,
      hm, hc, rowV, red]
  · simp only [vpr_writeV, a, b, ite_false]

/-- A group, then the rest of a block. -/
theorem group_then {s : State} {A B C : BitVec 128} {k : Nat} {n m c : VReg} {r : Reg} {a : Addr}
    {rest : List Instr} {Q : State → Prop} (hv : Regs s A B C)
    (hn : s.vpr n = srcP A B k) (hm : s.vpr m = srcP B C k) (hc : s.vpr c = tv k)
    (ha : s.gpr .r4 + s.gpr r = a) (oa : InRegions s.wr a 16)
    (hk : ∀ s', Regs s' A B C → s'.mem = s.mem.write a 16 (swapDwords (rowV A B C k)) →
      s'.gpr = s.gpr → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → s'.lr = s.lr → WP isa (.block rest) s' Q) :
    WP isa (.block (d12Group n m c r ++ rest)) s Q := by
  subst ha
  exact WP.block_append (WP.mono (group_ok hv hn hm hc oa) fun s' g =>
    hk s' (hv.of_vpr fun r a b => g.vpr r a b) g.mem g.gpr g.rd g.wr g.sp g.lr)

theorem srcP_lo {A B : BitVec 128} {k : Nat} (hk : k < 3) : srcP A B k = A := ite_eq_left hk
theorem srcP_hi {A B : BitVec 128} {k : Nat} (hk : ¬k < 3) : srcP A B k = B := ite_eq_right hk

/-- The sixteen bytes `lxvd2x` loads at `a + o`. -/
def ld (m : Mem) (a : Addr) (o : Nat) : BitVec 128 := swapDwords (m.read (a + BitVec.ofNat 64 o) 16)

/-- What the loop body does. -/
structure BOut (s s' : State) (a y : Addr) : Prop where
  cs : Regs s' (ld s.mem a 0) (ld s.mem a 16) (ld s.mem a 32)
  mem : s'.mem = VRows.rows s.mem y (rowV (ld s.mem a 0) (ld s.mem a 16) (ld s.mem a 32)) 8
  r3 : s'.gpr .r3 = a + BitVec.ofNat 64 48
  r4 : s'.gpr .r4 = y + BitVec.ofNat 64 128
  r9 : s'.gpr .r9 = s.gpr .r9 - BitVec.ofNat 64 1
  gpr : ∀ r, r ≠ .r3 → r ≠ .r4 → r ≠ .r9 → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  lr : s'.lr = s.lr

theorem body_ok {s : State} {a y : Addr} {A₀ B₀ C₀ : BitVec 128} (hv : Regs s A₀ B₀ C₀)
    (h3 : s.gpr .r3 = a) (h4 : s.gpr .r4 = y)
    (h5 : s.gpr .r5 = BitVec.ofNat 64 0) (h6 : s.gpr .r6 = BitVec.ofNat 64 16)
    (h7 : s.gpr .r7 = BitVec.ofNat 64 32) (h8 : s.gpr .r8 = BitVec.ofNat 64 48)
    (hr : ∀ t < 3, InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 (16 * t)) 16)
    (hw : ∀ r < 8, InRegions s.wr (y + BitVec.ofNat 64 (16 * r)) 16) :
    WP isa (.block decode12Body) s fun s' => BOut s s' a y := by
  unfold decode12Body
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine WP.block_cons_iff.2 ⟨s.writeV .v11 (ld s.mem a 0),
    (exec_lxvd2x .v11 .r3 .r5 s (by decide) (by rw [h3, h5]; exact hr 0 (by decide))).trans (by rw [h3, h5]; rfl), ?_⟩
  refine WP.block_cons_iff.2 ⟨(s.writeV .v11 (ld s.mem a 0)).writeV .v12 (ld s.mem a 16),
    (exec_lxvd2x .v12 .r3 .r6 _ (by decide)
      (by simp only [rd_writeV, wr_writeV, gpr_writeV, h3, h6]; exact hr 1 (by decide))).trans
      (by simp only [gpr_writeV, mem_writeV, h3, h6]; rfl), ?_⟩
  refine WP.block_cons_iff.2 ⟨((s.writeV .v11 (ld s.mem a 0)).writeV .v12 (ld s.mem a 16)).writeV .v13 (ld s.mem a 32),
    (exec_lxvd2x .v13 .r3 .r7 _ (by decide)
      (by simp only [rd_writeV, wr_writeV, gpr_writeV, h3, h7]; exact hr 2 (by decide))).trans
      (by simp only [gpr_writeV, mem_writeV, h3, h7]; rfl), ?_⟩
  have hR : Regs (((s.writeV .v11 (ld s.mem a 0)).writeV .v12 (ld s.mem a 16)).writeV .v13 (ld s.mem a 32))
      (ld s.mem a 0) (ld s.mem a 16) (ld s.mem a 32) := by
    constructor <;> simp only [vpr_writeV, reduceCtorEq, ↓reduceIte, hv.v0, hv.v1, hv.v2, hv.v3, hv.v4, hv.v5, hv.v6,
      hv.v7, hv.v8, hv.v9, hv.v10]
  refine group_then (k := 0) hR (by rw [srcP_lo (by decide)]; exact hR.v11) (by rw [srcP_lo (by decide)]; exact hR.v12)
    hR.v0 (a := y + BitVec.ofNat 64 (16 * 0)) (by simp only [gpr_writeV, h4, h5]) (hw 0 (by decide))
    fun s1 c1 m1 g1 rd1 wr1 sp1 lr1 => ?_
  refine group_then (k := 1) c1 (by rw [srcP_lo (by decide)]; exact c1.v11) (by rw [srcP_lo (by decide)]; exact c1.v12)
    c1.v1 (a := y + BitVec.ofNat 64 (16 * 1)) (by simp only [g1, gpr_writeV, h4, h6])
    (by rw [wr1]; exact hw 1 (by decide)) fun s2 c2 m2 g2 rd2 wr2 sp2 lr2 => ?_
  refine group_then (k := 2) c2 (by rw [srcP_lo (by decide)]; exact c2.v11) (by rw [srcP_lo (by decide)]; exact c2.v12)
    c2.v2 (a := y + BitVec.ofNat 64 (16 * 2)) (by simp only [g2, g1, gpr_writeV, h4, h7])
    (by rw [wr2, wr1]; exact hw 2 (by decide)) fun s3 c3 m3 g3 rd3 wr3 sp3 lr3 => ?_
  refine group_then (k := 3) c3 (by rw [srcP_hi (by decide)]; exact c3.v12) (by rw [srcP_hi (by decide)]; exact c3.v13)
    c3.v3 (a := y + BitVec.ofNat 64 (16 * 3)) (by simp only [g3, g2, g1, gpr_writeV, h4, h8])
    (by rw [wr3, wr2, wr1]; exact hw 3 (by decide)) fun s4 c4 m4 g4 rd4 wr4 sp4 lr4 => ?_
  refine WP.block_cons_iff.2 ⟨_, exec_addi' (d := .r4) (n := .r4) (imm := 64) (by decide), ?_⟩
  have e4 : (s4.write .r4 (s4.gpr .r4 + BitVec.ofNat 64 64)).gpr .r4 = y + BitVec.ofNat 64 64 := by
    rw [gpr_write_self, g4, g3, g2, g1, gpr_writeV, gpr_writeV, gpr_writeV, h4]
  have gw : ∀ r, r ≠ .r4 → (s4.write .r4 (s4.gpr .r4 + BitVec.ofNat 64 64)).gpr r = s.gpr r := fun r hr => by
    rw [gpr_write_of_ne _ _ hr, g4, g3, g2, g1]; rfl
  have hc4 := c4.write .r4 (s4.gpr .r4 + BitVec.ofNat 64 64)
  refine group_then (k := 4) hc4 (by rw [srcP_hi (by decide)]; exact hc4.v12) (by rw [srcP_hi (by decide)]; exact hc4.v13)
    hc4.v4 (a := y + BitVec.ofNat 64 (16 * 4)) (by rw [e4, gw _ (by decide), h5, ptr_add])
    (by rw [wr_write, wr4, wr3, wr2, wr1]; exact hw 4 (by decide)) fun s5 c5 m5 g5 rd5 wr5 sp5 lr5 => ?_
  refine group_then (k := 5) c5 (by rw [srcP_hi (by decide)]; exact c5.v12) (by rw [srcP_hi (by decide)]; exact c5.v13)
    c5.v5 (a := y + BitVec.ofNat 64 (16 * 5)) (by rw [g5, e4, gw _ (by decide), h6, ptr_add])
    (by rw [wr5, wr_write, wr4, wr3, wr2, wr1]; exact hw 5 (by decide)) fun s6 c6 m6 g6 rd6 wr6 sp6 lr6 => ?_
  refine group_then (k := 6) c6 (by rw [srcP_hi (by decide)]; exact c6.v12) (by rw [srcP_hi (by decide)]; exact c6.v13)
    c6.v6 (a := y + BitVec.ofNat 64 (16 * 6)) (by rw [g6, g5, e4, gw _ (by decide), h7, ptr_add])
    (by rw [wr6, wr5, wr_write, wr4, wr3, wr2, wr1]; exact hw 6 (by decide)) fun s7 c7 m7 g7 rd7 wr7 sp7 lr7 => ?_
  refine group_then (k := 7) c7 (by rw [srcP_hi (by decide)]; exact c7.v12) (by rw [srcP_hi (by decide)]; exact c7.v13)
    c7.v7 (a := y + BitVec.ofNat 64 (16 * 7)) (by rw [g7, g6, g5, e4, gw _ (by decide), h8, ptr_add])
    (by rw [wr7, wr6, wr5, wr_write, wr4, wr3, wr2, wr1]; exact hw 7 (by decide)) fun s8 c8 m8 g8 rd8 wr8 sp8 lr8 => ?_
  refine WP.block_cons_iff.2 ⟨_, exec_addi' (d := .r4) (n := .r4) (imm := 64) (by decide), ?_⟩
  refine WP.block_cons_iff.2 ⟨_, exec_addi' (d := .r3) (n := .r3) (imm := 48) (by decide), ?_⟩
  refine WP.block_cons_iff.2 ⟨_, exec_subi' (d := .r9) (n := .r9) (imm := 1) (by decide), WP.block_nil
    ⟨((c8.write _ _).write _ _).write _ _, ?_, ?_, ?_, ?_, fun r a b c => ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [VRows.rows_eight, mem_write, mem_write, mem_write, m8, m7, m6, m5, mem_write, m4, m3, m2, m1]
    simp only [mem_writeV]
  · rw [gpr_write_of_ne _ _ (by decide), gpr_write_self, gpr_write_of_ne _ _ (by decide), g8, g7, g6, g5,
      gw _ (by decide), h3]
  · rw [gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide), gpr_write_self, g8, g7, g6, g5, e4, ptr_add]
  · rw [gpr_write_self, gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide), g8, g7, g6, g5,
      gw _ (by decide)]
  · rw [gpr_write_of_ne _ _ c, gpr_write_of_ne _ _ a, gpr_write_of_ne _ _ b, g8, g7, g6, g5, gw _ b]
  · simp only [rd_write, rd8, rd7, rd6, rd5, rd4, rd3, rd2, rd1, rd_writeV]
  · simp only [wr_write, wr8, wr7, wr6, wr5, wr4, wr3, wr2, wr1, wr_writeV]
  · simp only [sp_write, sp8, sp7, sp6, sp5, sp4, sp3, sp2, sp1, sp_writeV]
  · simp only [lr_write, lr8, lr7, lr6, lr5, lr4, lr3, lr2, lr1, lr_writeV]

/-! ## The loop -/

section
variable (s₀ : State)

abbrev B : Addr := s₀.gpr .r3
abbrev F : Addr := s₀.gpr .r4
abbrev inR : Region := ⟨B s₀, 384⟩
abbrev D : Poly := Spec.MlKem.decode12 (bytesAt s₀.mem (B s₀) 384)

/-- The value stored in coefficient `j`. -/
def out (j : Nat) : BitVec 32 := BitVec.ofNat 32 ((D s₀)[j]!).val

end

structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [inR s₀]
  wr : s₀.wr = [polyRegion (F s₀)]
  disj : (inR s₀).Disjoint (polyRegion (F s₀))
  fitB : (B s₀).toNat + 384 ≤ 2 ^ 64
  fitF : (F s₀).toNat + 1024 ≤ 2 ^ 64

structure Inv (s₀ : State) (i : Nat) (s : State) : Prop where
  r3 : s.gpr .r3 = B s₀ + BitVec.ofNat 64 (48 * i)
  r4 : s.gpr .r4 = F s₀ + BitVec.ofNat 64 (128 * i)
  r5 : s.gpr .r5 = BitVec.ofNat 64 0
  r6 : s.gpr .r6 = BitVec.ofNat 64 16
  r7 : s.gpr .r7 = BitVec.ofNat 64 32
  r8 : s.gpr .r8 = BitVec.ofNat 64 48
  r9 : s.gpr .r9 = BitVec.ofNat 64 (8 - i)
  cs : ∃ A B C, Regs s A B C
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  lr : s.lr = s₀.lr
  pres : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  frame : Frame [polyRegion (F s₀)] s₀.mem s.mem
  coeff : ∀ j < 256, coeffAt s.mem (F s₀) j = if j < 32 * i then out s₀ j else coeffAt s₀.mem (F s₀) j

/-- A coefficient the body stores from forty-eight bytes of the input. -/
theorem row_val {s₀ : State} {X Y Z : BitVec 128} {i : Nat} (hi : i < 8)
    (hX : ∀ t < 16, vbyte X (lxPos t) = (bytesAt s₀.mem (B s₀) 384).getD (48 * i + t) 0)
    (hY : ∀ t < 16, vbyte Y (lxPos t) = (bytesAt s₀.mem (B s₀) 384).getD (48 * i + (16 + t)) 0)
    (hZ : ∀ t < 16, vbyte Z (lxPos t) = (bytesAt s₀.mem (B s₀) 384).getD (48 * i + (32 + t)) 0)
    {u : Nat} (hu : u < 32) :
    vword (rowV X Y Z (u / 4)) ((u % 4) ^^^ 1) = out s₀ (32 * i + u) := by
  have hl := xor1_lt (e := u % 4) (by omega_using [])
  have hL : (bytesAt s₀.mem (B s₀) 384).length = 384 := bytesAt_length _ _ _
  apply BitVec.eq_of_toNat_eq
  have hv := val_lt (D s₀)[32 * i + u]!
  rw [row_word (x := fun n => (bytesAt s₀.mem (B s₀) 384).getD (48 * i + n) 0) hX hY hZ (by omega_using [hu]) hl,
    xor1_xor1, show 4 * (u / 4) + u % 4 = u by omega_using [], out, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := ((D s₀)[32 * i + u]!).val) (b := 2 ^ 32) (by omega_using [hv]), coef, lowB]
  by_cases h : u % 2 = 0
  · rw [ite_eq_left h, show 32 * i + u = 2 * (16 * i + u / 2) by omega_using [h],
      decode12_even _ hL (by omega_using [hi, hu]), val_ofNat, q_eq, h, Nat.add_zero]
    simp only [Nat.add_assoc, show 3 * (16 * i + u / 2) = 48 * i + 3 * (u / 2) by omega_using []]
  · rw [ite_eq_right h, show 32 * i + u = 2 * (16 * i + u / 2) + 1 by omega_using [h],
      decode12_odd _ hL (by omega_using [hi, hu]), val_ofNat, q_eq, show u % 2 = 1 by omega_using [h]]
    simp only [Nat.add_assoc, show 3 * (16 * i + u / 2) = 48 * i + 3 * (u / 2) by omega_using []]

theorem step {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < 8) {s : State} (h : Inv s₀ i s) :
    WP isa (.block decode12Body) s fun s' => Inv s₀ (i + 1) s' ∧ (s'.gpr .r9 != 0) = decide (i + 1 ≠ 8) := by
  have fB := hp.fitB
  have fF := hp.fitF
  have hw : s.wr = [polyRegion (F s₀)] := by rw [h.wr, hp.wr]
  have cb : ∀ t < 3, (inR s₀).Contains (B s₀ + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 (16 * t)) 16 :=
    fun t ht => by rw [ptr_add]; exact Offset.contains_base _ (by omega_using [hi, ht]) (by omega_using [hi, ht])
  have cw : ∀ r < 8, (polyRegion (F s₀)).Contains (F s₀ + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 (16 * r)) 16 :=
    fun r hr => by rw [ptr_add]; exact Offset.contains_base _ (by omega_using [hi, hr]) (by omega_using [hi, hr])
  obtain ⟨_, _, _, cs⟩ := h.cs
  refine WP.mono (body_ok cs h.r3 h.r4 h.r5 h.r6 h.r7 h.r8 ?_ ?_) fun s' o => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨_, _, _, o.cs⟩, o.rd.trans h.rd, o.wr.trans h.wr, o.sp.trans h.sp, o.lr.trans h.lr, fun r hr => ?_, ?_, ?_⟩, ?_⟩
  · intro t ht; rw [h.rd, h.wr, hp.rd, hp.wr]; exact ⟨_, by simp, cb t ht⟩
  · intro r hr; rw [hw]; exact ⟨_, by simp, cw r hr⟩
  · rw [o.r3, ptr_add, show 48 * i + 48 = 48 * (i + 1) by omega_using []]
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
    have hx : ∀ o t, o + t < 48 → t < 16 →
        vbyte (ld s.mem (B s₀ + BitVec.ofNat 64 (48 * i)) o) (lxPos t) =
          (bytesAt s₀.mem (B s₀) 384).getD (48 * i + (o + t)) 0 := fun o t hot ht => by
      rw [ld, VRows.vbyte_load _ _ ht, ptr_add, ptr_add, bytesAt_getD _ _ (by omega_using [hi, hot])]
      exact h.frame.bytes (R := inR s₀) (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hp.disj)
        (by show 384 ≤ 2 ^ 64; decide) (show 48 * i + (o + t) < 384 by omega_using [hi, hot])
    have ey : F s₀ + BitVec.ofNat 64 (128 * i) = coeffAddr (F s₀) (32 * i) := by
      rw [coeffAddr, show 4 * (32 * i) = 128 * i by omega_using []]
    rw [o.mem, ey, VRows.coeffAt_rows _ _ _ hi hj 8 (Nat.le_refl 8)]
    by_cases h1 : 32 * i ≤ j ∧ j < 32 * i + 4 * 8
    · rw [ite_eq_left h1, ite_eq_left (by omega_using [h1]),
        row_val hi (fun t ht => by rw [hx 0 t (by omega_using [ht]) ht, Nat.zero_add])
          (fun t ht => hx 16 t (by omega_using [ht]) ht) (fun t ht => hx 32 t (by omega_using [ht]) ht)
          (by omega_using [h1]),
        Nat.add_sub_cancel' h1.1]
    · rw [ite_eq_right h1, h.coeff j hj]
      by_cases h2 : j < 32 * i
      · rw [ite_eq_left h2, ite_eq_left (by omega_using [h2])]
      · rw [ite_eq_right h2, ite_eq_right (by omega_using [h1, h2])]
  · rw [o.r9, h.r9, count_sub hi]; exact count_nz hi (by decide)

/-! ## The constants -/

theorem d12Tbl_length : d12Tbl.length = 22 := rfl

theorem exec_tbl {s : State} {d : VReg} {r : Reg} {i : Nat} (hi : i < 11) (hb : s.gpr .r12 = s.syms d12Sym)
    (hr : s.gpr r = BitVec.ofNat 64 (16 * i)) :
    exec (.lxvd2xTbl d .r12 r d12Sym d12Tbl) s = some (s.writeV d (tv i)) := by
  have hin : (s.gpr r).toNat = 16 * i := by
    rw [hr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [hi])
  simp only [reduceExec]
  rw [ite_eq_left ⟨by decide, hb, by rw [hin]; omega_using [], by rw [hin, d12Tbl_length]; omega_using [hi]⟩,
    hin, show 16 * i / 8 = 2 * i by omega_using []]
  rfl

theorem ld_then {s : State} {d : VReg} {r : Reg} {i : Nat} {rest : List Instr} {Q : State → Prop}
    (hi : i < 11) (hr : r ≠ .r12) (hb : s.gpr .r12 = s.syms d12Sym)
    (k : WP isa (.block rest) ((s.write r (BitVec.ofNat 64 (16 * i))).writeV d (tv i)) Q) :
    WP isa (.block (d12Ld d r i ++ rest)) s Q := by
  unfold d12Ld
  refine WP.block_cons_iff.2 ⟨_, exec_li (by omega_using [hi]), WP.block_cons_iff.2 ⟨_, exec_tbl hi ?_ ?_, k⟩⟩
  · rw [gpr_write_of_ne _ _ (Ne.symm hr)]; exact hb
  · rw [gpr_write_self]

theorem vpr_write (s : State) (r : Reg) (v : BitVec 64) : (s.write r v).vpr = s.vpr := rfl

theorem head_ok {s₀ : State} : WP isa (.block decode12Head) s₀ fun s =>
    Regs s (s.vpr .v11) (s.vpr .v12) (s.vpr .v13) ∧ s.gpr .r5 = BitVec.ofNat 64 0 ∧ s.gpr .r6 = BitVec.ofNat 64 16 ∧
    s.gpr .r7 = BitVec.ofNat 64 32 ∧ s.gpr .r8 = BitVec.ofNat 64 48 ∧ s.gpr .r9 = BitVec.ofNat 64 8 ∧
    (∀ r, r ≠ .r0 → r ≠ .r5 → r ≠ .r6 → r ≠ .r7 → r ≠ .r8 → r ≠ .r9 → r ≠ .r12 → s.gpr r = s₀.gpr r) ∧
    s.mem = s₀.mem ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ s.sp = s₀.sp ∧ s.lr = s₀.lr := by
  unfold decode12Head
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine WP.block_cons_iff.2 ⟨_, exec_mflr, WP.block_cons_iff.2 ⟨_, exec_adrSym (d := .r12) (by decide),
    WP.block_cons_iff.2 ⟨_, exec_mtlr, ?_⟩⟩⟩
  refine ld_then (by decide) (by decide) rfl (ld_then (by decide) (by decide) rfl (ld_then (by decide) (by decide) rfl
    (ld_then (by decide) (by decide) rfl (ld_then (by decide) (by decide) rfl (ld_then (by decide) (by decide) rfl
    (ld_then (by decide) (by decide) rfl (ld_then (by decide) (by decide) rfl (ld_then (by decide) (by decide) rfl
    (ld_then (by decide) (by decide) rfl (ld_then (by decide) (by decide) rfl ?_))))))))))
  refine WP.block_cons_iff.2 ⟨_, exec_li (imm := 8) (by decide), WP.block_nil ⟨?_,
    ?_, ?_, ?_, ?_, ?_, fun r h0 h5 h6 h7 h8 h9 h12 => by
      simp only [gpr_writeV, RegUpd.gpr_write, h0, h5, h6, h7, h8, h9, h12, ↓reduceIte],
    rfl, rfl, rfl, rfl, rfl⟩⟩
  · constructor <;> simp only [vpr_writeV, vpr_write, reduceCtorEq, ↓reduceIte] <;> rfl
  all_goals simp only [gpr_writeV, RegUpd.gpr_write, reduceCtorEq, ↓reduceIte]

theorem loop_ok {s₀ : State} (hp : Pre s₀) : WP isa decode12 s₀ (Inv s₀ 8) := by
  refine WP.seq (WP.mono head_ok fun s ⟨cs, r5, r6, r7, r8, r9, g, m, rd, wr, sp, lr⟩ => ?_)
  refine wp_loop_nz (Inv s₀) (N := 8) (by decide) (fun i hi s h => step hp hi h) (fun _ h => h)
    ⟨?_, ?_, r5, r6, r7, r8, r9, ⟨_, _, _, cs⟩, rd, wr, sp, lr, fun r hr => ?_, by rw [m]; exact Frame.refl _ _,
      fun j _ => by rw [m, ite_eq_right (by omega_using [])]⟩
  · rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (BitVec.add_zero _).symm
  · rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (BitVec.add_zero _).symm
  · have : r ≠ .r0 ∧ r ≠ .r5 ∧ r ≠ .r6 ∧ r ≠ .r7 ∧ r ≠ .r8 ∧ r ≠ .r9 ∧ r ≠ .r12 := by revert r hr; decide
    exact g r this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2.1 this.2.2.2.2.2.2

end VG.Proof.MlKem.PPC64LE.Decode12
