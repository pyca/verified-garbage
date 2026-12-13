module

import VerifiedGarbage.Proof.Framework.Arm.Call

public import VerifiedGarbage.Proof.Ed448.CombRef
import VerifiedGarbage.Proof.X448.Arm.Counters
public import VerifiedGarbage.Impl.Ed448.Arm.ScalarBase
public import VerifiedGarbage.Proof.X448.Arm.Ops
import VerifiedGarbage.Proof.X448.Arm.Iter
import VerifiedGarbage.Proof.X448.Arm.Carry
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.ReadHalves
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Arm.Syms
public import VerifiedGarbage.Proof.Framework.Arm.Steps
public import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Inline
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.X448.Arm.Env

/-! ### `Ed448.Arm.BaseInit`, which this module and modules that import it used -/

section

/-!
# Ed448 base-point multiplication on ARMv7: the entry

The callee-saved registers saved (X448's `setupHead`) and every slot set to
its initial value (`initSlots_ok`): `R = (0 : 1 : 1)`, `Q` the base point, `d`,
and zero elsewhere, every limb below `2¹⁶`.
-/

@[expose] public section

namespace VG.Proof.Ed448.Arm

open VG VG.Arm VG.Impl.Ed448.Arm VG.Proof.X448.Arm VG.Proof.X448.Radix16
open VG.Impl.X448.Arm (slot ACC st)

theorem initVal_lt (i : Nat) : initVal i < Spec.X448.P := by
  unfold initVal
  repeat (first | exact Fin.isLt _ | (split; exact Fin.isLt _) | split)
  decide +kernel

theorem initLimb_lt (i k : Nat) : initLimb i k < 65536 := Nat.mod_lt _ (by decide)

theorem valN_digits (v : Nat) : ∀ n, valN (fun k => v / 2 ^ (16 * k) % 65536) n = v % radix ^ n
  | 0 => by simp [valN, Nat.mod_one]
  | n + 1 => by
    rw [valN_succ, valN_digits v n, Nat.mod_pow_succ, radix, ← Nat.pow_mul]

theorem initStep_ok {s : State} {base : Addr} (hs : Scr s base) (h4 : s.gpr .r4 = 0) {i k : Nat}
    (hi : i < 22) (hk : k < 28) :
    WP isa (.block (initStep i k)) s fun t =>
      t.mem = s.mem.writeW (off base (slot i + 4 * k)) (BitVec.ofNat 32 (initLimb i k)) ∧
        Keeps [.r3] s t := by
  have hsl : slot i + 4 * k + 4 ≤ 4096 := by simp only [slot]; omega_using [hi, hk]
  unfold initStep
  split
  · rename_i h0
    refine store_ok hs (by omega_using [hsl]) fun t ht => WP.block_nil ⟨?_, ⟨fun r _ => by rw [ht.gpr], ht.rd, ht.wr⟩⟩
    rw [ht.mem, h4, h0]; rfl
  · refine VG.Proof.X25519.Arm.wp_movw fun u hu => ?_
    refine store_ok (hs.of_upd hu (by decide) (by decide)) (by omega_using [hsl]) fun t ht => WP.block_nil ⟨?_, ?_⟩
    · rw [ht.mem, hu.mem, hu.gpr]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (initLimb_lt i k)]
    · exact ⟨fun r hr => by rw [ht.gpr, hu.other r (fun h => hr (by simp [h]))], by rw [ht.rd, hu.rd],
        by rw [ht.wr, hu.wr]⟩

theorem initSlot_ok {s : State} {base : Addr} (hs : Scr s base) (h4 : s.gpr .r4 = 0) {i : Nat}
    (hi : i < 22) :
    WP isa (.block (initSlot i)) s fun t =>
      (∀ k < 28, limbs t.mem base (slot i) k = initLimb i k) ∧
        Outside base (slot i) 112 s.mem t.mem ∧ Keeps [.r3] s t := by
  have hsl : slot i + 112 ≤ 4096 := by simp only [slot]; omega_using [hi]
  let inv := fun n (t : State) => (∀ k < n, limbs t.mem base (slot i) k = initLimb i k) ∧
    Outside base (slot i) 112 s.mem t.mem ∧ Keeps [.r3] s t
  refine wp_range_flatMap (M := isa) (N := 28) inv (fun n t hn ⟨tf, tm, tk⟩ => ?_) 28 (by decide) s
    ⟨fun _ h => by omega, Outside.refl _ _ _ _, Keeps.refl _ _⟩
  refine WP.mono (initStep_ok (hs.of_keeps tk (by decide)) ((tk.1 _ (by decide)).trans h4) hi hn)
    fun u ⟨um, uk⟩ => ⟨fun k hk => ?_, tm.trans ?_, tk.trans uk⟩
  · change (word u.mem base (slot i + 4 * k)).toNat = _
    rw [um, word_write t.mem base (by omega_using [hsl, hn]) (by omega_using [hsl, hn, hk])]
    by_cases h : k = n
    · rw [ite_eq_left h, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := initLimb_lt i n; omega_using [this])]
    · rw [ite_eq_right h]; exact tf k (by omega_using [hk, h])
  · rw [um]; exact (writeW_outside _ _ _ (by omega_using [hsl, hn])).mono (by omega_using []) (by omega_using [hn])

theorem initSlots_ok {s : State} {base : Addr} (hs : Scr s base) :
    WP isa (.block initSlots) s fun t =>
      (∀ i < 22, ∀ k < 28, limbs t.mem base (slot i) k = initLimb i k) ∧
        Outside base 64 2816 s.mem t.mem ∧ Keeps [.r3, .r4] s t := by
  unfold initSlots
  refine VG.Proof.X25519.Arm.wp_mov (VG.Proof.X25519.Arm.op2_imm (by decide)) fun u hu => ?_
  have hsu := hs.of_upd hu (by decide) (by decide)
  have ku : Keeps [.r3, .r4] s u := rest_keeps (hu.rest (by decide))
  let inv := fun n (t : State) => (∀ i < n, ∀ k < 28, limbs t.mem base (slot i) k = initLimb i k) ∧
    Outside base 64 2816 u.mem t.mem ∧ Keeps [.r3] u t
  refine WP.mono (wp_range_flatMap (M := isa) (N := 22) inv (fun n t hn ⟨tf, tm, tk⟩ => ?_) 22
    (by decide) u ⟨fun _ h => by omega, Outside.refl _ _ _ _, Keeps.refl _ _⟩)
    fun t ⟨tf, tm, tk⟩ => ⟨tf, by rw [← hu.mem]; exact tm, ku.trans (tk.mono (by simp))⟩
  refine WP.mono (initSlot_ok (hsu.of_keeps tk (by decide)) ((tk.1 _ (by decide)).trans hu.gpr) hn)
    fun v ⟨vf, vm, vk⟩ => ⟨fun i hi k hk => ?_, tm.trans (vm.mono (by simp only [slot]; omega_using [])
      (by simp only [slot]; omega_using [hn])), tk.trans vk⟩
  by_cases h : i = n
  · subst h; exact vf k hk
  · rw [vm.limbs (by simp only [slot]; omega_using [h]) (by simp only [slot]; omega_using [hn, hi]) hk]
    exact tf i (by omega_using [hi, h]) k hk

/-- The slots' values. -/
theorem initSlots_E {m : Mem} {base : Addr}
    (h : ∀ i < 22, ∀ k < 28, limbs m base (slot i) k = initLimb i k) (i : Index) :
    E m base i = Proof.X448.toFe (initVal i.val) := by
  simp only [E, F, fe]
  rw [valN_congr (g := fun k => initVal i.val / 2 ^ (16 * k) % 65536) (h i.val i.isLt), valN_digits,
    Nat.mod_eq_of_lt (Nat.lt_trans (initVal_lt _) (by decide +kernel))]

theorem initSlots_bounded {m : Mem} {base : Addr}
    (h : ∀ i < 22, ∀ k < 28, limbs m base (slot i) k = initLimb i k) : BoundedEnv m base :=
  fun i k hk => by rw [h i.val i.isLt k hk]; exact initLimb_lt _ _

end VG.Proof.Ed448.Arm

end

end

/-!
# Ed448 base-point multiplication on ARMv7: the comb's rows

The doubling and addition programs run as X448's verified field operations
on the slots (`ops_ok`), and evaluate to `double` and the specification's
`pointAdd` (`rowEnv_r`): `Proof/Ed448/CombRef.lean`'s `combRow`. One row
(`combStep_ok`) doubles `R` (slots 0–2), computes the index of its four bits
of the scalar (`combDigit_ok`), selects the table's entry of that index into
`Q`'s `x` and `y` (slots 8 and 9: `combSelect_ok`, every entry ORed in under
the mask of its index being the row's), and adds `Q` into `T` (slots 3–5),
copied into `R`; the loop (`combLoop_ok`) leaves `R` as the comb over all 114
rows, `comb k 114`.
-/

@[expose] public section

namespace VG.Proof.Ed448.Arm

open VG VG.Arm VG.Impl.Ed448.Arm VG.Proof.X448.Arm VG.Proof.X448.Radix16
open VG.Proof.Ed448 (double comb combRow combDigit combPoint comb_row combDigit_lt)
open VG.Impl.X448.Arm (BITS slot ACC ld st)
open VG.Proof.X25519.Arm (wp_mov wp_dp wp_movw wp_ldrb wp_cmp op2_imm op2_reg op2_lsl op2_lsr)

variable {fv : Bool}

/-! ## The field programs -/

def doubleFields : List FieldOp := [
  .add 12 0 1, .mul 12 12 12, .mul 13 0 0, .mul 14 1 1, .add 15 13 14, .mul 16 2 2,
  .add 17 16 16, .sub 17 15 17, .sub 18 12 15, .mul 0 18 17, .sub 19 13 14, .mul 1 15 19,
  .mul 2 15 17]

def addFields : List FieldOp := [
  .mul 12 2 10, .mul 13 12 12, .mul 14 0 8, .mul 15 1 9, .mul 16 11 14, .mul 16 16 15,
  .sub 17 13 16, .add 18 13 16, .add 19 0 1, .add 20 8 9, .mul 19 19 20, .mul 20 12 17,
  .sub 19 19 14, .sub 19 19 15, .mul 3 20 19, .mul 20 12 18, .sub 19 15 14, .mul 4 20 19,
  .mul 5 17 18]

/-- `T` (slots 3–5) into `R` (slots 0–2). -/
def takeFields : List FieldOp := [.copy 0 3, .copy 1 4, .copy 2 5]

theorem doubleFields_impl : doubleFields.map FieldOp.impl = doubleOps := by decide +kernel
theorem addTake_impl : (addFields ++ takeFields).map FieldOp.impl = addOps ++ takeOps := by decide +kernel

/-- The point in slots `i`, `j`, `k`. -/
def pt (e : Env) (i j k : Index) : Spec.Ed448.Point := ⟨e i, e j, e k⟩

/-- The table's entry `i` in `Q`'s `x` and `y`. -/
def selEnv (i : Nat) (e : Env) : Env :=
  Fun.update (Fun.update e 8 (Impl.Ed448.Comb.entry i).1) 9 (Impl.Ed448.Comb.entry i).2

/-- The slots after a row of index `i`. -/
def rowEnv (i : Nat) (e : Env) : Env :=
  applyOps (addFields ++ takeFields) (selEnv i (applyOps doubleFields e))

/-- The specification's addition, with `d` a parameter. -/
def addWith (dd : Spec.X448.Fe) (p q : Spec.Ed448.Point) : Spec.Ed448.Point :=
  let a := p.Z * q.Z
  let b := a * a
  let c := p.X * q.X
  let d' := p.Y * q.Y
  let e := dd * c * d'
  let f := b - e
  let g := b + e
  let h := (p.X + p.Y) * (q.X + q.Y)
  ⟨a * f * (h - c - d'), a * g * (d' - c), f * g⟩

theorem rowEnv_pt (i : Nat) (e : Env) :
    pt (rowEnv i e) 0 1 2 = addWith (e 11) (double (pt e 0 1 2))
      ⟨(Impl.Ed448.Comb.entry i).1, (Impl.Ed448.Comb.entry i).2, e 10⟩ := rfl

theorem rowEnv_r (k t : Nat) (e : Env) (h1 : e 10 = 1) (hd : e 11 = Spec.Ed448.d) :
    pt (rowEnv (combDigit k t) e) 0 1 2 = combRow k t (pt e 0 1 2) := by
  rw [rowEnv_pt, h1, hd]; rfl

theorem rowEnv_one (i : Nat) (e : Env) : rowEnv i e 10 = e 10 := rfl

theorem rowEnv_d (i : Nat) (e : Env) : rowEnv i e 11 = e 11 := rfl

/-! ## The counter and the row's index -/

theorem decR11_ok {s : State} {t : Nat}
    (hb : s.gpr .r11 = BitVec.ofNat 32 (t + 1)) :
    WP isa (.block [.dp .sub .r11 .r11 (.imm 1)]) s fun u =>
      u.gpr .r11 = BitVec.ofNat 32 t ∧ (∀ r, r ≠ .r11 → u.gpr r = s.gpr r) ∧ u.mem = s.mem ∧
        u.rd = s.rd ∧ u.wr = s.wr :=
  wp_dp (op2_imm (by decide)) fun u hu => WP.block_nil
    ⟨by rw [hu.gpr]; change s.gpr .r11 - BitVec.ofNat 32 1 = _
        rw [hb, BitVec.ofNat_add, BitVec.add_sub_cancel], hu.other, hu.mem, hu.rd, hu.wr⟩

theorem bit_lt (k t : Nat) : (k >>> t) &&& 1 < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- Four bits, each a byte, as the row's index. -/
theorem digit_val : ∀ b0 < 2, ∀ b1 < 2, ∀ b2 < 2, ∀ b3 < 2,
    (BitVec.ofNat 8 b0).setWidth 32 + ((BitVec.ofNat 8 b1).setWidth 32 +
      ((BitVec.ofNat 8 b2).setWidth 32 + (BitVec.ofNat 8 b3).setWidth 32 <<< 1) <<< 1) <<< 1 =
      BitVec.ofNat 32 (b0 + 2 * b1 + 4 * b2 + 8 * b3) := by
  decide

theorem combDigit_ok {s : State} {base : Addr} (hs : Scr s base) {k t : Nat} (ht : t < 114)
    (hb : s.gpr .r11 = BitVec.ofNat 32 t)
    (hbits : ∀ i < 456, s.mem (off base (BITS + i)) = BitVec.ofNat 8 ((k >>> i) &&& 1)) :
    WP isa (.block Impl.Ed448.Arm.combDigit) s fun u =>
      u.gpr .r5 = BitVec.ofNat 32 (combDigit k t) ∧ Keeps [.r7, .r5, .r3] s u ∧ u.mem = s.mem := by
  have hB : BITS = 3072 := rfl
  unfold Impl.Ed448.Arm.combDigit
  refine wp_dp (op2_reg _ _) fun u1 v1 => ?_
  obtain e7 : u1.gpr .r7 = s.gpr .r0 + BitVec.ofNat 32 t := by
    rw [v1.gpr]; change s.gpr .r0 + s.gpr .r11 = _; rw [hb]
  obtain ea : ∀ c, t + c < 8192 → State.addr (u1.gpr .r7 + BitVec.ofNat 32 c) = off base (c + t) := fun c hc => by
    rw [e7, Offset.add_add]
    exact (hs.ea hc).trans (congrArg (off base) (Nat.add_comm t c))
  obtain rd : ∀ c, t + c < 8192 → InRegions (s.rd ++ s.wr) (off base (c + t)) 1 := fun c hc =>
    hs.read (by omega_using [hc])
  refine wp_ldrb (a := off base (BITS + 342 + t)) (by omega_arith) (ea _ (by omega_arith))
    (by rw [v1.rd, v1.wr]; exact rd _ (by omega_arith)) fun u2 v2 => ?_
  refine wp_ldrb (a := off base (BITS + 228 + t)) (by omega_arith)
    (by rw [v2.other _ (by decide)]; exact ea _ (by omega_arith))
    (by rw [v2.rd, v2.wr, v1.rd, v1.wr]; exact rd _ (by omega_arith)) fun u3 v3 => ?_
  refine wp_dp (op2_lsl (by decide)) fun u4 v4 => ?_
  refine wp_ldrb (a := off base (BITS + 114 + t)) (by omega_arith)
    (by rw [v4.other _ (by decide), v3.other _ (by decide), v2.other _ (by decide)]; exact ea _ (by omega_arith))
    (by rw [v4.rd, v4.wr, v3.rd, v3.wr, v2.rd, v2.wr, v1.rd, v1.wr]; exact rd _ (by omega_arith)) fun u5 v5 => ?_
  refine wp_dp (op2_lsl (by decide)) fun u6 v6 => ?_
  refine wp_ldrb (a := off base (BITS + t)) (by omega_arith)
    (by rw [v6.other _ (by decide), v5.other _ (by decide), v4.other _ (by decide), v3.other _ (by decide),
          v2.other _ (by decide)]; exact ea _ (by omega_arith))
    (by rw [v6.rd, v6.wr, v5.rd, v5.wr, v4.rd, v4.wr, v3.rd, v3.wr, v2.rd, v2.wr, v1.rd, v1.wr]
        exact rd _ (by omega_arith)) fun u7 v7 => ?_
  refine wp_dp (op2_lsl (by decide)) fun u8 v8 => WP.block_nil ⟨?_, ?_, ?_⟩
  · rw [v8.gpr]; change u7.gpr .r3 + u7.gpr .r5 <<< 1 = _
    rw [v7.gpr, v7.other _ (by decide), v6.gpr]; change _ + (u5.gpr .r3 + u5.gpr .r5 <<< 1) <<< 1 = _
    rw [v5.gpr, v5.other _ (by decide), v4.gpr]; change _ + (_ + (u3.gpr .r3 + u3.gpr .r5 <<< 1) <<< 1) <<< 1 = _
    rw [v3.gpr, v3.other _ (by decide), v2.gpr, v6.mem, v5.mem, v4.mem, v3.mem, v2.mem, v1.mem,
      show BITS + 342 + t = BITS + (t + 342) by omega_arith, show BITS + 228 + t = BITS + (t + 228) by omega_arith,
      show BITS + 114 + t = BITS + (t + 114) by omega_arith,
      hbits t (by omega_using [ht]), hbits (t + 114) (by omega_using [ht]), hbits (t + 228) (by omega_using [ht]),
      hbits (t + 342) (by omega_using [ht])]
    exact digit_val _ (bit_lt k t) _ (bit_lt k (t + 114)) _ (bit_lt k (t + 228)) _ (bit_lt k (t + 342))
  · obtain r2 := (v1.rest (ws := [.r7, .r5, .r3]) (by decide)).trans (v2.rest (by decide))
    obtain r4 := (r2.trans (v3.rest (by decide))).trans (v4.rest (by decide))
    obtain r6 := (r4.trans (v5.rest (by decide))).trans (v6.rest (by decide))
    exact rest_keeps ((r6.trans (v7.rest (by decide))).trans (v8.rest (by decide)))
  · rw [v8.mem, v7.mem, v6.mem, v5.mem, v4.mem, v3.mem, v2.mem, v1.mem]

/-! ## The selection -/

open VG.Proof.X25519.Arm (wp_ldr wp_str wp_dp wp_mov wp_movw wp_cmp op2_imm op2_reg op2_lsr op2_lsl dpVal)

/-- The working space at `base`, as `Scr` without the limb mask, which the selection's
accumulators use (and restore). -/
structure Ws (s : State) (base : Addr) : Prop where
  r0 : State.addr (s.gpr .r0) = base
  wr : (⟨base, 8192⟩ : Region) ∈ s.wr
  nowrap : (s.gpr .r0).toNat + 8192 ≤ 2 ^ 32

theorem Scr.toWs {s : State} {base : Addr} (hs : Scr s base) : Ws s base := ⟨hs.r0, hs.wr, hs.nowrap⟩

theorem Ws.of_rest {s t : State} {base : Addr} {rs : List Reg} (h : Ws s base)
    (hr : VG.Proof.X25519.Arm.Rest rs s t) (h0 : .r0 ∉ rs) : Ws t base :=
  ⟨by rw [hr.gpr _ h0]; exact h.r0, hr.wr ▸ h.wr, by rw [hr.gpr _ h0]; exact h.nowrap⟩

theorem Ws.ea {s : State} {base : Addr} (h : Ws s base) {d : Nat} (hd : d < 8192) :
    State.addr (s.gpr .r0 + BitVec.ofNat 32 d) = off base d := by
  rw [VG.Arm.addr_add (by have := h.nowrap; omega_using [hd, this]), h.r0]

theorem Ws.write {s : State} {base : Addr} (h : Ws s base) {d n : Nat} (hd : d + n ≤ 8192) :
    InRegions s.wr (off base d) n := ⟨_, h.wr, contains_sc hd⟩

theorem Ws.read {s : State} {base : Addr} (h : Ws s base) {d n : Nat} (hd : d + n ≤ 8192) :
    InRegions (s.rd ++ s.wr) (off base d) n := ⟨_, List.mem_append_right _ h.wr, contains_sc hd⟩

/-- The comb's table at `T`. -/
structure TblAt (s : State) (T : BitVec 32) : Prop where
  fit : T.toNat + 1792 ≤ 2 ^ 32
  rd : InRegions (s.rd ++ s.wr) (State.addr T) 1792
  words : ∀ j < 224, s.mem.readW (State.addr T + BitVec.ofNat 64 (8 * j)) 64 = combWord j

/-- The region of the comb's table at `T`. -/
abbrev TBL (T : BitVec 32) : Region := ⟨State.addr T, 1792⟩

/-- The table survives a change of the working space only, which it is apart from. -/
theorem TblAt.of_out {s t : State} {T : BitVec 32} {base : Addr} {x nx y ny : Nat} (h : TblAt s T)
    (hr : t.rd ++ t.wr = s.rd ++ s.wr) (hm : Outside2 base x nx y ny s.mem t.mem)
    (hx : x + nx ≤ 8192) (hy : y + ny ≤ 8192) (apart : (TBL T).Disjoint ⟨base, 8192⟩) : TblAt t T :=
  ⟨h.fit, hr ▸ h.rd, fun j hj => by
    rw [← h.words j hj]
    refine Mem.readW_congr fun i hi => ?_
    have ht : (TBL T).Contains (State.addr T + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) 1 := by
      simp only [Region.Contains]
      rw [Offset.add_add, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj, hi])]
      omega_using [hj, hi]
    have hw := apart _ ht
    simp only [Region.Contains] at hw
    exact hm _ (.inr (by simp only [ofs]; omega_using [hw, hx])) (.inr (by simp only [ofs]; omega_using [hw, hy]))⟩

theorem combLimb_lt (i c j : Nat) : combLimb i c j < 65536 := Nat.mod_lt _ (by decide)

/-- The table survives code that writes only regions it is apart from. -/
theorem TblAt.of_frame {s t : State} {T : BitVec 32} {rs : List Region} (h : TblAt s T)
    (hr : t.rd ++ t.wr = s.rd ++ s.wr) (hf : Frame rs s.mem t.mem) (hd : ∀ r ∈ rs, (TBL T).Disjoint r) :
    TblAt t T :=
  ⟨h.fit, hr ▸ h.rd, fun j hj => by
    rw [← h.words j hj]
    exact hf.readW (r := TBL T) (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])) hd
      (by decide)⟩

/-- The comb's table at `T`, its static's address, apart from every region the code may write. -/
structure Tb (T : BitVec 32) (s : State) : Prop where
  tbl : TblAt s T
  sym : s.syms combSym = T
  apart : ∀ r ∈ s.wr, (TBL T).Disjoint r

/-- Code without frames writes only what it may, so the table survives it. -/
theorem Tb.of_exec {c : Prog isa} {s s' : State} {tr : List Leak} {T : BitVec 32} (h : Tb T s)
    (he : Exec isa c s tr s') (hn : c.noFrames = true) : Tb T s' :=
  let ⟨r, w, _, f⟩ := Exec.regions he hn
  ⟨h.tbl.of_frame (by rw [r, w]) f h.apart, (congrFun (Exec.syms he) _).trans h.sym, by rw [w]; exact h.apart⟩

theorem WP.keepTb {c : Prog isa} {s : State} {Q : State → Prop} {T : BitVec 32} (h : WP isa c s Q)
    (hn : c.noFrames = true) (ht : Tb T s) : WP isa c s fun t => Q t ∧ Tb T t := by
  obtain ⟨tr, t, he, hq⟩ := h
  exact ⟨tr, t, he, hq, ht.of_exec he hn⟩


theorem combWords_length : combWords.length = 224 := by simp [combWords]

theorem combWords_getD {j : Nat} (hj : j < 224) : combWords.getD j 0 = combWord j := by
  simp [combWords, List.getD_eq_getElem?_getD, hj]

theorem combConsts_eq : combConsts = [(combSym, combWords)] := rfl

theorem combConsts_regs (s : State) : constRegs combConsts s = [TBL (s.syms combSym)] := by
  simp only [constRegs, Abi.constRegions, combConsts_eq, List.map_cons, List.map_nil, combWords_length]
  rfl

/-- The table at `0x100000`, zero elsewhere (irreducible: unfolding it in a definitional check
would evaluate the table). -/
@[irreducible] def combSatMem : Mem := constMem 0x100000 combWords

theorem combSatMem_held : ∀ i < combWords.length,
    combSatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = combWords.getD i 0 := by
  unfold combSatMem
  exact constMem_held _ _ (by rw [combWords_length]; decide)

theorem combPacked_lt (n : Nat) : combPacked n < 2 ^ 32 := by
  obtain lo := combLimb_lt (n % 112 / 7) (n / 112 / 2) (14 * (n / 112 % 2) + 2 * (n % 7))
  obtain hi := combLimb_lt (n % 112 / 7) (n / 112 / 2) (14 * (n / 112 % 2) + 2 * (n % 7) + 1)
  unfold combPacked
  omega_using [lo, hi]

/-- Word `n` (of 32 bits) of the table. -/
theorem tbl_read {m : Mem} {T : Addr}
    (hw : ∀ j < 224, m.readW (T + BitVec.ofNat 64 (8 * j)) 64 = combWord j) {n : Nat}
    (hn : n < 448) : m.readW (T + BitVec.ofNat 64 (4 * n)) 32 = BitVec.ofNat 32 (combPacked n) := by
  obtain lo := combPacked_lt (2 * (n / 2))
  obtain hi := combPacked_lt (2 * (n / 2) + 1)
  obtain w := hw (n / 2) (by omega_using [hn])
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have e : 4 * n = 8 * (n / 2) := by omega_using [h]
    rw [e, Mem.readW_lo32 w, combWord]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show 2 * (n / 2) = n by omega_using [h]] at lo ⊢
    omega_using [hi]
  · have e : T + BitVec.ofNat 64 (4 * n) = T + BitVec.ofNat 64 (8 * (n / 2)) + BitVec.ofNat 64 4 := by
      rw [Offset.add_add]; congr 2; omega_using [h]
    rw [e, Mem.readW_hi32 w, combWord]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [show 2 * (n / 2) + 1 = n by omega_using [h]] at hi ⊢
    omega_using [lo]

/-- Word `w` of chunk `q` of entry `d`: limbs `14 (q % 2) + 2 w` and `+ 1` of its coordinate
`q / 2`. -/
def chunkWord (q d w : Nat) : Nat :=
  combLimb d (q / 2) (14 * (q % 2) + 2 * w) + 2 ^ 16 * combLimb d (q / 2) (14 * (q % 2) + 2 * w + 1)

theorem combPacked_chunk {q m w : Nat} (hm : m < 16) (hw : w < 7) :
    combPacked (112 * q + 7 * m + w) = chunkWord q m w := by
  unfold combPacked chunkWord
  rw [show (112 * q + 7 * m + w) % 112 / 7 = m by omega_using [hm, hw],
    show (112 * q + 7 * m + w) / 112 = q by omega_using [hm, hw],
    show (112 * q + 7 * m + w) % 7 = w by omega_using [hw]]

/-! Steps that keep the flags and the statics' addresses (`VG.Arm.Steps`). -/

theorem updRest {s s' : State} {d : Reg} {v : BitVec 32} (h : VG.Arm.Steps.Upd s s' d v) {ws : List Reg}
    (hd : d ∈ ws) : VG.Proof.X25519.Arm.Rest ws s s' :=
  ⟨fun r hr => h.other r fun e => hr (e ▸ hd), h.rd, h.wr, h.sp⟩

theorem mupdRest {s s' : State} {m : Mem} (h : VG.Arm.Steps.Mupd s s' m) (ws : List Reg) :
    VG.Proof.X25519.Arm.Rest ws s s' :=
  ⟨fun r _ => by rw [h.gpr], h.rd, h.wr, h.sp⟩

section
variable {s : State} {is : List Instr} {Q : State → Prop}

theorem wpz_dp {op : DpOp} {d n : Reg} {o : Op2} {y : BitVec 32} (ho : o.eval s = some y)
    (k : ∀ s', VG.Arm.Steps.Upd s s' d (dpVal op (s.gpr n) y) → WP isa (.block is) s' Q) :
    WP isa (.block (.dp op d n o :: is)) s Q :=
  VG.Arm.Steps.WP.cons (s' := s.setReg d (dpVal op (s.gpr n) y))
    (by cases op <;> simp only [reduceExec, ho, Option.map_some, dpVal]) (k _ (VG.Arm.Steps.Upd.setReg _ _ _))

theorem wpz_mov {d : Reg} {o : Op2} {v : BitVec 32} (ho : o.eval s = some v)
    (k : ∀ s', VG.Arm.Steps.Upd s s' d v → WP isa (.block is) s' Q) : WP isa (.block (.mov d o :: is)) s Q :=
  VG.Arm.Steps.WP.cons (s' := s.setReg d v) (by simp only [reduceExec, ho, Option.map_some])
    (k _ (VG.Arm.Steps.Upd.setReg _ _ _))

theorem wpz_adrSym {d : Reg} {n : String}
    (k : ∀ s', VG.Arm.Steps.Upd s s' d (s.syms n) → WP isa (.block is) s' Q) :
    WP isa (.block (.adrSym d n :: is)) s Q :=
  VG.Arm.Steps.WP.cons exec_adrSym (k _ (VG.Arm.Steps.Upd.setReg _ _ _))

theorem wpz_cmp {n : Reg} {o : Op2} {y : BitVec 32} (ho : o.eval s = some y)
    (k : ∀ s', s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      s'.syms = s.syms → s'.z = (s.gpr n - y == 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.cmp n o :: is)) s Q :=
  VG.Arm.Steps.WP.cons (s' := subFlags s (s.gpr n) y) (by simp only [reduceExec, ho, Option.map_some])
    (k _ rfl rfl rfl rfl rfl rfl rfl)

end

/-- The mask of entry `m`, for the index `d`. -/
theorem selMask_val : ∀ d < 16, ∀ m < 16,
    (0 : BitVec 32) - ((BitVec.ofNat 32 d ^^^ BitVec.ofNat 32 m) - 1) >>> 31 = mask (decide (d = m)) := by
  decide

/-- Entry `m`'s mask, to `SELMASK + 4 m`. -/
theorem selMask_ok {s : State} {base : Addr} (hw : Ws s base) {d m : Nat} (hd : d < 16) (hm : m < 16)
    (h5 : s.gpr .r5 = BitVec.ofNat 32 d) :
    WP isa (.block (selMask m)) s fun u =>
      VG.Proof.X25519.Arm.Rest [.r9, .lr] s u ∧
      u.mem = s.mem.writeW (off base (SELMASK + 4 * m)) (mask (decide (d = m))) := by
  have hS : SELMASK = 3592 := rfl
  unfold selMask
  refine wp_dp (op2_imm (by revert m; decide)) fun u1 v1 => ?_
  refine wp_dp (op2_imm (by decide)) fun u2 v2 => ?_
  refine wp_mov (op2_lsr (by decide)) fun u3 v3 => ?_
  refine wp_mov (op2_imm (by decide)) fun u4 v4 => ?_
  refine wp_dp (op2_reg _ _) fun u5 v5 => ?_
  obtain r5 : VG.Proof.X25519.Arm.Rest [.r9, .lr] s u5 := (v1.rest (by decide)).trans ((v2.rest (by decide)).trans
      ((v3.rest (by decide)).trans ((v4.rest (by decide)).trans (v5.rest (by decide)))))
  obtain g9 : u5.gpr .r9 = mask (decide (d = m)) := by
    rw [v5.gpr]; change u4.gpr .lr - u4.gpr .r9 = _
    rw [v4.gpr, v4.other _ (by decide), v3.gpr, v2.gpr]; change (0 : BitVec 32) - (u1.gpr .r9 - 1) >>> 31 = _
    rw [v1.gpr]; change (0 : BitVec 32) - ((s.gpr .r5 ^^^ BitVec.ofNat 32 m) - 1) >>> 31 = _
    rw [h5]; exact selMask_val d hd m hm
  obtain hw5 := hw.of_rest r5 (by decide)
  refine wp_str (by omega_using [hS, hm]) (hw5.ea (by omega_using [hS, hm])) (hw5.write (by omega_using [hS, hm]))
    fun u6 v6 => WP.block_nil ⟨r5.trans (v6.rest _), ?_⟩
  rw [v6.mem, g9, v5.mem, v4.mem, v3.mem, v2.mem, v1.mem]

/-- The sixteen masks, to `SELMASK`. -/
theorem selMasks_ok {s : State} {base : Addr} (hw : Ws s base) {d : Nat} (hd : d < 16)
    (h5 : s.gpr .r5 = BitVec.ofNat 32 d) :
    WP isa (.block ((List.range 16).flatMap selMask)) s fun u =>
      VG.Proof.X25519.Arm.Rest [.r9, .lr] s u ∧ Outside base SELMASK 64 s.mem u.mem ∧
      ∀ m < 16, word u.mem base (SELMASK + 4 * m) = mask (decide (d = m)) := by
  have hS : SELMASK = 3592 := rfl
  refine WP.mono (wp_range_flatMap (M := isa) (fun (k : Nat) (t : State) =>
      VG.Proof.X25519.Arm.Rest [.r9, .lr] s t ∧ Outside base SELMASK 64 s.mem t.mem ∧
      ∀ m < k, word t.mem base (SELMASK + 4 * m) = mask (decide (d = m)))
    (fun (k : Nat) (t : State) hk ⟨rt, ot, wt⟩ => ?_) 16 (Nat.le_refl _) s
    ⟨VG.Proof.X25519.Arm.Rest.refl _ _, Outside.refl _ _ _ _, fun m hm => absurd hm (Nat.not_lt_zero _)⟩)
    fun t h => h
  refine WP.mono (selMask_ok (hw.of_rest rt (by decide)) hd hk (by rw [rt.gpr _ (by decide)]; exact h5))
    fun u ⟨ru, mu⟩ => ⟨rt.trans ru, ?_, fun m hm => ?_⟩
  · rw [mu]
    exact ot.trans ((writeW_outside _ _ _ (by omega_using [hS, hk])).mono (by omega_using []) (by omega_using [hk]))
  · rw [mu, word_write t.mem base (by omega_using [hS, hk]) (by omega_using [hS, hm, hk])]
    by_cases e : m = k
    · rw [ite_eq_left e, e]
    · rw [ite_eq_right e]; exact wt m (by omega_using [hm, e])

private theorem selAcc_out : ∀ w < 7, selAcc w ∉ [Reg.r0, .r9, .r12, .lr] := by decide
private theorem selAcc_ne : ∀ w < 7, ∀ w' < 7, w ≠ w' → selAcc w ≠ selAcc w' := by decide
private theorem selAcc_sub : ∀ w < 7, ∀ r ∈ [Reg.r9, selAcc w],
    r ∈ [Reg.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9] := by decide
private theorem selAcc_notlr : ∀ w < 7, selAcc w ∉ [Reg.lr] := by decide
private theorem selAcc_keep : ∀ k < 7, ∀ r ∈ [Reg.r0, .r12], r ∉ [Reg.r9, selAcc k] := by decide
private theorem selAcc_lr : ∀ k < 7, Reg.lr ∉ [Reg.r9, selAcc k] := by decide
private theorem selAcc_other : ∀ w < 7, ∀ k < 7, w ≠ k → selAcc w ∉ [Reg.r9, selAcc k] := by decide

/-- One word of entry `m`'s chunk: loaded from `r12`, masked by `lr`, ORed into its accumulator. -/
theorem selWord_ok {s : State} {T : BitVec 32} {q d m w : Nat} (ht : TblAt s T) (hq : q < 4) (hm : m < 16)
    (hw : w < 7) (h12 : s.gpr .r12 = T + BitVec.ofNat 32 (448 * q)) (hl : s.gpr .lr = mask (decide (d = m))) :
    WP isa (.block [.ldr .r9 .r12 (28 * m + 4 * w), .dp .and .r9 .r9 (.reg .lr),
      .dp .orr (selAcc w) (selAcc w) (.reg .r9)]) s fun t =>
      t.gpr (selAcc w) = s.gpr (selAcc w) ||| (BitVec.ofNat 32 (chunkWord q m w) &&& mask (decide (d = m))) ∧
      VG.Proof.X25519.Arm.Rest [.r9, selAcc w] s t ∧ t.mem = s.mem := by
  have fit := ht.fit
  obtain ea : State.addr (s.gpr .r12 + BitVec.ofNat 32 (28 * m + 4 * w)) =
      State.addr T + BitVec.ofNat 64 (4 * (112 * q + 7 * m + w)) := by
    rw [h12, BitVec.add_assoc, ← BitVec.ofNat_add, VG.Arm.addr_add (by omega_using [fit, hq, hm, hw])]
    congr 2; omega_using []
  refine wp_ldr (by omega_using [hm, hw]) ea
    (CallLay.inRegions_sub ht.rd (by omega_using [hq, hm, hw]) (by omega_using [fit])) fun s₁ u₁ =>
    wp_dp (op2_reg _ _) fun s₂ u₂ => wp_dp (op2_reg _ _) fun s₃ u₃ => WP.block_nil ?_
  obtain ho := selAcc_out w hw
  refine ⟨?_, (u₁.rest (List.mem_cons_self ..)).trans ((u₂.rest (List.mem_cons_self ..)).trans
    (u₃.rest (List.mem_cons_of_mem _ (List.mem_singleton_self _)))), by rw [u₃.mem, u₂.mem, u₁.mem]⟩
  rw [u₃.gpr, dpVal, u₂.other _ (by intro e; rw [e] at ho; exact ho (by decide)),
    u₁.other _ (by intro e; rw [e] at ho; exact ho (by decide)),
    u₂.gpr, dpVal, u₁.gpr, tbl_read ht.words (by omega_using [hq, hm, hw]), combPacked_chunk hm hw,
    u₁.other _ (by decide), hl]

/-- The accumulators after the entries below `n` of chunk `q`: entry `d`'s words if it is one of
them, zero otherwise. -/
def accVal (q d n w : Nat) : Nat := if d < n then chunkWord q d w else 0

private theorem cand_fact (d m : Nat) (x w : BitVec 32) :
    x ||| (w &&& mask (decide (d = m))) = if d = m then x ||| w else x := by
  by_cases h : d = m
  · rw [ite_eq_left h, decide_eq_true h]; show x ||| (w &&& BitVec.allOnes 32) = _; rw [BitVec.and_allOnes]
  · rw [ite_eq_right h, decide_eq_false h]
    have e : w &&& (0 : BitVec 32) = 0 := BitVec.and_zero
    show x ||| (w &&& 0) = x
    rw [e]
    exact BitVec.or_zero

/-- The selection's context in chunk `q`: the working space, the table at `T` and `r12` at its
chunk `q`, and the masks of the index `d` at `SELMASK`. -/
structure SelCtx (base : Addr) (T : BitVec 32) (d q : Nat) (s : State) : Prop where
  ws : Ws s base
  tbl : TblAt s T
  apart : (TBL T).Disjoint ⟨base, 8192⟩
  r12 : s.gpr .r12 = T + BitVec.ofNat 32 (448 * q)
  masks : ∀ m < 16, word s.mem base (SELMASK + 4 * m) = mask (decide (d = m))

theorem SelCtx.of_rest {base : Addr} {T : BitVec 32} {d q : Nat} {s t : State} {rs : List Reg}
    (h : SelCtx base T d q s) (hr : VG.Proof.X25519.Arm.Rest rs s t) (hm : t.mem = s.mem)
    (hn : ∀ r ∈ [Reg.r0, .r12], r ∉ rs) : SelCtx base T d q t :=
  ⟨h.ws.of_rest hr (hn _ (by decide)), h.tbl.of_out (by rw [hr.rd, hr.wr]) (x := 0) (nx := 0) (y := 0) (ny := 0)
      (by rw [hm]; exact Outside2.refl _ _ _ _ _ _) (by decide) (by decide) h.apart, h.apart,
    (hr.gpr _ (hn _ (by decide))).trans h.r12, fun m hm' => by rw [hm]; exact h.masks m hm'⟩

/-- One entry, `m`: its mask into `lr`, then its seven words. -/
theorem selCand_ok {base : Addr} {T : BitVec 32} {q d m : Nat} {s : State} (h : SelCtx base T d q s)
    (hq : q < 4) (hm : m < 16)
    (hacc : ∀ w < 7, s.gpr (selAcc w) = BitVec.ofNat 32 (accVal q d m w)) :
    WP isa (.block (selCand m)) s fun t =>
      (∀ w < 7, t.gpr (selAcc w) = BitVec.ofNat 32 (accVal q d (m + 1) w)) ∧
      VG.Proof.X25519.Arm.Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9, .lr] s t ∧ t.mem = s.mem := by
  have hS : SELMASK = 3592 := rfl
  unfold selCand
  refine wp_ldr (by omega_using [hS, hm]) (h.ws.ea (by omega_using [hS, hm])) (h.ws.read (by omega_using [hS, hm]))
    fun s₁ u₁ => ?_
  obtain m9 : s₁.gpr .lr = mask (decide (d = m)) := by rw [u₁.gpr]; exact h.masks m hm
  obtain r₁ := u₁.rest (ws := [.lr]) (List.mem_singleton_self _)
  obtain h₁ := h.of_rest r₁ u₁.mem (by decide)
  refine WP.mono (wp_range_flatMap (M := isa) (fun (k : Nat) (t : State) =>
      SelCtx base T d q t ∧ t.gpr .lr = mask (decide (d = m)) ∧
      VG.Proof.X25519.Arm.Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9] s₁ t ∧ t.mem = s₁.mem ∧
      ∀ w < 7, t.gpr (selAcc w) = BitVec.ofNat 32 (if w < k then accVal q d (m + 1) w else accVal q d m w))
    (fun (k : Nat) (t : State) hk ⟨ht, h9, rt, mt, gt⟩ => ?_) 7 (Nat.le_refl _) s₁
    ⟨h₁, m9, VG.Proof.X25519.Arm.Rest.refl _ _, rfl, fun w hw => by
      rw [ite_eq_right (by omega_using []), r₁.gpr _ (selAcc_notlr w hw), hacc w hw]⟩)
    fun t ⟨_, _, rt, mt, gt⟩ => ⟨fun w hw => by rw [gt w hw, ite_eq_left hw],
      (r₁.mono (by decide)).trans (rt.mono (by decide)), by rw [mt, u₁.mem]⟩
  refine WP.mono (selWord_ok ht.tbl hq hm hk ht.r12 h9) fun u ⟨gu, ru, mu⟩ => ?_
  refine ⟨ht.of_rest ru mu (selAcc_keep k hk), (ru.gpr _ (selAcc_lr k hk)).trans h9,
    rt.trans (ru.mono (selAcc_sub k hk)), mu.trans mt, fun w hw => ?_⟩
  by_cases hwk : w = k
  · subst hwk
    rw [gu, gt w hw, ite_eq_right (by omega_using []), ite_eq_left (by omega_using []), cand_fact]
    unfold accVal
    by_cases e : d = m
    · subst e
      rw [ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
      exact BitVec.zero_or
    · rw [ite_eq_right e]
      by_cases h1 : d < m
      · rw [ite_eq_left h1, ite_eq_left (by omega_using [h1])]
      · rw [ite_eq_right h1, ite_eq_right (by omega_using [h1, e])]
  · rw [ru.gpr _ (selAcc_other w hw k hk hwk), gt w hw]
    by_cases hlt : w < k
    · rw [ite_eq_left hlt, ite_eq_left (by omega_using [hlt])]
    · rw [ite_eq_right hlt, ite_eq_right (by omega_using [hlt, hwk])]

/-- Where chunk `q` goes: the low or high half of slot `8 + q / 2`. -/
def halfOff (q : Nat) : Nat := slot (8 + q / 2) + 56 * (q % 2)

private theorem halfOff_lt : ∀ q < 4, halfOff q + 56 ≤ 1328 := by decide
private theorem halfOff_ge : ∀ q < 4, 1088 ≤ halfOff q := by decide
private theorem next_z : ∀ q < 4,
    (BitVec.ofNat 32 (448 * q) - (1344 : BitVec 32) == 0) = decide (q + 1 = 4) := by decide
private theorem next_off : ∀ q < 4, BitVec.ofNat 32 (448 * q) >>> 3 +
    (BitVec.ofNat 32 (448 * q) + 128) >>> 10 <<< 4 + BitVec.ofNat 32 (slot 8) = BitVec.ofNat 32 (halfOff q) := by
  decide

theorem addN (a b : Nat) : BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) :=
  (BitVec.ofNat_add _ _).symm

/-- After chunk `q`: Z set after the fourth, `lr` its half slot, `r12` the next chunk. -/
theorem selNext_ok {base : Addr} {T : BitVec 32} {q d : Nat} {s : State} (h : SelCtx base T d q s)
    (hq : q < 4) (hsym : s.syms combSym = T) :
    WP isa (.block selNext) s fun t =>
      SelCtx base T d (q + 1) t ∧ t.gpr .lr = t.gpr .r0 + BitVec.ofNat 32 (halfOff q) ∧
      t.z = decide (q + 1 = 4) ∧ VG.Proof.X25519.Arm.Rest [.r9, .r12, .lr] s t ∧ t.mem = s.mem := by
  unfold selNext
  refine wpz_adrSym fun x₁ y₁ => wpz_dp (op2_reg _ _) fun x₂ y₂ => wpz_cmp (op2_imm (by decide))
    fun x₃ g₃ m₃ rd₃ wr₃ sp₃ _ z₃ => wpz_dp (op2_imm (by decide)) fun x₄ y₄ =>
    wpz_mov (op2_lsr (by decide)) fun x₅ y₅ => wpz_dp (op2_lsr (by decide)) fun x₆ y₆ =>
    wpz_dp (op2_lsl (by decide)) fun x₇ y₇ => wpz_dp (op2_imm (by decide)) fun x₈ y₈ =>
    wpz_dp (op2_imm (by decide)) fun t y₉ => WP.block_nil ?_
  obtain r₃ : VG.Proof.X25519.Arm.Rest [.r9, .r12, .lr] x₂ x₃ := ⟨fun r _ => by rw [g₃], rd₃, wr₃, sp₃⟩
  obtain rt : VG.Proof.X25519.Arm.Rest [.r9, .r12, .lr] s t :=
    (updRest (ws := [.r9, .r12, .lr]) y₁ (by decide)).trans ((updRest (ws := [.r9, .r12, .lr]) y₂ (by decide)).trans (r₃.trans ((updRest (ws := [.r9, .r12, .lr]) y₄ (by decide)).trans
      ((updRest (ws := [.r9, .r12, .lr]) y₅ (by decide)).trans ((updRest (ws := [.r9, .r12, .lr]) y₆ (by decide)).trans ((updRest (ws := [.r9, .r12, .lr]) y₇ (by decide)).trans
      ((updRest (ws := [.r9, .r12, .lr]) y₈ (by decide)).trans (updRest (ws := [.r9, .r12, .lr]) y₉ (by decide)))))))))
  obtain mt : t.mem = s.mem := by
    rw [y₉.mem, y₈.mem, y₇.mem, y₆.mem, y₅.mem, y₄.mem, m₃, y₂.mem, y₁.mem]
  obtain d₂ : x₂.gpr .lr = BitVec.ofNat 32 (448 * q) := by
    rw [y₂.gpr, dpVal, y₁.other _ (by decide), y₁.gpr, hsym, h.r12, BitVec.add_comm, BitVec.add_sub_cancel]
  obtain r12t : t.gpr .r12 = T + BitVec.ofNat 32 (448 * (q + 1)) := by
    rw [y₉.gpr, dpVal, y₈.other _ (by decide), y₇.other _ (by decide), y₆.other _ (by decide),
      y₅.other _ (by decide), y₄.other _ (by decide), g₃, y₂.other _ (by decide), y₁.other _ (by decide), h.r12,
      BitVec.add_assoc, show (448 : BitVec 32) = BitVec.ofNat 32 448 from rfl, addN,
      show 448 * q + 448 = 448 * (q + 1) by omega_using []]
  obtain r0t : t.gpr .r0 = s.gpr .r0 := rt.gpr _ (by decide)
  refine ⟨⟨h.ws.of_rest rt (by decide), h.tbl.of_out (by rw [rt.rd, rt.wr]) (x := 0) (nx := 0) (y := 0) (ny := 0)
      (by rw [mt]; exact Outside2.refl _ _ _ _ _ _) (by decide) (by decide) h.apart, h.apart, r12t,
      fun m hm => by rw [mt]; exact h.masks m hm⟩, ?_, ?_, rt, mt⟩
  · obtain l3 : x₃.gpr .lr = BitVec.ofNat 32 (448 * q) := by rw [g₃]; exact d₂
    obtain n5 : x₅.gpr .r9 = (BitVec.ofNat 32 (448 * q) + 128) >>> 10 := by rw [y₅.gpr, y₄.gpr, dpVal, l3]
    obtain l5 : x₅.gpr .lr = BitVec.ofNat 32 (448 * q) := by
      rw [y₅.other _ (by decide), y₄.other _ (by decide), l3]
    obtain o5 : x₅.gpr .r0 = s.gpr .r0 := by
      rw [y₅.other _ (by decide), y₄.other _ (by decide), g₃, y₂.other _ (by decide), y₁.other _ (by decide)]
    rw [y₉.other _ (by decide), y₈.gpr, dpVal, y₇.gpr, dpVal, y₆.gpr, dpVal, y₆.other _ (by decide), o5, l5, n5,
      r0t, ← next_off q hq]
    simp only [BitVec.add_assoc]
  · rw [y₉.z, y₈.z, y₇.z, y₆.z, y₅.z, y₄.z, z₃, d₂]
    exact next_z q hq

private theorem acc_zero : ∀ w < 7, ∀ r ∈ [selAcc w], r ∈ [Reg.r1, .r2, .r3, .r4, .r5, .r6, .r7] := by decide
private theorem acc_zero_ne : ∀ w < 7, ∀ k < 7, w ≠ k → selAcc w ∉ [selAcc k] := by decide
private theorem acc_zero_keep : ∀ w < 7, ∀ r ∈ [Reg.r0, .r12], r ∉ [selAcc w] := by decide
private theorem acc_unpack : ∀ w < 7, ∀ r ∈ [Reg.r0, .r12, .lr], r ∉ [Reg.r9, selAcc w] := by decide
private theorem acc_unpack_sub : ∀ w < 7, ∀ r ∈ [Reg.r9, selAcc w],
    r ∈ [Reg.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9] := by decide
private theorem acc_r9 : ∀ w < 7, selAcc w ≠ .r9 := by decide
private theorem acc_lr : ∀ w < 7, selAcc w ≠ .lr := by decide
private theorem acc_next : ∀ w < 7, selAcc w ∉ [Reg.r9, .r12, .lr] := by decide

/-- A word's low limb, by shifting it to the top and back. -/
theorem unpack_lo {x y : Nat} (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) :
    BitVec.ofNat 32 (x + 2 ^ 16 * y) <<< 16 >>> 16 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega_using [hx, hy]

/-- A word's high limb. -/
theorem unpack_hi {x y : Nat} (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) :
    BitVec.ofNat 32 (x + 2 ^ 16 * y) >>> 16 = BitVec.ofNat 32 y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega_using [hx, hy]

/-- The unpacking of the accumulators into the half slot at `lr`, the flags kept. -/
theorem selUnpack_ok {base : Addr} {T : BitVec 32} {q q' d : Nat} {s : State} (h : SelCtx base T d q' s)
    (hq : q < 4) (hl : s.gpr .lr = s.gpr .r0 + BitVec.ofNat 32 (halfOff q))
    (hacc : ∀ w < 7, s.gpr (selAcc w) = BitVec.ofNat 32 (chunkWord q d w)) :
    WP isa (.block selUnpack) s fun t =>
      SelCtx base T d q' t ∧ t.z = s.z ∧
      VG.Proof.X25519.Arm.Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9] s t ∧
      Outside base (halfOff q) 56 s.mem t.mem ∧
      ∀ k < 14, word t.mem base (halfOff q + 4 * k) = BitVec.ofNat 32 (combLimb d (q / 2) (14 * (q % 2) + k)) := by
  obtain hlo := halfOff_lt q hq
  obtain hge := halfOff_ge q hq
  have hS : SELMASK = 3592 := rfl
  refine WP.mono (wp_range_flatMap (M := isa) (fun (w : Nat) (v : State) =>
      Ws v base ∧ v.gpr .r0 = s.gpr .r0 ∧ v.gpr .r12 = s.gpr .r12 ∧ v.gpr .lr = s.gpr .lr ∧
      v.rd = s.rd ∧ v.wr = s.wr ∧ v.z = s.z ∧
      VG.Proof.X25519.Arm.Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9] s v ∧
      Outside base (halfOff q) 56 s.mem v.mem ∧
      (∀ w' < 7, w ≤ w' → v.gpr (selAcc w') = BitVec.ofNat 32 (chunkWord q d w')) ∧
      ∀ k < 2 * w, word v.mem base (halfOff q + 4 * k) = BitVec.ofNat 32 (combLimb d (q / 2) (14 * (q % 2) + k)))
    (fun (w : Nat) (v : State) hw ⟨hv, v0, v12, vl, vrd, vwr, vz, rv, ov, gv, lv⟩ => ?_) 7 (Nat.le_refl _) s
    ⟨h.ws, rfl, rfl, rfl, rfl, rfl, rfl, VG.Proof.X25519.Arm.Rest.refl _ _, Outside.refl _ _ _ _,
      fun w' hw' _ => hacc w' hw', fun k hk => absurd hk (by omega_using [])⟩)
    fun v ⟨hv, v0, v12, vl, vrd, vwr, vz, rv, ov, _, lv⟩ => ?_
  · obtain lo := combLimb_lt d (q / 2) (14 * (q % 2) + 2 * w)
    obtain hi := combLimb_lt d (q / 2) (14 * (q % 2) + 2 * w + 1)
    obtain gw := gv w hw (Nat.le_refl _)
    obtain ea : ∀ e, e < 8 →
        State.addr (v.gpr .lr + BitVec.ofNat 32 (8 * w + e)) = off base (halfOff q + 4 * (2 * w) + e) :=
      fun e he => by
        rw [vl, hl, ← v0, BitVec.add_assoc, ← BitVec.ofNat_add,
          show halfOff q + (8 * w + e) = halfOff q + 4 * (2 * w) + e by omega_using [],
          hv.ea (by omega_using [hlo, hw, he])]
    refine wpz_mov (op2_lsl (by decide)) fun v₁ x₁ => wpz_mov (op2_lsr (by decide)) fun v₂ x₂ => ?_
    refine VG.Arm.Steps.wp_str (a := off base (halfOff q + 4 * (2 * w))) (by omega_using [hw])
      (by rw [x₂.other _ (by decide), x₁.other _ (by decide)]; simpa using ea 0 (by decide))
      (by rw [x₂.wr, x₁.wr]; exact hv.write (by omega_using [hlo, hw])) fun v₃ x₃ => ?_
    refine wpz_mov (op2_lsr (by decide)) fun v₄ x₄ => ?_
    refine VG.Arm.Steps.wp_str (a := off base (halfOff q + 4 * (2 * w + 1))) (by omega_using [hw])
      (by rw [x₄.other _ (acc_lr w hw).symm, x₃.gpr, x₂.other _ (by decide), x₁.other _ (by decide)]
          rw [show halfOff q + 4 * (2 * w + 1) = halfOff q + 4 * (2 * w) + 4 by omega_using []]
          exact ea 4 (by decide))
      (by rw [x₄.wr, x₃.wr, x₂.wr, x₁.wr]; exact hv.write (by omega_using [hlo, hw])) fun v₅ x₅ => WP.block_nil ?_
    obtain m5 : v₅.mem = (v.mem.writeW (off base (halfOff q + 4 * (2 * w)))
        (BitVec.ofNat 32 (combLimb d (q / 2) (14 * (q % 2) + 2 * w)))).writeW (off base (halfOff q + 4 * (2 * w + 1)))
        (BitVec.ofNat 32 (combLimb d (q / 2) (14 * (q % 2) + 2 * w + 1))) := by
      rw [x₅.mem, x₄.gpr, x₃.gpr, x₂.other _ (acc_r9 w hw), x₁.other _ (acc_r9 w hw), gw, chunkWord,
        unpack_hi lo hi, x₄.mem, x₃.mem, x₂.gpr, x₁.gpr, gw, chunkWord, unpack_lo lo hi, x₂.mem, x₁.mem]
    obtain r5w : VG.Proof.X25519.Arm.Rest [.r9, selAcc w] v v₅ :=
      (updRest x₁ (List.mem_cons_self ..)).trans ((updRest x₂ (List.mem_cons_self ..)).trans ((mupdRest x₃ _).trans
        ((updRest x₄ (List.mem_cons_of_mem _ (List.mem_singleton_self _))).trans (mupdRest x₅ _))))
    obtain nk := acc_unpack w hw
    obtain o5 : Outside base (halfOff q) 56 v.mem v₅.mem := by
      rw [m5]
      exact (writeW_outside _ _ _ (by omega_using [hlo, hw])).mono (by omega_using []) (by omega_using [hw]) |>.trans
        ((writeW_outside _ _ _ (by omega_using [hlo, hw])).mono (by omega_using []) (by omega_using [hw]))
    refine ⟨hv.of_rest r5w (nk .r0 (by decide)), (r5w.gpr _ (nk .r0 (by decide))).trans v0,
      (r5w.gpr _ (nk .r12 (by decide))).trans v12, (r5w.gpr _ (nk .lr (by decide))).trans vl,
      r5w.rd.trans vrd, r5w.wr.trans vwr, by rw [x₅.z, x₄.z, x₃.z, x₂.z, x₁.z, vz],
      rv.trans (r5w.mono (acc_unpack_sub w hw)), ov.trans o5, fun w' hw' hww => ?_, fun k hk => ?_⟩
    · rw [r5w.gpr _ (by
        intro e; simp only [List.mem_cons, List.not_mem_nil, or_false] at e
        rcases e with e | e
        · exact acc_r9 w' hw' e
        · exact selAcc_ne w' hw' w hw (by omega_using [hww]) e)]
      exact gv w' hw' (by omega_using [hww])
    · rw [m5]
      rcases (by omega_using [hk] : k < 2 * w ∨ k = 2 * w ∨ k = 2 * w + 1) with hk' | rfl | rfl
      · rw [word_write _ base (by omega_using [hlo, hw]) (by omega_using [hlo, hk', hw]),
          ite_eq_right (by omega_using [hk']), word_write _ base (by omega_using [hlo, hw]) (by omega_using [hlo, hk', hw]),
          ite_eq_right (by omega_using [hk'])]
        exact lv k hk'
      · rw [word_write _ base (by omega_using [hlo, hw]) (by omega_using [hlo, hw]), ite_eq_right (by omega_using []),
          word_write _ base (by omega_using [hlo, hw]) (by omega_using [hlo, hw]), ite_eq_left rfl]
      · rw [word_write _ base (by omega_using [hlo, hw]) (by omega_using [hlo, hw]), ite_eq_left rfl, Nat.add_assoc]
  · exact ⟨⟨hv, h.tbl.of_out (by rw [vrd, vwr]) (x := halfOff q) (nx := 56) (y := 0) (ny := 0)
        (fun p hp _ => ov p hp) (by omega_using [hlo]) (by decide) h.apart, h.apart, v12.trans h.r12,
        fun m hm => by
          rw [ov.word (.inr (by omega_using [hlo, hS])) (by omega_using [hS, hm])]; exact h.masks m hm⟩,
      vz, rv, ov, fun k hk => lv k (by omega_using [hk])⟩

/-- **One pass**: chunk `q` of entry `d` into its half slot, and the table pointer moved on. -/
theorem selPass_ok {base : Addr} {T : BitVec 32} {q d : Nat} {s : State} (h : SelCtx base T d q s)
    (hq : q < 4) (hd : d < 16) (hsym : s.syms combSym = T) :
    WP isa (.block selPass) s fun t =>
      SelCtx base T d (q + 1) t ∧ t.z = decide (q + 1 = 4) ∧
      VG.Proof.X25519.Arm.Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9, .r12, .lr] s t ∧
      Outside base (halfOff q) 56 s.mem t.mem ∧
      ∀ k < 14, word t.mem base (halfOff q + 4 * k) = BitVec.ofNat 32 (combLimb d (q / 2) (14 * (q % 2) + k)) := by
  unfold selPass
  rw [List.append_assoc, List.append_assoc, List.map_eq_flatMap]
  -- The accumulators zeroed.
  refine VG.Proof.X25519.Arm.WP.append (WP.mono_syms (wp_range_flatMap (M := isa) (fun (k : Nat) (t : State) =>
      SelCtx base T d q t ∧ t.mem = s.mem ∧ VG.Proof.X25519.Arm.Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7] s t ∧
      ∀ w < 7, w < k → t.gpr (selAcc w) = BitVec.ofNat 32 (accVal q d 0 w))
    (fun (k : Nat) (t : State) hk ⟨ht, tm, rt, gt⟩ => ?_) 7 (Nat.le_refl _) s
    ⟨h, rfl, VG.Proof.X25519.Arm.Rest.refl _ _, fun w _ hw => absurd hw (Nat.not_lt_zero _)⟩)
    fun u hu su => And.intro hu su) fun u ⟨⟨hu, um, ru, gu⟩, su⟩ => ?_
  · refine wp_mov (op2_imm (by decide)) fun t₁ v₁ => WP.block_nil ?_
    obtain rv := v₁.rest (ws := [selAcc k]) (List.mem_singleton_self _)
    refine ⟨ht.of_rest rv v₁.mem (acc_zero_keep k hk), v₁.mem.trans tm, rt.trans (rv.mono (acc_zero k hk)),
      fun w hw hwk => ?_⟩
    by_cases e : w = k
    · subst e; rw [v₁.gpr, accVal, ite_eq_right (Nat.not_lt_zero _)]; rfl
    · rw [v₁.other _ (fun h' => acc_zero_ne w hw k hk e (List.mem_singleton.mpr h'))]
      exact gt w hw (by omega_using [hwk, e])
  -- The candidates.
  refine VG.Proof.X25519.Arm.WP.append (WP.mono_syms (wp_range_flatMap (M := isa) (fun (m : Nat) (t : State) =>
      SelCtx base T d q t ∧ t.mem = s.mem ∧
      VG.Proof.X25519.Arm.Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9, .lr] s t ∧
      ∀ w < 7, t.gpr (selAcc w) = BitVec.ofNat 32 (accVal q d m w))
    (fun (m : Nat) (t : State) hm ⟨ht, tm, rt, gt⟩ => ?_) 16 (Nat.le_refl _) u
    ⟨hu, um, ru.mono (by decide), fun w hw => gu w hw hw⟩) fun v hv sv => And.intro hv sv)
    fun v ⟨⟨hv, vm, rv, gv⟩, sv⟩ => ?_
  · exact WP.mono (selCand_ok ht hq hm gt) fun x ⟨gx, rx, mx⟩ =>
      ⟨ht.of_rest rx mx (by decide), mx.trans tm, rt.trans rx, gx⟩
  -- The next chunk, and where this one goes.
  refine VG.Proof.X25519.Arm.WP.append (selNext_ok hv hq (by rw [sv, su]; exact hsym))
    fun w ⟨hw, wl, wz, rw', wm⟩ => ?_
  -- The unpacking.
  refine WP.mono (selUnpack_ok hw hq wl fun k hk => by
      rw [rw'.gpr _ (acc_next k hk), gv k hk, accVal, ite_eq_left hd])
    fun t ⟨ht, tz, rt, ot, lt⟩ => ⟨ht, by rw [tz, wz], ((rv.mono (by decide)).trans (rw'.mono (by decide))).trans
      (rt.mono (by decide)), by rw [← vm, ← wm]; exact ot, lt⟩

/-- What the passes leave, after the first `q`: the halves below `q` hold the entry's limbs. -/
def Halves (base : Addr) (d q : Nat) (m : Mem) : Prop :=
  ∀ q' < q, ∀ k < 14, word m base (halfOff q' + 4 * k) = BitVec.ofNat 32 (combLimb d (q' / 2) (14 * (q' % 2) + k))

private theorem halfOff_disj : ∀ q < 4, ∀ q' < 4, q' ≠ q →
    halfOff q' + 56 ≤ halfOff q ∨ halfOff q + 56 ≤ halfOff q' := by
  decide

/-- **The passes**: the four chunks of entry `d` into slots 8 and 9. -/
theorem selLoop_ok {base : Addr} {T : BitVec 32} {d : Nat} {s : State} (h : SelCtx base T d 0 s)
    (hd : d < 16) (hsym : s.syms combSym = T) :
    WP isa (.loop (.block selPass) .ne) s fun t =>
      SelCtx base T d 4 t ∧ VG.Proof.X25519.Arm.Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9, .r12, .lr] s t ∧
      Outside base (slot 8) 240 s.mem t.mem ∧ Halves base d 4 t.mem := by
  have h8 : slot 8 = 1088 := rfl
  refine WP.loop (M := isa) (body := .block selPass) (c := .ne)
    (fun n (t : State) => n ≤ 4 ∧ 0 < n ∧ SelCtx base T d (4 - n) t ∧ t.syms combSym = T ∧
      VG.Proof.X25519.Arm.Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9, .r12, .lr] s t ∧
      Outside base (slot 8) 240 s.mem t.mem ∧ Halves base d (4 - n) t.mem) ?_ 4 s
    ⟨Nat.le_refl _, by decide, h, hsym, VG.Proof.X25519.Arm.Rest.refl _ _, Outside.refl _ _ _ _,
      fun q' hq' => absurd hq' (by omega_using [])⟩
  intro n t ⟨hn4, hn0, ht, ty, rt, ot, lt⟩
  obtain hq : 4 - n < 4 := by omega_using [hn0]
  refine WP.mono_syms (selPass_ok ht hq hd ty) fun u ⟨hu, uz, ru, ou, lu⟩ yu => ?_
  simp only [eval, uz]
  obtain hlo := halfOff_lt (4 - n) hq
  obtain hge := halfOff_ge (4 - n) hq
  obtain ou' : Outside base (slot 8) 240 s.mem u.mem :=
    ot.trans (ou.mono (by omega_using [hge, h8]) (by omega_using [hlo, h8]))
  obtain lu' : Halves base d (4 - n + 1) u.mem := fun q' hq' k hk => by
    by_cases e : q' = 4 - n
    · subst e; exact lu k hk
    · rw [ou.word (by
        rcases halfOff_disj (4 - n) hq q' (by omega_using [hq', hn0]) e with h' | h'
        · exact .inl (by omega_using [h', hk])
        · exact .inr (by omega_using [h', hk])) (by omega_using [hk, halfOff_lt q' (by omega_using [hq', hn0])])]
      exact lt q' (by omega_using [hq', e]) k hk
  by_cases e : n = 1
  · subst e
    exact .inl ⟨by simp, hu, rt.trans ru, ou', lu'⟩
  · refine .inr ⟨by simp only [decide_eq_false (by omega_using [e, hn0] : ¬(4 - n + 1 = 4)), Bool.not_false],
      n - 1, by omega_using [hn0], by omega_using [hn4], by omega_using [hn0, e], ?_, by rw [yu]; exact ty,
      rt.trans ru, ou', ?_⟩
    · rw [show 4 - (n - 1) = 4 - n + 1 by omega_using [hn4, hn0]]; exact hu
    · rw [show 4 - (n - 1) = 4 - n + 1 by omega_using [hn4, hn0]]; exact lu'

/-- A slot whose limbs are the digits of a field element holds it. -/
theorem F_digits {m : Mem} {base : Addr} {o : Nat} (x : Spec.X448.Fe)
    (h : ∀ k < 28, limbs m base o k = x.val / 2 ^ (16 * k) % 65536) : F m base o = x := by
  simp only [F, fe]
  rw [valN_congr (g := fun k => x.val / 2 ^ (16 * k) % 65536) h, valN_digits,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide +kernel)), Proof.X448.toFe_self]

private theorem sel_regs (r : Reg) (h : r ∉ workRegs) (h6 : r ≠ .r6) (h9 : r ≠ .r9) :
    r ∉ [Reg.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9, .r12, .lr] := by
  revert h h6 h9; cases r <;> decide

private theorem halves_idx : ∀ c < 2, ∀ j < 28,
    halfOff (2 * c + j / 14) + 4 * (j % 14) = slot (8 + c) + 4 * j ∧ (2 * c + j / 14) / 2 = c ∧
      14 * ((2 * c + j / 14) % 2) + j % 14 = j ∧ 2 * c + j / 14 < 4 := by decide

theorem halves_word {base : Addr} {d : Nat} {m : Mem} (h : Halves base d 4 m) {c j : Nat} (hc : c < 2)
    (hj : j < 28) : word m base (slot (8 + c) + 4 * j) = BitVec.ofNat 32 (combLimb d c j) := by
  obtain ⟨e1, e2, e3, e4⟩ := halves_idx c hc j hj
  have := h _ e4 (j % 14) (Nat.mod_lt _ (by decide))
  rwa [e1, e2, e3] at this

/-- **The selection**: entry `d` of the comb's table into slots 8 and 9, `lr` kept. -/
theorem combSelect_ok {s : State} {base : Addr} {T : BitVec 32} (hs : Scr s base) (hbd : BoundedEnv s.mem base)
    {d : Nat} (hd : d < 16) (h5 : s.gpr .r5 = BitVec.ofNat 32 d) (hT : TblAt s T)
    (hsym : s.syms combSym = T) (apart : (TBL T).Disjoint ⟨base, 8192⟩) :
    WP isa combSelect s fun t => Keep base s t ∧ t.gpr .lr = s.gpr .lr ∧ BoundedEnv t.mem base ∧
      E t.mem base = selEnv d (E s.mem base) := by
  have h8 : slot 8 = 1088 := rfl
  have h9 : slot 9 = 1216 := rfl
  have hS : SELSAVE = 3584 := rfl
  have hM : SELMASK = 3592 := rfl
  have hA : ACC = 3584 := rfl
  obtain hw := Scr.toWs hs
  unfold combSelect
  refine WP.seq ?_
  show WP isa (.block (.str .r9 .r0 SELSAVE :: .str .lr .r0 (SELSAVE + 4) ::
    ((List.range 16).flatMap selMask ++ [.adrSym .r12 combSym]))) s _
  -- `r9` and `lr` saved.
  refine VG.Arm.Steps.wp_str (by omega_using [hS]) (hw.ea (by omega_using [hS])) (hw.write (by omega_using [hS]))
    fun s₁ u₁ => ?_
  obtain hw₁ : Ws s₁ base := hw.of_rest (mupdRest u₁ []) (by decide)
  refine VG.Arm.Steps.wp_str (by omega_using [hS]) (hw₁.ea (by omega_using [hS])) (hw₁.write (by omega_using [hS]))
    fun s₂ u₂ => ?_
  obtain hw₂ : Ws s₂ base := hw₁.of_rest (mupdRest u₂ []) (by decide)
  obtain sv9 : word s₂.mem base SELSAVE = s.gpr .r9 := by
    rw [u₂.mem, word_write_aligned _ _ (by omega_using [hS]) (by omega_using [hS]) (by omega_using [hS])
      (by omega_using [hS]), ite_eq_right (by omega_using []), u₁.mem,
      word_write_aligned _ _ (by omega_using [hS]) (by omega_using [hS]) (by omega_using [hS]) (by omega_using [hS]),
      ite_eq_left rfl]
  obtain svl : word s₂.mem base (SELSAVE + 4) = s.gpr .lr := by
    rw [u₂.mem, word_write_aligned _ _ (by omega_using [hS]) (by omega_using [hS]) (by omega_using [hS])
      (by omega_using [hS]), ite_eq_left rfl, u₁.gpr]
  obtain o₂ : Outside base SELSAVE 8 s.mem s₂.mem := by
    rw [u₂.mem, u₁.mem]
    exact ((writeW_outside _ _ _ (by omega_using [hS])).mono (by omega_using []) (by omega_using [])).trans
      ((writeW_outside _ _ _ (by omega_using [hS])).mono (by omega_using [hS]) (by omega_using [hS]))
  -- The masks.
  rw [WP.block_append_iff]
  refine WP.mono_syms (selMasks_ok hw₂ hd (by rw [u₂.gpr, u₁.gpr]; exact h5)) fun s₃ ⟨r₃, o₃, w₃⟩ sy₃ => ?_
  refine VG.Proof.X25519.Arm.WP.cons (s' := s₃.setReg .r12 (s₃.syms combSym)) rfl (WP.block_nil ?_)
  obtain u₄ := VG.Proof.X25519.Arm.Upd.setReg s₃ .r12 (s₃.syms combSym)
  obtain sy₄ : (s₃.setReg .r12 (s₃.syms combSym)).syms = s₃.syms := rfl
  obtain ys : s₃.syms combSym = T := by rw [sy₃, u₂.syms, u₁.syms]; exact hsym
  generalize s₃.setReg .r12 (s₃.syms combSym) = s₄ at u₄ sy₄ ⊢
  obtain oall : Outside base SELSAVE 72 s.mem s₄.mem := by
    rw [u₄.mem]
    exact (o₂.mono (by omega_using []) (by omega_using [])).trans (o₃.mono (by omega_using [hS, hM])
      (by omega_using [hS, hM]))
  obtain r₄ : VG.Proof.X25519.Arm.Rest [.r9, .r12, .lr] s s₄ :=
    (mupdRest u₁ _).trans ((mupdRest u₂ _).trans ((r₃.mono (by decide)).trans (u₄.rest (by decide))))
  obtain c₄ : SelCtx base T d 0 s₄ :=
    ⟨hw.of_rest r₄ (by decide), hT.of_out (x := SELSAVE) (nx := 72) (y := SELSAVE) (ny := 72)
      (by rw [r₄.rd, r₄.wr]) (fun p hp _ => oall p hp) (by omega_using [hS]) (by omega_using [hS]) apart, apart,
      by rw [u₄.gpr, ys]; exact (BitVec.add_zero T).symm, fun m hm => by rw [u₄.mem]; exact w₃ m hm⟩
  -- The passes.
  refine WP.seq (WP.mono (selLoop_ok c₄ hd (by rw [sy₄]; exact ys)) fun s₅ ⟨c₅, r₅, o₅, hv₅⟩ => ?_)
  -- `r9` and `lr` restored, `r6` its mask again.
  refine wp_ldr (by omega_using [hS]) (c₅.ws.ea (by omega_using [hS])) (c₅.ws.read (by omega_using [hS]))
    fun s₆ u₆ => ?_
  obtain hw₆ := c₅.ws.of_rest (u₆.rest (ws := [.r9]) (by decide)) (by decide)
  refine wp_ldr (by omega_using [hS]) (hw₆.ea (by omega_using [hS])) (hw₆.read (by omega_using [hS]))
    fun s₇ u₇ => ?_
  refine wp_movw fun t u₈ => WP.block_nil ?_
  obtain rt : VG.Proof.X25519.Arm.Rest [.r9, .lr, .r6] s₅ t :=
    (u₆.rest (by decide)).trans ((u₇.rest (by decide)).trans (u₈.rest (by decide)))
  obtain mt : t.mem = s₅.mem := by rw [u₈.mem, u₇.mem, u₆.mem]
  obtain w5 : ∀ e, e ≤ 4 → word s₅.mem base (SELSAVE + e) = word s₂.mem base (SELSAVE + e) := fun e he => by
    rw [o₅.word (.inr (by omega_using [hS, h8])) (by omega_using [hS, he]), u₄.mem,
      o₃.word (.inl (by omega_using [hS, hM, he])) (by omega_using [hS, he])]
  obtain all : VG.Proof.X25519.Arm.Rest [.r1, .r2, .r3, .r4, .r5, .r6, .r7, .r9, .r12, .lr] s t :=
    (r₄.mono (by decide)).trans (r₅.trans (rt.mono (by decide)))
  obtain lrt : t.gpr .lr = s.gpr .lr := by
    rw [u₈.other _ (by decide), u₇.gpr, u₆.mem, ← svl, ← w5 4 (by decide)]
  obtain lx : ∀ c < 2, ∀ j < 28, limbs t.mem base (slot (8 + c)) j =
      (if c = 0 then (Impl.Ed448.Comb.entry d).1 else (Impl.Ed448.Comb.entry d).2).val / 2 ^ (16 * j) % 65536 :=
    fun c hc j hj => by
      change (word t.mem base (slot (8 + c) + 4 * j)).toNat = _
      rw [mt, halves_word hv₅ hc hj, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (combLimb_lt _ _ _) (by decide))]
      rcases (by omega_using [hc] : c = 0 ∨ c = 1) with rfl | rfl <;> rfl
  obtain other : ∀ i : Index, i ≠ 8 → i ≠ 9 → ∀ j < 28,
      limbs t.mem base (slot i.val) j = limbs s.mem base (slot i.val) j := fun i h8' h9' j hj => by
    have e8 := slot_sep h8'
    have e9 := slot_sep h9'
    have hi := slot_bound i
    change slot i.val + 112 ≤ 3584 at hi
    rw [mt, o₅.limbs (by change slot i.val + 112 ≤ slot 8 ∨ slot 8 + 112 ≤ slot i.val at e8
                         change slot i.val + 112 ≤ slot 9 ∨ slot 9 + 112 ≤ slot i.val at e9
                         omega_using [e8, e9, h8, h9]) (by omega_using [hi]) hj]
    exact oall.limbs (.inl (by omega_using [hi, hS])) (by omega_using [hi]) hj
  refine ⟨⟨⟨fun r hr => ?_, all.rd, all.wr⟩, fun p h1 h2 => ?_⟩, lrt, fun i j hj => ?_, ?_⟩
  · by_cases h6 : r = .r6
    · subst h6; rw [u₈.gpr, hs.mask]; decide
    · by_cases h9' : r = .r9
      · subst h9'
        rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, ← sv9]
        have := w5 0 (by decide)
        rw [Nat.add_zero] at this
        exact this
      · exact all.gpr r (sel_regs r hr h6 h9')
  · rw [mt, o₅ p (by omega_using [h1, h8]), oall p (by omega_using [h2, hS, hA])]
  · by_cases i8 : i = 8
    · subst i8; change limbs t.mem base (slot (8 + 0)) j < radix; rw [lx 0 (by decide) j hj]
      exact Nat.mod_lt _ (by decide)
    · by_cases i9 : i = 9
      · subst i9; change limbs t.mem base (slot (8 + 1)) j < radix; rw [lx 1 (by decide) j hj]
        exact Nat.mod_lt _ (by decide)
      · rw [other i i8 i9 j hj]; exact hbd i j hj
  · funext i
    by_cases i9 : i = 9
    · subst i9; rw [selEnv, Fun.update_self]; exact F_digits _ (lx 1 (by decide))
    · rw [selEnv, Fun.update_of_ne i9]
      by_cases i8 : i = 8
      · subst i8; rw [Fun.update_self]; exact F_digits _ (lx 0 (by decide))
      · rw [Fun.update_of_ne i8]
        exact congrArg Proof.X448.toFe (valN_congr (other i i8 i9))

/-- The shared selector, called. -/
theorem combSelectCall_ok {s : State} {base : Addr} {T : BitVec 32} (hs : Scr s base)
    (hbd : BoundedEnv s.mem base) {d : Nat} (hd : d < 16) (h5 : s.gpr .r5 = BitVec.ofNat 32 d) (hT : TblAt s T)
    (hsym : s.syms combSym = T) (apart : (TBL T).Disjoint ⟨base, 8192⟩) :
    WP isa combSelectCall s fun t => Keep base s t ∧ BoundedEnv t.mem base ∧
      E t.mem base = selEnv d (E s.mem base) := by
  have ce : Keeps workRegs s s.callEntry := ⟨fun r hr => State.callEntry_gpr _ (by
    revert hr; cases r <;> decide), rfl, rfl⟩
  obtain ⟨tr, t, he, hk, lr, hb, hv⟩ := combSelect_ok (hs.of_keeps ce (by decide)) hbd hd
    ((State.callEntry_gpr s (by decide)).trans h5) ⟨hT.fit, hT.rd, hT.words⟩ hsym apart
  refine ⟨_, t, Exec.call (call_callEntry s) he ?_, ⟨ce.trans hk.regs, hk.mem⟩, hb, hv⟩
  simp only [isa, VG.Arm.ret, lr, ite_true]

/-! ## One row -/

/-- The loop's invariant, after the rows above `n`. -/
structure CombInv (base : Addr) (k : Nat) (s₀ s : State) (n : Nat) : Prop where
  scr : Scr s base
  bounded : BoundedEnv s.mem base
  regs : Keeps (.r11 :: workRegs) s₀ s
  r11 : s.gpr .r11 = BitVec.ofNat 32 n
  mem : Outside2 base 64 2816 ACC 512 s₀.mem s.mem
  r : pt (E s.mem base) 0 1 2 = comb k (114 - n)
  one : E s.mem base 10 = 1
  d : E s.mem base 11 = Spec.Ed448.d
  syms : s.syms = s₀.syms

theorem combStep_ok {s₀ s : State} {base : Addr} {k n : Nat} {T : BitVec 32} (hn : n < 114)
    (hbits : ∀ t < 456, s₀.mem (off base (BITS + t)) = BitVec.ofNat 8 ((k >>> t) &&& 1))
    (hT : TblAt s₀ T) (hsym : s₀.syms combSym = T) (apart : (TBL T).Disjoint ⟨base, 8192⟩)
    (hi : CombInv base k s₀ s (n + 1)) :
    WP isa (combStep fv) s fun t => CombInv base k s₀ t n ∧ t.z = decide (n = 0) := by
  suffices H : WP isa (combStep fv) s fun t => t.syms = s.syms → CombInv base k s₀ t n ∧ t.z = decide (n = 0) from
    WP.mono_syms H fun t k hs => k hs
  have hs := hi.scr
  have hB : BITS = 3072 := rfl
  have hA : ACC = 3584 := rfl
  unfold combStep
  refine WP.seq (WP.mono_syms (decR11_ok hi.r11) fun s₁ ⟨b₁, g₁, m₁, rd₁, wr₁⟩ sy₁ => ?_)
  obtain K₁ : Keeps [.r11] s s₁ := ⟨fun r hr => g₁ r (fun h => hr (by simp [h])), rd₁, wr₁⟩
  obtain hs₁ := hs.of_keeps K₁ (by decide)
  rw [← doubleFields_impl]
  refine WP.seq (WP.mono_syms (ops_ok hs₁ (m₁ ▸ hi.bounded) doubleFields) fun s₂ ⟨k₂, bb₂, e₂⟩ sy₂ => ?_)
  obtain hs₂ := k₂.scr hs₁
  obtain b₂ : s₂.gpr .r11 = BitVec.ofNat 32 n := by rw [k₂.regs.1 _ (by decide), b₁]
  obtain bits₂ : ∀ t < 456, s₂.mem (off base (BITS + t)) = BitVec.ofNat 8 ((k >>> t) &&& 1) := fun t ht => by
    rw [k₂.mem _ (by rw [ofs_off' base (by omega_using [ht, hB])]; omega_using [hB])
      (by rw [ofs_off' base (by omega_using [ht, hB])]; omega_using [ht, hB, hA]), m₁,
      hi.mem _ (by rw [ofs_off' base (by omega_using [ht, hB])]; omega_using [hB])
        (by rw [ofs_off' base (by omega_using [ht, hB])]; omega_using [ht, hB, hA])]
    exact hbits t ht
  refine WP.seq (WP.mono_syms (combDigit_ok hs₂ hn b₂ bits₂) fun s₃ ⟨d₃, k₃, m₃⟩ sy₃ => ?_)
  obtain hs₃ := hs₂.of_keeps k₃ (by decide)
  obtain T₃ : TblAt s₃ T := hT.of_out (x := 64) (nx := 2816) (y := ACC) (ny := 512)
    (by rw [k₃.2.1, k₃.2.2, k₂.regs.2.1, k₂.regs.2.2, rd₁, wr₁, hi.regs.2.1, hi.regs.2.2])
    (by rw [m₃]; exact hi.mem.trans ((by rw [m₁]; exact Outside2.refl _ _ _ _ _ _ : Outside2 base 64 2816 ACC 512 s.mem s₁.mem).trans k₂.mem))
    (by decide) (by omega_using [hA]) apart
  refine WP.seq (WP.mono (combSelectCall_ok hs₃ (m₃ ▸ bb₂) (combDigit_lt k n) d₃ T₃
    (by rw [sy₃, sy₂, sy₁, hi.syms]; exact hsym) apart) fun s₄ ⟨k₄, bb₄, e₄⟩ => ?_)
  obtain hs₄ := k₄.scr hs₃
  rw [← addTake_impl]
  refine WP.seq (WP.mono (ops_ok hs₄ bb₄ (addFields ++ takeFields)) fun s₅ ⟨k₅, bb₅, e₅⟩ => ?_)
  refine wp_cmp (op2_imm (by decide)) fun t vt hz => WP.block_nil ?_
  obtain K₃ : Keep base s₂ s₃ := ⟨k₃.mono (by decide), by rw [m₃]; exact Outside2.refl _ _ _ _ _ _⟩
  obtain core := k₂.trans (K₃.trans (k₄.trans k₅))
  obtain b₅ : s₅.gpr .r11 = BitVec.ofNat 32 n := by rw [core.regs.1 _ (by decide), b₁]
  obtain ee : E t.mem base = rowEnv (combDigit k n) (E s.mem base) := by
    rw [vt.mem, e₅, e₄, m₃, e₂, m₁]; rfl
  intro hsy
  refine ⟨⟨(core.scr hs₁).of_keeps (rest_keeps (vt.rest [])) (by decide), vt.mem ▸ bb₅, ?_, ?_, ?_, ?_, ?_, ?_,
    hsy.trans hi.syms⟩, ?_⟩
  · refine hi.regs.trans ⟨fun r hr => ?_, ?_, ?_⟩
    · rw [vt.gpr, core.regs.1 r (fun h => hr (List.mem_cons_of_mem _ h)), g₁ r (fun h => hr (by simp [h]))]
    · rw [vt.rd, core.regs.2.1, rd₁]
    · rw [vt.wr, core.regs.2.2, wr₁]
  · rw [vt.gpr, b₅]
  · refine hi.mem.trans ?_
    intro p hp hq
    rw [vt.mem, core.mem p hp hq, m₁]
  · rw [ee, rowEnv_r _ _ _ hi.one hi.d, hi.r, comb_row k hn]
  · rw [ee, rowEnv_one]; exact hi.one
  · rw [ee, rowEnv_d]; exact hi.d
  · rw [hz, b₅]
    change (BitVec.ofNat 32 n - BitVec.ofNat 32 0 == 0) = _
    rw [BitVec.sub_zero]
    exact VG.Proof.X25519.Arm.ofNat_beq_zero (by omega_using [hn])

theorem combLoop_ok {s₀ s : State} {base : Addr} {k : Nat} {T : BitVec 32}
    (hbits : ∀ t < 456, s₀.mem (off base (BITS + t)) = BitVec.ofNat 8 ((k >>> t) &&& 1))
    (hT : TblAt s₀ T) (hsym : s₀.syms combSym = T) (apart : (TBL T).Disjoint ⟨base, 8192⟩)
    (hi : ∀ s', s'.gpr .r11 = BitVec.ofNat 32 114 → (∀ r, r ≠ .r11 → s'.gpr r = s.gpr r) →
      s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → s'.syms = s.syms → CombInv base k s₀ s' 114) :
    WP isa (combLoop fv) s fun s' => CombInv base k s₀ s' 0 := by
  unfold combLoop
  refine WP.seq (WP.mono_syms (setCounter_ok s 114 (by decide)) fun s' ⟨h1, h2, h3, h4, h5⟩ h6 => ?_)
  refine WP.loop (M := isa) (body := combStep fv) (c := .ne) (Q := fun s' => CombInv base k s₀ s' 0)
    (fun m (s : State) => 1 ≤ m ∧ m ≤ 114 ∧ CombInv base k s₀ s m) ?_ 114 s'
    ⟨by decide, by decide, hi s' h1 h2 h3 h4 h5 h6⟩
  intro m s ⟨h1, h2, hi⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega_using [h1]⟩
  refine WP.mono (combStep_ok (by omega_using [h2]) hbits hT hsym apart hi) fun s' ⟨hi', hz⟩ => ?_
  simp only [eval, hz]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact .inl ⟨rfl, hi'⟩
  · refine .inr ⟨by simp only [decide_eq_false (by omega_using [hm] : ¬m = 0), Bool.not_false], m, by omega_using [],
      by omega_using [hm], by omega_using [h2], hi'⟩

end VG.Proof.Ed448.Arm
