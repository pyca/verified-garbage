module

public import VerifiedGarbage.Proof.Curve448.AArch64.Fast.Sqr
public import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
public import VerifiedGarbage.Impl.X448.AArch64.Field56
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
public import VerifiedGarbage.Proof.X448.AArch64.Fast.Chain
public import VerifiedGarbage.Proof.Framework.AArch64.StoreFrame
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved

/-! ### `Ed448.AArch64.Point56.MulCall`, which only this module used -/

section

/-! ### `Ed448.AArch64.Point56.MulFn`, which only this module used -/

section

/-!
# Curve448's field product on AArch64, as a function

Untrusted: everything here is checked by Lean. `mulFn_ok`: from the arguments of
`vg_gf448_r56_mul` (`ws` in `x0`, the byte offsets `o`, `a`, `b` in `x1`–`x3`), the function
sets the operands' pointers (`ws + a` in `x10`, `ws + b` in `x30`, `ws + o` in `x1`), `ws` in
`x3` and the mask in `x12`, and runs `vg_x448`'s product with its operands addressed by the
pointers (`mulAt_ok`, `Proof/Curve448/AArch64/Fast/Sqr.lean`): the result's limbs, and only the
result's 64 bytes and the operand sums' (`KA`) written. The callee-saved registers it changes
(and the return address, which holds the second operand's pointer while it runs) are kept in
lanes of `v21`–`v25` (`insOf_ok`, `umovOf_ok`), which the product does not write. `sqrFn_ok`:
`vg_gf448_r56_sqr` squares the element at offset `x2` `x3` times into the one at `x1` (`sqrLoop_ok`),
and writes only the result and the products' coefficients.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Point56

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Impl.Curve448.AArch64.Fast (KA mulAt sqrAt)
open VG.Impl.X448.AArch64 (ACC)
open VG.Proof.X448.AArch64 (Scr Keeps Outside2 limbs off)
open VG.Proof.X448.AArch64 (FieldMem)
open VG.Proof.X448 (toFe)
open VG.Proof.X448.Wide (valN)
open VG.Proof.Curve448.AArch64.Fast (Ib Mb prodOut clob PtrOk mulAt_ok sqrAt_ok)
open VG.Proof.Ed25519.AArch64 (read_x)

/-- The registers `vg_gf448_r56_mul` may change and not restore: the product's (`clob`), the
result's pointer `x1`, and `x3` and `x12`, which it leaves as `ws` and the mask. -/
def mulClob : List Reg := .x1 :: .x3 :: .x12 :: clob

/-- What `vg_gf448_r56_mul` starts from: `ws` in `x0`, writable for its 8192 bytes, without
wrapping, the elements at the offsets in `x1`–`x3` below the products' coefficients, the result
not overlapping the second operand, and the operands' limbs below `Ib`. -/
structure MulPre (s : State) : Prop where
  wr : (⟨s.gpr .x0, 8192⟩ : Region) ∈ s.wr
  nowrap : (s.gpr .x0).toNat + 8192 ≤ 2 ^ 64
  o : (s.gpr .x1).toNat + 64 ≤ ACC
  a : (s.gpr .x2).toNat + 64 ≤ ACC
  b : (s.gpr .x3).toNat + 64 ≤ ACC
  ob : (s.gpr .x1).toNat + 64 ≤ (s.gpr .x3).toNat ∨ (s.gpr .x3).toNat + 64 ≤ (s.gpr .x1).toNat
  fa : ∀ i < 8, limbs s.mem (s.gpr .x0) (s.gpr .x2).toNat i < Ib
  fb : ∀ i < 8, limbs s.mem (s.gpr .x0) (s.gpr .x3).toNat i < Ib

/-- What `vg_gf448_r56_mul` ends in, from `s`: every register outside `mulClob`, or kept,
restored, `ws` in `x3` and the mask in `x12`; the product's limbs at `o`; and every byte but the
result's and the operand sums' kept. -/
abbrev MulPost (s u : State) : Prop :=
  (∀ r, (r ∉ mulClob ∨ r ∈ Point56.mulKept.map Prod.fst) → u.gpr r = s.gpr r) ∧
    u.gpr .x3 = s.gpr .x0 ∧ u.gpr .x12 = 0x0fffffff ∧ u.rd = s.rd ∧ u.wr = s.wr ∧ u.sp = s.sp ∧
    (∀ i < 8, limbs u.mem (s.gpr .x0) (s.gpr .x1).toNat i =
      prodOut (limbs s.mem (s.gpr .x0) (s.gpr .x2).toNat)
        (limbs s.mem (s.gpr .x0) (s.gpr .x3).toNat) i) ∧
    Outside2 (s.gpr .x0) (s.gpr .x1).toNat 64 KA 64 s.mem u.mem

/-! ## The product and the square, through pointers -/

open VG.AArch64.CallLink (Leaf)

/-- The mask. -/
theorem mask_ok (s : State) :
    WP isa (.block Point56.mask) s fun t => t.gpr .x12 = 0x0fffffff ∧
      (∀ r, r ≠ .x12 → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.of_runBlock
  simp only [Point56.mask, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
    Nat.reduceMul, Nat.reduceLT, ite_true, RegUpd.gpr_write, BitVec.setWidth_eq,
    Option.some.injEq, exists_eq_left']
  refine ⟨by decide, fun r h => ?_, rfl, rfl, rfl⟩
  simp only [h, ite_false]

theorem prodFn_leaf : Leaf [] Point56.prodFn := by
  constructor <;> decide +kernel

theorem squareFn_leaf : Leaf [.x12] Point56.squareFn := by
  constructor <;> decide +kernel

theorem callEntry_scr {s : State} {base : Addr} {m : BitVec 64} (hs : Scr s base m) :
    Scr s.callEntry base m :=
  ⟨by rw [State.callEntry_gpr _ (by decide)]; exact hs.x3,
    by rw [State.callEntry_gpr _ (by decide)]; exact hs.mask, hs.wr, hs.nowrap⟩

/-- What a call keeps from what its code keeps: not `x30`, nor (in `clob`) `x16` and `x17`. -/
theorem keeps_callEntry {rs : List Reg} {s t : State} (h : Keeps rs s.callEntry t)
    (h16 : .x16 ∈ rs) (h17 : .x17 ∈ rs) (h30 : .x30 ∈ rs) : Keeps rs s t := by
  refine ⟨fun r hr => ?_, h.2.1, h.2.2⟩
  rw [h.1 r hr, State.callEntry_gpr _ (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun e => hr (e ▸ h16), fun e => hr (e ▸ h17), fun e => hr (e ▸ h30)⟩)]

/-- **A call of `vg_gf448_r56_prod`.** -/
theorem prodCall_ok {s : State} {base : Addr} {m : BitVec 64} (hs : Scr s base m) {a b o : Nat}
    (hpa : PtrOk s base .x10 0 a) (hpb : PtrOk s base .x12 0 b) (hpo : PtrOk s base .x1 0 o)
    (ho : o + 64 ≤ ACC) (hb : b + 64 ≤ ACC) (hob : o + 64 ≤ b ∨ b + 64 ≤ o)
    (fa : ∀ i < 8, limbs s.mem base a i < Ib) (fb : ∀ i < 8, limbs s.mem base b i < Ib) :
    WP isa Point56.prodCall s fun t =>
      ((∀ i < 8, limbs t.mem base o i = prodOut (limbs s.mem base a) (limbs s.mem base b) i) ∧
        Outside2 base o 64 KA 64 s.mem t.mem) ∧ Keeps (.x12 :: .x30 :: clob) s t ∧
      t.gpr .x12 = 0x0fffffff := by
  refine WP.mono (VG.AArch64.CallLink.WP.callLeaf prodFn_leaf (Q := fun t =>
    ((∀ i < 8, limbs t.mem base o i = prodOut (limbs s.mem base a) (limbs s.mem base b) i) ∧
      Outside2 base o 64 KA 64 s.mem t.mem) ∧ Keeps (.x12 :: .x30 :: clob) s.callEntry t ∧
      t.gpr .x12 = 0x0fffffff) ?_)
    fun t ⟨⟨h1, h2, h3⟩, _⟩ => ⟨h1, keeps_callEntry h2 (by decide) (by decide) (by decide), h3⟩
  rw [Point56.prodFn, WP.block_append_iff]
  have hk : ∀ r ∈ [Reg.x10, .x12, .x1], s.callEntry.gpr r = s.gpr r := fun r hr =>
    State.callEntry_gpr _ (by revert hr; revert r; decide)
  refine WP.mono (mulAt_ok (callEntry_scr hs) (hpa.keep (hk _ (by decide))) (hpb.keep (hk _ (by decide)))
    (hpo.keep (hk _ (by decide))) (by decide) (by decide) (by decide) ho hb hob fa fb)
    fun t ⟨tl, tm, tk⟩ => ?_
  refine WP.mono (mask_ok t) fun u ⟨u12, ug, um, ur, uw⟩ => ?_
  refine ⟨⟨by rw [um]; exact tl, by rw [um]; exact tm⟩, ⟨fun r hr => ?_, by rw [ur]; exact tk.2.1,
    by rw [uw]; exact tk.2.2⟩, u12⟩
  simp only [List.mem_cons, not_or] at hr
  rw [ug r hr.1, tk.1 r (by simpa only [List.mem_cons, not_or] using hr.2.2)]

/-- **A call of `vg_gf448_r56_square`.** -/
theorem squareCall_ok {s : State} {base : Addr} {m : BitVec 64} (hs : Scr s base m) {a o : Nat}
    (hpa : PtrOk s base .x10 0 a) (hpo : PtrOk s base .x1 0 o)
    (ho : o + 64 ≤ ACC) (fa : ∀ i < 8, limbs s.mem base a i < Ib) :
    WP isa Point56.squareCall s fun t =>
      (∀ i < 8, limbs t.mem base o i = prodOut (limbs s.mem base a) (limbs s.mem base a) i) ∧
      FieldMem base o s.mem t.mem ∧ Keeps (.x30 :: clob) s t := by
  refine WP.mono (VG.AArch64.CallLink.WP.callLeaf squareFn_leaf (Q := fun t =>
    (∀ i < 8, limbs t.mem base o i = prodOut (limbs s.mem base a) (limbs s.mem base a) i) ∧
      FieldMem base o s.mem t.mem ∧ Keeps (.x30 :: clob) s.callEntry t) ?_)
    fun t ⟨⟨h1, h2, h3⟩, _⟩ => ⟨h1, h2, keeps_callEntry h3 (by decide) (by decide) (by decide)⟩
  have hk : ∀ r ∈ [Reg.x10, .x1], s.callEntry.gpr r = s.gpr r := fun r hr =>
    State.callEntry_gpr _ (by revert hr; revert r; decide)
  refine WP.mono (sqrAt_ok (callEntry_scr hs) (hpa.keep (hk _ (by decide))) (hpo.keep (hk _ (by decide)))
    (by decide) (by decide) ho fa) fun t ⟨tl, tm, tk⟩ =>
      ⟨tl, tm, tk.mono fun r h => List.mem_cons_of_mem _ h⟩

/-- The pointers, and `ws` in `x3`. -/
theorem mulSetup_ok (s : State) :
    WP isa (.block Point56.mulSetup) s fun t =>
      t.gpr .x10 = s.gpr .x0 + s.gpr .x2 ∧ t.gpr .x12 = s.gpr .x0 + s.gpr .x3 ∧
      t.gpr .x1 = s.gpr .x0 + s.gpr .x1 ∧ t.gpr .x3 = s.gpr .x0 ∧
      (∀ r, r ∉ [.x10, .x1, .x3, .x12] → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  apply WP.of_runBlock
  simp only [Point56.mulSetup, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
    show (0 : Nat) < 4096 from by decide, ite_true,
    RegUpd.gpr_write, BitVec.setWidth_eq, BitVec.add_zero, ite_false, reduceCtorEq,
    Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, trivial, trivial, fun r hr => ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_false]

/-- A pointer `ws + x` to the element at offset `x` of the working space. -/
theorem ptrOk_of {s : State} {ws x : Addr} {r : Reg} (hr : s.gpr r = ws + x)
    (hx : x.toNat + 64 ≤ 8192) : PtrOk s ws r 0 x.toNat := by
  refine ⟨fun e => ?_, rfl, by decide, hx⟩
  rw [hr, Nat.zero_add]
  apply BitVec.eq_of_toNat_eq
  simp only [off, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega_using []

theorem mulKept_lanes : ∀ k ∈ Point56.mulKept, k.2.2 < 2 := by decide
theorem mulKept_nodup_lanes : (Point56.mulKept.map fun k => (k.2.1, k.2.2)).Nodup := by decide
theorem mulKept_nodup : (Point56.mulKept.map Prod.fst).Nodup := by decide

/-- The product writes no vector register. -/
theorem prodCall_noV' : Point56.prodCall.allInstrs (fun i => vdstOf i == none) = true := by
  decide +kernel

theorem prodCall_noV : ∀ i ∈ instrs Point56.prodCall, vdstOf i = none := fun i hi => by
  have h := prodCall_noV'
  rw [Code.allInstrs_eq] at h
  simpa using List.all_eq_true.mp h i hi

/-- **`vg_gf448_r56_mul`**, from its arguments. -/
theorem mulFn_ok {s : State} (h : MulPre s) : WP isa Point56.mulFn s fun u => MulPost s u := by
  unfold Point56.mulFn
  rw [WP.seq_iff, WP.block_append_iff]
  refine WP.mono (insOf_ok Point56.mulKept s mulKept_lanes mulKept_nodup_lanes)
    fun s₀ ⟨hg, hm, hr, hw, hsp, hls, _⟩ => ?_
  refine WP.mono (mulSetup_ok s₀) fun s₁ ⟨g10, g12, g1, g3, gk, gm, gr, gw, gsp, gv⟩ => ?_
  rw [hg] at g10 g12 g1 g3 gk
  have hs : Scr s₁ (s.gpr .x0) (s₁.gpr .x12) := ⟨g3, rfl, by rw [gw, hw]; exact h.wr, h.nowrap⟩
  have hA : ACC = 3584 := rfl
  have pa : PtrOk s₁ (s.gpr .x0) .x10 0 (s.gpr .x2).toNat := ptrOk_of g10 (by have := h.a; omega_using [hA, this])
  have pb : PtrOk s₁ (s.gpr .x0) .x12 0 (s.gpr .x3).toNat := ptrOk_of g12 (by have := h.b; omega_using [hA, this])
  have po : PtrOk s₁ (s.gpr .x0) .x1 0 (s.gpr .x1).toNat := ptrOk_of g1 (by have := h.o; omega_using [hA, this])
  have fa : ∀ i < 8, limbs s₁.mem (s.gpr .x0) (s.gpr .x2).toNat i < Ib := by
    rw [gm, hm]; exact h.fa
  have fb : ∀ i < 8, limbs s₁.mem (s.gpr .x0) (s.gpr .x3).toNat i < Ib := by
    rw [gm, hm]; exact h.fb
  rw [WP.seq_iff]
  obtain ⟨tb, t, he, ⟨tv, tm⟩, tk, t12⟩ := prodCall_ok hs pa pb po h.o h.b h.ob fa fb
  refine ⟨tb, t, he, ?_⟩
  have tl : ∀ k ∈ Point56.mulKept, laneOf t k.2.1 k.2.2 = s.gpr k.1 := fun k hk' => by
    have hv' : ∀ i ∈ instrs Point56.prodCall,
        vclobbers i k.2.1 = false := fun i hi => vclobbers_of_none (prodCall_noV i hi) _
    rw [laneOf, Exec.vec hv' he, gv, ← laneOf, hls k hk']
  refine WP.mono (umovOf_ok Point56.mulKept t mulKept_lanes mulKept_nodup)
    fun u ⟨um, ur, uw, usp, uls, uoth⟩ => ?_
  have kept3 : .x3 ∉ Point56.mulKept.map Prod.fst := by decide
  have kept12 : .x12 ∉ Point56.mulKept.map Prod.fst := by decide
  refine ⟨fun r hr' => ?_, by rw [uoth _ kept3, tk.1 _ (by decide), g3],
    by rw [uoth _ kept12, t12], by rw [ur, tk.2.1, gr, hr],
    by rw [uw, tk.2.2, gw, hw], by rw [usp, Exec.sp he, gsp, hsp], ?_, ?_⟩
  · by_cases hm' : r ∈ Point56.mulKept.map Prod.fst
    · obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hm'
      rw [uls k hk', tl k hk']
    · have hr'' := hr'.resolve_right hm'
      simp only [mulClob, List.mem_cons, not_or] at hr''
      obtain ⟨h1, h3, h12, hc⟩ := hr''
      have h10 : r ≠ .x10 := fun e => hc (by rw [e]; decide)
      have h30 : r ≠ .x30 := fun e => hm' (by rw [e]; decide)
      rw [uoth r hm', tk.1 r (by simp only [List.mem_cons, not_or]; exact ⟨h12, h30, hc⟩), gk r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨h10, h1, h3, h12⟩)]
  · intro i hi
    rw [um, tv i hi, gm, hm]
  · rw [um, ← hm, ← gm]; exact tm

/-! ## The squares -/

/-- What `vg_gf448_r56_sqr` starts from: `ws` in `x0`, writable for its 8192 bytes, without
wrapping, the elements at the offsets in `x1` and `x2` below the products' coefficients, the
operand's limbs below `Ib`, and the number of squares in `x3`. -/
structure SqrPre (s : State) : Prop where
  wr : (⟨s.gpr .x0, 8192⟩ : Region) ∈ s.wr
  nowrap : (s.gpr .x0).toNat + 8192 ≤ 2 ^ 64
  o : (s.gpr .x1).toNat + 64 ≤ ACC
  a : (s.gpr .x2).toNat + 64 ≤ ACC
  fa : ∀ i < 8, limbs s.mem (s.gpr .x0) (s.gpr .x2).toNat i < Ib
  n1 : 1 ≤ (s.gpr .x3).toNat
  n : (s.gpr .x3).toNat < 2 ^ 16

/-- The pointers, the counter, and `ws` in `x3`. -/
theorem sqrSetup_ok (s : State) :
    WP isa (.block Point56.sqrSetup) s fun t =>
      t.gpr .x10 = s.gpr .x0 + s.gpr .x2 ∧ t.gpr .x12 = s.gpr .x3 ∧
      t.gpr .x1 = s.gpr .x0 + s.gpr .x1 ∧ t.gpr .x3 = s.gpr .x0 ∧
      (∀ r, r ∉ [.x10, .x1, .x3, .x12] → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  apply WP.of_runBlock
  simp only [Point56.sqrSetup, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
    show (0 : Nat) < 4096 from by decide, ite_true,
    RegUpd.gpr_write, BitVec.setWidth_eq, BitVec.add_zero, ite_false, reduceCtorEq,
    Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, trivial, trivial, fun r hr => ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_false]

/-- The operand's pointer becomes the result's. -/
theorem movPtr_ok (s : State) :
    WP isa (.block [.addImm .x .x10 .x1 0]) s fun t => t.gpr .x10 = s.gpr .x1 ∧
      (∀ r, r ≠ .x10 → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
    show (0 : Nat) < 4096 from by decide, ite_true, RegUpd.gpr_write_self, BitVec.setWidth_eq,
    BitVec.add_zero, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, fun r hr => RegUpd.gpr_write_of_ne _ _ _ hr, rfl, rfl, rfl⟩

/-- The squares' result from memory `m` in `m'`: the operand squared `n` times, bounded as a
product is. -/
def SqrLimbs (m m' : Mem) (base : Addr) (o a n : Nat) : Prop :=
  (∀ i < 8, limbs m' base o i < Mb) ∧ toFe (valN (limbs m' base o) 8) =
    VG.Proof.X448.sqn (toFe (valN (limbs m base a) 8)) n

theorem sqrEnd_split : (.block [.addImm .x .x10 .x1 0, .subImm .x .x12 .x12 1] : Prog isa) =
    .block (([.addImm .x .x10 .x1 0] : List Instr) ++ ([.subImm .x .x12 .x12 1] : List Instr)) := rfl

/-- **The loop**: `n` squares. -/
theorem sqrLoop_ok {s : State} {base : Addr} {m₀ : BitVec 64} (hs : Scr s base m₀) {o a n : Nat} (hn : 1 ≤ n)
    (hn' : n < 2 ^ 16) (hc : s.gpr .x12 = BitVec.ofNat 64 n)
    (ha : PtrOk s base .x10 0 a) (ho : PtrOk s base .x1 0 o) (ho' : o + 64 ≤ ACC)
    (fa : ∀ i < 8, limbs s.mem base a i < Ib) :
    WP isa (.loop Point56.sqrStep (.nonzero .x .x12)) s fun t =>
      SqrLimbs s.mem t.mem base o a n ∧ FieldMem base o s.mem t.mem ∧
        Keeps (.x12 :: .x30 :: clob) s t := by
  let inv := fun m (u : State) => 1 ≤ m ∧ m ≤ n ∧ u.gpr .x12 = BitVec.ofNat 64 m ∧
    Keeps (.x12 :: .x30 :: clob) s u ∧ FieldMem base o s.mem u.mem ∧
    ∃ a', PtrOk u base .x10 0 a' ∧ (∀ i < 8, limbs u.mem base a' i < Ib) ∧
      toFe (valN (limbs u.mem base a') 8) =
        VG.Proof.X448.sqn (toFe (valN (limbs s.mem base a) 8)) (n - m)
  refine WP.loop (M := isa) inv ?_ n s ⟨hn, Nat.le_refl n, hc, Keeps.refl _ _, fun _ _ _ => rfl,
    a, ha, fa, by rw [Nat.sub_self]; rfl⟩
  intro m u ⟨hm, hm', cu, ku, fu, a', pu, bu, eu⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega_using [hm]⟩
  have su : Scr u base (u.gpr .x12) :=
    ⟨(ku.1 _ (by decide)).trans hs.x3, rfl, ku.2.2 ▸ hs.wr, hs.nowrap⟩
  rw [Point56.sqrStep, WP.seq_iff]
  refine WP.mono (squareCall_ok su pu (ho.of_keeps ku (by decide)) ho' bu) fun v ⟨lv, fv, kv⟩ => ?_
  rw [sqrEnd_split, WP.block_append_iff]
  refine WP.mono (movPtr_ok v) fun w ⟨w10, wg, wm, wr, ww⟩ => ?_
  have c : w.gpr .x12 = BitVec.ofNat 64 (m + 1) := by
    rw [wg _ (by decide), kv.1 _ (by decide), cu]
  refine WP.mono (VG.Proof.X448.AArch64.Weak.decReg_ok .x12 (by omega_using [hn', hm']) c)
    fun x ⟨cx, xg, xm, xr, xw, xz⟩ => ?_
  have kx : Keeps (.x12 :: .x30 :: clob) s x := by
    refine ku.trans ((kv.mono fun r h => List.mem_cons_of_mem _ h).trans ⟨fun r hr => ?_, ?_, ?_⟩)
    · rw [xg r (fun h => hr (h ▸ List.mem_cons_self)), wg r (fun h => hr (h ▸ by decide))]
    · rw [xr, wr]
    · rw [xw, ww]
  have fx : FieldMem base o s.mem x.mem := by
    rw [xm, wm]; exact fu.trans fv
  have lx : ∀ i < 8, limbs x.mem base o i = prodOut (limbs u.mem base a') (limbs u.mem base a') i := by
    rw [xm, wm]; exact lv
  have bx : ∀ i < 8, limbs x.mem base o i < Mb := fun i hi => by
    rw [lx i hi]; exact VG.Proof.Curve448.AArch64.Fast.prod_bound bu bu i hi
  have ex : toFe (valN (limbs x.mem base o) 8) =
      VG.Proof.X448.sqn (toFe (valN (limbs s.mem base a) 8)) (n - m) := by
    rw [VG.Proof.X448.Wide.valN_congr lx, VG.Proof.Curve448.AArch64.Fast.prod_val, eu,
      ← VG.Proof.X448.sqn, show (n - (m + 1)).succ = n - m by omega_using [hm']]
  simp only [eval, State.read, BitVec.setWidth_eq, bne, xz]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inl ⟨rfl, ⟨bx, ex⟩, fx, kx⟩
  · refine Or.inr ⟨by rw [decide_eq_false (by omega_using [hm] : ¬m = 0)]; rfl, m,
      by omega_using [], hm, by omega_using [hm'], cx, kx, fx, o, ?_,
      fun i hi => Nat.lt_of_lt_of_le (bx i hi) VG.Proof.Curve448.AArch64.Fast.Mb_le_Ib, ex⟩
    have pw : PtrOk w base .x1 0 o := (ho.of_keeps (ku.trans (kv.mono fun r h =>
      List.mem_cons_of_mem _ h)) (by decide)).keep (wg _ (by decide))
    exact ⟨fun e => by rw [xg _ (by decide), w10, ← wg .x1 (by decide)]; exact pw.ptr e,
      pw.al, pw.lt, pw.fit⟩

/-- The squares write no vector register. -/
theorem sqrLoop_noV' : (.loop Point56.sqrStep (.nonzero .x .x12) : Prog isa).allInstrs
    (fun i => vdstOf i == none) = true := by decide +kernel

theorem sqrLoop_noV : ∀ i ∈ instrs (.loop Point56.sqrStep (.nonzero .x .x12) : Prog isa),
    vdstOf i = none := fun i hi => by
  have h := sqrLoop_noV'
  rw [Code.allInstrs_eq] at h
  simpa using List.all_eq_true.mp h i hi

/-- What `vg_gf448_r56_sqr` ends in, from `s`. -/
abbrev SqrPost (s u : State) : Prop :=
  (∀ r, (r ∉ mulClob ∨ r ∈ Point56.mulKept.map Prod.fst) → u.gpr r = s.gpr r) ∧
    u.gpr .x3 = s.gpr .x0 ∧ u.gpr .x12 = 0x0fffffff ∧ u.rd = s.rd ∧ u.wr = s.wr ∧ u.sp = s.sp ∧
    SqrLimbs s.mem u.mem (s.gpr .x0) (s.gpr .x1).toNat (s.gpr .x2).toNat (s.gpr .x3).toNat ∧
    FieldMem (s.gpr .x0) (s.gpr .x1).toNat s.mem u.mem

/-- **`vg_gf448_r56_sqr`**, from its arguments. -/
theorem sqrFn_ok {s : State} (h : SqrPre s) : WP isa Point56.sqrFn s fun u => SqrPost s u := by
  unfold Point56.sqrFn
  rw [WP.seq_iff, WP.block_append_iff]
  refine WP.mono (insOf_ok Point56.mulKept s mulKept_lanes mulKept_nodup_lanes)
    fun s₀ ⟨hg, hm, hr, hw, hsp, hls, _⟩ => ?_
  refine WP.mono (sqrSetup_ok s₀) fun s₁ ⟨g10, g12, g1, g3, gk, gm, gr, gw, gsp, gv⟩ => ?_
  rw [hg] at g10 g12 g1 g3 gk
  have hs : Scr s₁ (s.gpr .x0) (s₁.gpr .x12) := ⟨g3, rfl, by rw [gw, hw]; exact h.wr, h.nowrap⟩
  have hA : ACC = 3584 := rfl
  have pa : PtrOk s₁ (s.gpr .x0) .x10 0 (s.gpr .x2).toNat := ptrOk_of g10 (by have := h.a; omega_using [hA, this])
  have po : PtrOk s₁ (s.gpr .x0) .x1 0 (s.gpr .x1).toNat := ptrOk_of g1 (by have := h.o; omega_using [hA, this])
  have fa : ∀ i < 8, limbs s₁.mem (s.gpr .x0) (s.gpr .x2).toNat i < Ib := by
    rw [gm, hm]; exact h.fa
  have hc : s₁.gpr .x12 = BitVec.ofNat 64 (s.gpr .x3).toNat := by rw [g12, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [WP.seq_iff]
  obtain ⟨tb, t, he, tv, tm, tk⟩ := sqrLoop_ok hs h.n1 h.n hc pa po h.o fa
  refine ⟨tb, t, he, ?_⟩
  have tl : ∀ k ∈ Point56.mulKept, laneOf t k.2.1 k.2.2 = s.gpr k.1 := fun k hk' => by
    have hv' : ∀ i ∈ instrs (.loop Point56.sqrStep (.nonzero .x .x12) : Prog isa),
        vclobbers i k.2.1 = false := fun i hi => vclobbers_of_none (sqrLoop_noV i hi) _
    rw [laneOf, Exec.vec hv' he, gv, ← laneOf, hls k hk']
  show WP isa (.block (Point56.mask ++ Point56.mulKept.map fun k => .umov .x k.1 k.2.1 k.2.2)) t _
  rw [WP.block_append_iff]
  have hm12 : WP isa (.block Point56.mask) t fun t' => t'.gpr .x12 = 0x0fffffff ∧
      (∀ r, r ≠ .x12 → t'.gpr r = t.gpr r) ∧ t'.mem = t.mem ∧ t'.rd = t.rd ∧ t'.wr = t.wr := mask_ok t
  obtain ⟨tc, t', he', t12, tg', tm', tr', tw'⟩ := hm12
  refine ⟨tc, t', he', ?_⟩
  have tl' : ∀ k ∈ Point56.mulKept, laneOf t' k.2.1 k.2.2 = s.gpr k.1 := fun k hk' => by
    rw [← tl k hk', laneOf, laneOf, Exec.vec (c := .block Point56.mask) (fun i hi => by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact vclobbers_of_none rfl _
      · rw [List.mem_singleton.mp hi]; exact vclobbers_of_none rfl _) he']
  refine WP.mono (umovOf_ok Point56.mulKept t' mulKept_lanes mulKept_nodup)
    fun u ⟨um, ur, uw, usp, uls, uoth⟩ => ?_
  have kept3 : .x3 ∉ Point56.mulKept.map Prod.fst := by decide
  have kept12 : .x12 ∉ Point56.mulKept.map Prod.fst := by decide
  refine ⟨fun r hr' => ?_, by rw [uoth _ kept3, tg' _ (by decide), tk.1 _ (by decide), g3],
    by rw [uoth _ kept12, t12], by rw [ur, tr', tk.2.1, gr, hr],
    by rw [uw, tw', tk.2.2, gw, hw], by rw [usp, Exec.sp he', Exec.sp he, gsp, hsp], ?_, ?_⟩
  · by_cases hm' : r ∈ Point56.mulKept.map Prod.fst
    · obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hm'
      rw [uls k hk', tl' k hk']
    · have hr'' := hr'.resolve_right hm'
      simp only [mulClob, List.mem_cons, not_or] at hr''
      obtain ⟨h1, h3, h12, hcl⟩ := hr''
      have h10 : r ≠ .x10 := fun e => hcl (by rw [e]; decide)
      have h30 : r ≠ .x30 := fun e => hm' (by rw [e]; decide)
      rw [uoth r hm', tg' r h12, tk.1 r (by simp only [List.mem_cons, not_or]; exact ⟨h12, h30, hcl⟩), gk r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨h10, h1, h3, h12⟩)]
  · rw [um, tm', ← hm, ← gm]; exact tv
  · rw [um, tm', ← hm, ← gm]; exact tm

end VG.Proof.Ed448.AArch64.Point56

end

end


/-!
# Curve448's field product on AArch64: calls of `vg_gf448_r56_mul`

Untrusted: everything here is checked by Lean. `argCall_ok`: a call of a function of four
arguments (`argCall`: three as immediates and `ws` from `x3`, with `x1` kept in `x19`), from the
function's own proof. `mulCall_ok`: the product's, from the register-resident
arithmetic's state (`Scr`), computes what the inlined product does (`mulAt_ok`): the product's
limbs at `o`, only the result's and the operand sums' bytes written, and every register but
`x19`, `x30` and the product's kept, with `ws` back in `x3`. The call runs on the working space alone (`WP.callV`,
with the function's own proof as its contract, `argK`). `sqrCall_ok`: the squares'.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Point56

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Impl.Curve448.AArch64.Fast (KA)
open VG.Impl.X448.AArch64 (ACC)
open VG.Proof.X448.AArch64 (Scr Keeps Outside2 limbs FieldMem)
open VG.Proof.Curve448.AArch64.Fast (Ib prodOut clob)

/-- What a function of four arguments (`ws`, and three others) ends in, with `Q` of the memories:
every register outside `mulClob`, or kept, restored, `ws` in `x3` and the mask in `x12`. -/
abbrev ArgPost (Q : Mem → Mem → Prop) (s u : State) : Prop :=
  (∀ r, (r ∉ mulClob ∨ r ∈ Point56.mulKept.map Prod.fst) → u.gpr r = s.gpr r) ∧
    u.gpr .x3 = s.gpr .x0 ∧ u.gpr .x12 = 0x0fffffff ∧ u.rd = s.rd ∧ u.wr = s.wr ∧ u.sp = s.sp ∧
    Q s.mem u.mem

/-- The arguments of a call: `base`, writable for its 8192 bytes, `o`, `a` and `b`. -/
structure ArgPre (base : Addr) (o a b : Nat) (t : State) : Prop where
  wr : (⟨base, 8192⟩ : Region) ∈ t.wr
  nowrap : base.toNat + 8192 ≤ 2 ^ 64
  x0 : t.gpr .x0 = base
  x1 : (t.gpr .x1).toNat = o
  x2 : (t.gpr .x2).toNat = a
  x3 : (t.gpr .x3).toNat = b

/-- The contract of a call, from the function's own proof, on the working space alone. -/
def argK (base : Addr) (o a b : Nat) (P : Mem → Prop) (Q : Mem → Mem → Prop) : Contract isa where
  pre t := ArgPre base o a b t ∧ P t.mem
  post t t' := ArgPost Q t t'
  pub _ _ := True

theorem mulFn_keepsV' : Point56.mulFn.allInstrs keepsV = true := by decide +kernel
theorem sqrFn_keepsV' : Point56.sqrFn.allInstrs keepsV = true := by decide +kernel

/-- The arguments: `x1` kept in `x19`, `ws` from `x3`, and the offsets. -/
theorem mulArgs_ok (s : State) {o a b : Nat} (ho : o < 65536) (ha : a < 65536) (hb : b < 65536) :
    WP isa (.block [.addImm .x .x19 .x1 0, .addImm .x .x0 .x3 0, .movz .x .x1 (BitVec.ofNat 16 o) 0,
        .movz .x .x2 (BitVec.ofNat 16 a) 0, .movz .x .x3 (BitVec.ofNat 16 b) 0]) s fun t =>
      t.gpr .x19 = s.gpr .x1 ∧
      t.gpr .x0 = s.gpr .x3 ∧ (t.gpr .x1).toNat = o ∧ (t.gpr .x2).toNat = a ∧ (t.gpr .x3).toNat = b ∧
      (∀ r, r ∉ [.x0, .x1, .x2, .x3, .x19] → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧
      t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
    show (0 : Nat) < 4096 from by decide, Nat.reduceMul, Nat.reduceLT, ite_true, BitVec.shiftLeft_zero,
    RegUpd.gpr_write, BitVec.setWidth_eq, BitVec.add_zero, ite_false, reduceCtorEq,
    Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega_using [ho]
  · simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega_using [ha]
  · simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega_using [hb]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, ite_false]

/-- **A call** (`argCall`) of a function `fn` that, from its arguments and `P` of the memory, ends in
`ArgPost` with `Q` of the memories. -/
theorem argCall_ok {name : String} {fn : Prog isa} {s : State} {base : Addr} (hs : Scr s base)
    {o a b : Nat} (ho : o < 65536) (ha : a < 65536) (hb : b < 65536) {P : Mem → Prop}
    {Q : Mem → Mem → Prop} (hfn : ∀ t, ArgPre base o a b t → P t.mem → WP isa fn t (ArgPost Q t))
    (hkv : fn.allInstrs keepsV = true) (hnf : fn.noFrames = true) (hp : P s.mem) :
    WP isa (Point56.argCall name fn o a b) s fun t =>
      Q s.mem t.mem ∧ Keeps (.x19 :: .x30 :: clob) s t ∧ t.sp = s.sp ∧
      (∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) := by
  unfold Point56.argCall
  rw [WP.seq_iff]
  refine WP.mono (mulArgs_ok s (o := o) (a := a) (b := b) ho ha hb)
    fun s1 ⟨g19, g0, g1, g2, g3, gk, m1, r1, w1, sp1, v1⟩ => ?_
  rw [WP.seq_iff]
  have g0' : s1.gpr .x0 = base := by rw [g0, hs.x3]
  have hcov : Covers [⟨base, 8192⟩] s1.wr := Covers.of_mem fun r hr => by
    rw [List.mem_singleton.mp hr, w1]; exact hs.wr
  have e0 : (s1.callEntry.withRegions [] [⟨base, 8192⟩]).gpr .x0 = base := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g0']
  have em : (s1.callEntry.withRegions [] [⟨base, 8192⟩]).mem = s.mem := by
    rw [State.withRegions_mem, State.callEntry_mem, m1]
  refine WP.callV (k := argK base o a b P Q) (rd := []) (wr := [⟨base, 8192⟩]) ?hv
    ⟨⟨List.mem_singleton_self _, hs.nowrap, e0,
      by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g1],
      by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g2],
      by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g3]⟩, by rw [em]; exact hp⟩
    (Covers.right hcov) hcov ?_ hnf
  case hv =>
    intro t ⟨hpre, hpt⟩
    obtain ⟨tr, t', he, hpost, hv⟩ := WP.preservedV (hfn t hpre hpt) hkv
    exact ⟨tr, t', he, ⟨fun r hr => hpost.1 r (by revert hr; revert r; decide), hpost.2.2.2.2.2.1, hv⟩,
      hpost⟩
  intro t hrd hwr hsp _ _ _ hv ⟨hg, h3, h12, _, _, _, hq⟩
  rw [em] at hq
  simp only [State.withRegions_gpr, State.withRegions_mem] at hg h3 h12 hq
  have t19 : t.gpr .x19 = s.gpr .x1 := by
    rw [hg .x19 (.inl (by decide)), State.callEntry_gpr _ (by decide), g19]
  refine WP.of_runBlock ⟨t.write .x .x1 (t.gpr .x19 + BitVec.ofNat 64 0), ?_, ?_⟩
  · simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
      show (0 : Nat) < 4096 from by decide, ite_true, BitVec.setWidth_eq]
  have u1 : (t.write .x .x1 (t.gpr .x19 + BitVec.ofNat 64 0)).gpr .x1 = s.gpr .x1 := by
    rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, BitVec.add_zero, t19]
  have uk : ∀ r, r ≠ .x1 → (t.write .x .x1 (t.gpr .x19 + BitVec.ofNat 64 0)).gpr r = t.gpr r :=
    fun r hr => RegUpd.gpr_write_of_ne _ _ _ hr
  refine ⟨hq, ⟨fun r hr => ?_, by change t.rd = s.rd; rw [hrd, r1],
    by change t.wr = s.wr; rw [hwr, w1]⟩, by change t.sp = s.sp; rw [hsp, sp1],
    fun r hr => by change (t.v r).extractLsb' 0 64 = _; rw [hv r hr, v1]⟩
  by_cases e1' : r = .x1
  · subst e1'; exact u1
  rw [uk r e1']
  by_cases e3' : r = .x3
  · subst e3'; rw [h3, State.callEntry_gpr _ (by decide), g0', hs.x3]
  by_cases e12 : r = .x12
  · subst e12; rw [h12, hs.mask]
  simp only [List.mem_cons, not_or] at hr
  obtain ⟨h19, h30, hc⟩ := hr
  have hl' : r ∉ VG.AArch64.linkRegs := by
    simp only [VG.AArch64.linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, h30⟩ <;> intro h <;> subst h <;> exact hc (by decide)
  have hnc : r ∉ mulClob := by
    simp only [mulClob, List.mem_cons, not_or]
    exact ⟨e1', e3', e12, hc⟩
  have h0 : r ≠ .x0 := fun h => by subst h; exact hc (by decide)
  have h2 : r ≠ .x2 := fun h => by subst h; exact hc (by decide)
  rw [hg r (.inl hnc), State.callEntry_gpr _ hl', gk r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h0, e1', h2, e3', h19⟩)]

/-- **A call of `vg_gf448_r56_mul`**, as the inlined product. -/
theorem mulCall_ok {s : State} {base : Addr} (hs : Scr s base) {o a b : Nat}
    (ho : o + 64 ≤ ACC) (ha : a + 64 ≤ ACC) (hb : b + 64 ≤ ACC) (hob : o + 64 ≤ b ∨ b + 64 ≤ o)
    (fa : ∀ i < 8, limbs s.mem base a i < Ib) (fb : ∀ i < 8, limbs s.mem base b i < Ib) :
    WP isa (Point56.mulCall o a b) s fun t =>
      ((∀ i < 8, limbs t.mem base o i = prodOut (limbs s.mem base a) (limbs s.mem base b) i) ∧
        Outside2 base o 64 KA 64 s.mem t.mem) ∧ Keeps (.x19 :: .x30 :: clob) s t ∧ t.sp = s.sp ∧
      (∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) := by
  have hA : ACC = 3584 := rfl
  refine argCall_ok hs (by omega_using [ho, hA]) (by omega_using [ha, hA]) (by omega_using [hb, hA])
    (P := fun m => (∀ i < 8, limbs m base a i < Ib) ∧ ∀ i < 8, limbs m base b i < Ib)
    (Q := fun m m' => (∀ i < 8, limbs m' base o i = prodOut (limbs m base a) (limbs m base b) i) ∧
      Outside2 base o 64 KA 64 m m') (fun t ht hp => ?_) mulFn_keepsV' (by decide +kernel) ⟨fa, fb⟩
  refine WP.mono (mulFn_ok ⟨by rw [ht.x0]; exact ht.wr, by rw [ht.x0]; exact ht.nowrap,
    by rw [ht.x1]; exact ho, by rw [ht.x2]; exact ha, by rw [ht.x3]; exact hb,
    by rw [ht.x1, ht.x3]; exact hob, by rw [ht.x0, ht.x2]; exact hp.1,
    by rw [ht.x0, ht.x3]; exact hp.2⟩) fun u ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ?_
  rw [ht.x0, ht.x1] at h8
  rw [ht.x0, ht.x1, ht.x2, ht.x3] at h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **A call of `vg_gf448_r56_sqr`**: `n` squares. -/
theorem sqrCall_ok {s : State} {base : Addr} (hs : Scr s base) {o a n : Nat}
    (ho : o + 64 ≤ ACC) (ha : a + 64 ≤ ACC) (hn : 1 ≤ n) (hn' : n < 2 ^ 16)
    (fa : ∀ i < 8, limbs s.mem base a i < Ib) :
    WP isa (Point56.sqrCall o a n) s fun t =>
      (SqrLimbs s.mem t.mem base o a n ∧ FieldMem base o s.mem t.mem) ∧
      Keeps (.x19 :: .x30 :: clob) s t ∧ t.sp = s.sp ∧
      (∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) := by
  have hA : ACC = 3584 := rfl
  refine argCall_ok hs (by omega_using [ho, hA]) (by omega_using [ha, hA]) hn'
    (P := fun m => ∀ i < 8, limbs m base a i < Ib)
    (Q := fun m m' => SqrLimbs m m' base o a n ∧ FieldMem base o m m') (fun t ht hp => ?_)
    sqrFn_keepsV' (by decide +kernel) fa
  refine WP.mono (sqrFn_ok ⟨by rw [ht.x0]; exact ht.wr, by rw [ht.x0]; exact ht.nowrap,
    by rw [ht.x1]; exact ho, by rw [ht.x2]; exact ha, by rw [ht.x0, ht.x2]; exact hp,
    by rw [ht.x3]; exact hn, by rw [ht.x3]; exact hn'⟩) fun u ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ?_
  rw [ht.x0, ht.x1] at h8
  rw [ht.x0, ht.x1, ht.x2, ht.x3] at h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end VG.Proof.Ed448.AArch64.Point56

end

end


/-!
# Curve448's field product on AArch64: calls on the slots

Untrusted: everything here is checked by Lean. `mulCallE`: a call of `vg_gf448_r56_mul` on
slots of the working space does what the inlined product does to them (`fmulE`): it updates
the result's slot with the product (`opMul`), keeps every slot's limbs below `Ib` and the
result's below `Mb`, and writes nothing but the result and the operand sums. `sqrCallE`: a call of
`vg_gf448_r56_sqr`, the same for `n` squares (`sqnEnv`).

`PSpec`: what a chain of field operations whose products are calls (the square root's power,
`root`) computes, with the bytes it keeps (outside slots 14–21 and the products' coefficients),
from the calls (`sqrCallP`, `mulCallP`).
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Point56

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Impl.X448.AArch64 (slot ACC)
open VG.Proof.X448.AArch64 (Scr Keeps Outside2 limbs FieldMem ofs)
open VG.Proof.X448.AArch64.Weak (Index Env opMul FieldOp applyOps)
open VG.Proof.X448.AArch64.Fast (BEnv Bnd Same fclob ISpec IKeep FKeep fieldMem_same env_update slot_64
  slot_sep64)
open VG.Proof.Curve448.AArch64.Fast (prodOut clob)
open VG.Proof.Curve448.AArch64.Fast (Mb Ib)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

/-- **A call of `vg_gf448_r56_mul`** on slots, as the inlined product (`fmulE`). -/
theorem mulCallE {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) (o a b : Index)
    (hob : o ≠ b) :
    WP isa (Point56.mulCall (slot o.val) (slot a.val) (slot b.val)) s fun t =>
      Keeps (.x19 :: .x30 :: fclob) s t ∧ t.sp = s.sp ∧
      (∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) ∧
      Outside2 base (slot o.val) 64 ACC 64 s.mem t.mem ∧ BEnv t.mem base ∧
      Bnd Mb t.mem base (slot o.val) ∧ Same base [o] s.mem t.mem ∧
      EV t.mem base = opMul o a b (EV s.mem base) := by
  have hA : ACC = 3584 := rfl
  refine WP.mono (mulCall_ok hs (slot_64 o) (slot_64 a) (slot_64 b) (slot_sep64 hob) (hb a) (hb b))
    fun t ⟨⟨tv, tm⟩, tk, tsp, tV⟩ => ?_
  have fm : FieldMem base (slot o.val) s.mem t.mem := fun x h1 h2 =>
    tm x (by omega_using [h1]) (by have : VG.Impl.Curve448.AArch64.Fast.KA = 3584 := rfl; omega_using [hA, h2, this])
  have bo : Bnd Mb t.mem base (slot o.val) := fun i hi => by
    rw [tv i hi]; exact VG.Proof.Curve448.AArch64.Fast.prod_bound (hb a) (hb b) i hi
  refine ⟨tk, tsp, tV, tm, env_update hb fm (fun i hi =>
    Nat.lt_of_lt_of_le (bo i hi) VG.Proof.Curve448.AArch64.Fast.Mb_le_Ib), bo, fieldMem_same fm, ?_⟩
  rw [VG.Proof.X448.AArch64.Weak.E_update fm]
  simp only [opMul]
  refine congrArg (Fun.update _ o) ?_
  change VG.Proof.X448.toFe _ = VG.Proof.X448.toFe _ * VG.Proof.X448.toFe _
  rw [VG.Proof.X448.Wide.valN_congr tv]
  exact VG.Proof.Curve448.AArch64.Fast.prod_val _ _

/-! ## Calls keeping `x19` and the return address -/

theorem argCallK_keepsV (name : String) (fn : Prog isa) (o a b : Nat) (h : fn.allInstrs keepsV = true) :
    (Point56.argCallK name fn o a b).allInstrs keepsV = true := by
  simp only [Point56.argCallK, Point56.argCall, Code.allInstrs, h]
  rfl

/-- **A call keeping `x19` and `x30`** (`argCallK`), as the call (`argCall_ok`): every
register but the product's kept. -/
theorem argCallK_ok {name : String} {fn : Prog isa} {s : State} {base : Addr} (hs : Scr s base)
    {o a b : Nat} {Q : Mem → Mem → Prop}
    (hv26 : fn.allInstrs (fun i => !vclobbers i .v26) = true) (hkv : fn.allInstrs keepsV = true)
    (hcall : ∀ s₁, Scr s₁ base → s₁.mem = s.mem → WP isa (Point56.argCall name fn o a b) s₁ fun t =>
      Q s₁.mem t.mem ∧ Keeps (.x19 :: .x30 :: clob) s₁ t ∧ t.sp = s₁.sp ∧
      (∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (s₁.v r).extractLsb' 0 64)) :
    WP isa (Point56.argCallK name fn o a b) s fun t =>
      Q s.mem t.mem ∧ Keeps clob s t ∧ t.sp = s.sp ∧
      (∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) := by
  have hno' : (Point56.argCall name fn o a b).allInstrs (fun i => !vclobbers i .v26) = true := by
    simp only [Point56.argCall, Code.allInstrs, hv26]
    rfl
  have hno : ∀ i ∈ instrs (Point56.argCall name fn o a b), vclobbers i .v26 = false := fun i hi => by
    rw [Code.allInstrs_eq] at hno'
    simpa using List.all_eq_true.mp hno' i hi
  have h : WP isa (Point56.argCallK name fn o a b) s fun t =>
      Q s.mem t.mem ∧ Keeps clob s t ∧ t.sp = s.sp := by
    unfold Point56.argCallK
    rw [WP.seq_iff]
    refine WP.mono (insOf_ok [(.x19, .v26, 0), (.x30, .v26, 1)] s (by decide) (by decide))
      fun s₁ ⟨g₁, m₁, r₁, w₁, sp₁, l₁, _⟩ => ?_
    have hs₁ : Scr s₁ base := hs.of_keeps (rs := []) ⟨fun r _ => by rw [g₁], r₁, w₁⟩ (by decide)
    rw [WP.seq_iff]
    obtain ⟨tr, t, he, tq, tk, tsp, _⟩ := hcall s₁ hs₁ m₁
    refine ⟨tr, t, he, ?_⟩
    have hv : t.v .v26 = s₁.v .v26 := Exec.vec hno he
    have l19 : laneOf t .v26 0 = s.gpr .x19 := by
      rw [laneOf, hv, ← laneOf, l₁ (.x19, .v26, 0) List.mem_cons_self]
    have l30 : laneOf t .v26 1 = s.gpr .x30 := by
      rw [laneOf, hv, ← laneOf, l₁ (.x30, .v26, 1) (List.mem_cons_of_mem _ List.mem_cons_self)]
    refine WP.mono (umovOf_ok [(.x19, .v26, 0), (.x30, .v26, 1)] t (by decide) (by decide))
      fun u ⟨um, ur, uw, usp, ul, uo⟩ => ?_
    refine ⟨by rw [um, ← m₁]; exact tq,
      ⟨fun r hr => ?_, by rw [ur, tk.2.1, r₁], by rw [uw, tk.2.2, w₁]⟩, by rw [usp, tsp, sp₁]⟩
    by_cases h19 : r = .x19
    · subst h19; rw [ul (.x19, .v26, 0) List.mem_cons_self, l19]
    by_cases h30 : r = .x30
    · subst h30; rw [ul (.x30, .v26, 1) (List.mem_cons_of_mem _ List.mem_cons_self), l30]
    rw [uo r (by simp [h19, h30]), tk.1 r (by simp [h19, h30, hr]), g₁]
  exact WP.mono (WP.preservedV h (argCallK_keepsV name fn o a b hkv)) fun t ⟨⟨h1, h2, h3⟩, h4⟩ =>
    ⟨h1, h2, h3, h4⟩

theorem mulFn_noV26 : Point56.mulFn.allInstrs (fun i => !vclobbers i .v26) = true := by decide +kernel
theorem sqrFn_noV26 : Point56.sqrFn.allInstrs (fun i => !vclobbers i .v26) = true := by decide +kernel

/-- **A call of `vg_gf448_r56_mul` keeping `x19` and `x30`** on slots, as the inlined product
(`fmulE`). -/
theorem mulCallKE {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) (o a b : Index)
    (hob : o ≠ b) :
    WP isa (Point56.mulCallK (slot o.val) (slot a.val) (slot b.val)) s fun t =>
      FKeep base s t ∧ BEnv t.mem base ∧ Bnd Mb t.mem base (slot o.val) ∧
      Same base [o] s.mem t.mem ∧ EV t.mem base = VG.Proof.X448.AArch64.opMul o a b (EV s.mem base) := by
  have hA : ACC = 3584 := rfl
  refine WP.mono (argCallK_ok (name := "vg_gf448_r56_mul") (fn := Point56.mulFn)
    (o := slot o.val) (a := slot a.val) (b := slot b.val)
    (Q := fun m m' => (∀ i < 8, limbs m' base (slot o.val) i =
      prodOut (limbs m base (slot a.val)) (limbs m base (slot b.val)) i) ∧
      Outside2 base (slot o.val) 64 VG.Impl.Curve448.AArch64.Fast.KA 64 m m') hs mulFn_noV26 mulFn_keepsV'
    fun s₁ hs₁ hm₁ => mulCall_ok hs₁ (slot_64 o) (slot_64 a) (slot_64 b) (slot_sep64 hob)
      (hm₁ ▸ hb a) (hm₁ ▸ hb b)) fun t ⟨⟨tv, tm⟩, tk, _, _⟩ => ?_
  have fm : FieldMem base (slot o.val) s.mem t.mem := fun x h1 h2 =>
    tm x (by omega_using [h1]) (by have : VG.Impl.Curve448.AArch64.Fast.KA = 3584 := rfl; omega_using [hA, h2, this])
  have bo : Bnd Mb t.mem base (slot o.val) := fun i hi => by
    rw [tv i hi]; exact VG.Proof.Curve448.AArch64.Fast.prod_bound (hb a) (hb b) i hi
  refine ⟨⟨tk, VG.Proof.X448.AArch64.Fast.fieldMem_outside2 fm⟩, env_update hb fm (fun i hi =>
    Nat.lt_of_lt_of_le (bo i hi) VG.Proof.Curve448.AArch64.Fast.Mb_le_Ib), bo, fieldMem_same fm, ?_⟩
  rw [VG.Proof.X448.AArch64.Weak.E_update fm]
  simp only [VG.Proof.X448.AArch64.opMul]
  refine congrArg (Fun.update _ o) ?_
  change VG.Proof.X448.toFe _ = VG.Proof.X448.toFe _ * VG.Proof.X448.toFe _
  rw [VG.Proof.X448.Wide.valN_congr tv]
  exact VG.Proof.Curve448.AArch64.Fast.prod_val _ _

/-- The call in a chain of the register-resident arithmetic (`ISpec`), as the inlined product. -/
theorem mulCallKI (base : Addr) (o a b : Index) (hob : o ≠ b) :
    ISpec base (Point56.mulCallK (slot o.val) (slot a.val) (slot b.val)) (applyOps [.mul o a b]) :=
  fun _ hs hb => WP.mono (mulCallKE hs hb o a b hob) fun _ ⟨tk, tb, _, _, te⟩ =>
    ⟨tk.ikeep, tb, te⟩

/-! ## Calls of the squares -/

open VG.Proof.X448.AArch64.Weak (opSqn)

/-- What `n` squares of slot `a` into slot `o` do to the slots. -/
def sqnEnv (o a : Index) (n : Nat) (e : Env) : Env := Fun.update e o (VG.Proof.X448.sqn (e a) n)

theorem sqr_slots {s t : State} {base : Addr} {o a : Index} {n : Nat} (hb : BEnv s.mem base)
    (hl : SqrLimbs s.mem t.mem base (slot o.val) (slot a.val) n) (fm : FieldMem base (slot o.val) s.mem t.mem) :
    BEnv t.mem base ∧ Bnd Mb t.mem base (slot o.val) ∧ Same base [o] s.mem t.mem ∧
      EV t.mem base = sqnEnv o a n (EV s.mem base) := by
  refine ⟨env_update hb fm (fun i hi =>
    Nat.lt_of_lt_of_le (hl.1 i hi) VG.Proof.Curve448.AArch64.Fast.Mb_le_Ib), hl.1, fieldMem_same fm, ?_⟩
  rw [VG.Proof.X448.AArch64.Weak.E_update fm]
  simp only [sqnEnv]
  refine congrArg (Fun.update _ o) ?_
  change VG.Proof.X448.toFe _ = VG.Proof.X448.sqn (VG.Proof.X448.toFe _) n
  rw [hl.2]

/-- **A call of `vg_gf448_r56_sqr`** on slots. -/
theorem sqrCallE {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) (o a : Index)
    {n : Nat} (hn : 1 ≤ n) (hn' : n < 2 ^ 16) :
    WP isa (Point56.sqrCall (slot o.val) (slot a.val) n) s fun t =>
      Keeps (.x19 :: .x30 :: fclob) s t ∧ FieldMem base (slot o.val) s.mem t.mem ∧ BEnv t.mem base ∧
      EV t.mem base = sqnEnv o a n (EV s.mem base) :=
  WP.mono (sqrCall_ok hs (slot_64 o) (slot_64 a) hn hn' (hb a)) fun _ ⟨⟨tl, fm⟩, tk, _, _⟩ =>
    have h := sqr_slots hb tl fm
    ⟨tk, fm, h.1, h.2.2.2⟩

/-- The call keeping `x19` and `x30`. -/
theorem sqrCallKE {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) (o a : Index)
    {n : Nat} (hn : 1 ≤ n) (hn' : n < 2 ^ 16) :
    WP isa (Point56.sqrCallK (slot o.val) (slot a.val) n) s fun t =>
      FKeep base s t ∧ BEnv t.mem base ∧ Bnd Mb t.mem base (slot o.val) ∧
      Same base [o] s.mem t.mem ∧ EV t.mem base = sqnEnv o a n (EV s.mem base) :=
  WP.mono (argCallK_ok (name := "vg_gf448_r56_sqr") (fn := Point56.sqrFn)
    (o := slot o.val) (a := slot a.val) (b := n)
    (Q := fun m m' => SqrLimbs m m' base (slot o.val) (slot a.val) n ∧ FieldMem base (slot o.val) m m')
    hs sqrFn_noV26 sqrFn_keepsV' fun _ hs₁ hm₁ => sqrCall_ok hs₁ (slot_64 o) (slot_64 a) hn hn' (hm₁ ▸ hb a))
    fun _ ⟨⟨tl, fm⟩, tk, _, _⟩ =>
      ⟨⟨tk, VG.Proof.X448.AArch64.Fast.fieldMem_outside2 fm⟩, sqr_slots hb tl fm⟩

/-- The call in a chain of the register-resident arithmetic (`ISpec`), as the inlined squares. -/
theorem sqrCallKI (base : Addr) (o : Index) {n : Nat} (hn : 1 ≤ n) (hn' : n < 2 ^ 16) :
    ISpec base (Point56.sqrCallK (slot o.val) (slot o.val) n) (opSqn o n) :=
  fun _ hs hb => WP.mono (sqrCallKE hs hb o o hn hn') fun _ ⟨tk, tb, _, _, te⟩ => ⟨tk.ikeep, tb, te⟩

/-! ## Operations with calls -/

open VG.Impl.X448.AArch64.Fast (opsK)

/-- A product in `opsK`, a call, as the inlined product (`mulOp`). -/
theorem mulOpK {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) (o a b : Index)
    (hob : a = b ∨ o ≠ b)
    {rest : List Impl.X448.AArch64.Fast.Op} {Q : State → Prop}
    (h : ∀ t, FKeep base s t → BEnv t.mem base → Bnd Mb t.mem base (slot o.val) →
      Same base [o] s.mem t.mem →
      EV t.mem base = Fun.update (EV s.mem base) o (EV s.mem base a * EV s.mem base b) →
      WP isa (opsK rest) t Q) :
    WP isa (opsK (.mul (slot o.val) (slot a.val) (slot b.val) :: rest)) s Q := by
  simp only [opsK, Impl.X448.AArch64.Fast.Op.progK]
  split
  · rename_i hab
    refine WP.seq (WP.mono (sqrCallKE hs hb o a (n := 1) (by decide) (by decide))
      fun t ⟨tk, tb, tm, ts, te⟩ => h t tk tb tm ts ?_)
    rw [te, ← VG.Proof.X448.AArch64.Fast.slot_inj hab]; rfl
  · rename_i hab
    have hob' : o ≠ b := hob.resolve_left fun e => hab (e ▸ rfl)
    exact WP.seq (WP.mono (mulCallKE hs hb o a b hob') fun t ⟨tk, tb, tm, ts, te⟩ => h t tk tb tm ts te)

/-- A difference in `opsK`, as in `ops` (`subOp`). -/
theorem subOpK {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) {o a b : Index}
    (ha : Bnd Mb s.mem base (slot a.val)) (hb' : Bnd Mb s.mem base (slot b.val)) (hoa : o ≠ a)
    (hob : o ≠ b) {rest : List Impl.X448.AArch64.Fast.Op} {Q : State → Prop}
    (h : ∀ t, FKeep base s t → BEnv t.mem base → Same base [o] s.mem t.mem →
      EV t.mem base = Fun.update (EV s.mem base) o (EV s.mem base a - EV s.mem base b) →
      WP isa (opsK rest) t Q) :
    WP isa (opsK (.sub (slot o.val) (slot a.val) (slot b.val) :: rest)) s Q :=
  WP.seq (WP.mono (VG.Proof.X448.AArch64.Fast.subE hs hb ha hb' hoa hob) fun t ⟨tk, tb, ts, te⟩ =>
    h t tk tb ts te)

/-! ## Operations with calls through pointers -/

open VG.Impl.X448.AArch64.Fast (opsR)
open VG.Proof.Curve448.AArch64.Fast (PtrOk)

/-- What an operation with calls through pointers keeps: `x1` and `x30` may change too. -/
structure RKeep (base : Addr) (s t : State) : Prop where
  regs : Keeps (.x1 :: .x30 :: fclob) s t
  mem : Outside2 base 64 2816 ACC 1152 s.mem t.mem

theorem RKeep.trans {base : Addr} {s t u : State} (h : RKeep base s t) (h' : RKeep base t u) :
    RKeep base s u := ⟨h.regs.trans h'.regs, h.mem.trans h'.mem⟩

theorem RKeep.scr {base : Addr} {s t : State} (h : RKeep base s t) (hs : Scr s base) : Scr t base :=
  hs.of_keeps h.regs (by decide)

theorem RKeep.of_fkeep {base : Addr} {s t : State} (h : FKeep base s t) : RKeep base s t :=
  ⟨h.regs.mono fun _ hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), h.mem⟩

/-- The pointers of slots. -/
theorem ptr_of_addImm {s : State} {base : Addr} (hs : Scr s base) {r : Reg} (i : Index) {t : State}
    (h : t.gpr r = s.gpr .x3 + BitVec.ofNat 64 (slot i.val)) : PtrOk t base r 0 (slot i.val) := by
  have hi := i.isLt
  refine ⟨fun e => ?_, rfl, by decide, by simp only [slot]; omega_using [hi]⟩
  rw [h, hs.x3, Nat.zero_add]
  simp only [VG.Proof.X448.AArch64.off, Offset.add_add]

theorem prodPtrs_ok (s : State) (o a b : Index) :
    WP isa (.block [.addImm .x .x10 .x3 (slot a.val), .addImm .x .x12 .x3 (slot b.val),
        .addImm .x .x1 .x3 (slot o.val)]) s fun t =>
      t.gpr .x10 = s.gpr .x3 + BitVec.ofNat 64 (slot a.val) ∧
      t.gpr .x12 = s.gpr .x3 + BitVec.ofNat 64 (slot b.val) ∧
      t.gpr .x1 = s.gpr .x3 + BitVec.ofNat 64 (slot o.val) ∧
      Keeps [.x10, .x12, .x1] s t ∧ t.mem = s.mem := by
  have ho := o.isLt; have ha := a.isLt; have hb := b.isLt
  have h : ∀ i : Index, slot i.val < 4096 := fun i => by
    have := i.isLt; simp only [slot]; omega_using [this]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, h, ite_true,
    RegUpd.gpr_write, BitVec.setWidth_eq, ite_false, reduceCtorEq,
    Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, trivial, ⟨fun r hr => ?_, rfl, rfl⟩, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr.1, hr.2.1, hr.2.2, RegUpd.gpr_write, ite_false]

theorem squarePtrs_ok (s : State) (o a : Index) :
    WP isa (.block [.addImm .x .x10 .x3 (slot a.val), .addImm .x .x1 .x3 (slot o.val)]) s fun t =>
      t.gpr .x10 = s.gpr .x3 + BitVec.ofNat 64 (slot a.val) ∧
      t.gpr .x1 = s.gpr .x3 + BitVec.ofNat 64 (slot o.val) ∧
      Keeps [.x10, .x1] s t ∧ t.mem = s.mem := by
  have h : ∀ i : Index, slot i.val < 4096 := fun i => by
    have := i.isLt; simp only [slot]; omega_using [this]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, h, ite_true,
    RegUpd.gpr_write, BitVec.setWidth_eq, ite_false, reduceCtorEq,
    Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, ⟨fun r hr => ?_, rfl, rfl⟩, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [hr.1, hr.2, RegUpd.gpr_write, ite_false]

/-- What a product of slots does to them. -/
theorem prod_slots {s t : State} {base : Addr} (hb : BEnv s.mem base) {o a b : Index}
    (tv : ∀ i < 8, limbs t.mem base (slot o.val) i =
      prodOut (limbs s.mem base (slot a.val)) (limbs s.mem base (slot b.val)) i)
    (fm : FieldMem base (slot o.val) s.mem t.mem) :
    BEnv t.mem base ∧ Bnd Mb t.mem base (slot o.val) ∧ Same base [o] s.mem t.mem ∧
      EV t.mem base = Fun.update (EV s.mem base) o (EV s.mem base a * EV s.mem base b) := by
  have bo : Bnd Mb t.mem base (slot o.val) := fun i hi => by
    rw [tv i hi]; exact VG.Proof.Curve448.AArch64.Fast.prod_bound (hb a) (hb b) i hi
  refine ⟨env_update hb fm (fun i hi =>
    Nat.lt_of_lt_of_le (bo i hi) VG.Proof.Curve448.AArch64.Fast.Mb_le_Ib), bo, fieldMem_same fm, ?_⟩
  rw [VG.Proof.X448.AArch64.Weak.E_update fm]
  refine congrArg (Fun.update _ o) ?_
  change VG.Proof.X448.toFe _ = VG.Proof.X448.toFe _ * VG.Proof.X448.toFe _
  rw [VG.Proof.X448.Wide.valN_congr tv]
  exact VG.Proof.Curve448.AArch64.Fast.prod_val _ _

/-- A product in `opsR`, as the inlined one (`mulOp`). -/
theorem mulOpR {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) (o a b : Index)
    (hob : a = b ∨ o ≠ b)
    {rest : List Impl.X448.AArch64.Fast.Op} {Q : State → Prop}
    (h : ∀ t, RKeep base s t → BEnv t.mem base → Bnd Mb t.mem base (slot o.val) →
      Same base [o] s.mem t.mem →
      EV t.mem base = Fun.update (EV s.mem base) o (EV s.mem base a * EV s.mem base b) →
      WP isa (opsR rest) t Q) :
    WP isa (opsR (.mul (slot o.val) (slot a.val) (slot b.val) :: rest)) s Q := by
  have hA : ACC = 3584 := rfl
  simp only [opsR, Impl.X448.AArch64.Fast.Op.progR]
  split
  · rename_i hab
    obtain rfl : a = b := VG.Proof.X448.AArch64.Fast.slot_inj hab
    refine WP.seq (WP.seq (WP.mono (squarePtrs_ok s o a) fun t ⟨t10, t1, tk, tm⟩ => ?_))
    have st : Scr t base := hs.of_keeps tk (by decide)
    refine WP.mono (squareCall_ok st (ptr_of_addImm hs a t10) (ptr_of_addImm hs o t1) (slot_64 o)
      (by rw [tm]; exact hb a)) fun u ⟨ul, um, uk⟩ => ?_
    rw [tm] at ul um
    obtain ⟨b', m', s', e'⟩ := prod_slots hb ul um
    exact h u ⟨(tk.mono (by decide)).trans (uk.mono (by decide)),
      VG.Proof.X448.AArch64.Fast.fieldMem_outside2 um⟩ b' m' s' e'
  · rename_i hab
    have hob' : o ≠ b := hob.resolve_left fun e => hab (e ▸ rfl)
    refine WP.seq (WP.seq (WP.mono (prodPtrs_ok s o a b) fun t ⟨t10, t12, t1, tk, tm⟩ => ?_))
    have st : Scr t base (t.gpr .x12) :=
      ⟨(tk.1 _ (by decide)).trans hs.x3, rfl, tk.2.2 ▸ hs.wr, hs.nowrap⟩
    refine WP.mono (prodCall_ok st (ptr_of_addImm hs a t10) (ptr_of_addImm hs b t12) (ptr_of_addImm hs o t1)
      (slot_64 o) (slot_64 b) (slot_sep64 hob') (by rw [tm]; exact hb a) (by rw [tm]; exact hb b))
      fun u ⟨⟨ul, um⟩, uk, u12⟩ => ?_
    rw [tm] at ul um
    have fm : FieldMem base (slot o.val) s.mem u.mem := fun x h1 h2 =>
      um x (by omega_using [h1]) (by have : VG.Impl.Curve448.AArch64.Fast.KA = 3584 := rfl; omega_using [hA, h2, this])
    obtain ⟨b', m', s', e'⟩ := prod_slots hb ul fm
    refine h u ⟨⟨fun r hr => ?_, uk.2.1.trans tk.2.1, uk.2.2.trans tk.2.2⟩,
      VG.Proof.X448.AArch64.Fast.fieldMem_outside2 fm⟩ b' m' s' e'
    by_cases h12 : r = .x12
    · rw [h12, u12, hs.mask]
    · simp only [List.mem_cons, not_or] at hr
      rw [uk.1 r (by simp only [List.mem_cons, not_or]; exact ⟨h12, hr.2.1, hr.2.2⟩), tk.1 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hr.2.2 (by rw [e]; decide), h12, hr.1⟩)]

theorem addSubOpR {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) {o₁ o₂ a b : Index}
    (ha : Bnd Mb s.mem base (slot a.val)) (hb' : Bnd Mb s.mem base (slot b.val)) (h12 : o₁ ≠ o₂)
    (h1a : o₁ ≠ a) (h1b : o₁ ≠ b) (h2a : o₂ ≠ a) (h2b : o₂ ≠ b)
    {rest : List Impl.X448.AArch64.Fast.Op} {Q : State → Prop}
    (h : ∀ t, RKeep base s t → BEnv t.mem base → Same base [o₁, o₂] s.mem t.mem →
      EV t.mem base = Fun.update (Fun.update (EV s.mem base) o₁ (EV s.mem base a + EV s.mem base b))
        o₂ (EV s.mem base a - EV s.mem base b) → WP isa (opsR rest) t Q) :
    WP isa (opsR (.addSub (slot o₁.val) (slot o₂.val) (slot a.val) (slot b.val) :: rest)) s Q :=
  WP.seq (WP.mono (VG.Proof.X448.AArch64.Fast.addSubE hs hb ha hb' h12 h1a h1b h2a h2b)
    fun t ⟨tk, tb, ts, te⟩ => h t (.of_fkeep tk) tb ts te)

theorem subOpR {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) {o a b : Index}
    (ha : Bnd Mb s.mem base (slot a.val)) (hb' : Bnd Mb s.mem base (slot b.val)) (hoa : o ≠ a) (hob : o ≠ b)
    {rest : List Impl.X448.AArch64.Fast.Op} {Q : State → Prop}
    (h : ∀ t, RKeep base s t → BEnv t.mem base → Same base [o] s.mem t.mem →
      EV t.mem base = Fun.update (EV s.mem base) o (EV s.mem base a - EV s.mem base b) →
      WP isa (opsR rest) t Q) :
    WP isa (opsR (.sub (slot o.val) (slot a.val) (slot b.val) :: rest)) s Q :=
  WP.seq (WP.mono (VG.Proof.X448.AArch64.Fast.subE hs hb ha hb' hoa hob)
    fun t ⟨tk, tb, ts, te⟩ => h t (.of_fkeep tk) tb ts te)

theorem smallOpR {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) {o a e : Index}
    (ha : Bnd Mb s.mem base (slot a.val)) {rest : List Impl.X448.AArch64.Fast.Op} {Q : State → Prop}
    (h : ∀ t, RKeep base s t → BEnv t.mem base → Same base [o] s.mem t.mem →
      EV t.mem base = Fun.update (EV s.mem base) o (EV s.mem base a + Spec.X448.a24 * EV s.mem base e) →
      WP isa (opsR rest) t Q) :
    WP isa (opsR (.small (slot o.val) (slot a.val) (slot e.val) :: rest)) s Q :=
  WP.seq (WP.mono (VG.Proof.X448.AArch64.Fast.smallE hs hb ha)
    fun t ⟨tk, tb, ts, te⟩ => h t (.of_fkeep tk) tb ts te)

/-! ## Chains with calls -/

/-- The registers a chain with calls may change: the field operations', the counter `x19` (which
the calls change too), and the calls' `x30`. -/
abbrev pclob : List Reg := .x30 :: .x19 :: fclob

/-- What a chain with calls computes: `f` of the slots, every slot's limbs below `Ib`, and every
byte outside slots 14–21 and the products' coefficients kept. -/
def PSpec (base : Addr) (code : Prog isa) (f : Env → Env) : Prop :=
  ∀ s, Scr s base → BEnv s.mem base → WP isa code s fun t =>
    Keeps pclob s t ∧ BEnv t.mem base ∧ EV t.mem base = f (EV s.mem base) ∧
      Outside2 base 1856 1024 ACC 1152 s.mem t.mem

theorem PSpec.seq {base : Addr} {c₁ c₂ : Prog isa} {f g : Env → Env}
    (h₁ : PSpec base c₁ f) (h₂ : PSpec base c₂ g) :
    PSpec base (.seq c₁ c₂) (fun e => g (f e)) := fun s hs hb =>
  WP.seq (WP.mono (h₁ s hs hb) fun t ⟨tk, tb, te, tm⟩ =>
    WP.mono (h₂ t (hs.of_keeps tk (by decide)) tb) fun u ⟨uk, ub, ue, um⟩ =>
      ⟨tk.trans uk, ub, by rw [ue, te], tm.trans um⟩)

/-- A call of `vg_gf448_r56_sqr` writing one of slots 14–21. -/
theorem sqrCallP (base : Addr) (o a : Index) {n : Nat} (hn : 1 ≤ n) (hn' : n < 2 ^ 16)
    (ho : 14 ≤ o.val) :
    PSpec base (Point56.sqrCall (slot o.val) (slot a.val) n) (sqnEnv o a n) :=
  fun s hs hb => WP.mono (sqrCallE hs hb o a hn hn') fun t ⟨tk, fm, tb, te⟩ =>
    ⟨tk.mono fun r hr => by
        simp only [List.mem_cons] at hr ⊢
        rcases hr with h | h | h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h),
      tb, te, fun p h1 h2 => fm p (by have := o.isLt; simp only [slot]; omega_using [ho, h1])
        (by simp only [ACC] at h2 ⊢; omega_using [h2])⟩

/-- A call of `vg_gf448_r56_mul` writing one of slots 14–21. -/
theorem mulCallP (base : Addr) (o a b : Index) (hob : o ≠ b) (ho : 14 ≤ o.val) :
    PSpec base (Point56.mulCall (slot o.val) (slot a.val) (slot b.val)) (applyOps [.mul o a b]) :=
  fun s hs hb => WP.mono (mulCallE hs hb o a b hob) fun t ⟨tk, _, _, tm, tb, _, _, te⟩ =>
    ⟨tk.mono fun r hr => by
        simp only [List.mem_cons] at hr ⊢
        rcases hr with h | h | h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h),
      tb, te, fun p h1 h2 => tm p (by have := o.isLt; simp only [slot]; omega_using [ho, h1])
        (by simp only [ACC] at h2 ⊢; omega_using [h2])⟩

end VG.Proof.Ed448.AArch64.Point56
