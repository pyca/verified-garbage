module

-- separate module: the comb whose products are woven with the selections, generic over the curve,
-- whose user binds it to ECDSA's frame, which changes with that and not with this.

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombLoopC
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombLoopW
import VerifiedGarbage.Proof.Weierstrass.AArch64.Fprog
import VerifiedGarbage.Proof.Weierstrass.AArch64.ProdLit
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.CombFrame
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombSelectV
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombGeneral
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.InterleaveTable
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-!
# Hamburg's signed comb as one loop of rounds, its products woven with the selections, on AArch64

`TCombCfg.combLC` (`Impl/Weierstrass/AArch64/TCombLoopC.lean`) is `combLWith` with the additions
`weaveC`, which are right (`weaveC_ok`, for `combLWith_ok`). The selection's state between two
products is `SelSt`: the accumulators after `m` entries of the row. A product woven with a chunk
(`prodSelCall_ok`) runs as the chunk and then the product (`WP.weave_tab`), the product writing
neither a vector register nor the table.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

variable {C : Curve}

/-! ## The selection's state -/

/-- The vector registers that the selection keeps between two chunks. -/
def selState : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v17, .v19, .v28]

/-- After `m` entries of the row at `X`, for the magnitude `a`. -/
structure SelSt (K : TCombCfg) (X : Addr) (a m : Nat) (s : State) : Prop where
  idx : s.v .v17 = dup2 (BitVec.ofNat 64 m)
  acc : AccL K X a s.mem m s
  v19 : s.v .v19 = dup2 (BitVec.ofNat 64 a)
  v28 : s.v .v28 = dup2 1

theorem selAcc_mem : ∀ c ≤ 8, ∀ i < c, (TCombCfg.selL c).acc.getD i .v0 ∈ selState := by decide

/-- The state depends on `selState` and the row's bytes alone. -/
theorem SelSt.of {K : TCombCfg} {X : Addr} {a m : Nat} {s t : State} (h : SelSt K X a m s) (hn : K.M.n ≤ 8)
    (ha : a ≤ K.H) (hv : ∀ r ∈ selState, t.v r = s.v r)
    (hm : ∀ b < 16 * K.M.n * K.H, t.mem (X + BitVec.ofNat 64 b) = s.mem (X + BitVec.ofNat 64 b)) : SelSt K X a m t := by
  refine ⟨(hv _ (by decide)).trans h.idx, fun i hi => ?_, (hv _ (by decide)).trans h.v19, (hv _ (by decide)).trans h.v28⟩
  rw [hv _ (selAcc_mem _ hn i hi), h.acc i hi]
  split
  · next h1 =>
    refine Mem.read_congr fun k hk => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain h2 := Nat.mul_le_mul_left (16 * K.M.n) (show a - 1 + 1 ≤ K.H by omega_using [h1, ha])
    rw [Nat.mul_succ] at h2
    exact (hm _ (by omega_using [h2, hi, hk])).symm
  · rfl

/-- The selection from `k` more entries at `x26`. -/
theorem chunkSel_ok (K : TCombCfg) {X : Addr} {a m : Nat} {s : State} (hn : K.M.n ≤ 8) (hH : K.H ≤ 128) (ha : a ≤ K.H)
    (hx : s.gpr .x26 = X + BitVec.ofNat 64 (16 * K.M.n * m))
    (hreg : InRegions (s.rd ++ s.wr) X (16 * K.M.n * K.H)) (h : SelSt K X a m s) : ∀ k, k ≤ 32 → m + k ≤ K.H →
    WP isa (.block (K.chunkSel k)) s fun t => SelSt K X a (m + k) t ∧ VKeep [] (TCombCfg.selL K.M.n).wr s t
  | 0, _, _ => WP.block_nil ⟨h, VKeep.refl _ _ _⟩
  | k + 1, h32, hk => by
    have nb := selL_bcast K.M.n hn
    rw [TCombCfg.chunkSel, List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (chunkSel_ok K hn hH ha hx hreg h k (by omega_using [h32]) (by omega_using [hk])) fun u ⟨hu, ku⟩ => ?_
    have hle : 16 * K.M.n * k ≤ 16 * 8 * 31 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) (by omega_using [h32])
    refine WP.mono (selEntryL_ok K (tb := .x26) (X := X) (m := m + k) (o := 16 * K.M.n * k) hn (by omega_using [ha, hH])
      (by omega_using [hk, hH]) ⟨by rw [Nat.mul_assoc]; omega_using [], by omega_using [hle]⟩ hu.idx hu.v19 hu.v28
      (by rw [ku.gpr _ List.not_mem_nil, hx, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add])
      (fun i hi => by
        have := tbl_region (o := 0) (c := K.M.n) hreg (by omega_using []) (m + k) (by omega_using [hk]) i hi
        rw [ku.rd, ku.wr, ku.gpr _ List.not_mem_nil, hx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        rw [Nat.add_zero, Nat.mul_add] at this
        rw [← Nat.add_assoc]; exact this) hu.acc) fun t ⟨i, A, kt⟩ =>
      ⟨⟨i, by rw [kt.mem]; exact A, (kt.v _ (nb _ (by simp))).trans hu.v19, (kt.v _ (nb _ (by simp))).trans hu.v28⟩,
        ku.trans kt⟩

/-- A chunk is code that `WP.weave_tab` weaves. -/
theorem chunkSel_vec (K : TCombCfg) (k : Nat) :
    (K.chunkSel k).all (VG.AArch64.Interleave.vecOk .x26 (16 * K.M.n * k)) = true := by
  rw [List.all_eq_true]
  intro i hi
  obtain ⟨e, he, hi⟩ := List.mem_flatMap.mp hi
  have he := List.mem_range.mp he
  have hle := Nat.mul_le_mul_left (16 * K.M.n) (show e + 1 ≤ k from he)
  rw [Nat.mul_succ] at hle
  unfold TCombCfg.selEntryL at hi
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hi
  rcases hi with ((rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · rfl
  · rfl
  · simp only [VG.AArch64.Interleave.vecOk, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
    omega_using [hle, hj]
  · rfl

/-! ## The product woven with a chunk -/

/-- What the calls read: the counters, the table's address and its row. -/
structure TabCtx (K : TCombCfg) (c i : Nat) (T : Addr) (s : State) : Prop where
  x19 : s.gpr .x19 = BitVec.ofNat 64 (c + 4096 * i)
  tsym : s.syms K.tsym = T
  reg : InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (c * K.tblBytes)) (16 * K.M.n * K.H)

/-- `x26` = the address of a chunk. -/
theorem chunkAddr_ok (K : TCombCfg) (s : State) {c i d : Nat} {T : Addr} (hc : c < 4096) (hi : i < 4096)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 (c + 4096 * i)) (hT : s.syms K.tsym = T) (htb : K.tblBytes < 65536)
    (h1 : s.gpr .x1 = BitVec.ofNat 64 d) :
    WP isa (.block K.chunkAddr) s fun t => t.gpr .x26 = T + BitVec.ofNat 64 (c * K.tblBytes) + BitVec.ofNat 64 d ∧
      Keeps [.x2, .x17, .x26] s t ∧ t.v = s.v := by
  subst hT
  have ec : BitVec.setWidth 64 (BitVec.extractLsb' 0 12 (BitVec.ofNat 64 (c + 4096 * i))) = BitVec.ofNat 64 c := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    omega_using [hc, hi]
  apply WP.of_runBlock
  simp only [TCombCfg.chunkAddr, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, Size.bits,
    show 16 * 0 < Size.x.bits from by decide, Nat.reduceLeDiff, Nat.reduceAdd, and_self, ite_true, RegUpd.gpr_write,
    BitVec.setWidth_eq, ite_false, reduceCtorEq, h19, h1, ec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  · show s.syms K.tsym + _ + _ = _
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      Nat.shiftLeft_eq, Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
      Nat.mod_eq_of_lt (show K.tblBytes < 2 ^ 16 by omega_using [htb]), Nat.mod_mod]
    rw [← Nat.mul_mod]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]

theorem prodBody_eq (P : ProdField) : prodBody P = .block (TCombCfg.prodCode P) := rfl

private theorem prodCode_scal {P : ProdField} (hP : P ∈ prodFields) :
    (TCombCfg.prodCode P).all (VG.AArch64.Interleave.scalOk (prodO P.n) .x26 (8 * P.n)) = true := by
  have h : ∀ P ∈ prodFields, (prodBody P).allInstrs (VG.AArch64.Interleave.scalOk (prodO P.n) .x26 (8 * P.n)) = true := by
    simp only [prodFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> lit_decide
  have h := h P hP
  rw [prodBody_eq, Code.allInstrs_eq] at h
  exact h

/-- The registers of the woven product, by the number of words. -/
private structure SelRegs (n : Nat) : Prop where
  n8 : n ≤ 8
  held : ∀ r ∈ prodHeld n, r ∉ [Reg.x2, .x17, .x26]
  ptr : ∀ r ∈ [prodO n, prodA n, prodB n, .x0], r ∉ [Reg.x2, .x17, .x26]
  c26 : Reg.x26 ∉ clob n ∧ Reg.x26 ∉ prodM n ∧ Reg.x26 ∉ prodHeld n
  c2 : Reg.x2 ∈ clob n ∧ Reg.x17 ∈ clob n ∧ Reg.x1 ∈ clob n
  x1 : Reg.x1 ∉ prodHeld n ∧ Reg.x1 ∉ .x30 :: .x16 :: .x17 :: [prodO n, prodA n, prodB n]
  x19 : Reg.x19 ∉ .x30 :: .x16 :: .x17 :: [prodO n, prodA n, prodB n] ∧ Reg.x19 ∉ prodHeld n
  k19 : Reg.x19 ∉ clob n ∧ Reg.x19 ∉ (prodKept n).map Prod.fst
  st : ∀ r ∈ selState, r ∉ (prodKept n).map (·.2.1)
  kv : ∀ k ∈ prodKept n, k.2.1 ∉ .v18 :: (TCombCfg.selL n).wr
  w29 : VReg.v18 ∉ (TCombCfg.selL n).wr

private theorem selRegs {P : ProdField} (hP : P ∈ prodFields) : SelRegs P.n := by
  simp only [prodFields, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact { n8 := by decide, held := by decide, ptr := by decide, c26 := by decide, c2 := by decide
            x1 := by decide, x19 := by decide, k19 := by decide, st := by decide, kv := by decide
            w29 := by decide }

/-- What the selection needs of the comb and its table's row. -/
structure SelCtx (K : TCombCfg) (base : Addr) (size c i : Nat) (T : Addr) : Prop where
  h7 : K.H ≤ 128
  h8 : 8 * K.chunk = K.H
  c4 : c < 4096
  i4 : i < 4096
  tb : K.tblBytes < 65536
  out : ∀ b < 16 * K.M.n * K.H, size ≤ ofs base (T + BitVec.ofNat 64 (c * K.tblBytes) + BitVec.ofNat 64 b)

/-- The woven product, from its pointers and the chunk's offset. -/
private theorem prodSelBody_ok {K : TCombCfg} {P : ProdField} {tmp : Nat} (hKM : K.M = prodMod P tmp)
    (hP : P ∈ prodFields) {base : Addr} {size c i m : Nat} {T : Addr} (X : SelCtx K base size c i T) {a j : Nat} (hj : j < 8)
    (ha : a ≤ K.H) {q : State} (hT : TabCtx K c i T q)
    (h1 : q.gpr .x1 = BitVec.ofNat 64 (16 * K.M.n * (K.chunk * j))) (hs : Scr q base size)
    (hM : ModOkA (prodMod P tmp) size m q.mem base) (hA : ModA (prodMod P tmp)) (hH : Held P m q) {o : Nat} {x y : Addr}
    (lo : o + 8 * P.n ≤ size) (hpa : Ptr q (prodA P.n) x (8 * P.n)) (hpb : Ptr q (prodB P.n) y (8 * P.n))
    (hpo : PtrW q (prodO P.n) (off base o) (8 * P.n)) (hB : wordsVal q.mem y 0 P.n < m)
    (hS : SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a (K.chunk * j) q) :
    WP isa (K.prodSelBody P) q fun t => (OpKeepRegs P.n (prodM P.n) (off base o) 0 q t ∧
        (∀ r, r ∉ .v18 :: (TCombCfg.selL P.n).wr → t.v r = q.v r) ∧ ∀ r ∈ prodHeld P.n, t.gpr r = q.gpr r) ∧
      (wordsVal t.mem (off base o) 0 P.n < m ∧ wordsVal t.mem (off base o) 0 P.n * 2 ^ (64 * P.n) % m =
        wordsVal q.mem x 0 P.n * wordsVal q.mem y 0 P.n % m) ∧
      SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a (K.chunk * (j + 1)) t := by
  have R := selRegs hP
  have hKn : K.M.n = P.n := by rw [hKM]; rfl
  have hn8 : K.M.n ≤ 8 := hKn ▸ R.n8
  have h7 := X.h7
  have h8 := X.h8
  have hnw := hs.nowrap
  have hc1 : K.chunk * j + K.chunk ≤ K.H := by
    have := Nat.mul_le_mul_left K.chunk (show j + 1 ≤ 8 from hj)
    rw [Nat.mul_succ] at this; omega_using [this, h8]
  have hbz : 16 * K.M.n * (K.chunk * j) + 16 * K.M.n * K.chunk ≤ 16 * K.M.n * K.H := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hc1
  unfold TCombCfg.prodSelBody
  rw [List.cons_append]
  refine wp_vop (d := .v18) (x := setLane (q.v .v18) 64 0 (q.gpr .x26))
    (by simp only [VOp.eval, Nat.zero_lt_two, ite_true]) ?_
  generalize e₁ : q.setV .v18 (setLane (q.v .v18) 64 0 (q.gpr .x26)) = q₁
  have k₁ : VKeep [] [.v18] q q₁ := by rw [← e₁]; exact VKeep.setV _ _ _
  have l₁ : (q₁.v .v18).extractLsb' 0 64 = q.gpr .x26 := by
    rw [← e₁, RegUpd.v_setV_self]; exact extract_setLane64 _ _ (i := 0) (j := 0) (by decide) (by decide)
  have sy₁ : q₁.syms = q.syms := by rw [← e₁]; rfl
  rw [WP.block_append_iff]
  refine WP.mono (chunkAddr_ok K q₁ (T := T) X.c4 X.i4 ((k₁.gpr _ List.not_mem_nil).trans hT.x19) (by rw [sy₁]; exact hT.tsym)
    X.tb ((k₁.gpr _ List.not_mem_nil).trans h1)) fun q₂ ⟨x₂, k₂, v₂⟩ => ?_
  have K₂ : Keeps [.x2, .x17, .x26] q q₂ := (k₁.keeps.mono fun _ h => absurd h List.not_mem_nil).trans k₂
  have V₂ : ∀ r, r ≠ .v18 → q₂.v r = q.v r := fun r hr => by
    rw [v₂]; exact k₁.v r (by simpa only [List.mem_singleton] using hr)
  have S₂ : SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a (K.chunk * j) q₂ :=
    hS.of hn8 ha (fun r hr => V₂ r (by revert r; decide)) (fun _ _ => by rw [K₂.mem])
  rw [WP.block_append_iff]
  refine VG.AArch64.Interleave.WP.weave_tab (prodCode_scal hP) (chunkSel_vec K K.chunk) ?_ ?_
  · intro u hu u' hu' he
    obtain h := X.out (16 * K.M.n * (K.chunk * j) + u') (by omega_using [hbz, hu'])
    rw [K₂.gpr _ (R.ptr _ (by simp)), hpo.reg, x₂, BitVec.add_assoc, ← BitVec.ofNat_add] at he
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← he, BitVec.ofNat_add, ← BitVec.add_assoc, ← off, ofs_off base (by omega_using [hnw, lo, hu])] at h
    omega_using [h, lo, hu]
  refine WP.mono (chunkSel_ok K hn8 h7 ha x₂ (by rw [K₂.rd, K₂.wr]; exact hT.reg) S₂ K.chunk
    (by omega_using [h7, h8]) hc1) fun q₃ ⟨S₃, k₃⟩ => ?_
  have K₃ : Keeps [.x2, .x17, .x26] q q₃ := K₂.trans (k₃.keeps.mono fun _ h => absurd h List.not_mem_nil)
  have x₃ : ∀ r ∈ [prodO P.n, prodA P.n, prodB P.n, Reg.x0], r ∉ [Reg.x2, .x17, .x26] := R.ptr
  obtain ⟨tr, t, et, kt, lt, eq⟩ := prodBody_ok hP (hs.of_keeps K₃ (R.ptr _ (by simp))) (by rw [K₃.mem]; exact hM) hA
    (hH.keep fun r hr => K₃.gpr r (R.held r hr)) (hpa.of_keeps K₃ (R.ptr _ (by simp))) (hpb.of_keeps K₃ (R.ptr _ (by simp)))
    (hpo.of_keepRegs (Keeps.regs K₃) (R.ptr _ (by simp))) (by rw [K₃.mem]; exact hB)
  have vt : t.v = q₃.v := funext fun r =>
    Exec.vec (fun i hi => vclobbers_of_none (prodBody_novec hP i hi) r) et
  have ht : ∀ r ∈ prodHeld P.n, t.gpr r = q₃.gpr r := fun r hr =>
    Exec.gpr (fun i hi => prodBody_held hP r hr i hi) et (.inl rfl)
  refine WP.mono (Q := fun z => z = t) ⟨tr, t, et, rfl⟩ fun z hz => ?_
  subst hz
  have l₃ : (z.v .v18).extractLsb' 0 64 = q.gpr .x26 := by
    rw [vt, k₃.v _ (hKn ▸ R.w29), v₂, l₁]
  have row : ∀ b < 16 * K.M.n * K.H, z.mem (T + BitVec.ofNat 64 (c * K.tblBytes) + BitVec.ofNat 64 b) =
      q₃.mem (T + BitVec.ofNat 64 (c * K.tblBytes) + BitVec.ofNat 64 b) := fun b hb => by
    obtain h := X.out b hb
    exact (Mont.Outside.of_off kt.mem (by omega_using [lo, hs.enc])) _ (.inr (by omega_using [h, lo]))
  apply WP.of_runBlock
  simp only [runBlock_cons, Mont.exec_umov (show 0 < 2 by decide), runStep_some, runBlock_nil,
    Option.some.injEq, exists_eq_left', Nat.mul_zero, l₃]
  have g : ∀ r, r ≠ .x26 → (z.write .x .x26 (q.gpr .x26)).gpr r = z.gpr r := fun r hr => RegUpd.gpr_write_of_ne _ _ _ hr
  have ne : ∀ r ∈ prodHeld P.n, r ≠ .x26 := fun r hr h => R.c26.2.2 (h ▸ hr)
  refine ⟨⟨⟨fun r hr hr' => ?_, kt.rd.trans K₃.rd, kt.wr.trans K₃.wr, kt.sp.trans K₃.sp, ?_⟩, fun r hr => ?_, fun r hr => ?_⟩,
    ⟨lt, ?_⟩, ?_⟩
  · by_cases h : r = .x26
    · subst h; exact RegUpd.gpr_write_self ..
    · rw [g r h, kt.gpr r hr hr', K₃.gpr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hr (e ▸ R.c2.1), fun e => hr (e ▸ R.c2.2.1), h⟩)]
  · intro w hw; exact (kt.mem w hw).trans (by rw [K₃.mem])
  · show z.v r = _
    rw [List.mem_cons, not_or] at hr
    rw [vt, k₃.v r (hKn ▸ hr.2), V₂ r hr.1]
  · rw [g r (ne r hr), ht r hr, K₃.gpr r (R.held r hr)]
  · rw [← K₃.mem]; exact eq
  · rw [Nat.mul_succ]; exact S₃.of hn8 ha (fun r _ => by show z.v r = _; rw [vt]) row

/-! ## The operations -/

theorem TabCtx.keep {K : TCombCfg} {P : ProdField} (hP : P ∈ prodFields) {tmp c i : Nat} {T : Addr} {base : Addr}
    {W : List Nat} {VW : List VReg} {s t : State} (h : TabCtx K c i T s)
    (k : SharedKeep (prodMod P tmp) base W s t VW) (sy : t.syms = s.syms) : TabCtx K c i T t :=
  ⟨(k.gpr _ (selRegs hP).k19.1 (selRegs hP).k19.2).trans h.x19, by rw [sy]; exact h.tsym,
    by rw [k.rd, k.wr]; exact h.reg⟩

/-- An operation that writes `[o]` leaves the table's row alone. -/
private theorem row_keep {K : TCombCfg} {M : Mod} {base : Addr} {size c i m : Nat} {T : Addr} (X : SelCtx K base size c i T)
    {s t : State} {VW : List VReg} (hM : ModOkA M size m s.mem base) {o : Nat} (lo : o + 8 * M.n ≤ size)
    (k : SharedKeep M base [o] s t VW) : ∀ b < 16 * K.M.n * K.H,
      t.mem (T + BitVec.ofNat 64 (c * K.tblBytes) + BitVec.ofNat 64 b) =
        s.mem (T + BitVec.ofNat 64 (c * K.tblBytes) + BitVec.ofNat 64 b) := fun b hb => by
  have h := X.out b hb
  have ht := hM.tmp
  exact k.mem _ (fun w hw => by rw [List.mem_singleton.mp hw]; exact .inr (by omega_using [h, lo]))
    (.inr (by omega_using [h, ht]))

private theorem movzX1_ok (s : State) {v : Nat} (hv : v < 65536) :
    WP isa (.block [.movz .x .x1 (BitVec.ofNat 16 v) 0]) s fun t =>
      t.gpr .x1 = BitVec.ofNat 64 v ∧ Keeps [.x1] s t ∧ t.v = s.v := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide, ite_true,
    RegUpd.gpr_write_self, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa only [List.mem_singleton] using hr), rfl, rfl, rfl,
    rfl⟩, rfl⟩
  apply BitVec.eq_of_toNat_eq
  simp only [Size.bits, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mul_zero, Nat.shiftLeft_zero]
  omega_using [hv]

/-- The vector registers that a product woven with a chunk changes. -/
abbrev selVW (P : ProdField) : List VReg := .v18 :: (TCombCfg.selL P.n).wr

/-- A call of the product woven with chunk `j`. -/
private theorem prodSelCall_ok {K : TCombCfg} {P : ProdField} {tmp : Nat} (hKM : K.M = prodMod P tmp)
    (hP : P ∈ prodFields) {base : Addr} {size c i m : Nat} [NeZero m] {T : Addr} (X : SelCtx K base size c i T)
    {Sl : Nat → Prop} (hL : Lay (prodMod P tmp) size Sl) (hAl : Aligned (prodMod P tmp) Sl)
    (hm : UnitMod m (2 ^ (64 * P.n))) {V : List Nat} {E : Nat → Fin m} {s : State}
    (hI : Inv (prodMod P tmp) base size m Sl V E s) {a j : Nat} (hj : j < 8) (ha : a ≤ K.H) (hT : TabCtx K c i T s)
    {o x y : Nat} (ho : o < 4096) (hx : x < 4096) (hy : y < 4096)
    (hS : ∀ z ∈ (FOp.mul o x y).out :: (FOp.mul o x y).ins, Sl z) (hR : ∀ z ∈ (FOp.mul o x y).ins, z ∈ V)
    (hH : Held P m s) (hSt : SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a (K.chunk * j) s) :
    WP isa (K.prodSelCall P o x y j) s fun t => SharedKeep (prodMod P tmp) base [o] s t (selVW P) ∧
      Inv (prodMod P tmp) base size m Sl (o :: V) ((FOp.mul o x y).run E) t ∧
      SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a (K.chunk * (j + 1)) t := by
  have R := selRegs hP
  have hKn : K.M.n = P.n := by rw [hKM]; rfl
  simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hS hR
  have hv : 16 * K.M.n * (K.chunk * j) < 65536 := by
    have h1 : K.chunk * j ≤ 16 * 8 := Nat.mul_le_mul (by have := X.h7; have := X.h8; omega_arith) (Nat.le_of_lt hj)
    have h2 : 16 * K.M.n ≤ 16 * 8 := Nat.mul_le_mul_left _ (hKn ▸ R.n8)
    have := Nat.mul_le_mul h2 h1
    omega_using [this]
  unfold TCombCfg.prodSelCall
  refine WP.seq (WP.mono_syms (movzX1_ok s hv) fun s₁ ⟨x₁, k₁, v₁⟩ sy₁ => ?_)
  have hs₁ : Scr s₁ base size := hI.scr.of_keeps k₁ (by decide)
  have T₁ : TabCtx K c i T s₁ := ⟨(k₁.gpr _ (by decide)).trans hT.x19, by rw [sy₁]; exact hT.tsym,
    by rw [k₁.rd, k₁.wr]; exact hT.reg⟩
  have S₁ : SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a (K.chunk * j) s₁ :=
    hSt.of (hKn ▸ R.n8) ha (fun r _ => by rw [v₁]) fun _ _ => by rw [k₁.mem]
  have H₁ : Held P m s₁ := hH.keep fun r hr => k₁.gpr r fun h => R.x1.1 (List.mem_singleton.mp h ▸ hr)
  have lx := hI.lt y hR.2
  refine WP.mono (sharedCallV_ok hP (tmp := tmp) hs₁ ho hx hy (hL.le o hS.1) (hL.le x hS.2.1) (hL.le y hS.2.2) hI.mod.n0 H₁
    (VW := selVW P) (V := fun t v => (v < m ∧ v * 2 ^ (64 * P.n) % m =
      wordsVal s.mem base x P.n * wordsVal s.mem base y P.n % m) ∧
      SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a (K.chunk * (j + 1)) t)
    fun q hs hmem qrd qwr qsy qv qg hq hpa hpb hpo ev => ?_) fun t ⟨k, ⟨lt, eq⟩, St⟩ => ⟨?_, ?_, St⟩
  · have em : q.mem = s.mem := hmem.trans k₁.mem
    have ev' : ∀ z, wordsVal q.mem (off base z) 0 P.n = wordsVal s.mem base z P.n := fun z => by rw [ev, k₁.mem]
    have := prodSelBody_ok hKM hP X hj ha (q := q) ⟨(qg _ R.x19.1).trans T₁.x19, by rw [qsy]; exact T₁.tsym,
        by rw [qrd, qwr]; exact T₁.reg⟩ ((qg _ R.x1.2).trans x₁) hs (by rw [em]; exact hI.mod) hAl.mod hq
      (hL.le o hS.1) hpa hpb hpo (by rw [ev']; exact lx)
      (S₁.of (hKn ▸ R.n8) ha (fun r _ => by rw [qv]) fun _ _ => by rw [hmem])
    rw [ev', ev'] at this
    exact this
  · exact ⟨fun r hr hk => (k.gpr r hr hk).trans (k₁.gpr r fun h => hr (List.mem_singleton.mp h ▸ R.c2.2.2)),
      k.rd.trans k₁.rd, k.wr.trans k₁.wr, k.sp.trans k₁.sp, fun z hz hz' => (k.mem z hz hz').trans (by rw [k₁.mem]),
      fun r hr => (k.vec r hr).trans (by rw [v₁]),
      fun r hr => (k.held r hr).trans (k₁.gpr r fun h => R.x1.1 (List.mem_singleton.mp h ▸ hr))⟩
  · have hup := hI.update (o := o) (s' := { s with mem := t.mem }) hL hS.1
      ⟨fun _ _ => rfl, rfl, rfl, rfl, fun z hz ht => (k.mem z (fun w hw => List.mem_singleton.mp hw ▸ hz) ht).trans
        (by rw [k₁.mem])⟩ lt (v := E x * E y) (by
        show toM m (2 ^ (64 * P.n)) (wordsVal t.mem base o P.n) = E x * E y
        rw [← hI.val x hR.1, ← hI.val y hR.2]
        exact toM_mul hm eq)
    exact hup.of_same_mem (hs₁.of_keepRegs (rs := clob P.n ++ (prodKept P.n).map Prod.fst)
      ⟨fun r hr => k.gpr r (fun h => hr (List.mem_append_left _ h)) (fun h => hr (List.mem_append_right _ h)), k.rd, k.wr, k.sp⟩
      fun h => (List.mem_append.mp h).elim (x0_not_clob' _) (prodRegs P hP).x0) rfl

/-- The chunks selected after `ops`, from `j`. -/
def selCount : List FOp → Nat → Nat
  | [], j => j
  | .mul _ _ _ :: ops, j => selCount ops (if j < 8 then j + 1 else j)
  | _ :: ops, j => selCount ops j

theorem WP.progs_cons {p : Prog isa} {ps : List (Prog isa)} {s : State} {Q : State → Prop}
    (h : WP isa p s fun t => WP isa (progs ps) t Q) : WP isa (progs (p :: ps)) s Q := by
  cases ps with
  | nil => exact WP.mono h fun _ h => WP.block_nil_iff.mp h
  | cons p' ps => exact WP.seq h

/-- The operations of a program, its products woven with the chunks from `j` on. -/
private theorem opsSel_ok {K : TCombCfg} {P : ProdField} {tmp : Nat} (hKM : K.M = prodMod P tmp)
    (hP : P ∈ prodFields) {base : Addr} {size c i m : Nat} [NeZero m] {T : Addr} (X : SelCtx K base size c i T)
    {Sl : Nat → Prop} (hL : Lay (prodMod P tmp) size Sl) (hAl : Aligned (prodMod P tmp) Sl)
    (hm : UnitMod m (2 ^ (64 * P.n))) {a : Nat} (ha : a ≤ K.H) :
    ∀ (ops : List FOp) {j : Nat} {V : List Nat} {E : Nat → Fin m} {s : State},
      Inv (prodMod P tmp) base size m Sl V E s → prodSlots ops = true →
      (∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x) → readsOk ops V = true → Held P m s → TabCtx K c i T s →
      SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a (K.chunk * j) s →
      WP isa (progs (K.opsSel P ops j)) s fun t => SharedKeep (prodMod P tmp) base (ops.map FOp.out) s t (selVW P) ∧
        Inv (prodMod P tmp) base size m Sl (validAfter ops V) (runOps ops E) t ∧
        SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a (K.chunk * selCount ops j) t
  | [], _, _, _, s, hI, _, _, _, _, _, hSt =>
    WP.block_nil ⟨⟨fun _ _ _ => rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, hI, hSt⟩
  | op :: ops, j, V, E, s, hI, hlt, hS, hR, hH, hT, hSt => by
    have R := selRegs hP
    have hKn : K.M.n = P.n := by rw [hKM]; rfl
    rw [readsOk, Bool.and_eq_true, List.all_eq_true] at hR
    simp only [decide_eq_true_eq] at hR
    have hlt₁ : prodSlots [op] = true := by
      simp only [prodSlots, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hlt ⊢; exact hlt.1
    have hlt₂ : prodSlots ops = true := by
      simp only [prodSlots, List.all_cons, Bool.and_eq_true] at hlt ⊢; exact hlt.2
    have hS₁ := hS op (List.mem_cons_self ..)
    -- The rest, after the operation.
    have rest : ∀ {j' : Nat} {s₁ : State}, SharedKeep (prodMod P tmp) base [op.out] s s₁ (selVW P) →
        Inv (prodMod P tmp) base size m Sl (op.out :: V) (op.run E) s₁ → s₁.syms = s.syms →
        SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a (K.chunk * j') s₁ →
        WP isa (progs (K.opsSel P ops j')) s₁ fun t =>
          SharedKeep (prodMod P tmp) base ((op :: ops).map FOp.out) s t (selVW P) ∧
          Inv (prodMod P tmp) base size m Sl (validAfter (op :: ops) V) (runOps (op :: ops) E) t ∧
          SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a (K.chunk * selCount ops j') t := fun k₁ I₁ sy₁ S₁ =>
      WP.mono (opsSel_ok hKM hP X hL hAl hm ha ops I₁ hlt₂ (fun q h => hS q (List.mem_cons_of_mem _ h)) hR.2
        (hH.keep k₁.held) (hT.keep hP k₁ sy₁) S₁) fun t ⟨k₂, I₂, S₂⟩ => ⟨k₁.trans k₂, I₂, S₂⟩
    -- An operation that is not woven.
    have plain : WP isa (opShared P (prodMod P tmp) op) s fun s₁ =>
        WP isa (progs (K.opsSel P ops j)) s₁ fun t =>
          SharedKeep (prodMod P tmp) base ((op :: ops).map FOp.out) s t (selVW P) ∧
          Inv (prodMod P tmp) base size m Sl (validAfter (op :: ops) V) (runOps (op :: ops) E) t ∧
          SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a (K.chunk * selCount ops j) t :=
      WP.mono_syms (opShared_ok hP hL hAl hm hI hlt₁ hS₁ hR.1 hH) fun s₁ ⟨k₁, I₁⟩ sy₁ =>
        rest (k₁.weaken _) I₁ sy₁ (hSt.of (hKn ▸ R.n8) ha (fun r _ => k₁.vec r List.not_mem_nil)
          (row_keep X hI.mod (hL.le _ (hS₁ _ (List.mem_cons_self ..))) k₁))
    cases op with
    | mul o x y =>
      rw [TCombCfg.opsSel, selCount]
      split
      · next hj =>
        simp only [prodSlots, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hlt₁
        exact WP.progs_cons (WP.mono_syms (prodSelCall_ok hKM hP X hL hAl hm hI hj ha hT hlt₁.1.1 hlt₁.1.2 hlt₁.2
          hS₁ hR.1 hH hSt) fun s₁ ⟨k₁, I₁, S₁⟩ sy₁ => rest k₁ I₁ sy₁ S₁)
      · exact WP.progs_cons plain
    | add o x y =>
      show WP isa (progs (opShared P K.M (.add o x y) :: K.opsSel P ops j)) s _
      rw [hKM]; exact WP.progs_cons plain
    | sub o x y =>
      show WP isa (progs (opShared P K.M (.sub o x y) :: K.opsSel P ops j)) s _
      rw [hKM]; exact WP.progs_cons plain

/-- `maddSel` runs the mixed addition, and selects the row's entry. -/
theorem maddSel_ok {K : TCombCfg} {P : ProdField} (hP : prodField? K.M = some P) {base : Addr} {size c i : Nat}
    {T : Addr} (X : SelCtx K base size c i T) (hlt : prodSlots (maddZIP K.S K.A K.E K.zzz) = true) {a : Nat}
    (ha : a ≤ K.H) {s : State} (hT : TabCtx K c i T s)
    (hSt : SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a 0 s) :
    RunsOps K.M C base size (maddZIP K.S K.A K.E K.zzz) (K.maddSel P) s
      fun t => SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a K.H t ∧ t.gpr .x30 = s.gpr .x30 := by
  obtain ⟨hP, tmp, hKM⟩ := prodField_eq hP
  have R := selRegs hP
  have hKn : K.M.n = P.n := by rw [hKM]; rfl
  rw [hKM]
  intro _ Sl hL hAl hm V E hI hS _ hR
  refine WP.mono (kept_ok hP (tmp := tmp) (W := (maddZIP K.S K.A K.E K.zzz).map FOp.out) (VW := selVW P) R.kv
    (Q := fun t => Inv (prodMod P tmp) base size C.p Sl (validAfter (maddZIP K.S K.A K.E K.zzz) V)
      (runOps (maddZIP K.S K.A K.E K.zzz) E) { s with mem := t.mem } ∧
      SelSt K (T + BitVec.ofNat 64 (c * K.tblBytes)) a K.H t)
    (fun x y em ev ⟨hi, hst⟩ => ⟨em ▸ hi, hst.of (hKn ▸ R.n8) ha (fun r _ => by rw [ev]) fun _ _ => by rw [em]⟩)
    hI.scr hI.mod hAl.mod fun q qs qm qrd qwr qsy qg qv qh => ?_) fun z ⟨k, i, st⟩ =>
      ⟨⟨k, i.of_same_mem (k.scr hI.scr) rfl⟩, st, k.gpr _ (prodRegs P hP).x30⟩
  refine WP.mono (opsSel_ok hKM hP X hL hAl hm ha _ (j := 0) (hI.of_same_mem qs qm) hlt hS hR qh
    ⟨(qg _ R.x19.2).trans hT.x19, by rw [qsy]; exact hT.tsym, by rw [qrd, qwr]; exact hT.reg⟩
    (hSt.of (hKn ▸ R.n8) ha (fun r hr => qv r (R.st r hr)) fun _ _ => by rw [qm])) fun t ⟨kt, it, st⟩ =>
      ⟨kt, it.of_same_mem ⟨hI.scr.x0, hI.scr.wr, hI.scr.nowrap, hI.scr.enc⟩ rfl, ?_⟩
  have e : K.chunk * selCount (maddZIP K.S K.A K.E K.zzz) 0 = K.H := by
    rw [show selCount (maddZIP K.S K.A K.E K.zzz) 0 = 8 from rfl, Nat.mul_comm]; exact X.h8
  rw [← e]; exact st

/-! ## The woven addition -/

private theorem selZeroL_ok (K : TCombCfg) (hn : K.M.n ≤ 8) {X : Addr} {a : Nat} {s : State}
    (e19 : s.v .v19 = dup2 (BitVec.ofNat 64 a)) (e28 : s.v .v28 = dup2 1) :
    WP isa (.block K.selZeroL) s fun t => SelSt K X a 0 t ∧ VKeep [.x6] (TCombCfg.selL K.M.n).wr s t := by
  have hG := selL_ok K.M.n hn
  have nb := selL_bcast K.M.n hn
  rw [TCombCfg.selZeroL]
  refine wp_vop (d := .v17) (x := 0) (by simp only [reduceVOpEval, TCombCfg.selL]) ?_
  refine WP.mono (selInits_ok _ hn (s := s.setV .v17 0) K.M.n (Nat.le_refl _)) fun t ⟨v₁, k₁⟩ => ?_
  have k : VKeep [.x6] (TCombCfg.selL K.M.n).wr s t :=
    ((VKeep.setV' s 0 (by simp [SelGroup.wr, TCombCfg.selL])).mono (fun _ h => absurd h List.not_mem_nil)
      fun _ h => h).trans (k₁.mono (fun _ h => h) (map_range_sub hG.acc_wr))
  refine ⟨⟨?_, fun i hi => ?_, (k.v _ (nb _ (by simp))).trans e19, (k.v _ (nb _ (by simp))).trans e28⟩, k⟩
  · rw [k₁.v _ (not_mem_map_range fun i hi e => hG.acc_o i hi (by rw [e]; exact List.mem_cons_self ..)),
      RegUpd.v_setV_self]
    exact dup2_zero.symm
  · rw [v₁ i hi, ite_f (show ¬ (1 ≤ a ∧ a ≤ 0) by omega_using [])]

/-- Before comb `c`'s woven selection in round `i`: the broadcasts, the selection's start, and both counters
in `x19`. -/
private theorem prepC_ok {K : TCombCfg} {base : Addr} {size B nc st i c : Nat} (X : Addr)
    (hO : HOk K C size nc st) {s : State} (hs : Scr s base size) (hi : i < st) (hc : c < nc)
    (hx : s.gpr .x19 = BitVec.ofNat 64 c) (hx' : s.gpr .x21 = BitVec.ofNat 64 i)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.prepC st)) s fun t =>
      t.gpr .x19 = BitVec.ofNat 64 (c + 4096 * i) ∧ SelSt K X (hIdx B K.w st c i + 1) 0 t ∧
      Keeps [.x2, .x3, .x4, .x16, .x5, .x19, .x6] s t ∧ t.syms = s.syms := by
  have hL := hO.lay
  have hw := hL.w
  obtain ⟨hwi, hst4, hNb⟩ := hO.bits hc
  unfold TCombCfg.prepC
  rw [WP.block_append_iff]
  refine WP.mono_syms (hdigitR_ok K hs (B := B) (c := c) (N := K.w * K.J) (by omega_using [hw]) hw.2 hO.ws hi hwi
    hNb hst4 hx hx' hbits) fun s₁ ⟨m₁, k₁⟩ sy₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (roundX3_ok s₁ (i := i) (by rw [k₁.gpr _ (by decide), hx'])) fun s₂ ⟨x₂, k₂⟩ sy₂ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (one5_ok s₂) fun s₄ ⟨e₄, k₄⟩ sy₄ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (bcastV_ok s₄) fun s₅ ⟨v19, v28, _, k₅⟩ sy₅ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (Mont.WP.block_novec (by unfold TCombCfg.packX3; decide) (packX3_ok (s := s₅) (c := c) (i := i)
    (by rw [k₅.gpr _ List.not_mem_nil, k₄.gpr _ (by decide), k₂.gpr _ (by decide), k₁.gpr _ (by decide), hx])
    (by rw [k₅.gpr _ List.not_mem_nil, k₄.gpr _ (by decide), x₂]))) fun s₆ ⟨⟨x₆, k₆⟩, v₆⟩ sy₆ => ?_
  refine WP.mono_syms (selZeroL_ok K hO.n8 (X := X) (a := hIdx B K.w st c i + 1)
    (by rw [v₆, v19, k₄.gpr _ (by decide), k₂.gpr _ (by decide), m₁]) (by rw [v₆, v28, e₄]))
    fun t ⟨S, k₇⟩ sy₇ => ⟨by rw [k₇.gpr _ (by decide)]; exact x₆, S, ?_, by rw [sy₇, sy₆, sy₅, sy₄, sy₂, sy₁]⟩
  exact ((k₁.mono (by decide)).trans (k₂.mono (by decide))).trans
    (((k₄.mono (by decide)).trans (k₅.keeps.mono fun _ h => absurd h List.not_mem_nil)).trans
      ((k₆.mono (by decide)).trans (k₇.keeps.mono (by decide))))

/-- What the woven addition needs: the field's shared product, offsets that its calls can take, and code
that leaves the link alone but for its calls. -/
structure SelMadd (K : TCombCfg) (P : ProdField) (st : Nat) : Prop where
  fld : prodField? K.M = some P
  sl : prodSlots (maddZIP K.S K.A K.E K.zzz) = true
  neg30 : (K.negYBy (K.hsignMaskR st)).all (fun i => !clobbers i .x30) = true

/-- The addition woven with the selection in the products' calls does what a woven addition must, and
keeps the link. -/
theorem weaveC_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {F : ProdField} (h : HWLoop K C size nc st P tbl) (hm : SelMadd K F st)
    {s₀ : State} (hs₀ : Scr s₀ base size) (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HFixedL K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {i c : Nat} {z z' : Int} {s : State} {g : Prop} (hi : i < st) (hc : c < nc)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - z'))
    (hI : HInvZ K C base size P s₀ s g z c) (hx' : s.gpr .x21 = BitVec.ofNat 64 i) (hE : HEntZ K C base P s z') :
    WP isa (K.weaveC F st) s fun s' => (HInvZ K C base size P s₀ s' g (z + z') c ∧ s'.gpr .x21 = BitVec.ofNat 64 i ∧
      HEntZ K C base P s' (hDig B K.w st c i)) ∧ s'.gpr .x30 = s.gpr .x30 := by
  have hO := h.O
  have hV := h.V
  have hn := hI.scr.nowrap
  have hL := hO.lay
  have hsum := h.sum
  have hA := hO.A
  have hw := hL.w
  have hn8 := hO.n8
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain ⟨hE3, hap⟩ := combLay_E hL.comb hA
  dsimp only [TCombCfg.toComb] at hE3 hap
  obtain hF' := hF.of_unch hL h.kb hs₀ hM₀ hI.unch hI.syms (by rw [hI.keep.rd, hI.keep.wr])
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  obtain hHle : K.H ≤ 128 := by
    rw [hHd]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw])) (by decide)
  obtain hH8 : 8 * K.chunk = K.H := by
    unfold TCombCfg.chunk; rw [hHd, show K.w - 1 = (K.w - 4) + 3 by omega_using [hw], Nat.pow_add]; omega_using []
  obtain hidx := hIdx_lt B K.w st c i
  obtain hmag : hIdx B K.w st c i + 1 ≤ K.H := by omega_using [hidx, hHd]
  obtain ⟨hreg, hout⟩ := rowW_ok (s := s) hV hF'.tbl hF.out (c := c) hc
  have X : SelCtx K base size c i T := ⟨hHle, hH8, by omega_using [hc, hsum], by omega_using [hi, hsum], hL.tbl.2, hout⟩
  unfold TCombCfg.weaveC
  refine WP.seq (WP.mono_syms (prepC_ok (B := B) (T + BitVec.ofNat 64 (c * K.tblBytes)) hO hI.scr hi (c := c) hc
    hI.x19 hx' hF'.bits) fun s₂ ⟨x19₂, S₂, k₂, sy₂⟩ _ => ?_)
  obtain hcl : ∀ r ∈ [Reg.x2, .x3, .x4, .x16, .x5, .x19, .x6], r ∈ tcombClob K.M.n := by
    intro r hr
    obtain hsub := fun r (hr : r ∈ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x9, .x16, .x17]) =>
      tcombClob_sub _ (Nat.le_succ_of_le hn8) r (List.mem_append_left _ hr)
    by_cases h9 : r = .x19
    · subst h9; exact combClob_tcombClob _ (by simp [combClob])
    · exact hsub _ (by revert r; decide)
  have E₂ := hE.of_eq (t := s₂) fun x _ => by rw [k₂.mem]
  -- `A += E`, and the row's entry in the accumulators.
  refine WP.seq (WP.mono_syms (zsumP_ok hL hA hO.law h.ord hV.hamb.onP hV.unit hI (hI.scr.of_keeps k₂ (by decide))
    (by rw [k₂.mem]; exact Unch.refl _ _ _) ((Keeps.regs k₂).mono hcl) x19₂ E₂.lt E₂.rep E₂.z sy₂ hsafe
    (maddSel_ok hm.fld X hm.sl hmag ⟨x19₂, by rw [sy₂]; exact hF'.tsym, by rw [k₂.rd, k₂.wr]; exact hreg⟩ S₂))
    fun t ⟨⟨It, Et⟩, St, t30⟩ syt => ?_)
  -- The accumulators to `E`, then the entry negated.
  unfold TCombCfg.finC
  rw [WP.block_append_iff]
  have hxy := hO.xy
  have hEy := (hE3 K.E.y (by simp)).1
  refine WP.mono_syms (qstoresV_ok (fun i => (TCombCfg.selL K.M.n).acc.getD i .v0) It.scr hL.e16.1 K.M.n
    (by omega_using [hEy, hxy])) fun sS ⟨wS, kS, _, OS⟩ syS => ?_
  have hsS := It.scr.of_keepRegs kS List.not_mem_nil
  have hone : K.one < 2 ^ (64 * K.M.n) := Nat.lt_trans hV.one_lt hO.pn
  obtain w : ∀ w < 2 * K.M.n, word sS.mem base (K.E.x + 8 * w) =
      selEW K t.mem (T + BitVec.ofNat 64 (c * K.tblBytes)) (hIdx B K.w st c i + 1) w := fun w hw => by
    rw [wS w hw, St.acc _ (by omega_using [hw]), selEW, ite_t (show 1 ≤ hIdx B K.w st c i + 1 ∧ hIdx B K.w st c i + 1 ≤ K.H
      from ⟨by omega_using [], hmag⟩), ite_t (by omega_using []), vdword_read16 _ _ (Nat.mod_lt _ (by decide)),
      BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 16 * K.M.n * (hIdx B K.w st c i + 1 - 1) + 16 * (w / 2) + 8 * (w % 2) =
        16 * K.M.n * (hIdx B K.w st c i + 1 - 1) + 8 * w by omega_using []]
  obtain XY := selXY_of_words K hxy (s := { sS with mem := t.mem }) hone w ⟨fun _ _ => rfl, rfl, rfl, rfl⟩ OS hsS
  have exS : wordsVal sS.mem base K.E.x K.M.n = _ := XY.x
  have eyS : wordsVal sS.mem base K.E.y K.M.n = _ := XY.y
  have US : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n)] t.mem sS.mem := XY.unch
  rw [ite_t (by omega_using []), Nat.add_sub_cancel] at exS eyS
  obtain IS' : HInvZ K C base size P s₀ sS g (z + z') (c + 4096 * i) :=
    It.entry hL hsS (US.mono fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with h | h <;> simp [h])
      (kS.mono fun _ h => absurd h List.not_mem_nil) (by rw [kS.gpr _ List.not_mem_nil]; exact It.x19) syS
  rw [WP.block_append_iff]
  refine WP.mono_syms (unpackR_ok (c := c) (i := i) (by omega_using [hc, hsum]) (by omega_using [hi, hsum]) IS'.x19)
    fun sU ⟨x21U, x19U, kU⟩ syU => ?_
  obtain IS := IS'.of_keeps kU (counters_clob _) (by decide) x19U syU
  rw [← kU.mem] at US exS eyS
  obtain hFt := hF.of_unch hL h.kb hs₀ hM₀ It.unch It.syms (by rw [It.keep.rd, It.keep.wr])
  obtain hFS := hF.of_unch hL h.kb hs₀ hM₀ IS.unch IS.syms (by rw [IS.keep.rd, IS.keep.wr])
  obtain ⟨hentx, henty⟩ := tbl_entry hFt.tbl hV.hamb.len hV.hamb.lenH (j := c) hc (m := hIdx B K.w st c i) hidx
    (Nat.lt_trans (Nat.mod_lt _ hp0) hO.pn) (Nat.lt_trans (Nat.mod_lt _ hp0) hO.pn)
  rw [← hHd, ← TCombCfg.tblBytes] at hentx henty
  -- `E.z` is unchanged since `s`.
  obtain ezS : wordsVal sU.mem base K.E.z K.M.n = wordsVal s.mem base K.E.z K.M.n := by
    rw [US.wordsVal (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact hap.2.1.symm
        · exact hap.2.2.symm) (by have := (hE3 K.E.z (by simp)).1; omega_using [this, hn]),
      Et _ (by simp), k₂.mem]
  refine WP.mono_syms (WP.nox30 (hnegByW_ok hO hV (.inr h.quiet.2) IS.scr IS.mod (c := c) hc IS.x19 hFS.bits hFS.zero
    (exS.trans hentx) (eyS.trans henty) (by show toM _ _ _ = _; rw [ezS]; exact hE.z)
    (by rw [ezS]; exact hE.lt _ (by simp)) (sg := K.hsignMaskR st)
    (fun hs' hx' he hb' => hsignMaskR_ok K hs' (by omega_using [hw]) hO.ws hi (hO.bits hc).1
      (hO.bits hc).2.2 (hO.bits hc).2.1 hx' (he.trans x21U) hb'))
    (by simpa only [instrs] using hm.neg30) rfl)
    fun s' ⟨⟨EP, ez', e21⟩, e30⟩ sy' => ⟨⟨IS.entry hL EP.scr EP.unch EP.keep (by rw [EP.x19]; exact IS.x19) sy',
      e21.trans x21U, ⟨EP.lt, EP.rep, ez'⟩⟩,
      by rw [e30, kU.gpr _ (by decide), kS.gpr _ List.not_mem_nil, t30, k₂.gpr _ (by decide)]⟩

/-- A call of the woven addition. -/
theorem weaveCallC_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {F : ProdField} {name : String} (h : HWLoop K C size nc st P tbl)
    (hm : SelMadd K F st) {s₀ : State} (hs₀ : Scr s₀ base size) (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HFixedL K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) :
    WeaveOk K C base size nc st P B s₀ (.call name (K.weaveC F st)) := by
  intro i c z z' s g hi hc hsafe hI hx' hE
  have hl : ∀ r ∈ linkRegs, r ∈ tcombClob K.M.n := fun r hr => by
    have hsub := tcombClob_sub _ (Nat.le_succ_of_le h.O.n8)
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hsub _ (by simp)
    · exact hsub _ (by simp)
    · simp [tcombClob]
  have I₁ : HInvZ K C base size P s₀ s.callEntry g z c :=
    ⟨⟨by rw [State.callEntry_gpr _ (by decide)]; exact hI.scr.x0, hI.scr.wr, hI.scr.nowrap, hI.scr.enc⟩,
      by rw [State.callEntry_gpr _ (by decide)]; exact hI.x19,
      hI.keep.trans ⟨fun r hr => State.callEntry_gpr _ fun h => hr (hl r h), rfl, rfl, rfl⟩, hI.unch, hI.mod, hI.lt,
      hI.rep, hI.syms⟩
  refine WP.callBodyW ?_
  obtain ⟨tr, t, et, ⟨It, t21, Et⟩, t30⟩ := weaveC_ok h hm hs₀ hM₀ hF hi hc hsafe I₁
    (by rw [State.callEntry_gpr _ (by decide)]; exact hx') (hE.of_eq fun _ _ => rfl)
  exact ⟨tr, t, et, t30, It, t21, Et⟩

/-- `[hHi 0]P` into `A` by `combLC`, as `combLWith_ok`. -/
theorem combLC_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {F : ProdField} {g : Prop} {s : State} {name : String}
    (X : WCtx K C base size nc st P tbl s B T g) (hm : SelMadd K F st) :
    WP isa (K.combLC name st) s fun s' => KeepRegs (tcombClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkA K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHi B K.w st nc 0) P)) := by
  unfold TCombCfg.combLC
  rw [hm.fld]
  have har : FieldCompilerCorrect (fun M ops => fprogB M ops true) size :=
    fun _ _ _ _ _ hL hAl hm ops _ _ _ hI hS hLo hR => fprogB_ok hL hAl hm ops hI hS hLo hR
  exact combLWith_ok (har.on _ _) (fun _ h => absurd h List.not_mem_nil) X (weaveCallC_ok X.h hm X.scr X.mod X.fix)

end VG.Proof.Weierstrass.AArch64
