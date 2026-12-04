module

import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.RejNttLoop
public import VerifiedGarbage.Proof.MlDsa.Sample.ExpandMask
import VerifiedGarbage.Proof.MlDsa.Sample.LeWord
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sample.Ball
public import VerifiedGarbage.Proof.MlDsa.Sample.Mem
public import VerifiedGarbage.Proof.MlKem.AArch64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Sha3.AArch64.Sums

/-!
# ML-DSA on AArch64: a step of `SampleInBall`

The polynomial `c` is kept in memory as the words that represent its
coefficients modulo `q` (`CStored`), from zeros. Setting a coefficient does
what `bStep` does to it and to `i` (in `x10`, with `256 - i` in `x11`), with
the sign bits not yet used in `x9` (`set_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sample.Ball

open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Only Keep MemTo wp_nil wp_mov wp_movz wp_movk1 wp_addImm wp_subImm wp_strw
  wp_ldrw wp_ldrx wp_ldrb wp_sub wp_add wp_lsr wp_lsl wp_and wp_madd ptr_zero ptr_add toNat_sub_n
  toNat_add_n toNat_lsl_n toNat_byte toNat_lsr toNat_readW32 count_loop eval_zero eval_nonzero eq_zero_iff
  ne_zero_iff)
open VG.Impl.MlDsa.AArch64.Sample
open VG.Impl.MlKem.AArch64 (mov)
open VG.Proof.MlDsa.Sample
open VG.Proof.MlDsa.AArch64.Sample.RejNtt (lt_bit movQ_ok q_eq)
open VG.Spec.MlDsa (Zq q ofInt IPoly n)
open VG.Proof.MlDsa (coeffAt)

/-- The polynomial `c` of `R` is stored at `p`, as elements of `ℤ_q`. -/
def CStored (m : Mem) (p : Addr) (c : IPoly) : Prop := ∀ k < 256, coeffAt m p k = zw (ofInt c[k]!)

/-- The sign bits, as a `u64`. -/
abbrev W (X : List Byte) : BitVec 64 := BitVec.ofNat 64 (leNat (X.take 8))

/-- The polynomial and `i` after `t` iterations. -/
abbrev St (X : List Byte) (τ t : Nat) : IPoly × Nat :=
  bFold τ (signs X) (Vector.replicate n 0, 256 - τ) ((X.drop 8).take t)

/-- The registers the loop writes. -/
abbrev lRegs : List Reg := [.x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15]

theorem take_succ'' (L : List Byte) {i : Nat} (h : i < L.length) : L.take (i + 1) = L.take i ++ [L.getD i 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- The sign bit of `i`. -/
theorem sign_bit {X : List Byte} {τ i : Nat} (hτ : τ ≤ 256) (hi0 : 256 - τ ≤ i) (hi : i < 256) (hτ' : τ ≤ 64) :
    (W X >>> (i - (256 - τ))).getLsbD 0 = (signs X).getD (i + τ - 256) false := by
  rw [BitVec.getLsbD_ushiftRight, Nat.add_zero, signs_getD, BitVec.getLsbD_ofNat,
    show i - (256 - τ) = i + τ - 256 by omega_arith, decide_eq_true (show i + τ - 256 < 64 by omega_arith), Bool.true_and]

/-- The word of the sign `b`, `1 + (q - 2) b`. -/
theorem sgn_word (x : BitVec 64) {v : BitVec 64} (hv : v.toNat = q - 2) {o : BitVec 64} (ho : o.toNat = 1) :
    (o + (x &&& o) * v).setWidth 32 = zw (ofInt (if x.getLsbD 0 then -1 else 1)) := by
  obtain hb : (x &&& o).toNat = if x.getLsbD 0 then 1 else 0 := by
    rw [BitVec.toNat_and, ho, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.getLsbD, Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    split <;> rename_i h <;> simp at h <;> omega_arith
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, hb, hv, ho, zw_toNat]
  split <;> decide

/-- `c[i] ← c[j]`, `c[j] ← ±1` (with the sign bit 0 of `x9`), `i` incremented. -/
theorem set_ok {aP : Addr} {c : IPoly} {i j : Nat} (hij : j ≤ i) (hi : i < 256) {s : State}
    (h26 : s.gpr .x26 = aP) (h6 : (s.gpr .x6).toNat = j) (h10 : (s.gpr .x10).toNat = i)
    (h11 : (s.gpr .x11).toNat = 256 - i) (h12 : (s.gpr .x12).toNat = q - 2) (h15 : (s.gpr .x15).toNat = 1)
    (hw : ∀ k < 256, InRegions s.wr (coeffAddr aP k) 4) (hst : CStored s.mem aP c) :
    WP isa (.block bSet) s fun s' =>
      Keep [.x8, .x13, .x14, .x9, .x10, .x11] s s' ∧ (s'.gpr .x10).toNat = i + 1 ∧ (s'.gpr .x11).toNat = 256 - (i + 1) ∧
      s'.gpr .x9 = s.gpr .x9 >>> 1 ∧
      CStored s'.mem aP ((c.set! i c[j]!).set! j (if (s.gpr .x9).getLsbD 0 then -1 else 1)) ∧
      Frame [polyR aP] s.mem s'.mem := by
  obtain addr : ∀ {x : BitVec 64} {k : Nat}, x.toNat = k → k < 256 → aP + x <<< 2 = coeffAddr aP k :=
    fun {x k} hx hk => by
      rw [coeffAddr]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [toNat_lsl_n (by rw [hx]; simp only [Nat.reducePow]; omega_arith), hx, BitVec.toNat_ofNat]; omega_arith
  refine wp_lsl (by decide) fun s₁ o₁ e₁ => wp_add fun s₂ o₂ e₂ => wp_lsl (by decide) fun s₃ o₃ e₃ =>
    wp_add fun s₄ o₄ e₄ => ?_
  obtain a8 : s₄.gpr .x8 = coeffAddr aP j := by
    rw [o₄.get .x8, o₃.get .x8, e₂, o₁.get .x26, h26, e₁]; exact addr h6 (by omega_arith)
  obtain a13 : s₄.gpr .x13 = coeffAddr aP i := by
    rw [e₄, o₃.get .x26, o₂.get .x26, o₁.get .x26, h26, e₃, o₂.get .x10, o₁.get .x10]; exact addr h10 hi
  obtain w4 : s₄.wr = s.wr := by rw [o₄.wr, o₃.wr, o₂.wr, o₁.wr]
  obtain r4 : s₄.rd = s.rd := by rw [o₄.rd, o₃.rd, o₂.rd, o₁.rd]
  obtain m4 : s₄.mem = s.mem := by rw [o₄.mem, o₃.mem, o₂.mem, o₁.mem]
  refine wp_ldrw (a := coeffAddr aP j) (by decide) (by rw [a8, ptr_zero])
    (by rw [r4, w4]; exact Proof.MlKem.AArch64.in_rd_wr (hw j (by omega_arith))) fun s₅ o₅ e₅ => ?_
  refine wp_strw (a := coeffAddr aP i) (by decide) (by rw [o₅.get .x13, a13, ptr_zero])
    (by rw [o₅.wr, w4]; exact hw i hi) fun s₆ o₆ => ?_
  refine wp_and fun s₇ o₇ e₇ => wp_madd fun s₈ o₈ e₈ => ?_
  refine wp_strw (a := coeffAddr aP j) (by decide)
    (by rw [o₈.get .x8, o₇.get .x8, o₆.gpr, o₅.get .x8, a8, ptr_zero])
    (by rw [o₈.wr, o₇.wr, o₆.wr, o₅.wr, w4]; exact hw j (by omega_arith)) fun s₉ o₉ => ?_
  refine wp_lsr (by decide) fun s₁₀ o₁₀ e₁₀ => wp_addImm (by decide) fun s₁₁ o₁₁ e₁₁ =>
    wp_subImm (by decide) fun s₁₂ o₁₂ e₁₂ => wp_nil ?_
  obtain k₈ := (((((((o₁.keep.trans o₂.keep).trans o₃.keep).trans o₄.keep).trans o₅.keep).trans o₆.keep).trans
    o₇.keep).trans o₈.keep).mono (rs' := [.x8, .x13, .x14]) (by decide)
  obtain k₅ := ((((o₁.keep.trans o₂.keep).trans o₃.keep).trans o₄.keep).trans o₅.keep).mono
    (rs' := [.x8, .x13, .x14]) (by decide)
  obtain v14 : s₈.gpr .x14 = s.gpr .x15 + (s.gpr .x9 &&& s.gpr .x15) * s.gpr .x12 := by
    rw [e₈, o₇.get .x15, o₇.get .x12, e₇, o₆.gpr, k₅.get .x9, k₅.get .x15, k₅.get .x12]
  obtain m₉ : s₉.mem = (s.mem.writeW (coeffAddr aP i) (s.mem.readW (coeffAddr aP j) 32)).writeW
      (coeffAddr aP j) (zw (ofInt (if (s.gpr .x9).getLsbD 0 then -1 else 1))) := by
    rw [o₉.mem, o₈.mem, o₇.mem, o₆.mem, v14, sgn_word _ h12 h15, e₅, o₅.mem, m4]
    congr 2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, toNat_readW32, Nat.mod_eq_of_lt (s.mem.readW _ 32).isLt]
  obtain k₁₂ := (((((((((((o₁.keep.trans o₂.keep).trans o₃.keep).trans o₄.keep).trans o₅.keep).trans
    o₆.keep).trans o₇.keep).trans o₈.keep).trans o₉.keep).trans o₁₀.keep).trans o₁₁.keep).trans
    o₁₂.keep).mono (rs' := [.x8, .x13, .x14, .x9, .x10, .x11]) (by decide)
  obtain m₁₂ : s₁₂.mem = s₉.mem := by rw [o₁₂.mem, o₁₁.mem, o₁₀.mem]
  refine ⟨k₁₂, ?_, ?_, ?_, fun k hk => ?_, ?_⟩
  · rw [o₁₂.get .x10, e₁₁, o₁₀.get .x10, o₉.gpr, k₈.get .x10, toNat_add_n (by rw [h10]; simp; omega_arith), h10]; rfl
  · rw [e₁₂, o₁₁.get .x11, o₁₀.get .x11, o₉.gpr, k₈.get .x11, toNat_sub_n (by rw [h11]; simp; omega_arith),
      h11]; simp; omega_arith
  · rw [o₁₂.get .x9, o₁₁.get .x9, e₁₀, o₉.gpr, k₈.get .x9]
  · rw [m₁₂, m₉, coeffAt_writeW _ _ hk (by omega_arith), coeffAt_writeW _ _ hk hi,
      ipoly_set!_get _ _ (by simp only [n]; omega_arith), ipoly_set!_get _ _ (by simp only [n]; omega_arith)]
    by_cases ejk : j = k
    · subst ejk; rw [ifT rfl, ifT rfl]
    · rw [ifF ejk, ifF ejk]
      by_cases eik : i = k
      · subst eik; rw [ifT rfl, ifT rfl, ← coeffAt_eq, hst j (by omega_arith)]
      · rw [ifF eik, ifF eik]; exact hst k hk
  · rw [m₁₂, m₉]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (coeff_contains _ hi)).writeW
      (List.mem_singleton_self _) _ (coeff_contains _ (by omega_arith))


end VG.Proof.MlDsa.AArch64.Sample.Ball
