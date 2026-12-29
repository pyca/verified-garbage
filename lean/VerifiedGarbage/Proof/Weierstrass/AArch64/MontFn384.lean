module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.MontFn
import VerifiedGarbage.Proof.Weierstrass.AArch64.MontSaves
import VerifiedGarbage.Proof.Mont.AArch64.P384Field.Product
import VerifiedGarbage.Proof.Mont.AArch64.P384Field.Reduce
import VerifiedGarbage.Proof.Mont.AArch64.Ops
import VerifiedGarbage.Proof.Mont.AArch64.Chain
import VerifiedGarbage.Proof.Mont.AArch64.Blocks
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Lit

/-!
# P-384's Montgomery product and square modulo `p` as functions on AArch64

`mulFn384` and `sqrFn384` (`Impl/Weierstrass/AArch64/Mont.lean`) are
`mulFnS`'s entry and exit (`mulFnOf_ok`) around the product (`prod_ok`) or the
square (`sqr_ok`), the reduction (`reduce_ok`), the conditional subtraction
against `p` in registers (`csubM_ok`) and the store.
-/

@[expose] public section

-- Powers of two up to `2^768` are evaluated.
set_option exponentiation.threshold 1024

namespace VG.Proof.Weierstrass.AArch64.Mont

open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass.AArch64.Mont
open VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono)
open VG.Impl.Mont.AArch64 (P384Field.prod P384Field.sqr P384Field.reduce P384Field.rs P384Field.tl P384Field.th)

/-- The registers holding `p`'s words. -/
abbrev ms384 : List Reg := [.x23, .x24, .x25, .x26, .x26, .x26]

theorem fn384_wp {body : List Instr} {s : State} {Q : State → Prop} : WP isa (fn384 body) s Q ↔
    WP isa (.block (zextCode ++ (saveCode 6 ++ (ptrsCode 6 ++ ((zero7 :: body ++ finish384) ++ restoreCode 6))))) s Q := by
  rw [fn384, WP.seq_iff, ← WP.block_append_iff]
  simp only [List.append_assoc, ptrsCode]

/-- The reduction of `T`, its conditional subtraction and the store. -/
theorem finish384_ok {s : State} {po : Addr} (hpo : PtrW s (roF 6) po (8 * 6)) (hz : s.gpr .x7 = 0)
    (hT : regsVal s (P384Field.tl ++ P384Field.th) < 2 ^ 384 * p384) :
    WP isa (.block finish384) s fun t =>
      (∀ r, r ∉ bodyW 6 → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
      Outside po 0 (8 * 6) s.mem t.mem ∧ wordsVal t.mem po 0 6 < p384 ∧
      wordsVal t.mem po 0 6 * 2 ^ (64 * 6) % p384 = regsVal s (P384Field.tl ++ P384Field.th) % p384 := by
  have hp : P384Field.p = p384 := by decide
  simp only [finish384, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (P384Field.reduce_ok hz (hp ▸ hT)) fun s₁ ⟨⟨V, hV, hlt, hmod⟩, k₁⟩ => ?_
  rw [hp] at hlt hmod
  have z₁ : s₁.gpr .x7 = 0 := by rw [k₁.gpr _ (by decide), hz]
  rw [WP.block_append_iff]
  refine WP.mono (sparseLoad_ok s₁ z₁) fun s₂ ⟨e23, e24, e25, e26, k₂⟩ => ?_
  have hrs : regsVal s₂ P384Field.rs = regsVal s₁ P384Field.rs := P384Field.regsVal_keep k₂ (by decide)
  have hm : regsVal s₂ ms384 = p384 := by
    simp only [regsVal, e23, e24, e25, e26]; decide
  have hV₂ : regsVal s₂ P384Field.rs + 2 ^ (64 * 6) * (s₂.gpr .x13).toNat = V := by
    rw [hrs, k₂.gpr .x13 (by decide)]; exact hV
  rw [WP.block_append_iff]
  refine WP.mono (csubM_ok (n := 6) (ts := P384Field.rs) (ms := ms384) (top := .x13) rfl rfl (by decide) (by decide)
    (by unfold Fresh; decide) (by decide) (by rw [k₂.gpr _ (by decide), z₁]) hm (by decide)
    (by rw [hV₂]; exact hlt)) fun s₃ ⟨e₃, k₃⟩ => ?_
  rw [hV₂] at e₃
  have K : ∀ r, r ∉ bodyW 6 → s₃.gpr r = s.gpr r := fun r hr => by
    have sub₁ : ∀ q ∈ P384Field.redW, q ∈ bodyW 6 := by decide
    have sub₂ : ∀ q ∈ [Reg.x23, .x24, .x25, .x26], q ∈ bodyW 6 := by decide
    have sub₃ : ∀ q ∈ Reg.x2 :: P384Field.rs ++ dRegs 6, q ∈ bodyW 6 := by decide
    rw [k₃.gpr r fun h => hr (sub₃ r h), k₂.gpr r fun h => hr (sub₂ r h), k₁.gpr r fun h => hr (sub₁ r h)]
  have hpo₃ : PtrW s₃ (roF 6) po (8 * 6) :=
    ⟨(K _ (by decide)).trans hpo.reg, by rw [k₃.wr, k₂.wr, k₁.wr]; exact hpo.st, hpo.enc, hpo.nowrap⟩
  refine WP.mono (storesR_ok P384Field.rs hpo₃ (by decide) rfl (by decide)) fun t ⟨e₄, k₄, O₄⟩ => ?_
  rw [e₃] at e₄
  have e₄' : wordsVal t.mem po 0 6 = V % p384 := e₄
  refine ⟨fun r hr => (k₄.gpr r (by simp)).trans (K r hr), by rw [k₄.rd, k₃.rd, k₂.rd, k₁.rd],
    by rw [k₄.wr, k₃.wr, k₂.wr, k₁.wr], by rw [k₄.sp, k₃.sp, k₂.sp, k₁.sp], ?_, ?_, ?_⟩
  · have hmem : s₃.mem = s.mem := by rw [k₃.mem, k₂.mem, k₁.mem]
    rw [← hmem]; exact O₄
  · rw [e₄']; exact Nat.mod_lt _ (by decide)
  · rw [e₄', Nat.mod_mul_mod, hmod]

theorem prod_lt {A B : Nat} (hA : A < 2 ^ 384) (hB : B < p384) : A * B < 2 ^ 384 * p384 := Nat.mul_lt_mul'' hA hB

theorem zero7_ok (s : State) : WP isa (.block [zero7]) s fun t =>
    t.gpr .x7 = 0 ∧ Keeps [.x7] s t := by
  refine WP.mono (movz0_ok s .x7) fun t ⟨e, k⟩ => ⟨e, k⟩

/-- `vg_p384_mul_mod_p`: `[o] = [a] [b] R⁻¹ mod p`, for `[b]` below `p`. -/
theorem mulFn384_ok {W : Nat} {s : State} (hp : Pre 6 W s)
    (hb : wordsVal s.mem (s.gpr .x0) (arg s .x3) 6 < p384) :
    WP isa mulFn384 s fun s' => KeepsAbi s s' ∧ Kept 6 (s.gpr .x0) (arg s .x1) s.mem s'.mem ∧
      (wordsVal s'.mem (s.gpr .x0) (arg s .x1) 6 < p384 ∧
      wordsVal s'.mem (s.gpr .x0) (arg s .x1) 6 * 2 ^ (64 * 6) % p384 =
        wordsVal s.mem (s.gpr .x0) (arg s .x2) 6 * wordsVal s.mem (s.gpr .x0) (arg s .x3) 6 % p384) ∧
      s'.gpr .x0 = s.gpr .x0 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      ∀ d, (∀ i < 10, d ≠ (slot i).1) → s'.v d = s.v d := by
  rw [mulFn384, fn384_wp]
  refine mulFnOf_ok (.inl rfl) (fun _ B => B < p384) (fun A B => A * B) (by decide +kernel) ?_ hp hb
  intro s base size hs pa pb po hpa hpb hpo hB
  rw [List.cons_append, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (zero7_ok s) fun s₁ ⟨z₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (P384Field.prod_ok (hpa.of_keeps k₁ (by decide)) (hpb.of_keeps k₁ (by decide)) (by decide) (by decide)
    rfl rfl (by decide) (by decide) z₁) fun s₂ ⟨e₂, k₂⟩ => ?_
  rw [k₁.mem] at e₂
  have hpo₂ : PtrW s₂ (roF 6) po (8 * 6) := ⟨by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide), hpo.reg],
    by rw [k₂.wr, k₁.wr]; exact hpo.st, hpo.enc, hpo.nowrap⟩
  refine WP.mono (finish384_ok hpo₂ (by rw [k₂.gpr _ (by decide), z₁])
    (by rw [e₂]; exact prod_lt (wordsVal_lt ..) hB)) fun t ⟨g, rd, wr, sp, O, lt, md⟩ => ?_
  have hmem : s₂.mem = s.mem := by rw [k₂.mem, k₁.mem]
  refine ⟨fun r hr => ?_, by rw [rd, k₂.rd, k₁.rd], by rw [wr, k₂.wr, k₁.wr], by rw [sp, k₂.sp, k₁.sp],
    by rw [← hmem]; exact O, lt, by rw [md, e₂]⟩
  have sub : ∀ q ∈ Reg.x7 :: P384Field.prodW, q ∈ bodyW 6 := by decide
  rw [g r hr, k₂.gpr r fun h => hr (sub r (List.mem_cons_of_mem _ h)),
    k₁.gpr r fun h => hr (sub r (by rw [List.mem_singleton.mp h]; exact List.mem_cons_self ..))]

/-- `vg_p384_sqr_mod_p`: `[o] = [a]² R⁻¹ mod p`, for `[a]` below `p`. -/
theorem sqrFn384_ok {W : Nat} {s : State} (hp : Pre 6 W s)
    (ha : wordsVal s.mem (s.gpr .x0) (arg s .x2) 6 < p384) :
    WP isa sqrFn384 s fun s' => KeepsAbi s s' ∧ Kept 6 (s.gpr .x0) (arg s .x1) s.mem s'.mem ∧
      (wordsVal s'.mem (s.gpr .x0) (arg s .x1) 6 < p384 ∧
      wordsVal s'.mem (s.gpr .x0) (arg s .x1) 6 * 2 ^ (64 * 6) % p384 =
        wordsVal s.mem (s.gpr .x0) (arg s .x2) 6 * wordsVal s.mem (s.gpr .x0) (arg s .x2) 6 % p384) ∧
      s'.gpr .x0 = s.gpr .x0 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      ∀ d, (∀ i < 10, d ≠ (slot i).1) → s'.v d = s.v d := by
  rw [sqrFn384, fn384_wp]
  refine mulFnOf_ok (.inl rfl) (fun A _ => A < p384) (fun A _ => A * A) (by decide +kernel) ?_ hp ha
  intro s base size hs pa pb po hpa hpb hpo hA
  rw [List.cons_append, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (zero7_ok s) fun s₁ ⟨z₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (P384Field.sqr_ok (hpa.of_keeps k₁ (by decide)) (by decide) rfl (by decide) z₁)
    fun s₂ ⟨e₂, k₂⟩ => ?_
  rw [k₁.mem] at e₂
  have hpo₂ : PtrW s₂ (roF 6) po (8 * 6) := ⟨by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide), hpo.reg],
    by rw [k₂.wr, k₁.wr]; exact hpo.st, hpo.enc, hpo.nowrap⟩
  refine WP.mono (finish384_ok hpo₂ (by rw [k₂.gpr _ (by decide), z₁])
    (by rw [e₂]; exact prod_lt (wordsVal_lt ..) hA)) fun t ⟨g, rd, wr, sp, O, lt, md⟩ => ?_
  have hmem : s₂.mem = s.mem := by rw [k₂.mem, k₁.mem]
  refine ⟨fun r hr => ?_, by rw [rd, k₂.rd, k₁.rd], by rw [wr, k₂.wr, k₁.wr], by rw [sp, k₂.sp, k₁.sp],
    by rw [← hmem]; exact O, lt, by rw [md, e₂]⟩
  have sub : ∀ q ∈ Reg.x7 :: P384Field.prodW, q ∈ bodyW 6 := by decide
  rw [g r hr, k₂.gpr r fun h => hr (sub r (List.mem_cons_of_mem _ h)),
    k₁.gpr r fun h => hr (sub r (by rw [List.mem_singleton.mp h]; exact List.mem_cons_self ..))]

/-! ## A modulus just below `2^384` -/

section Near
open VG.Proof.Ed25519 (Word64.addCarry_value)
open VG.Impl.Mont.AArch64 (P384Field.adds P384Field.subs P384Field.muls)
open VG.Proof.Mont.AArch64.P384Field (adc_ok mulh_ok muls_ok adds_ok subs_ok part part_sum part_keep part_append)

theorem _root_.VG.Proof.Ed25519.AArch64.Keeps.app {W W' : List Reg} {s t u : State} (h : Keeps W s t) (k : Keeps W' t u) :
    Keeps (W ++ W') s u :=
  (h.mono fun _ => List.mem_append_left _).trans (k.mono fun _ => List.mem_append_right _)

/-- `T`'s registers. -/
abbrev tN : List Reg := [.x8, .x9, .x10, .x11, .x12, .x13, .x14]
/-- The registers a row writes. -/
abbrev rowW : List Reg := [.x1, .x2, .x3, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x26, .x27]

/-- `T + x B` in eight words. -/
theorem prodN_ok {s : State} (hz : s.gpr .x7 = 0) (hT : regsVal s tN < 2 * 2 ^ 384) {is : List Instr} {Q : State → Prop}
    (h : ∀ t, regsVal t [.x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15] = regsVal s tN + (s.gpr .x1).toNat * regsVal s bsN →
      Keeps [.x2, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15] s t → WP isa (.block is) t Q) :
    WP isa (.block (P384Field.muls false .x1 true [.x8, .x9, .x10, .x11, .x12, .x13] bsN ++
      (.adc .x .x14 .x14 .x7 :: (P384Field.muls true .x1 true [.x9, .x10, .x11, .x12, .x13, .x14] bsN ++
        (.adc .x .x15 .x7 .x7 :: is))))) s Q := by
  rw [WP.block_append_iff]
  refine WP.mono (muls_ok (by decide) false true [.x8, .x9, .x10, .x11, .x12, .x13] bsN (.inr (by simp)) rfl (by decide)) fun s₂ ⟨e₂, k₂⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (adc_ok s₂ .x14 .x14 .x7) fun s₃ ⟨e₃, k₃, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (muls_ok (by decide) true true [.x9, .x10, .x11, .x12, .x13, .x14] bsN (.inr (by simp)) rfl (by decide)) fun s₄ ⟨e₄, k₄⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (adc_ok s₄ .x15 .x7 .x7) fun s₅ ⟨e₅, k₅, _⟩ => ?_
  have k13 := k₂.app k₃
  have hp := part_sum (s.gpr .x1).toNat s bsN
  rw [k13.gpr .x1 (by decide), part_keep k13 (by decide)] at e₄
  rw [k₂.gpr .x14 (by decide), k₂.gpr .x7 (by decide), hz] at e₃
  rw [k₄.gpr .x7 (by decide), k13.gpr .x7 (by decide), hz] at e₅
  refine h s₅ ?_ (((k13.app k₄).app k₅).mono (by decide))
  simp only [regsVal, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, k₅.gpr .x8 (by decide), k₅.gpr .x9 (by decide), k₅.gpr .x10 (by decide), k₅.gpr .x11 (by decide),
    k₅.gpr .x12 (by decide), k₅.gpr .x13 (by decide), k₅.gpr .x14 (by decide), k₄.gpr .x8 (by decide), k₃.gpr .x8 (by decide),
    k₃.gpr .x9 (by decide), k₃.gpr .x10 (by decide), k₃.gpr .x11 (by decide), k₃.gpr .x12 (by decide), k₃.gpr .x13 (by decide),
    ite_true, Bool.toNat_false, Nat.add_zero, Nat.mul_zero, show (0 : BitVec 64).toNat = 0 from rfl] at e₂ e₃ e₄ e₅ hT ⊢
  have c₂ := Bool.toNat_le s₂.c
  have c₄ := Bool.toNat_le s₄.c
  rw [Nat.mod_eq_of_lt (by omega_using [c₂, hT])] at e₃
  rw [Nat.mod_eq_of_lt (by omega_using [c₄])] at e₅
  simp only [regsVal, Nat.mul_zero, Nat.add_zero] at hp
  omega_using [hp, e₂, e₃, e₄, e₅]

/-- `u = T d⁻¹` and `(u d) / 2^64`. -/
theorem quotN_ok {s : State} (hz : s.gpr .x7 = 0) {D : Nat} (hD : regsVal s [.x23, .x24, .x25] = D)
    (hk : D * (s.gpr .x6).toNat % 2 ^ 64 = 1) {is : List Instr} {Q : State → Prop}
    (h : ∀ t, 2 ^ 64 * regsVal t [.x8, .x26, .x2] + (s.gpr .x8).toNat = (t.gpr .x1).toNat * D →
      Keeps [.x1, .x2, .x8, .x26] s t → WP isa (.block is) t Q) :
    WP isa (.block (([.mul .x .x1 .x8 .x6,
        .umulh .x8 .x1 .x23, .mul .x .x2 .x1 .x24, .adds .x .x8 .x8 .x2,
        .umulh .x26 .x1 .x24, .mul .x .x2 .x1 .x25, .adcs .x .x26 .x26 .x2,
        .umulh .x2 .x1 .x25, .adc .x .x2 .x2 .x7] : List Instr) ++ is)) s Q := by
  simp only [List.cons_append, List.nil_append]
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (mulh_ok s false .x1 .x8 .x6) fun s₁ ⟨e₁, k₁, _⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (mulh_ok s₁ true .x8 .x1 .x23) fun s₂ ⟨e₂, k₂, _⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (mulh_ok s₂ false .x2 .x1 .x24) fun s₃ ⟨e₃, k₃, _⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (addc_ok s₃ .x8 .x8 .x2 true (c := false) rfl) fun s₄ ⟨e₄, c₄, k₄⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (mulh_ok s₄ true .x26 .x1 .x24) fun s₅ ⟨e₅, k₅, c₅⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (mulh_ok s₅ false .x2 .x1 .x25) fun s₆ ⟨e₆, k₆, c₆⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (addc_ok s₆ .x26 .x26 .x2 false (c := s₆.c) rfl) fun s₇ ⟨e₇, c₇, k₇⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (mulh_ok s₇ true .x2 .x1 .x25) fun s₈ ⟨e₈, k₈, c₈⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (adc_ok s₈ .x2 .x2 .x7) fun t ⟨e₉, k₉, _⟩ => ?_
  have v₄ := Word64.addCarry_value (s₃.gpr .x8) (s₃.gpr .x2) false
  rw [← e₄, ← c₄] at v₄
  have v₇ := Word64.addCarry_value (s₆.gpr .x26) (s₆.gpr .x2) s₆.c
  rw [← e₇, ← c₇, c₆, c₅] at v₇
  have K₂ := k₁.app k₂
  have K₄ := (K₂.app k₃).app k₄
  have K₅ := K₄.app k₅
  have K₇ := (K₅.app k₆).app k₇
  have K₈ := K₇.app k₈
  have x₈ : t.gpr .x8 = s₄.gpr .x8 := by
    rw [k₉.gpr _ (by decide), k₈.gpr _ (by decide), k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (by decide)]
  have x₂₆ : t.gpr .x26 = s₇.gpr .x26 := by rw [k₉.gpr _ (by decide), k₈.gpr _ (by decide)]
  have a₂ : s₂.gpr .x1 = s₁.gpr .x1 := k₂.gpr _ (by decide)
  have a₄ : s₄.gpr .x1 = s₁.gpr .x1 := by rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), a₂]
  have a₅ : s₅.gpr .x1 = s₁.gpr .x1 := by rw [k₅.gpr _ (by decide), a₄]
  have a₇ : s₇.gpr .x1 = s₁.gpr .x1 := by rw [k₇.gpr _ (by decide), k₆.gpr _ (by decide), a₅]
  have aₜ : t.gpr .x1 = s₁.gpr .x1 := by rw [k₉.gpr _ (by decide), k₈.gpr _ (by decide), a₇]
  refine h t ?_ ((K₈.app k₉).mono (by decide))
  simp only [ite_true, Bool.false_eq_true, ite_false] at e₁ e₂ e₃ e₅ e₆ e₈
  rw [k₁.gpr .x23 (by decide)] at e₂
  rw [a₂, K₂.gpr .x24 (by decide)] at e₃
  rw [a₄, K₄.gpr .x24 (by decide)] at e₅
  rw [a₅, K₅.gpr .x25 (by decide)] at e₆
  rw [a₇, K₇.gpr .x25 (by decide)] at e₈
  rw [e₈, K₈.gpr .x7 (by decide), hz, c₈] at e₉
  rw [e₃, k₃.gpr .x8 (by decide), e₂] at v₄
  rw [e₆, k₆.gpr .x26 (by decide), e₅] at v₇
  have hlow : (s₁.gpr .x1).toNat * (s.gpr .x23).toNat % 2 ^ 64 = (s.gpr .x8).toNat := by
    have hd : D % 2 ^ 64 = (s.gpr .x23).toNat := by
      rw [← hD, regsVal, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s.gpr .x23).isLt]
    rw [e₁, Nat.mod_mul_mod, ← hd, Nat.mul_mod_mod, Nat.mul_assoc, ← Nat.mul_mod_mod, Nat.mul_comm _ D, hk, Nat.mul_one,
      Nat.mod_eq_of_lt (s.gpr .x8).isLt]
  have hu := (s₁.gpr .x1).isLt
  have h25 := (s.gpr .x25).isLt
  have hq : (s₁.gpr .x1).toNat * (s.gpr .x25).toNat / 2 ^ 64 + 1 < 2 ^ 64 := by
    have : (s₁.gpr .x1).toNat * (s.gpr .x25).toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt hu) (Nat.le_sub_one_of_lt h25)
    omega_using [this]
  have c := Bool.toNat_le s₇.c
  rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero, Nat.mod_eq_of_lt (by omega_using [hq, c])] at e₉
  rw [← hD]
  simp only [regsVal, Nat.mul_zero, Nat.add_zero, x₈, x₂₆, aₜ, e₉, Nat.mul_add, Nat.mul_left_comm _ (2 ^ 64)]
  simp only [Bool.toNat_false, Nat.add_zero] at v₄
  generalize (s₁.gpr .x1).toNat * (s.gpr .x23).toNat = q0 at *
  generalize (s₁.gpr .x1).toNat * (s.gpr .x24).toNat = q1 at *
  generalize (s₁.gpr .x1).toNat * (s.gpr .x25).toNat = q2 at *
  omega_using [v₄, v₇, hlow]

theorem tailN_ok (s : State) : WP isa (.block [.addImm .x (raF 6) (raF 6) 8, .subImm .x .x3 .x3 1]) s fun t =>
    t.gpr .x27 = s.gpr .x27 + 8 ∧ t.gpr .x3 = s.gpr .x3 - 1 ∧ Keeps [.x3, .x27] s t := by
  apply WP.of_runBlock
  refine ⟨_, rfl, rfl, rfl, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  exact (RegUpd.gpr_write_of_ne _ _ _ hr.1).trans (RegUpd.gpr_write_of_ne _ _ _ hr.2)

/-- A row: `T = (T + x B + u m) / 2^64`, for `m = 2^384 - D`. -/
theorem rowN_ok {s : State} {pa : Addr} (hpa : Ptr s .x27 pa 8) (hz : s.gpr .x7 = 0) {D : Nat}
    (hD : regsVal s [.x23, .x24, .x25] = D) (hk : D * (s.gpr .x6).toNat % 2 ^ 64 = 1)
    (hT : regsVal s tN < 2 * 2 ^ 384) :
    WP isa (.block rowN) s fun t =>
      (∃ u < 2 ^ 64, 2 ^ 64 * regsVal t tN + u * D = regsVal s tN + (word s.mem pa 0).toNat * regsVal s bsN + u * 2 ^ 384) ∧
      t.gpr .x27 = s.gpr .x27 + 8 ∧ t.gpr .x3 = s.gpr .x3 - 1 ∧ Keeps rowW s t := by
  rw [rowN, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (loadsR_ok [.x1] (a := 0) hpa (by decide) rfl (by decide) (by decide)) fun s₁ ⟨e₁, k₁, _⟩ => ?_
  simp only [regsVal, wordsVal, List.length_singleton, Nat.mul_zero, Nat.add_zero] at e₁
  refine prodN_ok (by rw [k₁.gpr _ (by decide), hz]) (by rw [P384Field.regsVal_keep k₁ (by decide)]; exact hT) fun s₂ e₂ k₂ => ?_
  have K₂ := k₁.app k₂
  refine quotN_ok (D := D) (by rw [K₂.gpr _ (by decide), hz]) (by rw [P384Field.regsVal_keep K₂ (by decide), hD])
    (by rw [K₂.gpr _ (by decide), hk]) fun s₃ e₃ k₃ => ?_
  have K₃ := K₂.app k₃
  rw [WP.block_append_iff]
  refine WP.mono (adds_ok true [.x14, .x15] [.x14, .x15] [.x1, .x7] (.inr (by simp)) rfl rfl (by decide)) fun s₄ ⟨e₄, k₄⟩ => ?_
  have K₄ := K₃.app k₄
  rw [WP.block_append_iff]
  refine WP.mono (subs_ok true [.x8, .x9, .x10, .x11, .x12, .x13, .x14] [.x9, .x10, .x11, .x12, .x13, .x14, .x15]
    [.x8, .x26, .x2, .x7, .x7, .x7, .x7] (.inr (by simp)) rfl rfl (by decide)) fun s₅ ⟨e₅, k₅⟩ => ?_
  have K₅ := K₄.app k₅
  refine WP.mono (tailN_ok s₅) fun t ⟨g27, g3, k₆⟩ => ⟨⟨(s₃.gpr .x1).toNat, (s₃.gpr .x1).isLt, ?_⟩,
    by rw [g27, K₅.gpr _ (by decide)], by rw [g3, K₅.gpr _ (by decide)], (K₅.app k₆).mono (by decide)⟩
  rw [P384Field.regsVal_keep k₆ (by decide)]
  rw [e₁, P384Field.regsVal_keep k₁ (by decide), P384Field.regsVal_keep k₁ (by decide)] at e₂
  have hx := (word s.mem pa 0).isLt
  have hB : regsVal s bsN < 2 ^ 384 := regsVal_lt s bsN
  have hXB : (word s.mem pa 0).toNat * regsVal s bsN ≤ (2 ^ 64 - 1) * 2 ^ 384 :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt hx) (Nat.le_of_lt hB)
  have hr := regsVal_lt s₅ tN
  have hA := regsVal_lt s₄ [.x14, .x15]
  have hP := regsVal_lt s₂ [.x9, .x10, .x11, .x12, .x13]
  have hu := (s₃.gpr .x1).isLt
  have hDlt : D < 2 ^ 192 := hD ▸ regsVal_lt s [.x23, .x24, .x25]
  have huD : (s₃.gpr .x1).toNat * D ≤ (s₃.gpr .x1).toNat * 2 ^ 192 := Nat.mul_le_mul_left _ (Nat.le_of_lt hDlt)
  have z₃ : regsVal s₃ [.x1, .x7] = (s₃.gpr .x1).toNat := by
    simp only [regsVal, K₃.gpr .x7 (by decide), hz]; rfl
  have z₄ : regsVal s₄ [.x8, .x26, .x2, .x7, .x7, .x7, .x7] = regsVal s₃ [.x8, .x26, .x2] := by
    simp only [regsVal, K₄.gpr .x7 (by decide), hz, k₄.gpr .x8 (by decide), k₄.gpr .x26 (by decide), k₄.gpr .x2 (by decide)]; rfl
  have p₂ : regsVal s₂ [.x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15] =
      (s₂.gpr .x8).toNat + 2 ^ 64 * (regsVal s₂ [.x9, .x10, .x11, .x12, .x13] + 2 ^ 320 * regsVal s₂ [.x14, .x15]) :=
    congrArg (fun v => (s₂.gpr .x8).toNat + 2 ^ 64 * v) (regsVal_append s₂ [.x9, .x10, .x11, .x12, .x13] [.x14, .x15])
  have p₄ : regsVal s₄ [.x9, .x10, .x11, .x12, .x13, .x14, .x15] =
      regsVal s₂ [.x9, .x10, .x11, .x12, .x13] + 2 ^ 320 * regsVal s₄ [.x14, .x15] := by
    refine (regsVal_append s₄ [.x9, .x10, .x11, .x12, .x13] [.x14, .x15]).trans ?_
    rw [P384Field.regsVal_keep (k₃.app k₄) (rs := [.x9, .x10, .x11, .x12, .x13]) (by decide)]; rfl
  rw [p₂] at e₂
  rw [z₃, P384Field.regsVal_keep k₃ (rs := [.x14, .x15]) (by decide)] at e₄
  rw [z₄, p₄] at e₅
  have hc := Bool.toNat_le s₄.c
  have hc' := Bool.toNat_le (!s₅.c)
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, ite_true, Bool.toNat_false, Bool.not_true, Nat.add_zero] at e₄ e₅ hr hA hP
  generalize (s₃.gpr .x1).toNat * D = uD at *
  generalize (word s.mem pa 0).toNat * regsVal s bsN = XB at *
  generalize regsVal s tN = T at *
  generalize regsVal s₅ tN = R at *
  generalize regsVal s₄ [.x14, .x15] = A' at *
  generalize regsVal s₂ [.x14, .x15] = A at *
  generalize regsVal s₂ [.x9, .x10, .x11, .x12, .x13] = P at *
  generalize regsVal s₃ [.x8, .x26, .x2] = E at *
  generalize (s₃.gpr .x1).toNat = u at *
  omega_using [e₂, e₃, e₄, e₅, hr, hA, hP, hu, hc, hc', huD, hXB, hT]

/-- What the rows have after `6 - k` of them. -/
structure RowInv (s : State) (pa : Addr) (m k : Nat) (t : State) : Prop where
  le : k ≤ 6
  a : t.gpr .x27 = pa + BitVec.ofNat 64 (8 * (6 - k))
  n : t.gpr .x3 = BitVec.ofNat 64 k
  lt : regsVal t tN < regsVal s bsN + m
  v : ∃ U, 2 ^ (64 * (6 - k)) * regsVal t tN = wordsVal s.mem pa 0 (6 - k) * regsVal s bsN + U * m
  fr : Keeps rowW s t
  vec : t.v = s.v

theorem rows_step {s : State} {pa : Addr} (hpa : Ptr s .x27 pa (8 * 6)) (hz : s.gpr .x7 = 0) {D m : Nat}
    (hD : regsVal s [.x23, .x24, .x25] = D) (hk : D * (s.gpr .x6).toNat % 2 ^ 64 = 1) (hm : m + D = 2 ^ 384)
    (hB : regsVal s bsN < m) {k : Nat} {t : State} (I : RowInv s pa m (k + 1) t) :
    WP isa (.block rowN) t fun u => RowInv s pa m k u ∧ (u.gpr .x3 = 0 ↔ k = 0) := by
  have hk6 := I.le
  have hw : word t.mem (pa + BitVec.ofNat 64 (8 * (6 - (k + 1)))) 0 = word s.mem pa (0 + 8 * (6 - (k + 1))) := by
    rw [I.fr.mem]
    show s.mem.readW (off (off pa _) 0) 64 = s.mem.readW (off pa _) 64
    rw [off_off]
    congr 2
    omega_using []
  have hp : Ptr t .x27 (pa + BitVec.ofNat 64 (8 * (6 - (k + 1)))) 8 :=
    ⟨I.a, fun d hd => by
      have := hpa.ld (8 * (6 - (k + 1)) + d) (by omega_using [hd])
      rw [I.fr.rd, I.fr.wr, BitVec.add_assoc, ← BitVec.ofNat_add]; exact this, by decide⟩
  refine WP.mono (WP.block_novec (by decide) (rowN_ok (D := D) hp (by rw [I.fr.gpr _ (by decide), hz])
    (by rw [VG.Proof.Mont.AArch64.P384Field.regsVal_keep I.fr (by decide), hD]) (by rw [I.fr.gpr _ (by decide), hk])
    (Nat.lt_trans I.lt (by omega_using [hB, hm])))) fun u ⟨⟨⟨c, hc, e⟩, g27, g3, K⟩, V⟩ => ?_
  rw [hw, VG.Proof.Mont.AArch64.P384Field.regsVal_keep I.fr (rs := bsN) (by decide)] at e
  have hlt := I.lt
  obtain ⟨U, hU⟩ := I.v
  have hx := (word s.mem pa (0 + 8 * (6 - (k + 1)))).isLt
  have n' : u.gpr .x3 = BitVec.ofNat 64 k := by
    rw [g3, I.n, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have e' : 2 ^ 64 * regsVal u tN = regsVal t tN + (word s.mem pa (0 + 8 * (6 - (k + 1)))).toNat * regsVal s bsN + c * m := by
    have : c * 2 ^ 384 = c * m + c * D := by rw [← Nat.mul_add, hm]
    omega_using [this, e]
  have i6 : 6 - k = 6 - (k + 1) + 1 := by omega_using [hk6]
  refine ⟨⟨by omega_using [hk6], ?_, n', ?_, ⟨U + 2 ^ (64 * (6 - (k + 1))) * c, ?_⟩, (I.fr.trans K).mono (by decide), V.trans I.vec⟩, ?_⟩
  · rw [g27, I.a, BitVec.add_assoc, i6, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; rfl
  · have h1 : (word s.mem pa (0 + 8 * (6 - (k + 1)))).toNat * regsVal s bsN ≤ (2 ^ 64 - 1) * regsVal s bsN := Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hx)
    have h2 : c * m ≤ (2 ^ 64 - 1) * m := Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hc)
    omega_using [e', h1, h2, hlt]
  · rw [i6, wordsVal_succ_top, pow64_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ 64), Nat.mul_assoc (2 ^ _), Nat.mul_comm _ (2 ^ 64)] 
    rw [e', Nat.mul_add, Nat.mul_add, hU]
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega_using []
  · rw [n']; exact (by decide : ∀ k < 6, BitVec.ofNat 64 k = 0 ↔ k = 0) k (by omega_using [hk6])

theorem rows_ok {s : State} {pa : Addr} (hpa : Ptr s .x27 pa (8 * 6)) (hz : s.gpr .x7 = 0) {D m : Nat}
    (hD : regsVal s [.x23, .x24, .x25] = D) (hk : D * (s.gpr .x6).toNat % 2 ^ 64 = 1) (hm : m + D = 2 ^ 384)
    (hB : regsVal s bsN < m) (hT : regsVal s tN = 0) (hc : s.gpr .x3 = 6) :
    WP isa (.loop (.block rowN) (.nonzero .x .x3)) s (RowInv s pa m 0) := by
  refine WP.loop (M := isa) (fun k t => ∃ i, k = i + 1 ∧ RowInv s pa m (i + 1) t) (fun k t ⟨i, hi, I⟩ => ?_) 6 s
    ⟨5, rfl, ⟨by decide, by rw [hpa.reg]; exact (BitVec.add_zero _).symm, hc, by rw [hT]; omega_using [hB], ⟨0, by rw [hT]; simp [wordsVal]⟩,
      ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
  refine WP.mono (rows_step hpa hz hD hk hm hB I) fun u ⟨J, hz'⟩ => ?_
  have hv : isa.eval (.nonzero .x .x3) u = some (u.gpr .x3 != 0) :=
    congrArg (fun x : BitVec 64 => some (x != 0)) (BitVec.setWidth_eq _)
  match i with
  | 0 => exact .inl ⟨by rw [hv, show u.gpr .x3 = 0 from hz'.mpr rfl]; rfl, J⟩
  | i + 1 =>
    exact .inr ⟨by rw [hv, show (u.gpr .x3 != 0) = true from bne_iff_ne.mpr fun e => absurd (hz'.mp e) (Nat.succ_ne_zero i)],
      i + 1, by omega_using [hi], i, rfl, J⟩

/-- Adding `D` and `2^448 - 2^384` to `T` carries if and only if `T` is at least `m`, and then leaves `T - m`. -/
theorem pickN_eq {D m T R L h h' : Nat} {c : Bool} (hm : m + D = 2 ^ 384) (hT : T < 2 * m)
    (e : R + 2 ^ 384 * h' + 2 ^ 448 * c.toNat = T + (D + 2 ^ 384 * (2 ^ 64 - 1))) (hR : R < 2 ^ 384) (hL : L < 2 ^ 384)
    (hh : h' < 2 ^ 64) (hTL : T = L + 2 ^ 384 * h) : (if (!c) = true then L else R) = T % m := by
  cases c
  · have hlt : T < m := by simp only [Bool.toNat_false] at e; omega
    rw [Nat.mod_eq_of_lt hlt]
    simp only [Bool.not_false, ite_true]
    omega
  · have hle : m ≤ T := by simp only [Bool.toNat_true] at e; omega
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
    simp only [Bool.toNat_true] at e
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    omega

theorem endN_ok {s : State} {po : Addr} (hpo : PtrW s .x19 po (8 * 6)) (hz : s.gpr .x7 = 0) {D m : Nat}
    (hD : regsVal s [.x23, .x24, .x25] = D) (hm : m + D = 2 ^ 384) (hT : regsVal s tN < 2 * m) :
    WP isa (.block endN) s fun t =>
      wordsVal t.mem po 0 6 = regsVal s tN % m ∧ Outside po 0 (8 * 6) s.mem t.mem ∧
      t.gpr .x27 = s.gpr .x27 - 48 ∧ KeepRegs [.x1, .x3, .x4, .x5, .x6, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x27] s t := by
  rw [endN, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (Q := fun t : State => t.gpr .x3 = -1 ∧ Keeps [.x3] s t) (WP.of_runBlock ⟨_, rfl, by simp only [RegUpd.gpr_write_self]; rfl,
    fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl, rfl⟩) fun s₁ ⟨e₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (adds_ok true [.x4, .x5, .x6, .x16, .x17, .x1, .x14] tN [.x23, .x24, .x25, .x7, .x7, .x7, .x3]
    (.inr (by simp)) rfl rfl (by decide)) fun s₂ ⟨e₂, k₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (selectsR_ok [.x8, .x9, .x10, .x11, .x12, .x13] [.x4, .x5, .x6, .x16, .x17, .x1] (!s₂.c) rfl
    (by unfold Fresh; decide) (by unfold DRegs; decide) (Bool.not_not _).symm) fun s₃ ⟨e₃, k₃, _⟩ => ?_
  have K₃ := (k₁.app k₂).app k₃
  rw [WP.block_append_iff]
  refine WP.mono (storesR_ok [.x8, .x9, .x10, .x11, .x12, .x13] (rn := .x19) (o := 0)
    ⟨(K₃.gpr _ (by decide)).trans hpo.reg, by rw [K₃.wr]; exact hpo.st, hpo.enc, hpo.nowrap⟩ (by decide) rfl (by decide)) fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  refine WP.of_runBlock ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · show wordsVal s₄.mem po 0 6 = _
    refine e₄.trans (e₃.trans ?_)
    have h₁ : regsVal s₁ [.x23, .x24, .x25, .x7, .x7, .x7, .x3] = D + 2 ^ 384 * (2 ^ 64 - 1) := by
      rw [← hD]
      simp only [regsVal, e₁, k₁.gpr .x7 (by decide), k₁.gpr .x23 (by decide), k₁.gpr .x24 (by decide), k₁.gpr .x25 (by decide), hz,
        show (0 : BitVec 64).toNat = 0 from rfl, show (-1 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
      omega_using []
    have h₂ : regsVal s₂ [.x4, .x5, .x6, .x16, .x17, .x1, .x14] =
        regsVal s₂ [.x4, .x5, .x6, .x16, .x17, .x1] + 2 ^ 384 * (s₂.gpr .x14).toNat := by
      refine (regsVal_append s₂ [.x4, .x5, .x6, .x16, .x17, .x1] [.x14]).trans ?_
      rw [P384Field.regsVal_single]; rfl
    have h₃ : regsVal s tN = regsVal s₂ [.x8, .x9, .x10, .x11, .x12, .x13] + 2 ^ 384 * (s.gpr .x14).toNat := by
      refine (regsVal_append s [.x8, .x9, .x10, .x11, .x12, .x13] [.x14]).trans ?_
      rw [P384Field.regsVal_single, ← P384Field.regsVal_keep (k₁.app k₂) (rs := [.x8, .x9, .x10, .x11, .x12, .x13]) (by decide)]; rfl
    have hs : regsVal s₂ [.x4, .x5, .x6, .x16, .x17, .x1, .x14] + 2 ^ 448 * s₂.c.toNat =
        regsVal s₁ tN + regsVal s₁ [.x23, .x24, .x25, .x7, .x7, .x7, .x3] := by
      simpa only [ite_true, Bool.toNat_false, Nat.add_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
        Nat.reduceMul] using e₂
    rw [h₁, h₂, P384Field.regsVal_keep k₁ (by decide)] at hs
    have b₁ := regsVal_lt s₂ [.x4, .x5, .x6, .x16, .x17, .x1]
    have b₂ := regsVal_lt s₂ [.x8, .x9, .x10, .x11, .x12, .x13]
    have b₃ := (s₂.gpr .x14).isLt
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at b₁ b₂
    exact pickN_eq (R := regsVal s₂ [.x4, .x5, .x6, .x16, .x17, .x1]) (L := regsVal s₂ [.x8, .x9, .x10, .x11, .x12, .x13])
      (h := (s.gpr .x14).toNat) (h' := (s₂.gpr .x14).toNat) hm hT
      hs b₁ b₂ b₃ h₃
  · intro x hx
    show s₄.mem x = _
    rw [O₄ x hx, K₃.mem]
  · show s₄.gpr .x27 - 48 = _
    rw [k₄.gpr _ (by simp), K₃.gpr _ (by decide)]
  · refine ⟨fun r hr => ?_, by show s₄.rd = _; rw [k₄.rd, K₃.rd], by show s₄.wr = _; rw [k₄.wr, K₃.wr], by show s₄.sp = _; rw [k₄.sp, K₃.sp]⟩
    refine (RegUpd.gpr_write_of_ne _ _ _ fun e => hr (by rw [e]; decide)).trans ((k₄.gpr r (by simp)).trans (K₃.gpr r fun h => hr ?_))
    exact (by decide : ∀ r ∈ ([Reg.x3] ++ [Reg.x4, .x5, .x6, .x16, .x17, .x1, .x14]) ++ [Reg.x8, .x9, .x10, .x11, .x12, .x13],
      r ∈ [Reg.x1, .x3, .x4, .x5, .x6, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x27]) r h

theorem words3 {D : Nat} (h : D < 2 ^ 192) :
    (mWord D 0).toNat + 2 ^ 64 * ((mWord D 1).toNat + 2 ^ 64 * ((mWord D 2).toNat + 2 ^ 64 * 0)) = D := by
  simp only [mWord, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mul_zero, Nat.mul_one, Nat.reduceMul]
  omega_using [h]

theorem startN_ok {s : State} {pb : Addr} {D m : Nat} (hpb : Ptr s .x3 pb (8 * 6)) (hm : m + D = 2 ^ 384) (hD : D < 2 ^ 192) :
    WP isa (.block (startN m)) s fun t =>
      (regsVal t bsN = wordsVal s.mem pb 0 6 ∧ regsVal t [.x23, .x24, .x25] = D ∧ t.gpr .x6 = BitVec.ofNat 64 (minv m) ∧
        t.gpr .x7 = 0 ∧ regsVal t tN = 0 ∧ t.gpr .x3 = 6) ∧
      Keeps [.x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x21, .x22, .x23, .x24, .x25] s t := by
  rw [startN, show 2 ^ 384 - m = D by omega_using [hm], WP.block_append_iff]
  refine WP.mono (loadsR_ok bsN (a := 0) hpb (by decide) rfl (by decide) (by decide)) fun s₁ ⟨e₁, k₁, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (const64_ok s₁ .x23 _) fun s₂ ⟨e₂, k₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (const64_ok s₂ .x24 _) fun s₃ ⟨e₃, k₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (const64_ok s₃ .x25 _) fun s₄ ⟨e₄, k₄⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (const64_ok s₄ .x6 _) fun s₅ ⟨e₅, k₅⟩ => ?_
  rw [List.cons_append, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (zero7_ok s₅) fun s₆ ⟨e₆, k₆⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zeros_ok s₆ tN) fun s₇ ⟨e₇, k₇⟩ => ?_
  refine WP.mono (Q := fun t : State => t.gpr .x3 = 6 ∧ Keeps [.x3] s₇ t) (WP.of_runBlock ⟨_, rfl, by simp only [RegUpd.gpr_write_self]; rfl,
    fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl, rfl⟩) fun t ⟨e₈, k₈⟩ => ?_
  have K := ((((((k₁.app k₂).app k₃).app k₄).app k₅).app k₆).app k₇).app k₈
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, e₈⟩, K.mono (by decide)⟩
  · rw [P384Field.regsVal_keep (((((k₂.app k₃).app k₄).app k₅).app k₆).app k₇ |>.app k₈) (by decide)]; exact e₁
  · rw [← words3 hD]
    simp only [regsVal]
    rw [((((k₃.app k₄).app k₅).app k₆).app k₇ |>.app k₈).gpr .x23 (by decide), e₂,
      (((k₄.app k₅).app k₆).app k₇ |>.app k₈).gpr .x24 (by decide), e₃,
      ((k₅.app k₆).app k₇ |>.app k₈).gpr .x25 (by decide), e₄]
  · rw [((k₆.app k₇).app k₈).gpr .x6 (by decide), e₅]
  · rw [(k₇.app k₈).gpr .x7 (by decide), e₆]
  · rw [P384Field.regsVal_keep k₈ (by decide)]
    simp only [regsVal, e₇ .x8 (by decide), e₇ .x9 (by decide), e₇ .x10 (by decide), e₇ .x11 (by decide), e₇ .x12 (by decide),
      e₇ .x13 (by decide), e₇ .x14 (by decide)]; rfl

theorem startN_novec (m : Nat) : ∀ i ∈ startN m, vdstOf i = none := by
  have h (r : Reg) (v : BitVec 64) : ∀ i ∈ const64 r v, vdstOf i = none := fun i hi => by
    obtain ⟨a, k, rfl⟩ | ⟨a, k, rfl⟩ := const64_cases r v i hi <;> rfl
  intro i hi
  simp only [startN, List.mem_append] at hi
  rcases hi with hi | hi | hi | hi | hi | hi
  · exact (by decide : ∀ i ∈ loadsR .x3 bsN 0, vdstOf i = none) i hi
  · exact h _ _ i hi
  · exact h _ _ i hi
  · exact h _ _ i hi
  · exact h _ _ i hi
  · exact (by decide : ∀ i ∈ zero7 :: zeros tN ++ ([.movz .x .x3 6 0] : List Instr), vdstOf i = none) i (List.mem_append.mpr hi)

/-- `d⁻¹` is `-m⁻¹` modulo `2^64`. -/
theorem near_inv {m D k : Nat} (hm : m + D = 2 ^ 384) (h : (m * k + 1) % 2 ^ 64 = 0) : D * k % 2 ^ 64 = 1 := by
  have e : m * k + D * k = 2 ^ 384 * k := by rw [← Nat.add_mul, hm]
  omega_using [e, h]

/-- `vg_p384_mul_mod_n`: `[o] = [a] [b] R⁻¹ mod m`, for `[b]` below `m`. -/
theorem mulFnN_ok {W m : Nat} (hn : nearOk 6 m = true) (hlt : m < 2 ^ (64 * 6)) (hinv : (m * minv m + 1) % 2 ^ 64 = 0)
    {s : State} (hp : Pre 6 W s) (hb : wordsVal s.mem (s.gpr .x0) (arg s .x3) 6 < m) :
    WP isa (mulFnN m) s fun s' => KeepsAbi s s' ∧ Kept 6 (s.gpr .x0) (arg s .x1) s.mem s'.mem ∧
      (wordsVal s'.mem (s.gpr .x0) (arg s .x1) 6 < m ∧
      wordsVal s'.mem (s.gpr .x0) (arg s .x1) 6 * 2 ^ (64 * 6) % m =
        wordsVal s.mem (s.gpr .x0) (arg s .x2) 6 * wordsVal s.mem (s.gpr .x0) (arg s .x3) 6 % m) ∧
      s'.gpr .x0 = s.gpr .x0 ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      ∀ d, (∀ i < 10, d ≠ (slot i).1) → s'.v d = s.v d := by
  rw [show 64 * 6 = 384 from rfl] at hlt
  obtain ⟨D, hm, hD⟩ : ∃ D, m + D = 2 ^ 384 ∧ D < 2 ^ 192 := by
    simp only [nearOk, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact ⟨2 ^ 384 - m, by omega_using [hlt], by have := hn.2; omega_using [this]⟩
  have H := mulFnProg_ok (m := m) (.inl rfl) (body := .seq (.block (startN m)) (.seq (.loop (.block rowN) (.nonzero .x .x3)) (.block endN)))
    (fun _ B => B < m) (fun A B => A * B) ?_ hp hb
  · refine WP.seq (WP.mono H fun s₁ h => WP.seq (WP.block_append_iff.mpr (WP.mono h fun s₂ h => WP.block_append_iff.mpr (WP.mono h fun s₃ h => ?_))))
    refine WP.mono (WP.seq_iff.mp h) fun s₄ h => WP.seq (WP.mono (WP.seq_iff.mp h) fun s₅ h => WP.block_append_iff.mpr h)
  intro s base size hs pa pb po hpa hpb hpo hB
  refine WP.seq (WP.mono (WP.block_novec (startN_novec m) (startN_ok hpb hm hD)) fun s₁ ⟨⟨⟨eb, ed, e6, e7, et, e3⟩, k₁⟩, v₁⟩ => ?_)
  have hB' : regsVal s₁ bsN < m := eb ▸ hB
  refine WP.seq (WP.mono (rows_ok (hpa.of_keeps k₁ (by decide)) e7 ed (by
    rw [e6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (minv_lt m)]; exact near_inv hm hinv) hm hB' et e3) fun s₂ I => ?_)
  have k₂ := I.fr
  obtain ⟨U, hU⟩ := I.v
  have hpo₂ : PtrW s₂ .x19 po (8 * 6) := ⟨by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact hpo.reg,
    by rw [k₂.wr, k₁.wr]; exact hpo.st, hpo.enc, hpo.nowrap⟩
  refine WP.mono (WP.block_novec (by decide) (endN_ok hpo₂ (by rw [k₂.gpr _ (by decide), e7]) (by rw [P384Field.regsVal_keep k₂ (by decide), ed]) hm
    (by have := I.lt; omega_using [this, hB']))) fun t ⟨⟨ev, O, g27, k₃⟩, v₃⟩ => ?_
  have hmem : s₂.mem = s.mem := by rw [k₂.mem, k₁.mem]
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hB
  refine ⟨⟨fun r hr => ?_, by rw [k₃.rd, k₂.rd, k₁.rd], by rw [k₃.wr, k₂.wr, k₁.wr], by rw [k₃.sp, k₂.sp, k₁.sp],
    by rw [← hmem]; exact O, by rw [ev]; exact Nat.mod_lt _ hm0, ?_⟩, by rw [v₃, I.vec, v₁]⟩
  · by_cases h27 : r = .x27
    · subst h27
      rw [g27, I.a, show s.gpr .x27 = pa from hpa.reg]
      exact BitVec.add_sub_cancel _ _
    · have s1 : ∀ q ∈ [Reg.x1, .x3, .x4, .x5, .x6, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x27], q = .x27 ∨ q ∈ bodyW 6 := by decide
      have s2 : ∀ q ∈ rowW, q = .x27 ∨ q ∈ bodyW 6 := by decide
      have s3 : ∀ q ∈ [Reg.x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x21, .x22, .x23, .x24, .x25], q ∈ bodyW 6 := by decide
      rw [k₃.gpr r fun h => (s1 r h).elim h27 hr, k₂.gpr r fun h => (s2 r h).elim h27 hr, k₁.gpr r fun h => hr (s3 r h)]
  · rw [ev, Nat.mod_mul_mod, Nat.mul_comm, hU, Nat.add_mul_mod_self_right, eb, k₁.mem]

end Near

end VG.Proof.Weierstrass.AArch64.Mont
