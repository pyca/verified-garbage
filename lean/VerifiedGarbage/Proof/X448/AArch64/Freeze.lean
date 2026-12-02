module

public import VerifiedGarbage.Proof.X448.AArch64.Env
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.X448.Wide.Pack
public import VerifiedGarbage.Proof.X448.Wide.Limbs
import VerifiedGarbage.Proof.X448.AArch64.Mul

/-!
# X448 on AArch64: canonical reduction

`freeze`: each pass (`pass56_ok`) leaves the digits of the limbs and their carry; folding the first
pass's carry into limbs 0 and 4 leaves a value below `2 p` (`folded_lt`), and the carry of it plus
`1 + 2^224`, folded in again, subtracts `p` once if it is at least that (`freeze56_value`).
-/

@[expose] public section

namespace VG.Proof.X448.AArch64

open VG VG.AArch64 VG.Impl.X448.AArch64
open VG.Spec.X448 (P)

/-! ## The value -/

/-- `f` with `c` added to limbs 0 and 4. -/
def plus04 (f : Nat → Nat) (c : Nat) (i : Nat) : Nat := f i + if i = 0 ∨ i = 4 then c else 0

theorem plus04_val (f : Nat → Nat) (c : Nat) :
    Wide.valN (plus04 f c) 8 = Wide.valN f 8 + (Wide.half + 1) * c := by
  change Wide.valN (fun i => f i + if i = 0 ∨ i = 4 then c else 0) 8 = _
  rw [Wide.valN_add]
  congr 1
  simp only [Wide.valN, Wide.half, Nat.reduceEqDiff, true_or, or_true, or_self, ite_true, ite_false,
    reduceCtorEq, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.pow_zero, Nat.one_mul]
  grind

/-- Whether the value is at least `p`: the carry of it plus `1 + 2^224`. -/
def over (f : Nat → Nat) : Nat := Wide.carry (plus04 f 1) 8

/-- The canonical representative's limbs. -/
def frozen (f : Nat → Nat) : Nat → Nat := Wide.digit (plus04 f (over f))

theorem frozen_val {f : Nat → Nat} (h : Wide.valN f 8 < 2 * P) : Wide.valN (frozen f) 8 = Wide.valN f 8 % P := by
  have e1 := Wide.pass_eq (plus04 f 1) 8
  have e2 := Wide.pass_eq (plus04 f (over f)) 8
  have d1 := Wide.valN_lt (n := 8) (fun i _ => Wide.digit_lt (plus04 f 1) i)
  have d2 := Wide.valN_lt (n := 8) (fun i _ => Wide.digit_lt (plus04 f (over f)) i)
  rw [plus04_val] at e1 e2
  change Wide.valN (Wide.digit (plus04 f 1)) 8 + Wide.full * over f = _ at e1
  change Wide.valN (frozen f) 8 + Wide.full * Wide.carry (plus04 f (over f)) 8 = _ at e2
  change _ < Wide.full at d1 d2
  change Wide.valN (frozen f) 8 < Wide.full at d2
  have hf := Wide.full_eq
  have hp : Wide.half + 1 < P := by decide +kernel
  generalize Wide.carry (plus04 f (over f)) 8 = c2 at e2
  generalize Wide.valN (Wide.digit (plus04 f 1)) 8 = D1 at e1 d1
  generalize Wide.valN (frozen f) 8 = D2 at e2 d2 ⊢
  generalize Wide.valN f 8 = V at *
  generalize over f = q at *
  generalize Wide.half + 1 = H at *
  generalize Wide.full = F at *
  have hq : q ≤ 1 := by
    by_contra hn
    have := Nat.mul_le_mul_left F (show 2 ≤ q by omega)
    omega
  rcases Nat.eq_zero_or_pos q with h0 | h1
  · subst h0
    rw [Nat.mul_zero, Nat.add_zero] at e1 e2
    have hV : V < P := by omega
    have : c2 = 0 := by
      rcases Nat.eq_zero_or_pos c2 with h | h
      · exact h
      · have := Nat.mul_le_mul_left F h
        omega
    rw [Nat.mod_eq_of_lt hV]
    rw [this] at e2
    omega
  · obtain rfl : q = 1 := by omega
    rw [Nat.mul_one] at e1 e2
    have hV : P ≤ V := by omega
    have c1 : c2 = 1 := by
      rcases (by omega : c2 = 0 ∨ c2 = 1 ∨ 2 ≤ c2) with h | h | h
      · rw [h] at e2; omega
      · exact h
      · have := Nat.mul_le_mul_left F h
        omega
    rw [Nat.mod_eq_sub_mod hV, Nat.mod_eq_of_lt (by omega)]
    rw [c1] at e2
    omega

theorem carry_small {f : Nat → Nat} (h : ∀ i < 8, f i < 2 ^ 63) : ∀ n ≤ 8, Wide.carry f n < 2 ^ 8
  | 0, _ => by simp only [Wide.carry]; decide
  | n + 1, hn => by
    have hi := carry_small h n (by omega)
    have hf := h n (by omega)
    simp only [Wide.carry, Wide.radix]
    omega

/-- The first pass's value, its carry folded in. -/
theorem folded_lt {f : Nat → Nat} (h : ∀ i < 8, f i < 2 ^ 63) : Wide.valN (Wide.folded f) 8 < 2 * P := by
  have hc := carry_small h 8 (Nat.le_refl _)
  have d := Wide.valN_lt (n := 8) (fun i _ => Wide.digit_lt f i)
  change _ < Wide.full at d
  rw [Wide.folded_val]
  have hm := Nat.mul_le_mul_left (Wide.half + 1) (Nat.le_of_lt hc)
  have hs : Wide.full + (Wide.half + 1) * 2 ^ 8 < 2 * P := by decide +kernel
  omega

/-! ## The code -/

theorem and56 (v m : BitVec 64) (hm : m = BitVec.ofNat 64 (2 ^ 56 - 1)) : (v &&& m).toNat = v.toNat % Wide.radix := by
  rw [hm, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- Words of `X2` after a store of one. -/
theorem put_limb (m : Mem) (base : Addr) (v : BitVec 64) {k j : Nat} (hk : k < 16) (hj : j < 16) :
    limbs (m.writeW (off base (X2 + 8 * k)) v) base X2 j = if j = k then v.toNat else limbs m base X2 j := by
  change (word _ base (X2 + 8 * j)).toNat = _
  rw [word_write m base (by simp only [X2, slot]; omega) (by simp only [X2, slot]; omega)]
  split <;> rfl

theorem put_out (m : Mem) (base : Addr) (v : BitVec 64) {k : Nat} (hk : k < 16) :
    Outside base X2 128 m (m.writeW (off base (X2 + 8 * k)) v) :=
  (writeW_outside _ _ _ (by simp only [X2, slot]; omega)).mono (by omega) (by omega)

theorem limb_addr {s : State} {base : Addr} (hs : Scr s base) {k : Nat} (hk : k < 16) :
    (X2 + 8 * k) % 8 = 0 ∧ X2 + 8 * k < 32768 ∧ InRegions (s.rd ++ s.wr) (off base (X2 + 8 * k)) 8 ∧
      InRegions s.wr (off base (X2 + 8 * k)) 8 :=
  ⟨by simp only [X2, slot]; omega, by simp only [X2, slot]; omega, hs.read (by simp only [X2, slot]; omega),
    hs.write (by simp only [X2, slot]; omega)⟩

theorem mask56_ok (s : State) :
    WP isa (.block mask56) s fun t => t.gpr .x7 = BitVec.ofNat 64 (2 ^ 56 - 1) ∧ t.mem = s.mem ∧ Keeps [.x7] s t := by
  apply WP.of_runBlock
  simp only [mask56, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, Nat.reduceMul, Nat.reduceLT,
    ite_true, RegUpd.gpr_write, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨by decide, rfl, (fun r hr => ?_), rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

theorem set6_ok (s : State) (v : BitVec 16) :
    WP isa (.block [.movz .x .x6 v 0]) s fun t => t.gpr .x6 = v.setWidth 64 ∧ t.mem = s.mem ∧ Keeps [.x6] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Size.bits, Nat.reduceMul, Nat.reduceLT,
    ite_true, RegUpd.gpr_write_self, BitVec.setWidth_eq, BitVec.shiftLeft_zero, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, rfl, (fun r hr => ?_), rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

theorem pass56Step_ok {s : State} {base : Addr} (hs : Scr s base) (h7 : s.gpr .x7 = BitVec.ofNat 64 (2 ^ 56 - 1))
    {i : Nat} (hi : i < 8) (hb : limbs s.mem base X2 i + (s.gpr .x6).toNat < 2 ^ 64) :
    WP isa (.block (pass56Step i)) s fun t => ∃ v : BitVec 64,
      v.toNat = (limbs s.mem base X2 i + (s.gpr .x6).toNat) % Wide.radix ∧
      t.mem = s.mem.writeW (off base (X2 + 8 * i)) v ∧
      (t.gpr .x6).toNat = (limbs s.mem base X2 i + (s.gpr .x6).toNat) / Wide.radix ∧ Keeps [.x4, .x6] s t := by
  obtain ⟨e8, elt, hr, hw⟩ := limb_addr hs (k := i) (by omega)
  have hv : (s.mem.readW (off base (X2 + 8 * i)) 64 + s.gpr .x6).toNat = limbs s.mem base X2 i + (s.gpr .x6).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hb]
  apply WP.of_runBlock
  simp only [pass56Step, ld, st, runBlock_cons, runStep_some, runBlock_nil, exec, addr, Size.bytes, Size.bits, Nat.reduceMul,
    Nat.reduceLT, State.read, State.load, State.store, e8, elt, and_self, hs.x3, hr, hw, RegUpd.gpr_write,
    RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, BitVec.setWidth_eq, ite_true, ite_false, reduceCtorEq,
    Option.map_some, Option.bind_some, read8_eq, write8_eq, Option.some.injEq, exists_eq_left']
  refine ⟨_, ?_, rfl, ?_, (fun r h => ?_), rfl, rfl⟩
  · rw [and56 _ _ h7, hv]
  · rw [BitVec.toNat_ushiftRight, hv, Nat.shiftRight_eq_div_pow]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [RegUpd.gpr_write, h.1, h.2, ite_false]

/-- A pass over `X2`'s eight limbs. -/
theorem pass56_ok {s : State} {base : Addr} (hs : Scr s base) (h7 : s.gpr .x7 = BitVec.ofNat 64 (2 ^ 56 - 1))
    (hb : ∀ i < 8, limbs s.mem base X2 i < 2 ^ 63) :
    WP isa (.block (([.movz .x .x6 0 0] : List Instr) ++ (List.range 8).flatMap pass56Step)) s fun t =>
      (∀ i < 8, limbs t.mem base X2 i = Wide.digit (limbs s.mem base X2) i) ∧
      (t.gpr .x6).toNat = Wide.carry (limbs s.mem base X2) 8 ∧ Outside base X2 128 s.mem t.mem ∧ Keeps [.x4, .x6] s t := by
  rw [WP.block_append_iff]
  refine WP.mono (set6_ok s 0) fun a ⟨a6, am, ak⟩ => ?_
  let inv := fun n (t : State) =>
    (∀ i < n, limbs t.mem base X2 i = Wide.digit (limbs s.mem base X2) i) ∧
    (∀ i, n ≤ i → i < 8 → limbs t.mem base X2 i = limbs s.mem base X2 i) ∧
    (t.gpr .x6).toNat = Wide.carry (limbs s.mem base X2) n ∧ Outside base X2 128 s.mem t.mem ∧ Keeps [.x4, .x6] s t
  have step : ∀ n t, n < 8 → inv n t → WP isa (.block (pass56Step n)) t (inv (n + 1)) := by
    intro n t hn ⟨td, tl, tc, tm, tk⟩
    have hc := carry_small hb n (by omega)
    have hn' := hb n hn
    refine WP.mono (pass56Step_ok (hs.of_keeps tk (by decide)) ((tk.1 _ (by decide)).trans h7) hn (by
      rw [tl n (Nat.le_refl _) hn, tc]; omega)) fun u ⟨v, vv, um, uc, uk⟩ => ?_
    rw [tl n (Nat.le_refl _) hn, tc] at vv uc
    refine ⟨fun i hi => ?_, fun i h1 h2 => ?_, uc, by rw [um]; exact tm.trans (put_out _ _ _ (by omega)), tk.trans uk⟩
    · rw [um, put_limb _ _ _ (by omega) (by omega)]
      by_cases h : i = n
      · rw [ite_eq_left h, h]; exact vv
      · rw [ite_eq_right h]; exact td i (by omega)
    · rw [um, put_limb _ _ _ (by omega) (by omega), ite_eq_right (by omega)]; exact tl i (by omega) h2
  refine WP.mono (wp_range_flatMap (M := isa) (N := 8) inv step 8 (Nat.le_refl _) a
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun i _ _ => by rw [am], by rw [a6]; rfl, by rw [am]; exact Outside.refl _ _ _ _,
      ak.mono (by decide)⟩) fun t ⟨td, _, tc, tm, tk⟩ => ⟨td, tc, tm, tk⟩

theorem fold56Step_ok {s : State} {base : Addr} (hs : Scr s base) {i : Nat} (hi : i < 2)
    (hb : limbs s.mem base X2 (4 * i) + (s.gpr .x6).toNat < 2 ^ 64) :
    WP isa (.block (fold56Step i)) s fun t => ∃ v : BitVec 64,
      v.toNat = limbs s.mem base X2 (4 * i) + (s.gpr .x6).toNat ∧
      t.mem = s.mem.writeW (off base (X2 + 8 * (4 * i))) v ∧ Keeps [.x4] s t := by
  obtain ⟨e8, elt, hr, hw⟩ := limb_addr hs (k := 4 * i) (by omega)
  have hv : (s.mem.readW (off base (X2 + 8 * (4 * i))) 64 + s.gpr .x6).toNat =
      limbs s.mem base X2 (4 * i) + (s.gpr .x6).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hb]
  apply WP.of_runBlock
  simp only [fold56Step, ld, st, runBlock_cons, runStep_some, runBlock_nil, exec, addr, Size.bytes, Size.bits, Nat.reduceMul,
    State.read, State.load, State.store, e8, elt, and_self, hs.x3, hr, hw, RegUpd.gpr_write,
    RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, BitVec.setWidth_eq, ite_true, ite_false, reduceCtorEq,
    Option.map_some, Option.bind_some, read8_eq, write8_eq, Option.some.injEq, exists_eq_left']
  refine ⟨_, hv, rfl, (fun r h => ?_), rfl, rfl⟩
  simp only [List.mem_singleton] at h
  simp only [RegUpd.gpr_write, h, ite_false]

/-- The carry folded in. -/
theorem fold56_ok {s : State} {base : Addr} (hs : Scr s base) (h6 : (s.gpr .x6).toNat < 2 ^ 8)
    (hb : ∀ i < 8, limbs s.mem base X2 i < 2 ^ 63) :
    WP isa (.block ((List.range 2).flatMap fold56Step)) s fun t =>
      (∀ i < 8, limbs t.mem base X2 i = plus04 (limbs s.mem base X2) (s.gpr .x6).toNat i) ∧
      Outside base X2 128 s.mem t.mem ∧ Keeps [.x4] s t := by
  let inv := fun n (t : State) =>
    (∀ i < 8, limbs t.mem base X2 i = limbs s.mem base X2 i +
      if i % 4 = 0 ∧ i < 4 * n then (s.gpr .x6).toNat else 0) ∧
    Outside base X2 128 s.mem t.mem ∧ Keeps [.x4] s t
  have step : ∀ n t, n < 2 → inv n t → WP isa (.block (fold56Step n)) t (inv (n + 1)) := by
    intro n t hn ⟨tl, tm, tk⟩
    have e : limbs t.mem base X2 (4 * n) = limbs s.mem base X2 (4 * n) := by
      rw [tl _ (by omega), ite_eq_right (by omega), Nat.add_zero]
    have h' := hb (4 * n) (by omega)
    refine WP.mono (fold56Step_ok (hs.of_keeps tk (by decide)) hn (by
      rw [e, tk.1 _ (by decide)]; omega)) fun u ⟨v, vv, um, uk⟩ => ?_
    rw [e, tk.1 _ (by decide)] at vv
    refine ⟨fun i hi => ?_, by rw [um]; exact tm.trans (put_out _ _ _ (by omega)), tk.trans uk⟩
    rw [um, put_limb _ _ _ (by omega) (by omega)]
    by_cases h : i = 4 * n
    · rw [ite_eq_left h, vv, h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, tl i hi]
      by_cases h2 : i % 4 = 0 ∧ i < 4 * n
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
  refine WP.mono (wp_range_flatMap (M := isa) (N := 2) inv step 2 (Nat.le_refl _) s
    ⟨fun i _ => by rw [ite_eq_right (by omega), Nat.add_zero], Outside.refl _ _ _ _, Keeps.refl _ _⟩)
    fun t ⟨tl, tm, tk⟩ => ⟨fun i hi => ?_, tm, tk⟩
  rw [tl i hi, plus04]
  by_cases h : i = 0 ∨ i = 4
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem carry56Step_ok {s : State} {base : Addr} (hs : Scr s base) {i : Nat} (hi : i < 8)
    (hb : limbs s.mem base X2 i + (if i = 4 then 1 else 0) + (s.gpr .x6).toNat < 2 ^ 64) :
    WP isa (.block (carry56Step i)) s fun t =>
      (t.gpr .x6).toNat = (limbs s.mem base X2 i + (if i = 4 then 1 else 0) + (s.gpr .x6).toNat) / Wide.radix ∧
      t.mem = s.mem ∧ Keeps [.x4, .x6] s t := by
  obtain ⟨e8, elt, hr, -⟩ := limb_addr hs (k := i) (by omega)
  rw [carry56Step, WP.block_append_iff]
  have hd : WP isa (.block (if i = 4 then [.addImm .x .x6 .x6 1] else [])) s fun t =>
      (t.gpr .x6).toNat = (if i = 4 then 1 else 0) + (s.gpr .x6).toNat ∧ t.mem = s.mem ∧ Keeps [.x6] s t := by
    by_cases h : i = 4
    · simp only [h, ite_true] at hb ⊢
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, Nat.reduceLT, ite_true,
        RegUpd.gpr_write_self, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
      refine ⟨?_, rfl, (fun r hr => ?_), rfl, rfl⟩
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt (by omega), Nat.add_comm]
      · simp only [List.mem_singleton] at hr
        exact RegUpd.gpr_write_of_ne _ _ _ hr
    · simp only [h, ite_false]
      exact WP.block_nil ⟨(Nat.zero_add _).symm, rfl, Keeps.refl _ _⟩
  refine WP.mono hd fun a ⟨a6, am, ak⟩ => ?_
  have hr' : InRegions (a.rd ++ a.wr) (off base (X2 + 8 * i)) 8 := by rw [ak.2.1, ak.2.2]; exact hr
  have hv : (a.mem.readW (off base (X2 + 8 * i)) 64 + a.gpr .x6).toNat =
      limbs s.mem base X2 i + (if i = 4 then 1 else 0) + (s.gpr .x6).toNat := by
    rw [BitVec.toNat_add, a6, am, Nat.mod_eq_of_lt]
    · rw [Nat.add_assoc]
    · rw [← Nat.add_assoc]; exact hb
  apply WP.of_runBlock
  simp only [ld, runBlock_cons, runStep_some, runBlock_nil, exec, addr, Size.bytes, Size.bits, Nat.reduceMul,
    Nat.reduceLT, State.read, State.load, e8, elt, and_self, (hs.of_keeps ak (by decide)).x3, hr', RegUpd.gpr_write,
    RegUpd.mem_write, BitVec.setWidth_eq, ite_true, ite_false, reduceCtorEq,
    Option.map_some, Option.bind_some, read8_eq, Option.some.injEq, exists_eq_left']
  refine ⟨?_, am, (fun r h => ?_), ak.2.1, ak.2.2⟩
  · rw [BitVec.toNat_ushiftRight, hv, Nat.shiftRight_eq_div_pow]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [RegUpd.gpr_write, h.1, h.2, ite_false]
    exact ak.1 r (by simp only [List.mem_singleton]; exact h.2)

theorem plus04_small {f : Nat → Nat} (h : ∀ i < 8, f i < 2 ^ 58) {c : Nat} (hc : c < 2 ^ 8) :
    ∀ i < 8, plus04 f c i < 2 ^ 63 := by
  intro i hi
  have := h i hi
  simp only [plus04]
  split <;> omega

/-- The carry of the value plus `1 + 2^224`. -/
theorem over_ok {s : State} {base : Addr} (hs : Scr s base) (hb : ∀ i < 8, limbs s.mem base X2 i < 2 ^ 58) :
    WP isa (.block (([.movz .x .x6 1 0] : List Instr) ++ (List.range 8).flatMap carry56Step)) s fun t =>
      (t.gpr .x6).toNat = over (limbs s.mem base X2) ∧ t.mem = s.mem ∧ Keeps [.x4, .x6] s t := by
  rw [WP.block_append_iff]
  refine WP.mono (set6_ok s 1) fun a ⟨a6, am, ak⟩ => ?_
  let g := plus04 (limbs s.mem base X2) 1
  have hg := plus04_small hb (c := 1) (by decide)
  let inv := fun n (t : State) =>
    (t.gpr .x6).toNat = Wide.carry g n + (if n = 0 then 1 else 0) ∧ t.mem = s.mem ∧ Keeps [.x4, .x6] s t
  have step : ∀ n t, n < 8 → inv n t → WP isa (.block (carry56Step n)) t (inv (n + 1)) := by
    intro n t hn ⟨tc, tm, tk⟩
    have hc := carry_small hg n (by omega)
    have hl := hb n hn
    have hs1 : limbs t.mem base X2 n + (if n = 4 then 1 else 0) + (t.gpr .x6).toNat = g n + Wide.carry g n := by
      rw [tc, tm]
      simp only [g, plus04]
      by_cases h0 : n = 0
      · subst h0; rfl
      · by_cases h4 : n = 4
        · subst h4; rfl
        · rw [ite_eq_right h4, ite_eq_right h0, ite_eq_right (by omega)]; rfl
    have hgn := hg n hn
    refine WP.mono (carry56Step_ok (hs.of_keeps tk (by decide)) hn (by
      rw [hs1]; change g n < _ at hgn; change Wide.carry g n < _ at hc; omega)) fun u ⟨uc, um, uk⟩ => ⟨?_, um.trans tm, tk.trans uk⟩
    rw [uc, hs1, ite_eq_right (Nat.succ_ne_zero n), Nat.add_zero]; rfl
  refine WP.mono (wp_range_flatMap (M := isa) (N := 8) inv step 8 (Nat.le_refl _) a
    ⟨by rw [a6]; rfl, am, ak.mono (by decide)⟩) fun t ⟨tc, tm, tk⟩ => ⟨by rw [tc]; rfl, tm, tk⟩

theorem splitStep_ok {s : State} {base : Addr} (hs : Scr s base) {n : Nat} (hn : n < 8) :
    WP isa (.block (splitStep n)) s fun t => ∃ v w : BitVec 64,
      v.toNat = limbs s.mem base X2 (7 - n) % radix ∧ w.toNat = limbs s.mem base X2 (7 - n) / radix ∧
      t.mem = (s.mem.writeW (off base (X2 + 8 * (2 * (7 - n)))) v).writeW (off base (X2 + 8 * (2 * (7 - n) + 1))) w ∧
      Keeps [.x4, .x5] s t := by
  obtain ⟨e8, elt, hr, -⟩ := limb_addr hs (k := 7 - n) (by omega)
  obtain ⟨f8, flt, -, fw⟩ := limb_addr hs (k := 2 * (7 - n)) (by omega)
  obtain ⟨g8, glt, -, gw⟩ := limb_addr hs (k := 2 * (7 - n) + 1) (by omega)
  apply WP.of_runBlock
  simp only [splitStep, ld, st, runBlock_cons, runStep_some, runBlock_nil, exec, addr, Size.bytes, Size.bits, Nat.reduceMul,
    Nat.reduceLT, State.read, State.load, State.store, e8, elt, f8, flt, g8, glt, and_self, hs.x3, hs.mask, hr, fw, gw,
    RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, BitVec.setWidth_eq, ite_true, ite_false, reduceCtorEq,
    Option.map_some, Option.bind_some, read8_eq, write8_eq, Option.some.injEq, exists_eq_left']
  refine ⟨_, _, ?_, ?_, rfl, (fun r h => ?_), rfl, rfl⟩
  · rw [BitVec.toNat_and, show (0x0fffffff : BitVec 64).toNat = 2 ^ 28 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [RegUpd.gpr_write, h.1, h.2, ite_false]

/-- The limbs split. -/
theorem split_ok {s : State} {base : Addr} (hs : Scr s base) :
    WP isa (.block ((List.range 8).flatMap splitStep)) s fun t =>
      (∀ i < 16, limbs t.mem base X2 i = Wide.unpacked (limbs s.mem base X2) i) ∧
      Outside base X2 128 s.mem t.mem ∧ Keeps [.x4, .x5] s t := by
  let inv := fun n (t : State) =>
    (∀ i < 16, limbs t.mem base X2 i = if 16 - 2 * n ≤ i then Wide.unpacked (limbs s.mem base X2) i
      else limbs s.mem base X2 i) ∧
    Outside base X2 128 s.mem t.mem ∧ Keeps [.x4, .x5] s t
  have step : ∀ n t, n < 8 → inv n t → WP isa (.block (splitStep n)) t (inv (n + 1)) := by
    intro n t hn ⟨tl, tm, tk⟩
    refine WP.mono (splitStep_ok (hs.of_keeps tk (by decide)) hn) fun u ⟨v, w, vv, vw, um, uk⟩ => ?_
    rw [tl _ (by omega), ite_eq_right (by omega)] at vv vw
    refine ⟨fun i hi => ?_, by rw [um]; exact (tm.trans (put_out _ _ _ (by omega))).trans (put_out _ _ _ (by omega)), tk.trans uk⟩
    rw [um, put_limb _ _ _ (by omega) hi, put_limb _ _ _ (by omega) hi]
    by_cases h1 : i = 2 * (7 - n) + 1
    · rw [ite_eq_left h1, vw, ite_eq_left (by omega), Wide.unpacked, ite_eq_right (by omega), show i / 2 = 7 - n by omega]
    · by_cases h0 : i = 2 * (7 - n)
      · rw [ite_eq_right h1, ite_eq_left h0, vv, ite_eq_left (by omega), Wide.unpacked, ite_eq_left (by omega),
          show i / 2 = 7 - n by omega]
      · rw [ite_eq_right h1, ite_eq_right h0, tl i hi]
        by_cases h : 16 - 2 * n ≤ i
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
  refine WP.mono (wp_range_flatMap (M := isa) (N := 8) inv step 8 (Nat.le_refl _) s
    ⟨fun i hi => by rw [ite_eq_right (by omega)], Outside.refl _ _ _ _, Keeps.refl _ _⟩)
    fun t ⟨tl, tm, tk⟩ => ⟨fun i hi => ?_, tm, tk⟩
  rw [tl i hi, ite_eq_left (by omega)]

/-! ## The whole -/

theorem carry_congr {f g : Nat → Nat} (h : ∀ i < 8, f i = g i) : ∀ n ≤ 8, Wide.carry f n = Wide.carry g n
  | 0, _ => rfl
  | n + 1, hn => by rw [Wide.carry, Wide.carry, carry_congr h n (by omega), h n (by omega)]

theorem digit_congr {f g : Nat → Nat} (h : ∀ i < 8, f i = g i) {i : Nat} (hi : i < 8) : Wide.digit f i = Wide.digit g i := by
  rw [Wide.digit, Wide.digit, carry_congr h i (by omega), h i hi]

theorem plus04_congr {f g : Nat → Nat} (h : ∀ i < 8, f i = g i) (c : Nat) : ∀ i < 8, plus04 f c i = plus04 g c i :=
  fun i hi => by rw [plus04, plus04, h i hi]

theorem frozen_congr {e c g : Nat → Nat} (he : ∀ i < 8, e i = plus04 c (over c) i) (hc : ∀ i < 8, c i = g i) :
    ∀ i < 8, Wide.digit e i = frozen g i := fun i hi => by
  have ho : over c = over g := carry_congr (plus04_congr hc 1) 8 (Nat.le_refl _)
  rw [frozen, ← ho]
  exact digit_congr (fun j hj => (he j hj).trans (plus04_congr hc _ j hj)) hi

theorem folded_small {f : Nat → Nat} (h : ∀ i < 8, f i < 2 ^ 63) : ∀ i < 8, Wide.folded f i < 2 ^ 58 := by
  intro i _
  have hc := carry_small h 8 (Nat.le_refl _)
  have hd := Wide.digit_lt f i
  simp only [Wide.radix] at hd
  simp only [Wide.folded]
  split <;> omega

theorem freeze_ok {s : State} {base : Addr} (hs : Scr s base) (hb : ∀ i < 8, limbs s.mem base X2 i < 2 ^ 63) :
    WP isa (.block freeze) s fun t =>
      Bounded t.mem base X2 ∧ fe t.mem base X2 = Wide.valN (limbs s.mem base X2) 8 % P ∧
      FieldMem base X2 s.mem t.mem ∧ Keeps workRegs s t := by
  simp only [freeze, List.append_assoc]
  simp only [← List.append_assoc ([.movz .x .x6 0 0] : List Instr), ← List.append_assoc ([.movz .x .x6 1 0] : List Instr)]
  rw [WP.block_append_iff]
  refine WP.mono (mask56_ok s) fun a ⟨a7, am, ak⟩ => ?_
  have hsa := hs.of_keeps ak (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (pass56_ok hsa a7 (by rw [am]; exact hb)) fun b ⟨bd, bc, bo, bk⟩ => ?_
  rw [am] at bd bc bo
  have hsb := hsa.of_keeps bk (by decide)
  have b7 := (bk.1 .x7 (by decide)).trans a7
  have bb : ∀ i < 8, limbs b.mem base X2 i < 2 ^ 63 := fun i hi => by
    rw [bd i hi]; exact Nat.lt_trans (Wide.digit_lt _ _) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (fold56_ok hsb (by rw [bc]; exact carry_small hb 8 (Nat.le_refl _)) bb) fun c ⟨cl, co, ck⟩ => ?_
  have hsc := hsb.of_keeps ck (by decide)
  have cl' : ∀ i < 8, limbs c.mem base X2 i = Wide.folded (limbs s.mem base X2) i := fun i hi => by
    rw [cl i hi, plus04, bd i hi, bc]; rfl
  have cb : ∀ i < 8, limbs c.mem base X2 i < 2 ^ 58 := fun i hi => by rw [cl' i hi]; exact folded_small hb i hi
  rw [WP.block_append_iff]
  refine WP.mono (over_ok hsc cb) fun d ⟨dc, dm, dk⟩ => ?_
  have hsd := hsc.of_keeps dk (by decide)
  have hq : over (limbs c.mem base X2) < 2 ^ 8 := carry_small (plus04_small cb (c := 1) (by decide)) 8 (Nat.le_refl _)
  rw [WP.block_append_iff]
  refine WP.mono (fold56_ok hsd (by rw [dc]; exact hq) (fun i hi => by
    rw [dm]; exact Nat.lt_trans (cb i hi) (by decide))) fun e ⟨el, eo, ek⟩ => ?_
  rw [dm, dc] at el
  rw [dm] at eo
  have hse := hsd.of_keeps ek (by decide)
  have eb : ∀ i < 8, limbs e.mem base X2 i < 2 ^ 63 := fun i hi => by
    rw [el i hi]; exact plus04_small cb hq i hi
  rw [WP.block_append_iff]
  refine WP.mono (pass56_ok hse ((ek.1 .x7 (by decide)).trans ((dk.1 .x7 (by decide)).trans ((ck.1 .x7 (by decide)).trans b7))) eb)
    fun f ⟨fd, _, fo, fk⟩ => ?_
  refine WP.mono (split_ok (hse.of_keeps fk (by decide))) fun t ⟨tl, to, tk⟩ => ?_
  have fl : ∀ i < 8, limbs f.mem base X2 i = frozen (Wide.folded (limbs s.mem base X2)) i := fun i hi => by
    rw [fd i hi]
    exact frozen_congr el cl' i hi
  refine ⟨fun i hi => ?_, ?_, FieldMem.output ((((bo.trans co).trans eo).trans fo).trans to),
    ((((((ak.mono ?_).trans (bk.mono ?_)).trans (ck.mono ?_)).trans (dk.mono ?_)).trans (ek.mono ?_)).trans
      (fk.mono ?_)).trans (tk.mono ?_)⟩
  · rw [tl i hi]
    exact Wide.unpacked_bound (fun j hj => by rw [fd j hj]; exact Wide.digit_lt _ _) i hi
  · change valN (limbs t.mem base X2) 16 = _
    rw [valN_congr tl, Wide.unpacked_val, Wide.valN_congr fl, frozen_val (folded_lt hb), Wide.folded_mod]
  all_goals decide

end VG.Proof.X448.AArch64
