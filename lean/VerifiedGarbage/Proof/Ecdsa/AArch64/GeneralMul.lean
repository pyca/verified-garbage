module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.GeneralMul
public import VerifiedGarbage.Proof.Ecdsa.AArch64.MulFn
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Ecdsa.AArch64.SlotOps
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.SumAll
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombSelectV
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64

/-!
# `vg_<curve>_mul` by calls of the verification's complete addition, and `R = [k]P` by its call

`GeneralMul.step`: `R` represents `[k >>> j]Q` at iteration `j` (`GInv`,
`gStep_ok`): `R = R + R`, then `R = R + T`, for `T` the point `Q` if bit `j`
is set (`Law.step`), else the point at infinity (`Law.add`).
`GeneralMul.mulFn` (`gMulFn_ok`) and `GeneralMul.mulAt` (`gMulAt_ok`) are as
`Cfg.mulFn` and `Cfg.mulAt` (`MulFn.lean`), with `3 b R` at `EXPP`'s slot.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open VG.Proof.Ecdsa.Verify.AArch64.JointKit (sumR sumW sum_keep_ok rcbAdd_swap)

variable {c : VG.Impl.Ecdsa.AArch64.Cfg}

/-- What the ladder writes. -/
abbrev gLoopW (c : Cfg) : List (Nat × Nat) :=
  slW c [RX, RY, RZ, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP]

/-- The bytes of the words past the table of bits where the function keeps registers. -/
abbrev gSaveLen (c : Cfg) : Nat := 8 * (GeneralMul.kept c).length

/-- What the function's body writes: the ladder's slots, `ACC`'s and `PT`'s
(its copy of `Q`), and the table of bits. -/
abbrev gBodyW (c : Cfg) : List (Nat × Nat) :=
  slW c [RX, RY, RZ, ACC, PT, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0, 64 * c.n)]

/-- What the function writes: the ladder's slots, `ACC`'s and `PT`'s (its copy
of `Q`), and the table of bits with the words past it. -/
abbrev gMulW (c : Cfg) : List (Nat × Nat) :=
  slW c [RX, RY, RZ, ACC, PT, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
    [(bitsAt c.n 0, 64 * c.n + gSaveLen c)]

theorem gSaveLen_le (c : Cfg) : gSaveLen c ≤ 56 := by
  unfold gSaveLen GeneralMul.kept Cfg.invKept Cfg.invRegs; split <;> simp

theorem kept_ne_x0 (c : Cfg) : ∀ r ∈ GeneralMul.kept c, r ≠ .x0 := by
  unfold GeneralMul.kept Cfg.invKept Cfg.invRegs; split <;> decide

private theorem tmv_of {base : Addr} {s t : State} {x y : Nat} (h : wordsVal s.mem base x c.n = wordsVal t.mem base y c.n) :
    tmv c.C c.n base s x = tmv c.C c.n base t y := congrArg (fun v => toM c.C.p (2 ^ (64 * c.n)) v) h

/-! ## The copies -/

theorem copyQ_ok {size : Nat} : ∀ (m : Nat) {s : State} {base : Addr} {o a : Nat},
    Scr s base size → o + 16 * m ≤ size → a + 16 * m ≤ size → o % 16 = 0 → a % 16 = 0 →
    (a + 16 * m ≤ o ∨ o + 16 * m ≤ a) →
    WP isa (.block (GeneralMul.copyQ m o a)) s fun t =>
      (∀ j < 2 * m, word t.mem base (o + 8 * j) = word s.mem base (a + 8 * j)) ∧ KeepRegs [] s t ∧
      Outside base o (16 * m) s.mem t.mem
  | 0, _, _, _, _, _, _, _, _, _, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _),
      ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Outside.refl _ _ _ _⟩
  | m + 1, s, base, o, a, hs, ho, ha, ho16, ha16, hap => by
    have hn := hs.nowrap
    have he := hs.enc
    rw [GeneralMul.copyQ, WP.block_append_iff]
    obtain W : WP isa (.block [.ldrq .v31 .x0 a, .strq .v31 .x0 o]) s fun t =>
        word t.mem base o = word s.mem base a ∧ word t.mem base (o + 8) = word s.mem base (a + 8) ∧
        KeepRegs [] s t ∧ Outside base o 16 s.mem t.mem := by
      refine wp_ldrq (by omega_using [ha, ha16, he]) (by
        rw [hs.x0]
        exact ⟨_, List.mem_append_right _ hs.wr, hs.contains (by omega_using [ha]) (by decide)⟩) ?_
      refine wp_strq (by omega_using [ho, ho16, he]) (by
        show InRegions s.wr (s.gpr .x0 + BitVec.ofNat 64 o) 16
        rw [hs.x0]; exact ⟨_, hs.wr, hs.contains (by omega_using [ho]) (by decide)⟩) ?_
      generalize hv : (s.setV .v31 (s.mem.read (s.gpr .x0 + BitVec.ofNat 64 a) 16)).v .v31 = v
      rw [RegUpd.v_setV_self, hs.x0] at hv
      obtain e0 : vdword v 0 = word s.mem base a := by rw [← hv, vdword_read16 _ _ (by decide)]; simp [word]
      obtain e1 : vdword v 1 = word s.mem base (a + 8) := by
        rw [← hv, vdword_read16 _ _ (by decide), BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      show word (s.mem.write (s.gpr .x0 + BitVec.ofNat 64 o) 16 v) base o = _ ∧
        word (s.mem.write (s.gpr .x0 + BitVec.ofNat 64 o) 16 v) base (o + 8) = _ ∧ _ ∧
        Outside base o 16 s.mem (s.mem.write (s.gpr .x0 + BitVec.ofNat 64 o) 16 v)
      rw [hs.x0, ← ofVDwords_vdword v, write16_dwords, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      obtain Oa := writeW_outside s.mem base (d := o) (vdword v 0) (by omega_using [ho, he])
      obtain Ob := writeW_outside (s.mem.writeW (off base o) (vdword v 0)) base
        (d := o + 8) (vdword v 1) (by omega_using [ho, he])
      refine ⟨?_, ?_, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩,
        (Oa.mono (Nat.le_refl _) (by omega_using [])).trans (Ob.mono (by omega_using []) (by omega_using []))⟩
      · rw [Ob.word (by omega_using []) (by omega_using [ho, he]), word_writeW_self, e0]
      · rw [word_writeW_self, e1]
    refine WP.mono W fun s₁ ⟨w0, w1, k₁, O₁⟩ => ?_
    obtain hs₁ := hs.of_keepRegs k₁ List.not_mem_nil
    refine WP.mono (copyQ_ok m hs₁ (o := o + 16) (a := a + 16) (by omega_using [ho]) (by omega_using [ha])
      (by omega_using [ho16]) (by omega_using [ha16]) (by omega_using [hap])) fun s₂ ⟨w₂, k₂, O₂⟩ => ?_
    refine ⟨fun j hj => ?_, k₁.trans k₂,
      (O₁.mono (Nat.le_refl _) (by omega_using [])).trans (O₂.mono (by omega_using []) (by omega_using []))⟩
    rcases Nat.lt_or_ge j 2 with h | h
    · rw [O₂.word (by omega_using [h]) (by omega_using [ho, he, h])]
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega_using [h]
      · exact w0
      · exact w1
    · have := w₂ (j - 2) (by omega_using [hj, h])
      rw [show o + 16 + 8 * (j - 2) = o + 8 * j by omega_using [h],
        show a + 16 + 8 * (j - 2) = a + 8 * j by omega_using [h]] at this
      rw [this, O₁.word (by omega_using [hap, hj, h]) (by omega_using [ha, he, hj])]

theorem andWords_ok {size : Nat} (c : Bool) : ∀ (n : Nat) {s : State} {base : Addr} {o b : Nat},
    Scr s base size → s.gpr .x3 = (if c then BitVec.allOnes 64 else 0) →
    o + 8 * n ≤ size → b + 8 * n ≤ size → o % 8 = 0 → b % 8 = 0 → (o ≤ b ∨ b + 8 * n ≤ o) →
    WP isa (.block (GeneralMul.andWords n o b)) s fun s' =>
      wordsVal s'.mem base o n = (if c then wordsVal s.mem base b n else 0) ∧
      KeepRegs [.x1] s s' ∧ Outside base o (8 * n) s.mem s'.mem
  | 0, _, _, _, _, _, _, _, _, _, _, _ => WP.block_nil ⟨by cases c <;> rfl,
      ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Outside.refl _ _ _ _⟩
  | n + 1, s, base, o, b, hs, hc, ho, hb, ho8, hb8, hsb => by
    have hn := hs.nowrap
    rw [GeneralMul.andWords, WP.block_append_iff, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (ld_ok hs (d := b) (by omega_using [hb]) hb8 .x1) fun s₁ ⟨l₁, k₁, _⟩ => ?_
    have hs₁ := hs.of_keeps k₁ (by decide)
    rw [← List.singleton_append, WP.block_append_iff]
    obtain W : WP isa (.block [.logic .and .x .x1 .x1 .x3]) s₁ fun t =>
        t.gpr .x1 = s₁.gpr .x1 &&& s₁.gpr .x3 ∧ Keeps [.x1] s₁ t := by
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write,
        BitVec.setWidth_eq, ite_true, Option.some.injEq, exists_eq_left']
      refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
      simp only [List.mem_singleton] at hr
      simp only [RegUpd.gpr_write, hr, ite_false]
    refine WP.mono W fun s₂ ⟨v₂, k₂⟩ => ?_
    have hs₂ := hs₁.of_keeps k₂ (by decide)
    refine WP.mono (st_out hs₂ (o := o) (by omega_using [ho]) ho8 .x1) fun s₃ ⟨m₃, k₃, _⟩ => ?_
    have k₀₃ : KeepRegs [.x1] s s₃ := ((Keeps.regs k₁).trans (Keeps.regs k₂)).trans (k₃.mono (by simp))
    rw [v₂, l₁, k₁.gpr _ (by decide), hc, k₂.mem, k₁.mem] at m₃
    have hs₃ := hs.of_keepRegs k₀₃ (by decide)
    have O₁ : Outside base o 8 s.mem s₃.mem := by rw [m₃]; exact writeW_outside _ _ _ (by omega_using [ho, hn])
    have eb : wordsVal s₃.mem base (b + 8) n = wordsVal s.mem base (b + 8) n :=
      O₁.wordsVal (by omega_using [hsb]) (by omega_using [hb, hn])
    refine WP.mono (andWords_ok c n hs₃ (o := o + 8) (b := b + 8)
      (by rw [k₀₃.gpr _ (by decide), hc]) (by omega_using [ho]) (by omega_using [hb]) (by omega_using [ho8])
      (by omega_using [hb8]) (by omega_using [hsb])) fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
    refine ⟨?_, k₀₃.trans k₄, fun x hx => by rw [O₄ x (by omega_using [hx]), O₁ x (by omega_using [hx])]⟩
    rw [wordsVal, O₄.word (by omega_using []) (by omega_using [ho, hn]), m₃, word_writeW_self, e₄, eb]
    cases c
    · simp
    · simp only [ite_true, BitVec.and_allOnes, wordsVal]

/-- `T = R`. -/
theorem copyR_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base size) :
    WP isa (.block (GeneralMul.copyR c)) s fun t =>
      sv c base t TX = sv c base s RX ∧ sv c base t TY = sv c base s RY ∧ sv c base t TZ = sv c base s RZ ∧
      KeepRegs [.x1] s t ∧ Unch base (slW c [TX, TY, TZ]) s.mem t.mem := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hz := sl_le c h7 (i := TZ) (by decide)
  have sl : ∀ i, i ≠ TMP → c.sl i = 64 + 8 * c.n * i := fun i hi => sl_eq c i hi
  have tx := sl TX (by decide)
  have ty := sl TY (by decide)
  have tz := sl TZ (by decide)
  have rx := sl RX (by decide)
  have ry := sl RY (by decide)
  have rz := sl RZ (by decide)
  simp only [TX, TY, TZ, RX, RY, RZ] at tx ty tz rx ry rz hz
  have m : 2 * (3 * c.n / 2) + 3 * c.n % 2 = 3 * c.n := by omega_using []
  have m1 : 3 * c.n % 2 < 2 := by omega_using []
  rw [GeneralMul.copyR]
  show WP isa (.block (GeneralMul.copyQ (3 * c.n / 2) (c.sl 20) (c.sl 14) ++
    copy (3 * c.n % 2) (c.sl 20 + 16 * (3 * c.n / 2)) (c.sl 14 + 16 * (3 * c.n / 2)))) s _
  generalize 3 * c.n / 2 = q at *
  generalize 3 * c.n % 2 = e at *
  rw [WP.block_append_iff, tx, rx]
  refine WP.mono (copyQ_ok q hs (by omega_using [m, hz, tz]) (by omega_using [m, hz, tz]) (by omega_using [])
    (by omega_using []) (by omega_using [m])) fun s₁ ⟨w₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ List.not_mem_nil
  refine WP.mono (copy_ok (size := size) e hs₁ (by omega_using [m, hz, tz]) (by omega_using [m, hz, tz])
    (by omega_using []) (by omega_using []) (by omega_using [m])) fun t ⟨w₂, k₂, O₂⟩ => ?_
  have hz' : 64 + 8 * c.n * 22 + 8 * c.n + base.toNat ≤ 2 ^ 64 := by omega_using [hz, tz, hn]
  obtain w : ∀ j < 3 * c.n, word t.mem base (64 + 8 * c.n * 20 + 8 * j) = word s.mem base (64 + 8 * c.n * 14 + 8 * j) := by
    intro j hj
    rcases Nat.lt_or_ge j (2 * q) with h | h
    · rw [O₂.word (by omega_using [h]) (by omega_using [hz', h, m]), w₁ j h]
    · obtain rfl : e = 1 := by omega_using [m, m1, hj, h]
      obtain rfl : j = 2 * q := by omega_using [m, hj, h]
      rw [wordsVal, wordsVal, wordsVal, wordsVal] at w₂
      have w₃ : word t.mem base (64 + 8 * c.n * 20 + 16 * q) = word s₁.mem base (64 + 8 * c.n * 14 + 16 * q) :=
        BitVec.eq_of_toNat_eq (by omega_using [w₂])
      rw [show 8 * (2 * q) = 16 * q by omega_using [], w₃]
      exact O₁.word (by omega_using [m]) (by omega_using [hz', m])
  refine ⟨?_, ?_, ?_, (k₁.mono (by simp)).trans k₂, fun x hx => ?_⟩
  · show wordsVal t.mem base (c.sl 20) c.n = wordsVal s.mem base (c.sl 14) c.n
    rw [tx, rx]
    exact wordsVal_of_words₂ _ _ _ fun j hj => w j (by omega_using [hj])
  · show wordsVal t.mem base (c.sl 21) c.n = wordsVal s.mem base (c.sl 15) c.n
    rw [ty, ry]
    exact wordsVal_of_words₂ _ _ _ fun j hj => by
      have := w (c.n + j) (by omega_using [hj])
      rwa [show 64 + 8 * c.n * 20 + 8 * (c.n + j) = 64 + 8 * c.n * 21 + 8 * j by omega_using [],
        show 64 + 8 * c.n * 14 + 8 * (c.n + j) = 64 + 8 * c.n * 15 + 8 * j by omega_using []] at this
  · show wordsVal t.mem base (c.sl 22) c.n = wordsVal s.mem base (c.sl 16) c.n
    rw [tz, rz]
    exact wordsVal_of_words₂ _ _ _ fun j hj => by
      have := w (2 * c.n + j) (by omega_using [hj])
      rwa [show 64 + 8 * c.n * 20 + 8 * (2 * c.n + j) = 64 + 8 * c.n * 22 + 8 * j by omega_using [],
        show 64 + 8 * c.n * 14 + 8 * (2 * c.n + j) = 64 + 8 * c.n * 16 + 8 * j by omega_using []] at this
  · have h₁ := hx (c.sl 20, 8 * c.n) (by simp [TX])
    have h₂ := hx (c.sl 21, 8 * c.n) (by simp [TY])
    have h₃ := hx (c.sl 22, 8 * c.n) (by simp [TZ])
    simp only [tx, ty, tz] at h₁ h₂ h₃
    rw [O₂ x (by omega_using [h₁, h₂, h₃, m]), O₁ x (by omega_using [h₁, h₂, h₃, m])]

/-- What the ladder reads, and nothing it writes. -/
structure GFixed (c : Cfg) (base : Addr) (k : Nat) (Q : Point c.C) (s : State) : Prop where
  mp : sv c base s MP = c.C.p
  zero : sv c base s ZERO = 0
  one : sv c base s ONEP = c.mont 1
  ap : sv c base s AP = c.mont c.C.a
  b3 : sv c base s EXPP = c.mont (3 * c.C.b)
  accLt : sv c base s ACC < c.C.p
  ptLt : sv c base s PT < c.C.p
  rep : Rep c.C (tmv c.C c.n base s (c.sl ACC)) (tmv c.C c.n base s (c.sl PT)) (tmv c.C c.n base s (c.sl ONEP)) Q
  bits : ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0

theorem GFixed.of_mem {base : Addr} {k : Nat} {Q : Point c.C} {s t : State} (h : GFixed c base k Q s) (hm : t.mem = s.mem) :
    GFixed c base k Q t := by
  obtain e : ∀ i, sv c base t i = sv c base s i := fun i => by show wordsVal t.mem _ _ _ = wordsVal s.mem _ _ _; rw [hm]
  refine ⟨(e _).trans h.mp, (e _).trans h.zero, (e _).trans h.one, (e _).trans h.ap, (e _).trans h.b3,
    lt_of_eq_of_lt (e _) h.accLt, lt_of_eq_of_lt (e _) h.ptLt, ?_, fun t ht => by rw [hm]; exact h.bits t ht⟩
  rw [tmv_of (c := c) (e ACC), tmv_of (c := c) (e PT), tmv_of (c := c) (e ONEP)]
  exact h.rep

/-- The ladder's invariant at `x19 = j`: `R` represents `[k >>> j]Q`. -/
structure GInv (c : Cfg) (base : Addr) (k : Nat) (Q : Point c.C) (s₀ s : State) (j : Nat) : Prop where
  scr : Scr s base size
  x19 : s.gpr .x19 = BitVec.ofNat 64 j
  keep : KeepRegs (.x30 :: powClob c.n) s₀ s
  unch : Unch base (gLoopW c) s₀.mem s.mem
  lt : ∀ i ∈ [RX, RY, RZ], sv c base s i < c.C.p
  rep : Rep c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY)) (tmv c.C c.n base s (c.sl RZ))
    (mul (k >>> j) Q)

theorem gKeep : ∀ r ∈ Reg.x30 :: clob c.n, r ∈ Reg.x30 :: powClob c.n := fun r hr => by
  rcases List.mem_cons.mp hr with h | h
  · exact h ▸ List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem gX19 : Reg.x19 ∉ Reg.x30 :: clob c.n := fun h =>
  (List.mem_cons.mp h).elim (by decide) (x19_not_clob _)

/-- An iteration. -/
theorem gStep_ok (hc : BaseCfgOk c) (ha : c.C.a ≠ 0) (hC : Law c.C) {base : Addr} {k : Nat} {Q : Point c.C}
    (hQ : onCurve c.C Q = true) {s₀ : State} (hF : GFixed c base k Q s₀) {j : Nat} {s : State}
    (hj : 1 ≤ j) (hjn : j ≤ 64 * c.n) (hI : GInv c base k Q s₀ s j) :
    WP isa (GeneralMul.step c) s fun s' => GInv c base k Q s₀ s' (j - 1) ∧ s'.gpr .x19 = BitVec.ofNat 64 (j - 1) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hI.scr.nowrap
  have hp3 := hc.p_ge
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_using [hp3])
  obtain hb4 := bitsAt0_le c h7
  -- What the ladder does not write.
  obtain con : ∀ {t : State}, Unch base (gLoopW c) s₀.mem t.mem → ∀ {i}, i < 45 →
      i ∉ [RX, RY, RZ, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] → sv c base t i = sv c base s₀ i :=
    fun {t} U {i} hi hl => sv_unch U h7 hn hi (apart_slW hl (by constructor <;> omega_arith))
  obtain md : ∀ {t : State}, Unch base (gLoopW c) s₀.mem t.mem → ModOkA c.MP' size c.C.p t.mem base :=
    fun {t} U => modP_of hc ((con U (i := MP) (by decide) (by decide)).trans hF.mp)
  rw [GeneralMul.step]
  refine WP.seq ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (decCounter_ok s hj (by omega_using [hjn, h7]) hI.x19) fun s₁ ⟨b₁, k₁⟩ => ?_
  obtain hs₁ := hI.scr.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.mem
  -- `T = R`.
  refine WP.mono (copyR_ok hc hs₁) fun s₂ ⟨ex, ey, ez, k₂, O₂⟩ => ?_
  have e₁ : ∀ i, sv c base s₁ i = sv c base s i := fun i => by
    show wordsVal s₁.mem _ _ _ = wordsVal s.mem _ _ _; rw [hm₁]
  rw [e₁] at ex ey ez
  have O₂ : Unch base (slW c [TX, TY, TZ]) s.mem s₂.mem := by rw [← hm₁]; exact O₂
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain U₂ : Unch base (gLoopW c) s₀.mem s₂.mem := (hI.unch.trans O₂).mono fun w hw =>
    (List.mem_append.mp hw).elim id fun h => List.map_subset _ (by decide) h
  obtain r₂ : ∀ i ∈ [RX, RY, RZ], sv c base s₂ i = sv c base s i := fun i hi =>
    sv_unch O₂ h7 hn ((show ∀ i ∈ [RX, RY, RZ], i < 45 by decide) i hi)
      (apart_slW ((show ∀ i ∈ [RX, RY, RZ], i ∉ [TX, TY, TZ] by decide) i hi)
        ((show ∀ i ∈ [RX, RY, RZ], i ≠ 54 ∧ i ≠ 61 ∧ i ≠ 82 by decide) i hi))
  obtain ltR := hI.lt
  -- `R = R + R`.
  refine WP.seq (WP.mono (sum_keep_ok hc hs₂ (fun h => (ha h).elim) (md U₂) (fun i hi => ?_))
    fun s₃ ⟨K₃, hs₃, _, _, V₃, _, ⟨lz₃, lx₃, ly₃⟩, v₃⟩ => ?_)
  · simp only [sumR, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [con U₂ (by decide) (by decide), hF.ap]; exact hmont _
    · rw [con U₂ (by decide) (by decide), hF.b3]; exact hmont _
    · rw [r₂ _ (by decide)]; exact ltR _ (by decide)
    · rw [r₂ _ (by decide)]; exact ltR _ (by decide)
    · rw [r₂ _ (by decide)]; exact ltR _ (by decide)
    · exact lt_of_eq_of_lt ex (ltR RX (by decide))
    · exact lt_of_eq_of_lt ey (ltR RY (by decide))
    · exact lt_of_eq_of_lt ez (ltR RZ (by decide))
  obtain U₃ : Unch base (gLoopW c) s₀.mem s₃.mem := (U₂.trans V₃).mono fun w hw =>
    (List.mem_append.mp hw).elim id fun h => List.map_subset _ (by decide) h
  obtain cv : ∀ {t : State}, Unch base (gLoopW c) s₀.mem t.mem →
      tmv c.C c.n base t (c.sl AP) = Fin.ofNat c.C.p c.C.a ∧
      tmv c.C c.n base t (c.sl EXPP) = Fin.ofNat c.C.p (3 * c.C.b) := fun {t} U => ⟨by
    show toM _ _ (sv c base _ AP) = _
    rw [con U (by decide) (by decide), hF.ap]; exact toM_cmont hc _, by
    show toM _ _ (sv c base _ EXPP) = _
    rw [con U (by decide) (by decide), hF.b3]; exact toM_cmont hc _⟩
  obtain t₂ : ∀ i ∈ [RX, RY, RZ], tmv c.C c.n base s₂ (c.sl i) = tmv c.C c.n base s (c.sl i) := fun i hi =>
    tmv_of (c := c) (r₂ i hi)
  obtain tx : tmv c.C c.n base s₂ (c.sl TX) = tmv c.C c.n base s (c.sl RX) := tmv_of ex
  obtain ty : tmv c.C c.n base s₂ (c.sl TY) = tmv c.C c.n base s (c.sl RY) := tmv_of ey
  obtain tz : tmv c.C c.n base s₂ (c.sl TZ) = tmv c.C c.n base s (c.sl RZ) := tmv_of ez
  rw [(cv U₂).1, (cv U₂).2, tx, ty, tz, t₂ RX (by decide), t₂ RY (by decide), t₂ RZ (by decide)] at v₃
  -- `T` by the bit.
  have b₃ : s₃.gpr .x19 = BitVec.ofNat 64 (j - 1) := by
    rw [K₃.gpr _ gX19, k₂.gpr _ (by decide), b₁]
  have hbit : s₃.mem (off base (bitsAt c.n 0 + (j - 1))) = if k.testBit (j - 1) then 1 else 0 := by
    have hs : size = 8192 := rfl
    rw [U₃.byte (fun w hw => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      have := sl_bits0 c ((show ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 by decide) i hi)
        (L := 64 * c.n) (by omega_arith)
      rcases this with h | h
      · exact .inl (by dsimp only; omega_arith)
      · exact .inr (by dsimp only; omega_arith)) (by omega_arith)]
    exact hF.bits _ (by omega_arith)
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (bitMask_bool_ok hs₃ b₃ (by have : size = 8192 := rfl; omega_arith) (by omega_arith) hbit)
    fun s₄ ⟨c₄, k₄⟩ => ?_
  obtain hs₄ := hs₃.of_keeps k₄ (by decide)
  have hm₄ : s₄.mem = s₃.mem := k₄.mem
  obtain ap : ∀ {i j}, i ≠ j → i ≠ TMP → j ≠ TMP → c.sl i ≤ c.sl j ∨ c.sl j + 8 * c.n ≤ c.sl i :=
    fun h hi hj => (sl_apart c h (.inl hi) (.inl hj)).imp (fun h => by omega_using [h]) id
  obtain m8 := sl_mod8 c
  obtain sz : ∀ {i}, i < 45 → c.sl i + 8 * c.n ≤ size := fun hi => sl_le c h7 hi
  rw [GeneralMul.choose, WP.block_append_iff]
  refine WP.mono (andWords_ok (size := size) (k.testBit (j - 1)) c.n hs₄ c₄ (o := c.sl TX) (b := c.sl ACC)
    (sz (by decide)) (sz (by decide)) (m8 _) (m8 _) (ap (by decide) (by decide) (by decide)))
    fun a₁ ⟨x₁, j₁, A₁⟩ => ?_
  obtain ha₁ := hs₄.of_keepRegs j₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (sel_ok (size := size) (k.testBit (j - 1)) c.n ha₁ (by rw [j₁.gpr _ (by decide)]; exact c₄)
    (o := c.sl TY) (a := c.sl ONEP) (b := c.sl PT) (sz (by decide)) (sz (by decide)) (sz (by decide))
    (m8 _) (m8 _) (m8 _) (ap (by decide) (by decide) (by decide)) (ap (by decide) (by decide) (by decide)))
    fun a₂ ⟨y₂, j₂, A₂⟩ => ?_
  obtain ha₂ := ha₁.of_keepRegs j₂ (by decide)
  refine WP.mono (andWords_ok (size := size) (k.testBit (j - 1)) c.n ha₂
    (by rw [j₂.gpr _ (by decide), j₁.gpr _ (by decide)]; exact c₄) (o := c.sl TZ) (b := c.sl ONEP)
    (sz (by decide)) (sz (by decide)) (m8 _) (m8 _) (ap (by decide) (by decide) (by decide)))
    fun s₅ ⟨z₅, j₃, A₃⟩ => ?_
  obtain hs₅ := ha₂.of_keepRegs j₃ (by decide)
  have A₁ : Unch base (slW c [TX]) s₄.mem a₁.mem := A₁.unch
  have A₂ : Unch base (slW c [TY]) a₁.mem a₂.mem := A₂.unch
  have A₃ : Unch base (slW c [TZ]) a₂.mem s₅.mem := A₃.unch
  have A₁₂ : Unch base (slW c [TX, TY]) s₄.mem a₂.mem := A₁.trans A₂
  have A₂₃ : Unch base (slW c [TY, TZ]) a₁.mem s₅.mem := A₂.trans A₃
  have O₅ : Unch base (slW c [TX, TY, TZ]) s₃.mem s₅.mem := by rw [← hm₄]; exact A₁₂.trans A₃
  have k₅ : KeepRegs [.x1, .x2] s₄ s₅ := ((j₁.mono (by simp)).trans j₂).trans (j₃.mono (by simp))
  have ex₅ : sv c base s₅ TX = if k.testBit (j - 1) then sv c base s₃ ACC else 0 := by
    show wordsVal s₅.mem base (c.sl TX) c.n = if k.testBit (j - 1) then wordsVal s₃.mem base (c.sl ACC) c.n else 0
    rw [sv_unch A₂₃ h7 hn (i := TX) (by decide) (apart_slW (by decide)), x₁, hm₄]
  have ey₅ : sv c base s₅ TY = if k.testBit (j - 1) then sv c base s₃ PT else sv c base s₃ ONEP := by
    show wordsVal s₅.mem base (c.sl TY) c.n = if k.testBit (j - 1) then wordsVal s₃.mem base (c.sl PT) c.n else wordsVal s₃.mem base (c.sl ONEP) c.n
    rw [sv_unch A₃ h7 hn (i := TY) (by decide) (apart_slW (by decide)), y₂,
      sv_unch A₁ h7 hn (i := PT) (by decide) (apart_slW (by decide)),
      sv_unch A₁ h7 hn (i := ONEP) (by decide) (apart_slW (by decide)), hm₄]
  have ez₅ : sv c base s₅ TZ = if k.testBit (j - 1) then sv c base s₃ ONEP else 0 := by
    show wordsVal s₅.mem base (c.sl TZ) c.n = if k.testBit (j - 1) then wordsVal s₃.mem base (c.sl ONEP) c.n else 0
    rw [z₅, sv_unch A₁₂ h7 hn (i := ONEP) (by decide) (apart_slW (by decide)), hm₄]
  obtain U₅ : Unch base (gLoopW c) s₀.mem s₅.mem := (U₃.trans O₅).mono fun w hw =>
    (List.mem_append.mp hw).elim id fun h => List.map_subset _ (by decide) h
  obtain r₅ : ∀ i ∈ [RX, RY, RZ], sv c base s₅ i = sv c base s₃ i := fun i hi =>
    sv_unch O₅ h7 hn ((show ∀ i ∈ [RX, RY, RZ], i < 45 by decide) i hi)
      (apart_slW ((show ∀ i ∈ [RX, RY, RZ], i ∉ [TX, TY, TZ] by decide) i hi)
        ((show ∀ i ∈ [RX, RY, RZ], i ≠ 54 ∧ i ≠ 61 ∧ i ≠ 82 by decide) i hi))
  rw [con U₃ (i := ACC) (by decide) (by decide)] at ex₅
  rw [con U₃ (i := PT) (by decide) (by decide), con U₃ (i := ONEP) (by decide) (by decide)] at ey₅
  rw [con U₃ (i := ONEP) (by decide) (by decide)] at ez₅
  have hp0 : 0 < c.C.p := by omega_using [hp3]
  -- `R = R + T`.
  refine WP.mono (sum_keep_ok hc hs₅ (fun h => (ha h).elim) (md U₅) (fun i hi => ?_))
    fun s₆ ⟨K₆, hs₆, _, _, V₆, _, ⟨lz₆, lx₆, ly₆⟩, v₆⟩ => ?_
  · simp only [sumR, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [con U₅ (by decide) (by decide), hF.ap]; exact hmont _
    · rw [con U₅ (by decide) (by decide), hF.b3]; exact hmont _
    · rw [r₅ _ (by decide)]; exact lx₃
    · rw [r₅ _ (by decide)]; exact ly₃
    · rw [r₅ _ (by decide)]; exact lz₃
    · rw [ex₅]; split
      · exact hF.accLt
      · exact hp0
    · rw [ey₅]; split
      · exact hF.ptLt
      · rw [hF.one]; exact hmont _
    · rw [ez₅]; split
      · rw [hF.one]; exact hmont _
      · exact hp0
  obtain U₆ : Unch base (gLoopW c) s₀.mem s₆.mem := (U₅.trans V₆).mono fun w hw =>
    (List.mem_append.mp hw).elim id fun h => List.map_subset _ (by decide) h
  have b₆ : s₆.gpr .x19 = BitVec.ofNat 64 (j - 1) := by
    rw [K₆.gpr _ gX19, k₅.gpr _ (by decide), k₄.gpr _ (by decide), b₃]
  obtain t₅ : ∀ i ∈ [RX, RY, RZ], tmv c.C c.n base s₅ (c.sl i) = tmv c.C c.n base s₃ (c.sl i) := fun i hi =>
    tmv_of (r₅ i hi)
  rw [(cv U₅).1, (cv U₅).2, t₅ RX (by decide), t₅ RY (by decide), t₅ RZ (by decide)] at v₆
  have hst : ∀ {X3 Y3 Z3 : Fe c.C}, rcbAddC c.C _ _ _ _ _ _ = (X3, Y3, Z3) → _ := fun {X3 Y3 Z3} h =>
    hC.step hQ (k := k) (j := j - 1) hF.rep (by rw [Nat.sub_add_cancel hj]; exact hI.rep) v₃.symm h
  refine ⟨⟨hs₆, b₆, ?_, U₆, ?_, ?_⟩, b₆⟩
  · refine ((((((hI.keep.trans ((Keeps.regs k₁).mono ?_)).trans (k₂.mono ?_)).trans (K₃.mono gKeep)).trans
      ((Keeps.regs k₄).mono ?_)).trans (k₅.mono ?_)).trans (K₆.mono gKeep))
    all_goals
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · subst hr; simp [powClob]
    · subst hr; simp [powClob, clob]
    · rcases hr with rfl | rfl | rfl | rfl <;> simp [powClob, clob]
    · rcases hr with rfl | rfl <;> simp [powClob, clob]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact lx₆
    · exact ly₆
    · exact lz₆
  · cases hb : k.testBit (j - 1)
    · rw [hb] at ex₅ ey₅ ez₅
      simp only [Bool.false_eq_true, ite_false] at ex₅ ey₅ ez₅
      have hD := hst (X3 := _) (Y3 := _) (Z3 := _) rfl
      rw [hb] at hD
      simp only [Bool.false_eq_true, ite_false] at hD
      have zx : tmv c.C c.n base s₅ (c.sl TX) = 0 := by
        show toM _ _ (sv c base s₅ TX) = 0; rw [ex₅]; exact toM_zero _ _
      have zy : tmv c.C c.n base s₅ (c.sl TY) = 1 := by
        show toM _ _ (sv c base s₅ TY) = 1
        rw [ey₅, hF.one, toM_cmont hc]; rfl
      have zz : tmv c.C c.n base s₅ (c.sl TZ) = 0 := by
        show toM _ _ (sv c base s₅ TZ) = 0; rw [ez₅]; exact toM_zero _ _
      rw [zx, zy, zz] at v₆
      exact hC.add (P := .infinity) rfl (hC.onCurve_mul hQ _) (rep_infinity' hC) hD v₆.symm
    · rw [hb] at ex₅ ey₅ ez₅
      simp only [ite_true] at ex₅ ey₅ ez₅
      have zx : tmv c.C c.n base s₅ (c.sl TX) = tmv c.C c.n base s₀ (c.sl ACC) :=
        tmv_of ex₅
      have zy : tmv c.C c.n base s₅ (c.sl TY) = tmv c.C c.n base s₀ (c.sl PT) :=
        tmv_of ey₅
      have zz : tmv c.C c.n base s₅ (c.sl TZ) = tmv c.C c.n base s₀ (c.sl ONEP) :=
        tmv_of ez₅
      rw [zx, zy, zz] at v₆
      have hT := hst (X3 := _) (Y3 := _) (Z3 := _) ((v₆.trans (rcbAdd_swap ..)).symm)
      rw [hb] at hT
      simpa only [ite_true] using hT

/-- `R = [k]Q` for the `k` in `K`'s slot and the point `Q` on the curve in
`R`'s first two slots, with the table of `k`'s bits, from `p`, zero, one,
`a R` and `3 b R` in their slots. -/
theorem gMulBody_ok (hc : BaseCfgOk c) (h4 : c.n = 4 ∨ c.n = 5 ∨ c.n = 6 ∨ c.n = 8) (ha : c.C.a ≠ 0)
    (hC : Law c.C) {base : Addr} {s : State} (hs : Scr s base size)
    (hmp : sv c base s MP = c.C.p) (hz : sv c base s ZERO = 0)
    (hone : sv c base s ONEP = 2 ^ (64 * c.n) % c.C.p)
    (hap : sv c base s AP = c.mont c.C.a) (hb3 : sv c base s EXPP = c.mont (3 * c.C.b))
    (hqx : sv c base s RX < c.C.p) (hqy : sv c base s RY < c.C.p)
    (hQ : onCurve c.C (ptQ c base s) = true) :
    WP isa (GeneralMul.mulBody c) s fun s' => KeepRegs (.x30 :: powClob c.n) s s' ∧ Unch base (gBodyW c) s.mem s'.mem ∧
      ModOkA c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul (sv c base s K) (ptQ c base s)) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have hp3 := hc.p_ge
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain hsz : bitsAt c.n 0 + 64 * c.n ≤ size := bitsAt_le c h7 (j := 0) (by decide)
  obtain hb4 := bitsAt0_le c h7
  obtain sz : ∀ {i}, i < 45 → c.sl i + 8 * c.n ≤ size := fun hi => sl_le c h7 hi
  obtain ap : ∀ {i j}, i ≠ j → i ≠ TMP → j ≠ TMP → c.sl i ≤ c.sl j ∨ c.sl j + 8 * c.n ≤ c.sl i :=
    fun h hi hj => by rcases sl_apart c h (.inl hi) (.inl hj) with h | h <;> omega_arith
  obtain m8 := sl_mod8 c
  rw [GeneralMul.mulBody]
  -- The table of `k`'s bits.
  refine WP.seq (WP.mono (bits_ok hs h0 (by omega_arith) (sz (i := K) (by decide)) hsz
    (by rcases h4 with h4 | h4 | h4 | h4 <;> rw [sl_eq c K (by decide), h4] <;> decide) (by omega_arith)
    (Or.inl (by have := sl_below_bits c (i := K) (by decide) 0 0; omega_arith)))
    fun s₁ ⟨b₁, k₁, O₁⟩ => ?_)
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  have U₁ : Unch base [(bitsAt c.n 0, 64 * c.n)] s.mem s₁.mem := O₁.unch
  -- `Q` to `ACC` and `PT`, and `R` the point at infinity.
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (copy_ok (size := size) c.n hs₁ (o := c.sl ACC) (a := c.sl RX)
    (sz (by decide)) (sz (by decide)) (m8 _) (m8 _) (ap (by decide) (by decide) (by decide))) fun s₂ ⟨v₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (copy_ok (size := size) c.n hs₂ (o := c.sl PT) (a := c.sl RY)
    (sz (by decide)) (sz (by decide)) (m8 _) (m8 _) (ap (by decide) (by decide) (by decide))) fun s₃ ⟨v₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  refine WP.mono (copy_ok (size := size) c.n hs₃ (o := c.sl RX) (a := c.sl ZERO)
    (sz (by decide)) (sz (by decide)) (m8 _) (m8 _) (ap (by decide) (by decide) (by decide))) fun s₄ ⟨v₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  refine WP.mono (copy_ok (size := size) c.n hs₄ (o := c.sl RY) (a := c.sl ONEP)
    (sz (by decide)) (sz (by decide)) (m8 _) (m8 _) (ap (by decide) (by decide) (by decide))) fun s₅ ⟨v₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  refine WP.mono (copy_ok (size := size) c.n hs₅ (o := c.sl RZ) (a := c.sl ZERO)
    (sz (by decide)) (sz (by decide)) (m8 _) (m8 _) (ap (by decide) (by decide) (by decide))) fun s₆ ⟨v₆, k₆, O₆⟩ => ?_
  obtain hs₆ := hs₅.of_keepRegs k₆ (by decide)
  -- What each copy leaves.
  obtain U₂ : Unch base ([(bitsAt c.n 0, 64 * c.n)] ++ slW c [ACC]) s.mem s₂.mem := U₁.trans O₂.unch
  obtain U₃ : Unch base ([(bitsAt c.n 0, 64 * c.n)] ++ slW c [ACC, PT]) s.mem s₃.mem := U₂.trans O₃.unch
  obtain U₄ : Unch base ([(bitsAt c.n 0, 64 * c.n)] ++ slW c [ACC, PT, RX]) s.mem s₄.mem :=
    U₃.trans O₄.unch
  obtain U₅ : Unch base ([(bitsAt c.n 0, 64 * c.n)] ++ slW c [ACC, PT, RX, RY]) s.mem s₅.mem :=
    U₄.trans O₅.unch
  obtain U₆ : Unch base ([(bitsAt c.n 0, 64 * c.n)] ++ slW c [ACC, PT, RX, RY, RZ]) s.mem s₆.mem :=
    U₅.trans O₆.unch
  obtain U₂₆ : Unch base (slW c [PT, RX, RY, RZ]) s₂.mem s₆.mem :=
    ((O₃.unch.trans O₄.unch).trans O₅.unch).trans O₆.unch
  obtain U₃₆ : Unch base (slW c [RX, RY, RZ]) s₃.mem s₆.mem := (O₄.unch.trans O₅.unch).trans O₆.unch
  obtain U₄₆ : Unch base (slW c [RY, RZ]) s₄.mem s₆.mem := O₅.unch.trans O₆.unch
  have U₅₆ : Unch base (slW c [RZ]) s₅.mem s₆.mem := O₆.unch
  obtain abt : ∀ {i}, i < 45 → ∀ {l : List Nat}, i ∉ l → i ≠ 54 ∧ i ≠ 61 ∧ i ≠ 82 → (∀ j ∈ l, j ≠ 54 ∧ j ≠ 61 ∧ j ≠ 82) →
      ∀ w ∈ [(bitsAt c.n 0, 64 * c.n)] ++ slW c l, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
    fun hi _ hl ha hb => apart_append (apart_tbl hi 0 h7) (apart_slW hl ha hb)
  obtain e₁ := fun {i} (hi : i < 45) => sv_unch U₁ h7 hn hi (apart_tbl hi 0 h7)
  obtain acc₆ : sv c base s₆ ACC = sv c base s RX :=
    (sv_unch U₂₆ h7 hn (i := ACC) (by decide) (apart_slW (by decide))).trans (v₂.trans (e₁ (by decide)))
  obtain pt₆ : sv c base s₆ PT = sv c base s RY :=
    (sv_unch U₃₆ h7 hn (i := PT) (by decide) (apart_slW (by decide))).trans
      (v₃.trans (sv_unch U₂ h7 hn (i := RY) (by decide) (abt (by decide) (by decide) (by decide) (by decide))))
  obtain rx₆ : sv c base s₆ RX = 0 :=
    (sv_unch U₄₆ h7 hn (i := RX) (by decide) (apart_slW (by decide))).trans
      (v₄.trans ((sv_unch U₃ h7 hn (i := ZERO) (by decide) (abt (by decide) (by decide) (by decide) (by decide))).trans hz))
  obtain one₄ : sv c base s₄ ONEP = 2 ^ (64 * c.n) % c.C.p :=
    (sv_unch U₄ h7 hn (i := ONEP) (by decide) (abt (by decide) (by decide) (by decide) (by decide))).trans hone
  obtain ry₆ : sv c base s₆ RY = c.mont 1 := by
    obtain h := (sv_unch U₅₆ h7 hn (i := RY) (by decide) (apart_slW (by decide))).trans (v₅.trans one₄)
    rw [show c.mont 1 = 2 ^ (64 * c.n) % c.C.p by show 1 * c.R % c.C.p = _; rw [Nat.one_mul]; rfl]
    exact h
  obtain rz₆ : sv c base s₆ RZ = 0 :=
    v₆.trans ((sv_unch U₅ h7 hn (i := ZERO) (by decide) (abt (by decide) (by decide) (by decide) (by decide))).trans hz)
  obtain e₆ := fun {i} (hi : i < 45) (hl : i ∉ [ACC, PT, RX, RY, RZ]) (ha : i ≠ 54 ∧ i ≠ 61 ∧ i ≠ 82) =>
    sv_unch U₆ h7 hn hi (abt hi hl ha (by decide))
  obtain mp₆ : sv c base s₆ MP = c.C.p := (e₆ (i := MP) (by decide) (by decide) (by decide)).trans hmp
  obtain ap₆ : sv c base s₆ AP = c.mont c.C.a := (e₆ (i := AP) (by decide) (by decide) (by decide)).trans hap
  obtain b3₆ : sv c base s₆ EXPP = c.mont (3 * c.C.b) := (e₆ (i := EXPP) (by decide) (by decide) (by decide)).trans hb3
  obtain one₆ : sv c base s₆ ONEP = 2 ^ (64 * c.n) % c.C.p :=
    (e₆ (i := ONEP) (by decide) (by decide) (by decide)).trans hone
  obtain U₂₆' : Unch base (slW c [ACC, PT, RX, RY, RZ]) s₁.mem s₆.mem :=
    ((((O₂.unch.trans O₃.unch).trans O₄.unch).trans O₅.unch).trans O₆.unch)
  obtain k₆' : ∀ t < 64 * c.n, s₆.mem (off base (bitsAt c.n 0 + t)) =
      if (sv c base s K).testBit t then 1 else 0 := fun t ht => by
    rw [tbl_unch U₂₆' h7 (j := 0) (by decide) ht (tbl_apart_slW (by decide) 0 t)]
    exact b₁ t ht
  obtain hG : Rep c.C (tmv c.C c.n base s₆ (c.sl ACC)) (tmv c.C c.n base s₆ (c.sl PT))
      (tmv c.C c.n base s₆ (c.sl ONEP)) (ptQ c base s) := by
    show Rep c.C (toM _ _ (sv c base s₆ ACC)) (toM _ _ (sv c base s₆ PT)) (toM _ _ (sv c base s₆ ONEP))
      (Point.affine (toM _ _ (sv c base s RX)) (toM _ _ (sv c base s RY)))
    rw [acc₆, pt₆, one₆, toM_one hpR]
    exact rep_affine' hC _ _
  obtain hR : Rep c.C (tmv c.C c.n base s₆ (c.sl RX)) (tmv c.C c.n base s₆ (c.sl RY))
      (tmv c.C c.n base s₆ (c.sl RZ)) (mul (sv c base s K >>> (64 * c.n)) (ptQ c base s)) := by
    show Rep c.C (toM _ _ (sv c base s₆ RX)) (toM _ _ (sv c base s₆ RY)) (toM _ _ (sv c base s₆ RZ)) _
    rw [rx₆, ry₆, rz₆, toM_cmont hc, toM_zero, shiftRight_eq_zero (wordsVal_lt _ _ _ _), mul_zero_pt]
    exact rep_infinity' hC
  obtain hk1 : ∀ r ∈ [Reg.x1, .x2, .x5, .x16, .x17, .x19], r ∈ Reg.x30 :: powClob c.n := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [powClob, clob]
  obtain hk2 : ∀ r ∈ [Reg.x1], r ∈ Reg.x30 :: powClob c.n := fun r hr => hk1 r (by
    simp only [List.mem_singleton] at hr; simp [hr])
  obtain hF : GFixed c base (sv c base s K) (ptQ c base s) s₆ :=
    ⟨mp₆, (e₆ (i := ZERO) (by decide) (by decide) (by decide)).trans hz,
      one₆.trans (by show _ = 1 * c.R % c.C.p; rw [Nat.one_mul]; rfl), ap₆, b3₆,
      by rw [acc₆]; exact hqx, by rw [pt₆]; exact hqy, hG, k₆'⟩
  refine WP.seq (WP.mono (setCounter_ok s₆ (by omega_arith)) fun s₇ ⟨b₇, k₇⟩ => ?_)
  have hm₇ : s₇.mem = s₆.mem := k₇.mem
  have hF₇ : GFixed c base (sv c base s K) (ptQ c base s) s₇ := by
    exact hF.of_mem hm₇
  have I₇ : GInv c base (sv c base s K) (ptQ c base s) s₇ s₇ (64 * c.n) := by
    refine ⟨hs₆.of_keeps k₇ (by decide), b₇, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Unch.refl _ _ _, ?_, ?_⟩
    · intro i hi
      show wordsVal s₇.mem _ _ _ < _
      rw [hm₇]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact lt_of_eq_of_lt rx₆ (by omega_arith)
      · exact lt_of_eq_of_lt ry₆ (hmont _)
      · exact lt_of_eq_of_lt rz₆ (by omega_arith)
    · show Rep c.C (toM _ _ (wordsVal s₇.mem _ _ _)) (toM _ _ (wordsVal s₇.mem _ _ _)) (toM _ _ (wordsVal s₇.mem _ _ _)) _
      rw [hm₇]
      exact hR
  refine countLoop_ok (Inv := fun j s' => GInv c base (sv c base s K) (ptQ c base s) s₇ s' j) (n := 64 * c.n)
    (by omega_arith) (fun j s' h1 h2 hi => gStep_ok hc ha hC hQ hF₇ h1 h2 hi) (fun s' hi => ?_) (by omega_arith) I₇
  have hs' := hi.unch
  have mp' : sv c base s' MP = c.C.p :=
    (sv_unch hs' h7 hn (i := MP) (by decide) (apart_slW (by decide))).trans hF₇.mp
  refine ⟨?_, ?_, modP_of hc mp', fun x hx => ?_, ?_⟩
  · exact ((((((k₁.mono hk1).trans (k₂.mono hk2)).trans (k₃.mono hk2)).trans (k₄.mono hk2)).trans
      (k₅.mono hk2)).trans (k₆.mono hk2)).trans (((Keeps.regs k₇).mono (by
        intro r hr; simp only [List.mem_singleton] at hr; simp [hr, powClob])).trans hi.keep)
  · rw [hm₇] at hs'
    refine (U₆.trans hs').mono fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_right _ hw
      · exact List.mem_append_left _ (List.map_subset _ (by decide) hw)
    · exact List.mem_append_left _ (List.map_subset _ (by decide) hw)
  · obtain ⟨i, hi', rfl⟩ := List.mem_map.mp (show x ∈ [RX, RY, RZ].map c.sl from hx)
    exact hi.lt i hi'
  · have R' := hi.rep
    rw [Nat.shiftRight_zero] at R'
    exact R'

/-- `vg_<curve>_mul`: what its body gives (`mulBody_ok`), with `kept` back
from the words past the table of bits; it changes only `invClob`'s registers. -/
theorem gMulFn_ok (hc : BaseCfgOk c) (h4 : c.n = 4 ∨ c.n = 5 ∨ c.n = 6 ∨ c.n = 8) (ha : c.C.a ≠ 0)
    (hC : Law c.C) {base : Addr} {s : State} (hs : Scr s base size)
    (hmp : sv c base s MP = c.C.p) (hz : sv c base s ZERO = 0)
    (hone : sv c base s ONEP = 2 ^ (64 * c.n) % c.C.p)
    (hap : sv c base s AP = c.mont c.C.a) (hb3 : sv c base s EXPP = c.mont (3 * c.C.b))
    (hqx : sv c base s RX < c.C.p) (hqy : sv c base s RY < c.C.p)
    (hQ : onCurve c.C (ptQ c base s) = true) :
    WP isa (GeneralMul.mulFn c) s fun s' => KeepRegs (invClob c) s s' ∧ Unch base (gMulW c) s.mem s'.mem ∧
      ModOkA c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul (sv c base s K) (ptQ c base s)) := by
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hb4 := bitsAt0_le c h7
  have hl : gSaveLen c = 8 * (GeneralMul.kept c).length := rfl
  obtain hk := gSaveLen_le c
  obtain hsz : c.mulSave + gSaveLen c ≤ size := by unfold Cfg.mulSave; have : size = 8192 := rfl; omega_arith
  obtain hsv8 : c.mulSave % 8 = 0 := by unfold Cfg.mulSave; have := bitsAt_mod8 c 0; omega_arith
  rw [GeneralMul.mulFn]
  refine WP.seq (WP.mono (stAll_ok hs (GeneralMul.kept c) (d := c.mulSave) (by omega_arith) hsv8)
    fun s₁ ⟨k₁, g₁, O₁, S₁⟩ => ?_)
  obtain hs₁ : Scr s₁ base size := hs.of_keepRegs k₁ (by decide)
  obtain U₁ : Unch base [(c.mulSave, gSaveLen c)] s.mem s₁.mem := by rw [hl]; exact O₁.unch
  obtain below : ∀ {i}, i < 45 → c.sl i + 8 * c.n ≤ c.mulSave ∨ c.mulSave + gSaveLen c ≤ c.sl i :=
      fun {i} hi => by
    have := sl_bits0 c hi (L := 64 * c.n + gSaveLen c) (by omega_arith)
    unfold Cfg.mulSave
    rcases this with h | h
    · right; omega_arith
    · left; omega_arith
  obtain e₁ : ∀ {i}, i < 45 → sv c base s₁ i = sv c base s i := fun hi =>
    sv_unch U₁ h7 hn hi fun w hw => by
      rw [List.mem_singleton.mp hw]; exact below hi
  obtain q₁ : ptQ c base s₁ = ptQ c base s := by
    show Point.affine (toM _ _ (sv c base s₁ RX)) (toM _ _ (sv c base s₁ RY)) = _
    rw [e₁ (by decide), e₁ (by decide)]
  refine WP.seq (WP.mono (gMulBody_ok hc h4 ha hC hs₁ ((e₁ (by decide)).trans hmp)
    ((e₁ (by decide)).trans hz) ((e₁ (by decide)).trans hone) ((e₁ (by decide)).trans hap)
    ((e₁ (by decide)).trans hb3) (by rw [e₁ (by decide)]; exact hqx) (by rw [e₁ (by decide)]; exact hqy)
    (by rw [q₁]; exact hQ)) fun s₂ ⟨K₂, U₂, M₂, L₂, R₂⟩ => ?_)
  rw [q₁, e₁ (by decide)] at R₂
  obtain hs₂ := hs₁.of_keepRegs K₂ (fun h => (List.mem_cons.mp h).elim (by decide) (x0_not_powClob h7))
  obtain S₂ : SavedAt s₂.mem base s.gpr c.mulSave (GeneralMul.kept c) := SavedAt.congr S₁ fun e h₁ h₂ => by
    refine U₂.word (fun w hw => ?_) (by omega_arith)
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      obtain hi45 : ∀ i ∈ [RX, RY, RZ, ACC, PT, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
        decide
      rcases below (hi45 i hi) with h | h
      · exact Or.inr (by dsimp only; omega_arith)
      · exact Or.inl (by dsimp only; omega_arith)
    · rw [List.mem_singleton.mp hw]
      exact Or.inr (by unfold Cfg.mulSave at *; dsimp only; omega_arith)
  refine WP.mono (ldAll_ok hs₂ (GeneralMul.kept c) (d := c.mulSave) (by omega_arith) hsv8 (kept_ne_x0 c))
    fun s₃ ⟨K₃, m₃, V₃⟩ => ?_
  refine ⟨⟨fun r hr => ?_, by rw [K₃.rd, K₂.rd, k₁.rd], by rw [K₃.wr, K₂.wr, k₁.wr],
    by rw [K₃.sp, K₂.sp, k₁.sp]⟩, ?_, by rw [m₃]; exact M₂, by rw [m₃]; exact L₂, ?_⟩
  · by_cases hkp : r ∈ GeneralMul.kept c
    · exact V₃ s.gpr S₂ r hkp
    · have hk' : r ≠ .x30 ∧ r ∉ c.invKept := by simpa [GeneralMul.kept] using hkp
      have h19 : r ≠ .x19 := fun e => hk'.2 (e ▸ List.mem_cons_self)
      obtain hcl : r ∉ clob c.n := fun h => hr (List.mem_filter.mpr ⟨h, by simpa using hk'.2⟩)
      rw [K₃.gpr _ hkp, K₂.gpr _ (by simp [powClob, h19, hcl, hk'.1]), k₁.gpr _ (by simp)]
  · rw [m₃]
    obtain hB : (bitsAt c.n 0, 64 * c.n + gSaveLen c) ∈ gMulW c :=
      List.mem_append_right _ (List.mem_singleton_self _)
    refine (U₁.trans U₂).cover fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · rw [List.mem_singleton.mp hw]
      exact ⟨_, hB, by unfold Cfg.mulSave; dsimp only; omega_arith, by unfold Cfg.mulSave; dsimp only; omega_arith⟩
    · rcases List.mem_append.mp hw with hw | hw
      · exact ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩
      · rw [List.mem_singleton.mp hw]
        exact ⟨_, hB, Nat.le_refl _, by dsimp only; omega_arith⟩
  · have e : ∀ x, tmv c.C c.n base s₃ x = tmv c.C c.n base s₂ x := fun x => by
      show toM _ _ _ = toM _ _ _; rw [m₃]
    rw [e, e, e]; exact R₂

theorem apart_gMulW {i : Nat} (hi : i < 45)
    (hl : i ∉ [RX, RY, RZ, ACC, PT, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP])
    (hiA : i ≠ 54 ∧ i ≠ 61 ∧ i ≠ 82 := by first | decide | exact ⟨by omega_arith, by omega_arith⟩) :
    ∀ w ∈ gMulW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  refine apart_append (apart_slW hl hiA) fun w hw => ?_
  rw [List.mem_singleton.mp hw]
  have hk := gSaveLen_le c
  rcases sl_bits0 c hi (L := 64 * c.n + gSaveLen c) (by omega_arith) with h | h
  · exact .inr (by dsimp only; omega_arith)
  · exact .inl (by dsimp only; omega_arith)

/-- The flag word apart from what the function and the slots `l` hold. -/
theorem flag_unch_gMulW {base : Addr} {l : List Nat} {m m' : Mem} (hu : Unch base (slW c l ++ gMulW c) m m')
    (h7 : c.n < 10) (h0 : 0 < c.n) (hn : base.toNat + size ≤ 2 ^ 64) (hl : FLAG ∉ l)
    (hlA : ∀ j ∈ l, j ≠ 54 ∧ j ≠ 61 ∧ j ≠ 82 := by decide) :
    word m' base (c.sl FLAG) = word m base (c.sl FLAG) := by
  obtain hF := sl_le c h7 (i := FLAG) (by decide)
  refine hu.word (fun w hw => ?_) (by omega_arith)
  rcases apart_append (apart_slW hl (by decide) hlA) (apart_gMulW (c := c) (i := FLAG) (by decide) (by decide)) w hw with
    h | h
  · exact Or.inl (by omega_arith)
  · exact Or.inr h

theorem fixedOk_gMulW : FixedOk c (gMulW c) := by
  refine (fixedOk_slW (by decide)).append fun w hw => ?_
  rw [List.mem_singleton.mp hw]
  exact Or.inr (by have := sl_below_bits c (i := 12) (by decide) 0 0; dsimp only; omega_arith)

/-- `R = [k]P`, for the `k` in `K`'s slot and the affine point `P` on the curve
at `px` and `py`, by a call of `vg_<curve>_mul`: `P` copied to `R`'s first two
slots and `3 b R` to `EXPP`'s slot; the constants are kept. -/
theorem gMulAt_ok (hc : BaseCfgOk c) (h4 : c.n = 4 ∨ c.n = 5 ∨ c.n = 6 ∨ c.n = 8) (ha : c.C.a ≠ 0)
    (hC : Law c.C) (hv : (GeneralMul.mulFn c).allInstrs (fun i => (!vclobbers i .v29) && keepsV i) = true)
    (hnf : (GeneralMul.mulFn c).noFrames = true) {name : String} {px py : Nat}
    (hpx45 : px < 45) (hpy45 : py < 45) (hpxl : px ∉ [RX, RY, EXPP, TMP]) (hpyl : py ∉ [RX, RY, EXPP, TMP])
    (hpyA : py ≠ 54 ∧ py ≠ 61 ∧ py ≠ 82)
    {base : Addr} {g : Reg → BitVec 64} {s : State} (hs : Scr s base size) (F : Fixed c base g s.mem)
    (hpx : sv c base s px < c.C.p) (hpy : sv c base s py < c.C.p)
    (hP : onCurve c.C (.affine (tmv c.C c.n base s (c.sl px)) (tmv c.C c.n base s (c.sl py))) = true) :
    WP isa (GeneralMul.mulAt c name px py) s fun s' => KeepRegs (powClob c.n) s s' ∧
      Unch base (slW c [EXPP] ++ gMulW c) s.mem s'.mem ∧ Fixed c base g s'.mem ∧
      ModOkA c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ))
        (mul (sv c base s K) (.affine (tmv c.C c.n base s (c.sl px)) (tmv c.C c.n base s (c.sl py)))) := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hp3 := hc.p_ge
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain sz : ∀ {i}, i < 45 → c.sl i + 8 * c.n ≤ size := fun hi => sl_le c h7 hi
  obtain m8 := sl_mod8 c
  obtain ap : ∀ {i j}, i ≠ j → i ≠ TMP → j ≠ TMP → c.sl i ≤ c.sl j ∨ c.sl j + 8 * c.n ≤ c.sl i :=
    fun h hi hj => by rcases sl_apart c h (.inl hi) (.inl hj) with h | h <;> omega_arith
  rw [GeneralMul.mulAt]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (copy_ok (size := size) c.n hs (o := c.sl RX) (a := c.sl px)
    (sz (by decide)) (sz hpx45) (m8 _) (m8 _) (ap (by simp at hpxl; omega_arith) (by decide) (by simp at hpxl; omega_arith))) fun s₁ ⟨v₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  refine WP.mono (copy_ok (size := size) c.n hs₁ (o := c.sl RY) (a := c.sl py)
    (sz (by decide)) (sz hpy45) (m8 _) (m8 _) (ap (by simp at hpyl; omega_arith) (by decide) (by simp at hpyl; omega_arith))) fun s₂ ⟨v₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (setConst_ok hs₂ (n := c.n) (o := c.sl EXPP) (x := c.mont (3 * c.C.b))
    (sz (by decide)) (m8 _) (Nat.lt_trans (hmont _) hc.p_lt)) fun s₃ ⟨b₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain U₃ : Unch base (slW c [RX, RY, EXPP]) s.mem s₃.mem :=
    ((O₁.unch.trans O₂.unch).trans O₃.unch).mono fun w hw => by simpa [or_assoc] using hw
  have O₁' : Unch base (slW c [RX]) s.mem s₁.mem := O₁.unch
  have O₂' : Unch base (slW c [RY]) s₁.mem s₂.mem := O₂.unch
  have O₃' : Unch base (slW c [EXPP]) s₂.mem s₃.mem := O₃.unch
  obtain e₃ : ∀ {i}, i < 45 → i ∉ [RX, RY, EXPP] → sv c base s₃ i = sv c base s i := fun hi hl =>
    sv_unch U₃ h7 hn hi (apart_slW hl)
  obtain rx₃ : sv c base s₃ RX = sv c base s px :=
    (sv_unch (O₂'.trans O₃') h7 hn (i := RX) (by decide)
      (apart_append (apart_slW (by decide)) (apart_slW (by decide)))).trans v₁
  obtain px₁ : sv c base s₁ py = sv c base s py :=
    sv_unch O₁' h7 hn hpy45 (apart_slW (by simp at hpyl ⊢; omega_arith) hpyA)
  obtain ry₃ : sv c base s₃ RY = sv c base s py :=
    ((sv_unch O₃' h7 hn (i := RY) (by decide) (apart_slW (by decide))).trans v₂).trans px₁
  obtain hq₃ : ptQ c base s₃ = .affine (tmv c.C c.n base s (c.sl px)) (tmv c.C c.n base s (c.sl py)) := by
    show Point.affine (toM _ _ (sv c base s₃ RX)) (toM _ _ (sv c base s₃ RY)) = _
    rw [rx₃, ry₃]
  obtain k₃' : sv c base s₃ K = sv c base s K := e₃ (by decide) (by decide)
  -- The call.
  let Rr : Mem → Mem → Prop := fun _ m' => ModOkA c.MP' size c.C.p m' base ∧
    (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal m' base x c.n < c.C.p) ∧
    Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (wordsVal m' base (c.sl RX) c.n))
      (toM c.C.p (2 ^ (64 * c.n)) (wordsVal m' base (c.sl RY) c.n))
      (toM c.C.p (2 ^ (64 * c.n)) (wordsVal m' base (c.sl RZ) c.n))
      (mul (sv c base s K) (.affine (tmv c.C c.n base s (c.sl px)) (tmv c.C c.n base s (c.sl py))))
  obtain hpres : ∀ r ∈ preserved, r ∉ clob c.n ∨ r ∈ c.invKept := by
    unfold Cfg.invKept Cfg.invRegs; rcases h4 with h4 | h4 | h4 | h4 <;> rw [h4] <;> decide
  refine WP.mono (fnCall_ok (name := name) (W := gMulW c) (R := Rr) hs₃ (fun t ht hm => ?_) hpres hv hnf)
    fun s₄ ⟨K₄, U₄, R₄⟩ => ?_
  · have et : ∀ i, sv c base t i = sv c base s₃ i := fun i => by
      show wordsVal t.mem _ _ _ = wordsVal s₃.mem _ _ _; rw [hm]
    obtain hqt : ptQ c base t = ptQ c base s₃ := by
      show Point.affine (toM _ _ (sv c base t RX)) (toM _ _ (sv c base t RY)) = _
      rw [et, et]
    refine WP.mono (gMulFn_ok hc h4 ha hC ht
      (by rw [et, e₃ (by decide) (by decide)]; exact F.mp)
      (by rw [et, e₃ (by decide) (by decide)]; exact F.zero)
      (by rw [et, e₃ (by decide) (by decide)]; exact F.onep)
      (by rw [et, e₃ (by decide) (by decide)]; exact F.ap)
      (by rw [et]; exact b₃)
      (by rw [et, rx₃]; exact hpx) (by rw [et, ry₃]; exact hpy)
      (by rw [hqt, hq₃]; exact hP)) fun t' ⟨K', U', M', L', R'⟩ => ⟨K', U', M', L', ?_⟩
    rw [hqt, hq₃, et, k₃'] at R'
    exact R'
  obtain hs₄ := hs₃.of_keepRegs K₄ (x0_not_powClob h7)
  obtain ⟨M₄, L₄, R₄⟩ := R₄
  obtain U₅ : Unch base (slW c [EXPP] ++ gMulW c) s.mem s₄.mem := (U₃.trans U₄).mono fun w hw => by
    simp only [List.mem_append] at hw ⊢
    rcases hw with hw | hw
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact .inr (.inl (List.mem_map_of_mem (by decide)))
      · exact .inr (.inl (List.mem_map_of_mem (by decide)))
      · exact .inl (List.mem_singleton_self _)
    · exact .inr hw
  obtain hk : ∀ r ∈ [Reg.x1], r ∈ powClob c.n := fun r hr => by
    simp only [List.mem_singleton] at hr; simp [hr, powClob, clob]
  exact ⟨(((k₁.mono hk).trans (k₂.mono hk)).trans (k₃.mono hk)).trans K₄, U₅,
    F.unch h7 hn ((fixedOk_slW (by decide)).append fixedOk_gMulW) U₅, M₄, L₄, R₄⟩

end VG.Proof.Ecdsa.AArch64
