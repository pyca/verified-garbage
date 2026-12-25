module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvNeonSteps
public import VerifiedGarbage.Proof.Framework.CountedLoop
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.Const64
import VerifiedGarbage.Proof.Ed25519.AArch64.Step
import Mathlib.Tactic.Ring

/-! # A group of the NEON inversion's core

A group's steps and limbs, interleaved: each step keeps the pass's limbs, and
each limb keeps the rows (`unit_ok`); a list of them (`stepsLimbs_ok`); the
group's counted loops (`loop_ok`). -/

-- separate module: the core's groups of divsteps, which a change to the proof of its loop (`InvNeonCore`) does not rebuild

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.Neon

open VG VG.AArch64 VG.Impl.Weierstrass.AArch64.Neon
open VG.Proof.Ed25519.AArch64 (read_x)
/-- The registers a group's steps and limbs change. -/
abbrev unitRegs : List Reg := [.x1, .x4, .x5, .x6, .x7, .x8, .x16, .x17]

/-- A group after `K` steps and `i` limbs, from the rows `w0` and the state `s0`. -/
def GInv (P : Pass) (veil : BitVec 128) (w0 : Rows) (s0 : State) (K i : Nat) (s : State) : Prop :=
  rowsOf s = wrun K w0 ∧ LimbInv P veil i s ∧ PassConsts P veil s ∧
  (∀ r, r ∉ unitRegs → s.gpr r = s0.gpr r) ∧ s.rd = s0.rd ∧ s.wr = s0.wr ∧ s.sp = s0.sp ∧ s.v .v30 = s0.v .v30 ∧
  SlotFrame P.B P.L s0.mem s.mem

theorem wstep_six {k : Nat} (hk : 0 < k) : wstep (k + 6) = wstep k := by
  funext w
  simp only [wstep, show (k + 6) % 2 = k % 2 by omega, show (k + 6) % 3 = k % 3 by omega,
    show 0 < k + 6 by omega, hk]

theorem stepCode_six {k : Nat} (hk : 0 < k) : stepCode (k + 6) = stepCode k := by
  simp only [stepCode, show (k + 6) % 2 = k % 2 by omega, show (k + 6) % 3 = k % 3 by omega,
    show k + 6 > 0 by omega, show k > 0 from hk]

/-- The limb after a step, if any. -/
def limbsOpt : Option Nat → List Instr
  | some j => limbCode j
  | none => []

theorem unit_ok {P : Pass} {veil : BitVec 128} {w0 : Rows} {s0 s : State} {K i : Nat} (k : Nat)
    (hk : stepCode k = stepCode K ∧ wstep k = wstep K) (oj : Option Nat)
    (hj : ∀ j, oj = some j → j = i % 4 ∧ i < P.L) (hP : PassOk P)
    (hw : ∀ t < P.L + 1 + P.L / 4, InRegions s0.wr (slotA P.B t) 16) (h : GInv P veil w0 s0 K i s) :
    WP isa (.block (stepCode k ++ limbsOpt oj)) s
      (GInv P veil w0 s0 (K + 1) (if oj.isSome then i + 1 else i)) := by
  obtain ⟨hr, hl, hc, hg, hrd, hwr, hsp, h30, hf0⟩ := h
  apply WP.block_append
  rw [hk.1]
  refine WP.mono (stepCode_ok s K) fun s1 ⟨h1r, ⟨k1g, k1m, k1v, k1rd, k1wr, k1sp⟩⟩ => ?_
  have hr1 : rowsOf s1 = wrun (K + 1) w0 := by rw [h1r, hr, wrun]
  have hl1 : LimbInv P veil i s1 := by
    obtain ⟨a, b, c, d, e, f, g, h⟩ := hl
    refine ⟨by rw [k1g _ (by decide), a], by rw [k1g _ (by decide), b], by rw [k1v]; exact c,
      by rw [k1m]; exact d, by rw [k1m]; exact e, by rw [k1m]; exact f, by rw [k1v]; exact g, by rw [k1v]; exact h⟩
  have hc1 : PassConsts P veil s1 := by unfold PassConsts; rw [k1v]; exact hc
  have hg1 : ∀ r, r ∉ unitRegs → s1.gpr r = s0.gpr r := fun r hr' => by
    rw [k1g r (fun hm => hr' (by
      simp only [stepRegs, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)), hg r hr']
  cases oj with
  | none =>
    exact WP.block_nil ⟨hr1, hl1, hc1, hg1, by rw [k1rd, hrd], by rw [k1wr, hwr], by rw [k1sp, hsp], by rw [k1v, h30],
      by rw [k1m]; exact hf0⟩
  | some j =>
    show WP isa (.block (limbCode j)) s1 _
    obtain ⟨rfl, hi⟩ := hj j rfl
    refine WP.mono (limb_step P veil s1 hi hP (by rw [k1wr, hwr]; exact hw) hc1 hl1) fun s2 ⟨h2l, h2c, h2g, h2rd, h2wr, h2sp, h2v, h2f⟩ => ?_
    refine ⟨?_, h2l, h2c, ?_, by rw [h2rd, k1rd, hrd], by rw [h2wr, k1wr, hwr], by rw [h2sp, k1sp, hsp],
      by rw [h2v, k1v, h30], by rw [k1m] at h2f; exact hf0.trans h2f⟩
    · rw [← hr1]; simp only [rowsOf, h2g .x1 (by decide) (by decide), h2g .x4 (by decide) (by decide),
        h2g .x5 (by decide) (by decide), h2g .x6 (by decide) (by decide), h2g .x8 (by decide) (by decide)]
    · intro r hr'
      rw [h2g r (fun e => hr' (by subst e; decide)) (fun e => hr' (by subst e; decide)), hg1 r hr']

/-- The limbs after the steps `ks`, from limb `i`. -/
def endI (after : Nat → Option Nat) : List Nat → Nat → Nat
  | [], i => i
  | k :: ks, i => endI after ks (if (after k).isSome then i + 1 else i)

/-- The steps `ks` are steps `K, K + 1, …` and their limbs are limbs `i, i + 1, …`. -/
def Fits (L : Nat) (after : Nat → Option Nat) : List Nat → Nat → Nat → Prop
  | [], _, _ => True
  | k :: ks, K, i => (stepCode k = stepCode K ∧ wstep k = wstep K) ∧ (∀ j, after k = some j → j = i % 4 ∧ i < L) ∧
      Fits L after ks (K + 1) (if (after k).isSome then i + 1 else i)

theorem stepsLimbs_ok {P : Pass} {veil : BitVec 128} {w0 : Rows} {s0 : State} (hP : PassOk P)
    (hw : ∀ t < P.L + 1 + P.L / 4, InRegions s0.wr (slotA P.B t) 16) (after : Nat → Option Nat) :
    ∀ (ks : List Nat) (K i : Nat) (s : State), Fits P.L after ks K i → GInv P veil w0 s0 K i s →
      WP isa (.block (stepsLimbs ks after)) s (GInv P veil w0 s0 (K + ks.length) (endI after ks i))
  | [], K, i, s, _, h => WP.block_nil h
  | k :: ks, K, i, s, ⟨hk, hj, hf⟩, h => by
    have ih := fun s1 (h1 : GInv P veil w0 s0 (K + 1) _ s1) => stepsLimbs_ok hP hw after ks (K + 1) _ s1 hf h1
    rw [show K + (k :: ks).length = K + 1 + ks.length by simp; omega]
    show WP isa (.block ((stepCode k ++ limbsOpt (after k)) ++
      stepsLimbs ks after)) s (GInv P veil w0 s0 _ (endI after ks (if (after k).isSome then i + 1 else i)))
    clear hf
    revert hj ih
    generalize after k = oj
    intro hj ih
    exact WP.block_append (WP.mono (unit_ok k hk oj hj hP hw h) ih)

theorem stepCode_period {n : Nat} (hn : 0 < n) (k : Nat) : stepCode (n + 6 * k) = stepCode n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show n + 6 * (k + 1) = n + 6 * k + 6 by ring, stepCode_six (by omega), ih]

theorem wstep_period {n : Nat} (hn : 0 < n) (k : Nat) : wstep (n + 6 * k) = wstep n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show n + 6 * (k + 1) = n + 6 * k + 6 by ring, wstep_six (by omega), ih]

theorem fits_chunk {L k : Nat} (hk : 4 * k + 4 ≤ L) :
    Fits L chunkAfter [1, 2, 3, 4, 5, 6] (6 * k + 1) (4 * k) := by
  have e : ∀ n, 0 < n → n ≤ 6 → stepCode n = stepCode (6 * k + n) ∧ wstep n = wstep (6 * k + n) :=
    fun n hn _ => by rw [Nat.add_comm (6 * k), stepCode_period hn, wstep_period hn]; exact ⟨rfl, rfl⟩
  simp only [Fits, chunkAfter, Option.isSome_some, Option.isSome_none, ↓reduceIte, Bool.false_eq_true,
    Option.some.injEq, reduceCtorEq, false_implies, implies_true, and_true, true_and, forall_eq']
  refine ⟨e 1 (by decide) (by decide), ⟨by omega, by omega⟩, ?_, ⟨by omega, by omega⟩, ?_, ?_, ⟨by omega, by omega⟩,
    ?_, ?_, ⟨by omega, by omega⟩⟩
  · rw [show 6 * k + 1 + 1 = 6 * k + 2 by omega]; exact e 2 (by decide) (by decide)
  · rw [show 6 * k + 1 + 1 + 1 = 6 * k + 3 by omega]; exact e 3 (by decide) (by decide)
  · rw [show 6 * k + 1 + 1 + 1 + 1 = 6 * k + 4 by omega]; exact e 4 (by decide) (by decide)
  · rw [show 6 * k + 1 + 1 + 1 + 1 + 1 = 6 * k + 5 by omega]; exact e 5 (by decide) (by decide)
  · rw [show 6 * k + 1 + 1 + 1 + 1 + 1 + 1 = 6 * k + 6 by omega]; exact e 6 (by decide) (by decide)

/-- A group's loops: after `K` steps and `i` limbs, with `x3 = x3v`, from `s00`. -/
def CInv (P : Pass) (veil : BitVec 128) (w0 : Rows) (s00 : State) (K i : Nat) (x3v : BitVec 64) (s : State) :
    Prop :=
  rowsOf s = wrun K w0 ∧ LimbInv P veil i s ∧ PassConsts P veil s ∧
  (∀ r, r ∉ unitRegs → r ≠ .x3 → s.gpr r = s00.gpr r) ∧ s.gpr .x3 = x3v ∧
  s.rd = s00.rd ∧ s.wr = s00.wr ∧ s.sp = s00.sp ∧ s.v .v30 = s00.v .v30 ∧ SlotFrame P.B P.L s00.mem s.mem

/-- A loop body's steps and limbs, then `x3 - 1`. -/
theorem body_ok {P : Pass} {veil : BitVec 128} {w0 : Rows} {s00 : State} (hP : PassOk P)
    (hw : ∀ t < P.L + 1 + P.L / 4, InRegions s00.wr (slotA P.B t) 16) {ks : List Nat} {after : Nat → Option Nat}
    {K i : Nat} (hf : Fits P.L after ks K i) {x3v : BitVec 64} {s : State} (h : CInv P veil w0 s00 K i x3v s) :
    WP isa (.block (stepsLimbs ks after ++ ([.subImm .x .x3 .x3 1] : List Instr))) s
      (CInv P veil w0 s00 (K + ks.length) (endI after ks i) (x3v - 1)) := by
  obtain ⟨hr, hl, hc, hg, h3, hrd, hwr, hsp, h30, hfr⟩ := h
  apply WP.block_append
  refine WP.mono (stepsLimbs_ok (s0 := s) hP (by rw [hwr]; exact hw) after ks K i s hf
    ⟨hr, hl, hc, fun _ _ => rfl, rfl, rfl, rfl, rfl, SlotFrame.refl _ _ _⟩)
    fun s1 ⟨h1r, h1l, h1c, h1g, h1rd, h1wr, h1sp, h1v, h1f⟩ => ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, Size.bits,
    show 1 < 4096 from by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ?_, fun r hr h3' => ?_, ?_, h1rd.trans hrd, h1wr.trans hwr, h1sp.trans hsp, ?_,
    by rw [RegUpd.mem_write]; exact hfr.trans h1f⟩
  · simpa only [rowsOf, RegUpd.gpr_write, reduceCtorEq, ite_false] using h1r
  · simpa only [LimbInv, RegUpd.gpr_write, RegUpd.mem_write, RegUpd.v_write, reduceCtorEq, ite_false] using h1l
  · simpa only [PassConsts, RegUpd.v_write] using h1c
  · simp only [RegUpd.gpr_write, h3', ite_false]
    exact (h1g r hr).trans (hg r hr h3')
  · simp only [RegUpd.gpr_write, ite_true]
    rw [BitVec.setWidth_eq, h1g .x3 (by decide), h3]; rfl
  · rw [RegUpd.v_write, h1v, h30]

/-- A counted loop of steps and limbs, `n` times. -/
theorem loop_ok {P : Pass} {veil : BitVec 128} {w0 : Rows} {s00 : State} (hP : PassOk P)
    (hw : ∀ t < P.L + 1 + P.L / 4, InRegions s00.wr (slotA P.B t) 16) {ks : List Nat} {after : Nat → Option Nat}
    {K0 i0 d n : Nat} (hn : 0 < n) (hn' : n < 2 ^ 64)
    (hf : ∀ m < n, Fits P.L after ks (K0 + ks.length * m) (i0 + d * m) ∧
      endI after ks (i0 + d * m) = i0 + d * (m + 1))
    {s : State} (h : CInv P veil w0 s00 K0 i0 (BitVec.ofNat 64 n) s) :
    WP isa (.loop (.block (stepsLimbs ks after ++ ([.subImm .x .x3 .x3 1] : List Instr))) (.nonzero .x .x3)) s
      (CInv P veil w0 s00 (K0 + ks.length * n) (i0 + d * n) 0#64) := by
  have W := WP.chunk_loop (M := isa) (I := fun k t => CInv P veil w0 s00 (K0 + ks.length * k) (i0 + d * k)
      (BitVec.ofNat 64 (n - k)) t) (n := n) (N := 1) (k := 0) (body := .block (stepsLimbs ks after ++
      [.subImm .x .x3 .x3 1])) (cond := Cond.nonzero .x .x3) (by decide) (by omega)
    (by simpa only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero] using h)
    (fun k t hk ht => by
      obtain ⟨hf1, he⟩ := hf k (by omega)
      refine WP.mono (body_ok hP hw hf1 ht) fun u hu => ?_
      rw [he, show K0 + ks.length * k + ks.length = K0 + ks.length * (k + 1) by ring,
        show BitVec.ofNat 64 (n - k) - 1 = BitVec.ofNat 64 (n - (k + 1)) by
          rw [show n - k = n - (k + 1) + 1 by omega, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _] at hu
      exact hu)
    (fun k t hk ht => by
      have e : isa.eval (.nonzero .x .x3) t = some (decide (n - k ≠ 0)) := by
        show some (t.read .x .x3 != 0) = _
        rw [read_x, ht.2.2.2.2.1]
        congr 1
        by_cases h0 : n - k = 0
        · simp [h0]
        · simp only [h0, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
          intro h1
          have := congrArg BitVec.toNat h1
          rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at this
          omega
      refine ⟨fun hl => ?_, fun hl => ?_⟩ <;> rw [e] <;> simp <;> omega)
  refine WP.mono W fun t ⟨j, hj, hj', ht⟩ => ?_
  obtain rfl : j = n := by omega
  simpa only [Nat.sub_self, BitVec.ofNat_eq_ofNat] using ht

theorem fits_tail {L k i : Nat} : Fits L (fun _ => none) [19, 20, 21, 22, 23, 24] (6 * k + 1) i := by
  have e : ∀ n, 0 < n → n ≤ 6 → stepCode (n + 18) = stepCode (6 * k + n) ∧ wstep (n + 18) = wstep (6 * k + n) :=
    fun n hn _ => by
      rw [Nat.add_comm (6 * k), stepCode_period hn, wstep_period hn,
        show n + 18 = n + 6 * 3 by rfl, stepCode_period hn, wstep_period hn]
      exact ⟨rfl, rfl⟩
  simp only [Fits, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_implies, implies_true,
    and_true, true_and]
  refine ⟨e 1 (by decide) (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 6 * k + 1 + 1 = 6 * k + 2 by omega]; exact e 2 (by decide) (by decide)
  · rw [show 6 * k + 1 + 1 + 1 = 6 * k + 3 by omega]; exact e 3 (by decide) (by decide)
  · rw [show 6 * k + 1 + 1 + 1 + 1 = 6 * k + 4 by omega]; exact e 4 (by decide) (by decide)
  · rw [show 6 * k + 1 + 1 + 1 + 1 + 1 = 6 * k + 5 by omega]; exact e 5 (by decide) (by decide)
  · rw [show 6 * k + 1 + 1 + 1 + 1 + 1 + 1 = 6 * k + 6 by omega]; exact e 6 (by decide) (by decide)

theorem fits_last {L i : Nat} (hi : i + 4 ≤ L) (h4 : i % 4 = 0) : Fits L tailAfter [25, 26, 27, 28, 29] 25 i := by
  simp only [Fits, tailAfter, Option.isSome_some, Option.isSome_none, ↓reduceIte, Bool.false_eq_true,
    Option.some.injEq, reduceCtorEq, false_implies, implies_true, and_true, true_and, forall_eq']
  omega

/-- A `const64` to `x3` keeps a group's invariant, but its counter. -/
theorem const_x3_ok {P : Pass} {veil : BitVec 128} {w0 : Rows} {s00 : State} {K i : Nat} {x v : BitVec 64}
    {s : State} (h : CInv P veil w0 s00 K i x s) :
    WP isa (.block (VG.Impl.Mont.AArch64.const64 .x3 v)) s (CInv P veil w0 s00 K i v) := by
  obtain ⟨hr, hl, hc, hg, h3, hrd, hwr, hsp, h30, hf⟩ := h
  refine WP.mono (VG.Proof.Mont.AArch64.const64_run s .x3 v) fun t e => ?_
  subst e
  refine ⟨?_, ?_, ?_, fun r hr h3' => ?_, ?_, hrd, hwr, hsp, by rw [RegUpd.v_write, h30],
    by rw [RegUpd.mem_write]; exact hf⟩
  · simpa only [rowsOf, RegUpd.gpr_write, reduceCtorEq, ite_false] using hr
  · simpa only [LimbInv, RegUpd.gpr_write, RegUpd.mem_write, RegUpd.v_write, reduceCtorEq, ite_false] using hl
  · simpa only [PassConsts, RegUpd.v_write] using hc
  · simp only [RegUpd.gpr_write, h3', ite_false]
    exact hg r hr h3'
  · simp only [RegUpd.gpr_write, ite_true, BitVec.setWidth_eq]

/-- A group after its step 0, up to its end: `c` chunks, `4 - c` passes of steps
19 to 24, and steps 25 to 29 with the last chunk's limbs. -/
theorem group_mid {P : Pass} {veil : BitVec 128} {w0 : Rows} {s00 : State} (hP : PassOk P)
    (hw : ∀ t < P.L + 1 + P.L / 4, InRegions s00.wr (slotA P.B t) 16) {c : Nat} (hc1 : 1 ≤ c) (hc4 : c ≤ 4)
    (hL : P.L = 4 * c + 4) {s : State} (h : CInv P veil w0 s00 1 0 (BitVec.ofNat 64 c) s)
    {rest : List Instr} {Q : State → Prop} (hrest : ∀ t, CInv P veil w0 s00 30 P.L 0#64 t → WP isa (.block rest) t Q) :
    WP isa (.seq (.loop (.block (stepsLimbs [1, 2, 3, 4, 5, 6] chunkAfter ++ ([.subImm .x .x3 .x3 1] : List Instr)))
        (.nonzero .x .x3))
      (.seq (if c < 4 then
            .seq (.block (VG.Impl.Mont.AArch64.const64 .x3 (BitVec.ofNat 64 (4 - c))))
              (.loop (.block (stepsLimbs [19, 20, 21, 22, 23, 24] (fun _ => none) ++
                ([.subImm .x .x3 .x3 1] : List Instr))) (.nonzero .x .x3))
          else .block [])
        (.block (stepsLimbs [25, 26, 27, 28, 29] tailAfter ++ rest)))) s Q := by
  have endC : ∀ i, endI chunkAfter [1, 2, 3, 4, 5, 6] i = i + 4 := fun i => by
    simp only [endI, chunkAfter, Option.isSome_some, Option.isSome_none, ↓reduceIte, Bool.false_eq_true]
  have endT : ∀ i, endI (fun _ => none) [19, 20, 21, 22, 23, 24] i = i := fun i => by
    simp only [endI, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  have endL : endI tailAfter [25, 26, 27, 28, 29] (4 * c) = P.L := by
    simp only [endI, tailAfter, Option.isSome_some, Option.isSome_none, ↓reduceIte, Bool.false_eq_true]; omega
  have last : ∀ t, CInv P veil w0 s00 25 (4 * c) 0#64 t →
      WP isa (.block (stepsLimbs [25, 26, 27, 28, 29] tailAfter ++ rest)) t Q := by
    intro t ht
    apply WP.block_append
    obtain ⟨hr, hl, hc, hg, h3, hrd, hwr, hsp, h30, hf⟩ := ht
    refine WP.mono (stepsLimbs_ok (s0 := t) hP (by rw [hwr]; exact hw) tailAfter [25, 26, 27, 28, 29] 25 (4 * c) t
      (fits_last (by omega) (by omega)) ⟨hr, hl, hc, fun _ _ => rfl, rfl, rfl, rfl, rfl, SlotFrame.refl _ _ _⟩)
      fun u ⟨h1r, h1l, h1c, h1g, h1rd, h1wr, h1sp, h1v, h1f⟩ => ?_
    rw [endL] at h1l
    exact hrest u ⟨h1r, h1l, h1c, fun r hr h3' => (h1g r hr).trans (hg r hr h3'), (h1g .x3 (by decide)).trans h3,
      h1rd.trans hrd, h1wr.trans hwr, h1sp.trans hsp, h1v.trans h30, hf.trans h1f⟩
  have chunks := loop_ok (K0 := 1) (i0 := 0) (d := 4) (n := c) (ks := [1, 2, 3, 4, 5, 6]) (after := chunkAfter)
    hP hw (by omega) (by omega)
    (fun m hm => ⟨by
      have := fits_chunk (L := P.L) (k := m) (by omega)
      simpa only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_add, Nat.add_comm 1] using this,
      by rw [endC]; ring⟩) h
  refine WP.seq_iff.mpr (WP.mono chunks fun t ht => WP.seq_iff.mpr ?_)
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_add] at ht
  split
  · rename_i hc
    refine WP.seq_iff.mpr (WP.mono (const_x3_ok ht) fun u hu => ?_)
    have tails := loop_ok (K0 := 1 + 6 * c) (i0 := 4 * c) (d := 0) (n := 4 - c)
      (ks := [19, 20, 21, 22, 23, 24]) (after := fun _ => none) hP hw (by omega) (by omega)
      (fun m hm => ⟨by
        have := fits_tail (L := P.L) (k := c + m) (i := 4 * c)
        simpa only [Nat.zero_mul, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_add, Nat.mul_zero,
          Nat.add_zero, show 6 * (c + m) + 1 = 1 + 6 * c + 6 * m by ring] using this,
        by rw [endT]; simp only [Nat.zero_mul, Nat.add_zero]⟩) hu
    refine WP.mono tails fun v hv => last v ?_
    simpa only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_add, Nat.zero_mul, Nat.add_zero,
      show 1 + 6 * c + 6 * (4 - c) = 25 by omega] using hv
  · rename_i hc
    obtain rfl : c = 4 := by omega
    exact WP.block_nil_iff.mpr (last t ht)

/-! ## A group's start -/

theorem veil_valid : decodeBitMaskValid 0 0 60 = true := by decide
theorem veil_mask : decodeBitMask 0 0 60 = 0x5555555555555555#64 := by decide

/-- The low limbs of `f` and `g` and their low limbs after the matrix. -/
def lowA (lo : Nat) : List Instr :=
  [.ldr .x .x5 .x0 (lo + 16), .ldr .x .x7 .x0 (lo + 32), veilX .x5 .x5, veilX .x7 .x7,
    .lsr .x .x6 .x5 32, .lsr .x .x8 .x7 32, .mov32 .x5 .x5, .mov32 .x7 .x7,
    .logicShift .orr .lsl .x .x5 .x5 .x7 30, .logicShift .orr .lsl .x .x6 .x6 .x8 30,
    .mul .x .x10 .x12 .x5, .madd .x .x10 .x13 .x6 .x10, .ubfx .x10 .x10 30 30,
    .mul .x .x11 .x14 .x5, .madd .x .x11 .x15 .x6 .x11, .ubfx .x11 .x11 30 30]

def lowF (w1 w2 : BitVec 64) : BitVec 64 :=
  ((w1 ^^^ 0x5555555555555555#64).setWidth 32).setWidth 64 ||| ((w2 ^^^ 0x5555555555555555#64).setWidth 32).setWidth 64 <<< 30
def lowG (w1 w2 : BitVec 64) : BitVec 64 :=
  (w1 ^^^ 0x5555555555555555#64) >>> 32 ||| (w2 ^^^ 0x5555555555555555#64) >>> 32 <<< 30

theorem lowA_ok (s : State) (lo : Nat) (w1 w2 : BitVec 64)
    (hl2 : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (lo + 32)) 8)
    (hl3 : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (lo + 16)) 8)
    (ha1 : (lo + 16) % 8 = 0 ∧ lo + 16 < 32768) (ha2 : (lo + 32) % 8 = 0 ∧ lo + 32 < 32768)
    (r1 : s.mem.read (s.gpr .x0 + BitVec.ofNat 64 (lo + 16)) 8 = w1)
    (r2 : s.mem.read (s.gpr .x0 + BitVec.ofNat 64 (lo + 32)) 8 = w2) :
    WP isa (.block (lowA lo)) s (fun t =>
      t.gpr .x10 = ((s.gpr .x12 * lowF w1 w2 + s.gpr .x13 * lowG w1 w2).extractLsb' 30 30).setWidth 64 ∧
      t.gpr .x11 = ((s.gpr .x14 * lowF w1 w2 + s.gpr .x15 * lowG w1 w2).extractLsb' 30 30).setWidth 64 ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → r ≠ .x10 → r ≠ .x11 → t.gpr r = s.gpr r) ∧
      t.v = s.v ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp) := by
  apply WP.of_runBlock
  simp only [lowA, veilX, runBlock_cons, runStep_some, runBlock_nil, exec, AArch64.addr, State.load, Size.bytes, ha1, ha2,
      and_self, ↓reduceIte, Option.bind_some, Option.map_some, Nat.reduceMul, Nat.reduceLT,
      reduceCtorEq, Option.some.injEq, exists_eq_left', hl2, hl3, State.read, r1, r2, veil_valid, veil_mask,
      RegUpd.gpr_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.mem_write, RegUpd.v_write,
      RegUpd.sp_write, Size.bits, BitVec.setWidth_eq, RegShift.eval, show 1 ≤ 30 ∧ 30 + 30 ≤ 64 from by decide,
      lowF, lowG, true_and, and_true]
  intro r h5 h6 h7 h8 h10 h11
  simp only [h5, h6, h7, h8, h10, h11, ↓reduceIte]

theorem low_pair {f0 f1 g0 g1 : Nat} (hf0 : f0 < 2 ^ 30) (hf1 : f1 < 2 ^ 30) (hg0 : g0 < 2 ^ 30) (hg1 : g1 < 2 ^ 30) :
    lowF ((BitVec.ofNat 32 g0 ++ BitVec.ofNat 32 f0) ^^^ 0x5555555555555555#64)
        ((BitVec.ofNat 32 g1 ++ BitVec.ofNat 32 f1) ^^^ 0x5555555555555555#64) = BitVec.ofNat 64 (f0 + 2 ^ 30 * f1) ∧
    lowG ((BitVec.ofNat 32 g0 ++ BitVec.ofNat 32 f0) ^^^ 0x5555555555555555#64)
        ((BitVec.ofNat 32 g1 ++ BitVec.ofNat 32 f1) ^^^ 0x5555555555555555#64) = BitVec.ofNat 64 (g0 + 2 ^ 30 * g1) := by
  simp only [lowF, lowG, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have m32 : ∀ x : Nat, x < 2 ^ 30 → x % 2 ^ 32 = x := fun x hx => Nat.mod_eq_of_lt (by omega)
  have pk : ∀ g f : Nat, g < 2 ^ 30 → f < 2 ^ 30 → (g <<< 32 ||| f) = g * 2 ^ 32 + f := fun g f hg hf => by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega : f < 2 ^ 32), Nat.shiftLeft_eq]
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
      BitVec.toNat_append, BitVec.toNat_ofNat, m32 _ hf0, m32 _ hf1, m32 _ hg0, m32 _ hg1, pk _ _ hg0 hf0,
      pk _ _ hg1 hf1, Nat.shiftRight_eq_div_pow]
  · rw [show (g0 * 2 ^ 32 + f0) % 2 ^ 32 % 2 ^ 64 = f0 by omega, show (g1 * 2 ^ 32 + f1) % 2 ^ 32 % 2 ^ 64 = f1 by omega,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show f1 * 2 ^ 30 < 2 ^ 64 by omega), ← Nat.shiftLeft_eq,
      Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hf0, Nat.shiftLeft_eq]
    omega
  · rw [show (g0 * 2 ^ 32 + f0) / 2 ^ 32 = g0 by omega, show (g1 * 2 ^ 32 + f1) / 2 ^ 32 = g1 by omega,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show g1 * 2 ^ 30 < 2 ^ 64 by omega), ← Nat.shiftLeft_eq,
      Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hg0, Nat.shiftLeft_eq]
    omega

theorem read8_slot {m : Mem} {p : Addr} {F G D E : Int}
    (h : m.read p 16 = ofLimb F G D E ^^^ 0x55555555555555555555555555555555#128) :
    m.read p 8 = (BitVec.ofInt 32 G ++ BitVec.ofInt 32 F) ^^^ 0x5555555555555555#64 := by
  have e : vdword (m.read p 16) 0 = m.read p 8 := by
    rw [vdword_read16 m p (by decide), show p + BitVec.ofNat 64 (8 * 0) = p by simp]
    exact BitVec.setWidth_eq _
  rw [← e, h, show 0x55555555555555555555555555555555#128 = 0x5555555555555555#64 ++ 0x5555555555555555#64 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vdword, ofLimb, ofVWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append, hi,
    decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]
  by_cases h1 : i < 32
  · simp only [h1, ↓reduceIte]
  · simp only [h1, show i - 32 < 32 by omega, ↓reduceIte]

theorem ofNat_word (n : Nat) : BitVec.ofNat 64 n = word n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, word, BitVec.toNat_ofInt]; omega

theorem low_limb (A : Int) : ((word A).extractLsb' 30 30).setWidth 64 = word (A / 2 ^ 30 % 2 ^ 30) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, word, BitVec.toNat_ofInt, word, BitVec.toNat_ofInt,
    Nat.shiftRight_eq_div_pow]
  omega

theorem lowA_val (u v F G : Int) :
    ((word u * word F + word v * word G).extractLsb' 30 30).setWidth 64 = word ((u * F + v * G) / 2 ^ 30 % 2 ^ 30) := by
  rw [word_mul, word_mul, word_add, low_limb]

def vecB (lo : Nat) : List Instr :=
  [.ldrq .v0 .x0 (lo + 16), .vop (.logic .eor .v0 .v0 .v25),
    .vop (.dup .s4 .v26 .x12), .vop (.ins .s4 .v26 1 .x14),
    .vop (.dup .s4 .v27 .x13), .vop (.ins .s4 .v27 1 .x15),
    .vop (.dupE .s4 .v24 .v0 2), .vop (.mul .v28 .v26 .v24),
    .vop (.dupE .s4 .v24 .v0 3), .vop (.mla .v28 .v27 .v24),
    .vop (.dupE .s4 .v24 .v30 0), .vop (.mul .v28 .v28 .v24),
    .vop (.logic .and .v28 .v28 .v31),
    .vop (.movi0 .v16), .vop (.movi0 .v17)]

theorem vword_setLaneN (v : BitVec 128) {j c : Nat} (hj : j < 4) (hc : c < 4) (x : BitVec 32) :
    vword (setLane v 32 j x) c = if c = j then x else vword v c := by
  by_cases h : c = j
  · subst h
    simp only [ite_true]
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have e1 : ¬ 32 * c + b < 32 * c := by omega_arith
    have e2 : 32 * c + b - 32 * c = b := by omega_arith
    have e3 : b < 128 := by omega_arith
    have h1 : 32 * c + b < 128 := by omega_arith
    simp only [vword, setLane, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, h1, e1, e2, e3, decide_false, Bool.not_false,
      Bool.not_true, Bool.and_false, Bool.false_or]
  · simp only [h, ite_false]
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have h1 : 32 * c + b < 128 := by omega_arith
    have hm : (32 * c + b < 32 * j) ∨ ¬ 32 * c + b - 32 * j < 32 := by omega_arith
    simp only [vword, setLane, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, h1]
    rcases hm with hm | hm
    · simp only [hm, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, Bool.not_false, Bool.and_true]
    · have hn : ¬ 32 * c + b < 32 * j := by omega_arith
      have hx' : x.getLsbD (32 * c + b - 32 * j) = false := x.getLsbD_of_ge _ (by omega_arith)
      simp only [hn, hm, hx', decide_false, Bool.not_false, Bool.and_false, Bool.and_true, Bool.or_false]

theorem vword_dupE (x : BitVec 128) {i e : Nat} (he : e < 4) :
    vword (VArr.s4.map2 (fun w _ _ => x.extractLsb' (w * i) w) 0 0) e = vword x i := by
  rw [vword_map2 _ _ _ he]; rfl

theorem vword_mla (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (x y z : BitVec 128) :
    vword (mapWords3 f x y z) 0 = f (vword x 0) (vword y 0) (vword z 0) ∧
    vword (mapWords3 f x y z) 1 = f (vword x 1) (vword y 1) (vword z 1) :=
  ⟨vword_ofVWords_0 _ _ _ _, vword_ofVWords_1 _ _ _ _⟩

theorem vword_and (x y : BitVec 128) (e : Nat) : vword (x &&& y) e = vword x e &&& vword y e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [vword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hi, decide_true, Bool.true_and]

theorem vecB_ok (s : State) (lo : Nat)
    (hl : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (lo + 16)) 16)
    (ha3 : (lo + 16) % 16 = 0 ∧ lo + 16 < 65536) :
    WP isa (.block (vecB lo)) s (fun t =>
      let V0 := s.mem.read (s.gpr .x0 + BitVec.ofNat 64 (lo + 16)) 16 ^^^ s.v .v25
      vword (t.v .v26) 0 = (s.gpr .x12).setWidth 32 ∧ vword (t.v .v26) 1 = (s.gpr .x14).setWidth 32 ∧
      vword (t.v .v27) 0 = (s.gpr .x13).setWidth 32 ∧ vword (t.v .v27) 1 = (s.gpr .x15).setWidth 32 ∧
      vword (t.v .v28) 0 = ((s.gpr .x12).setWidth 32 * vword V0 2 + (s.gpr .x13).setWidth 32 * vword V0 3) *
        vword (s.v .v30) 0 &&& vword (s.v .v31) 0 ∧
      vword (t.v .v28) 1 = ((s.gpr .x14).setWidth 32 * vword V0 2 + (s.gpr .x15).setWidth 32 * vword V0 3) *
        vword (s.v .v30) 0 &&& vword (s.v .v31) 1 ∧
      t.v .v16 = 0 ∧ t.v .v17 = 0 ∧
      (∀ r, r ≠ .v0 → r ≠ .v16 → r ≠ .v17 → r ≠ .v24 → r ≠ .v26 → r ≠ .v27 → r ≠ .v28 → t.v r = s.v r) ∧
      t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp) := by
  apply WP.of_runBlock
  simp only [vecB, runBlock_cons, runStep_some, runBlock_nil, exec, VOp.eval, AArch64.addr, State.load, ha3, hl,
      and_self, ↓reduceIte, Option.bind_some, Option.map_some, Nat.reduceMul, Nat.reduceLT, Nat.reduceDiv,
      VArr.esize, reduceCtorEq, Option.some.injEq, exists_eq_left', RegUpd.v_setV, RegUpd.gpr_setV, RegUpd.mem_setV,
      RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun r h0 h16 h17 h24 h26 h27 h28 => ?_⟩
  all_goals try simp only [vword_and, vword_map2 _ _ _ (show 0 < 4 by decide), vword_map2 _ _ _ (show 1 < 4 by decide),
    (vword_mla _ _ _ _).1, (vword_mla _ _ _ _).2,
    vword_setLaneN _ (show 1 < 4 by decide) (show 0 < 4 by decide), vword_setLaneN _ (show 1 < 4 by decide) (show 1 < 4 by decide),
    ↓reduceIte, vword_ofVWords_0, Nat.zero_ne_one]
  · rfl
  · rfl
  · simp only [h0, h16, h17, h24, h26, h27, h28, ↓reduceIte]

theorem m61_valid : decodeBitMaskValid 1 3 0 = true := by decide
theorem m61_mask : decodeBitMask 1 3 0 = 0x2000000000000000#64 := by decide
theorem two_valid : decodeBitMaskValid 1 63 0 = true := by decide
theorem two_mask : decodeBitMask 1 63 0 = 2#64 := by decide

def rowsC : List Instr :=
  [.mov .x5 .x10, .lsl .x .x6 .x11 2,
    .orrImm .x8 .x11 1 3 0, .addShift .lsl .x .x9 .x10 .x10 1, .eorImm .x9 .x9 1 63 0] ++
  (List.replicate 3 [.mul .x .x7 .x10 .x9, .neg .x7 .x7, .addImm .x .x7 .x7 2, .mul .x .x9 .x9 .x7]).flatten

theorem rowsC_ok (s : State) :
    WP isa (.block rowsC) s (fun t =>
      t.gpr .x5 = s.gpr .x10 ∧ t.gpr .x6 = s.gpr .x11 <<< 2 ∧ t.gpr .x8 = s.gpr .x11 ||| 0x2000000000000000#64 ∧
      t.gpr .x9 = nstep (s.gpr .x10) (nstep (s.gpr .x10) (nstep (s.gpr .x10)
        ((s.gpr .x10 + s.gpr .x10 <<< 1) ^^^ 2#64))) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 → t.gpr r = s.gpr r) ∧
      t.v = s.v ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp) := by
  apply WP.of_runBlock
  simp only [rowsC, List.replicate, List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
    List.append_nil, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, ↓reduceIte, Nat.reduceLT,
    reduceCtorEq, Option.some.injEq, exists_eq_left', m61_valid, m61_mask, two_valid, two_mask,
    RegUpd.gpr_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.mem_write, RegUpd.v_write, RegUpd.sp_write,
    Size.bits, BitVec.setWidth_eq, RegShift.eval, true_and, and_true, nstep]
  intro r h5 h6 h7 h8 h9
  simp only [h5, h6, h7, h8, h9, ↓reduceIte]

theorem addr_ok (s : State) {d : Reg} (hd : d ≠ .x0) (off : Nat) :
    WP isa (.block (addr d off)) s (fun t => t.gpr d = s.gpr .x0 + BitVec.ofNat 64 off ∧
      (∀ r, r ≠ d → t.gpr r = s.gpr r) ∧ t.v = s.v ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp) := by
  apply WP.block_append
  refine WP.mono (VG.Proof.Mont.AArch64.const64_run s d _) fun t e => ?_
  subst e
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Option.some.injEq, exists_eq_left',
    RegUpd.gpr_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.mem_write, RegUpd.v_write, RegUpd.sp_write,
    Size.bits, BitVec.setWidth_eq, ↓reduceIte, Ne.symm hd, true_and, and_true]
  intro r hr
  simp only [hr, ↓reduceIte]

theorem lane_k (u v D E : Int) (minv : Nat) :
    ((BitVec.ofInt 32 u * BitVec.ofInt 32 D + BitVec.ofInt 32 v * BitVec.ofInt 32 E) * BitVec.ofNat 32 minv &&&
      0x3fffffff#32).toInt = (u * D + v * E) * minv % 2 ^ 30 := by
  rw [show BitVec.ofNat 32 minv = BitVec.ofInt 32 (minv : Int) by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega,
    ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← BitVec.ofInt_mul]
  generalize (u * D + v * E) * (minv : Int) = A
  rw [BitVec.toInt_eq_toNat_of_lt]
  · rw [BitVec.toNat_and, show (0x3fffffff#32).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofInt]
    omega
  · rw [BitVec.toNat_and, show (0x3fffffff#32).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- The veil of the entries. -/
abbrev V128 : BitVec 128 := 0x55555555555555555555555555555555#128

/-- A group's input: the pass's limbs in their slots, the matrix in `x12`–`x15`, the constants. -/
structure GIn (P : Pass) (lo minv : Nat) (s : State) : Prop where
  base : P.B = s.gpr .x0 + BitVec.ofNat 64 lo
  slots : ∀ t < P.L, s.mem.read (slotA P.B (t + 1)) 16 = ofLimb (P.F t) (P.G t) (P.D t) (P.E t) ^^^ V128
  mods : ∀ c, 4 * c < P.L → s.mem.read (slotA P.B (P.L + 1 + c)) 16 = P.mblock c
  x12 : s.gpr .x12 = word P.u
  x13 : s.gpr .x13 = word P.v
  x14 : s.gpr .x14 = word P.q
  x15 : s.gpr .x15 = word P.r
  mat : ∀ x ∈ [P.u, P.v, P.q, P.r], -2 ^ 31 ≤ x ∧ x < 2 ^ 31
  kd : P.kd = (P.u * P.D 0 + P.v * P.E 0) * minv % 2 ^ 30
  ke : P.ke = (P.q * P.D 0 + P.r * P.E 0) * minv % 2 ^ 30
  v25 : s.v .v25 = V128
  v31 : s.v .v31 = ofVWords 0x3fffffff#32 0x3fffffff#32 0x3fffffff#32 0x3fffffff#32
  v30 : vword (s.v .v30) 0 = BitVec.ofNat 32 minv
  low : ∀ x ∈ [P.F 0, P.F 1, P.G 0, P.G 1], 0 ≤ x ∧ x < 2 ^ 30
  L4 : 4 ≤ P.L
  regions : ∀ t < P.L + 1 + P.L / 4, InRegions s.wr (slotA P.B t) 16
  align : lo % 16 = 0 ∧ lo + 32 < 32768

/-- The low limbs of `f` and `g` after the matrix. -/
def f0Of (P : Pass) : Int := (P.u * (P.F 0 + 2 ^ 30 * P.F 1) + P.v * (P.G 0 + 2 ^ 30 * P.G 1)) / 2 ^ 30 % 2 ^ 30
def g0Of (P : Pass) : Int := (P.q * (P.F 0 + 2 ^ 30 * P.F 1) + P.r * (P.G 0 + 2 ^ 30 * P.G 1)) / 2 ^ 30 % 2 ^ 30

/-- After a group's start. -/
structure GStart (P : Pass) (s t : State) : Prop where
  x10 : t.gpr .x10 = word (f0Of P)
  x11 : t.gpr .x11 = word (g0Of P)
  x5 : t.gpr .x5 = t.gpr .x10
  x6 : t.gpr .x6 = t.gpr .x11 <<< 2
  x8 : t.gpr .x8 = t.gpr .x11 ||| 0x2000000000000000#64
  x9 : t.gpr .x9 = nstep (t.gpr .x10) (nstep (t.gpr .x10) (nstep (t.gpr .x10)
        ((t.gpr .x10 + t.gpr .x10 <<< 1) ^^^ 2#64)))
  limb : LimbInv P V128 0 t
  consts : PassConsts P V128 t
  frame : ∀ r, r ∉ [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x16, .x17] → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  v30 : t.v .v30 = s.v .v30
  mem : t.mem = s.mem

theorem groupStart_split (lo mo : Nat) :
    groupStart lo mo = lowA lo ++ vecB lo ++ rowsC ++ addr .x16 lo ++ addr .x17 mo := rfl

theorem inRegions_shrink {rs : List Region} {a : Addr} {n k : Nat} (hk : k ≤ n) (h : InRegions rs a n) :
    InRegions rs a k := by
  obtain ⟨r, hr, hc⟩ := h; exact ⟨r, hr, by unfold Region.Contains at *; omega⟩

theorem slot_addr (x0 : Addr) (lo t : Nat) :
    slotA (x0 + BitVec.ofNat 64 lo) t = x0 + BitVec.ofNat 64 (lo + 16 * t) := by
  rw [slotA, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ofInt_nonneg32 {x : Int} (h : 0 ≤ x) : BitVec.ofInt 32 x = BitVec.ofNat 32 x.toNat := by
  rw [show x = (x.toNat : Int) by omega, BitVec.ofInt_natCast, Int.toNat_natCast]

theorem groupStart_ok {P : Pass} {lo mo minv : Nat} {s : State} (hmo : mo = lo + 16 * (P.L + 1))
    (h : GIn P lo minv s) : WP isa (.block (groupStart lo mo)) s (GStart P s) := by
  obtain ⟨hB, hsl, hmod, h12, h13, h14, h15, hmat, hkd, hke, h25, h29, h30, hlow, hL4, hreg, hal⟩ := h
  have rr : ∀ t < P.L + 1 + P.L / 4, InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (lo + 16 * t)) 16 :=
    fun t ht => by rw [← slot_addr, ← hB]; exact inRegions_rd (hreg t ht)
  have r1 := read8_slot (hsl 0 (by omega))
  have r2 := read8_slot (hsl 1 (by omega))
  rw [hB, slot_addr] at r1 r2
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlow
  obtain ⟨⟨f0a, f0b⟩, ⟨f1a, f1b⟩, ⟨g0a, g0b⟩, ⟨g1a, g1b⟩⟩ := hlow
  rw [ofInt_nonneg32 f0a, ofInt_nonneg32 g0a] at r1
  rw [ofInt_nonneg32 f1a, ofInt_nonneg32 g1a] at r2
  obtain ⟨lF, lG⟩ := low_pair (f0 := (P.F 0).toNat) (f1 := (P.F 1).toNat) (g0 := (P.G 0).toNat)
    (g1 := (P.G 1).toNat) (by omega) (by omega) (by omega) (by omega)
  rw [groupStart_split, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (lowA_ok s lo _ _ (inRegions_shrink (by decide) (rr 2 (by omega)))
      (inRegions_shrink (by decide) (rr 1 (by omega))) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ r1 r2)
    fun t1 ⟨a10, a11, ag, av, amem, ard, awr, asp⟩ => ?_
  have e0 : t1.gpr .x0 = s.gpr .x0 := ag .x0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl : InRegions (t1.rd ++ t1.wr) (t1.gpr .x0 + BitVec.ofNat 64 (lo + 16)) 16 := by
    rw [ard, awr, e0]; exact rr 1 (by omega)
  refine WP.mono (vecB_ok t1 lo hl ⟨by omega, by omega⟩)
    fun t2 ⟨b26a, b26b, b27a, b27b, b28a, b28b, b16, b17, bv, bg, bmem, brd, bwr, bsp⟩ => ?_
  refine WP.mono (rowsC_ok t2) fun t3 ⟨c5, c6, c8, c9, cg, cv, cmem, crd, cwr, csp⟩ => ?_
  refine WP.mono (addr_ok t3 (by decide) lo) fun t4 ⟨d16, dg, dv, dmem, drd, dwr, dsp⟩ => ?_
  refine WP.mono (addr_ok t4 (by decide) mo) fun t5 ⟨e17, eg, ev, emem, erd, ewr, esp⟩ => ?_
  -- registers through the pieces
  have G5 : ∀ r, r ≠ .x17 → r ≠ .x16 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 → t5.gpr r = t1.gpr r :=
    fun r h17 h16 h5 h6 h7 h8 h9 => by rw [eg r h17, dg r h16, cg r h5 h6 h7 h8 h9, bg]
  have V5 : t5.v = t2.v := by rw [ev, dv, cv]
  have M5 : t5.mem = s.mem := by rw [emem, dmem, cmem, bmem, amem]
  have X0 : t1.gpr .x0 = s.gpr .x0 := e0
  have x10e : t5.gpr .x10 = t1.gpr .x10 := G5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have x11e : t5.gpr .x11 = t1.gpr .x11 := G5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have x1012 : t1.gpr .x12 = word P.u := by rw [ag _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h12]
  have x1013 : t1.gpr .x13 = word P.v := by rw [ag _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h13]
  have x1014 : t1.gpr .x14 = word P.q := by rw [ag _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h14]
  have x1015 : t1.gpr .x15 = word P.r := by rw [ag _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h15]
  have cast2 : ∀ a b : Int, 0 ≤ a → 0 ≤ b → ((a.toNat + 2 ^ 30 * b.toNat : Nat) : Int) = a + 2 ^ 30 * b :=
    fun a b ha hb => by push_cast; rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
  have hF := lF.trans (by rw [ofNat_word, cast2 _ _ f0a f1a])
  have hG := lG.trans (by rw [ofNat_word, cast2 _ _ g0a g1a])
  have v10 : t5.gpr .x10 = word (f0Of P) := by
    rw [x10e, a10, h12, h13, hF, hG, lowA_val]; rfl
  have v11 : t5.gpr .x11 = word (g0Of P) := by
    rw [x11e, a11, h14, h15, hF, hG, lowA_val]; rfl
  have V0 : t1.mem.read (t1.gpr .x0 + BitVec.ofNat 64 (lo + 16)) 16 ^^^ t1.v .v25 = ofLimb (P.F 0) (P.G 0) (P.D 0) (P.E 0) := by
    rw [amem, av, X0, h25, show s.gpr .x0 + BitVec.ofNat 64 (lo + 16) = slotA P.B (0 + 1) by rw [hB, slot_addr],
      hsl 0 (by omega), xor_veil]
  rw [V0] at b28a b28b
  obtain ⟨-, -, oD, oE⟩ := vword_ofLimb (P.F 0) (P.G 0) (P.D 0) (P.E 0)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hmat
  obtain ⟨mu, mv, mq, mr⟩ := hmat
  refine ⟨v10, v11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, erd.trans (drd.trans (crd.trans (brd.trans ard))),
    ewr.trans (dwr.trans (cwr.trans (bwr.trans awr))), esp.trans (dsp.trans (csp.trans (bsp.trans asp))),
    by rw [V5, bv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), av], M5⟩
  · rw [eg _ (by decide), dg _ (by decide), c5, x10e, bg]
  · rw [eg _ (by decide), dg _ (by decide), c6, x11e, bg]
  · rw [eg _ (by decide), dg _ (by decide), c8, x11e, bg]
  · rw [eg _ (by decide), dg _ (by decide), c9, x10e, bg]
  · refine ⟨?_, ?_, fun h => absurd rfl h, fun _ h => absurd h (Nat.not_lt_zero _), fun t _ ht => ?_,
      fun c hc => ?_, ?_, ?_⟩
    · rw [eg _ (by decide), d16, cg _ (by decide) (by decide) (by decide) (by decide) (by decide), bg, X0, slotA, hB]
      simp only [Nat.mul_zero, BitVec.add_zero]
    · rw [e17, dg _ (by decide), cg _ (by decide) (by decide) (by decide) (by decide) (by decide), bg, X0, hB, slot_addr,
        hmo]
    · rw [M5]; exact hsl t ht
    · rw [M5]; exact hmod c hc
    · show t5.v .v16 = _
      rw [V5, b16]; simp only [prev, ↓reduceIte]; decide
    · show t5.v .v17 = _
      rw [V5, b17]; simp only [prev, ↓reduceIte]; decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [V5, bv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), av, h25]
    · rw [V5, bv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), av, h29]
    · rw [V5, b26a, x1012, setWidth32_word, toInt_ofInt32 mu.1 mu.2]
    · rw [V5, b26b, x1014, setWidth32_word, toInt_ofInt32 mq.1 mq.2]
    · rw [V5, b27a, x1013, setWidth32_word, toInt_ofInt32 mv.1 mv.2]
    · rw [V5, b27b, x1015, setWidth32_word, toInt_ofInt32 mr.1 mr.2]
    · rw [V5, b28a, x1012, x1013, setWidth32_word, setWidth32_word, oD, oE, av, h30, h29, vword_ofVWords_0, lane_k,
        hkd]
    · rw [V5, b28b, x1014, x1015, setWidth32_word, setWidth32_word, oD, oE, av, h30, h29, vword_ofVWords_1, lane_k,
        hke]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n5, n6, n7, n8, n9, n10, n11, n16, n17⟩ := hr
    rw [G5 r n17 n16 n5 n6 n7 n8 n9, ag r n5 n6 n7 n8 n10 n11]

/-- Step 0 after the start, and the chunk counter. -/
theorem step0_ok {P : Pass} {s t : State} (hP : PassOk P) (h : GStart P s t)
    (hw : ∀ i < P.L + 1 + P.L / 4, InRegions s.wr (slotA P.B i) 16) (c : Nat) :
    WP isa (.block (stepCode 0 ++ VG.Impl.Mont.AArch64.const64 .x3 (BitVec.ofNat 64 c))) t
      (CInv P V128 (rowsOf t) t 1 0 (BitVec.ofNat 64 c)) := by
  apply WP.block_append
  have u := unit_ok (P := P) (veil := V128) (w0 := rowsOf t) (s0 := t) (K := 0) (i := 0) 0 ⟨rfl, rfl⟩ none
    (fun _ h => absurd h (by simp)) hP (by rw [h.wr]; exact hw)
    ⟨rfl, h.limb, h.consts, fun _ _ => rfl, rfl, rfl, rfl, rfl, SlotFrame.refl _ _ _⟩
  simp only [limbsOpt, List.append_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at u
  refine WP.mono u fun t1 ⟨h1r, h1l, h1c, h1g, h1rd, h1wr, h1sp, h1v, h1f⟩ => ?_
  exact const_x3_ok ⟨h1r, h1l, h1c, fun r hr _ => h1g r hr, rfl, h1rd, h1wr, h1sp, h1v, h1f⟩


/-! ## A group's end -/

def endStore : List Instr :=
  [.vop (.shift .ushr .d2 .v16 .v16 30), .vop (.shift .ushr .d2 .v17 .v17 30),
    .vop (.perm .uzp1 .s4 .v0 .v16 .v17), .vop (.logic .eor .v0 .v0 .v25), .strq .v0 .x16 0]

theorem endStore_ok (s : State) (hw : InRegions s.wr (s.gpr .x16) 16) :
    WP isa (.block endStore) s (fun t =>
      t.mem = s.mem.write (s.gpr .x16) 16
        (VPermOp.uzp1.eval .s4 (VArr.d2.map2 (fun w x y => VShiftOp.ushr.eval 30 w x y) (s.v .v16) (s.v .v16))
          (VArr.d2.map2 (fun w x y => VShiftOp.ushr.eval 30 w x y) (s.v .v17) (s.v .v17)) ^^^ s.v .v25) ∧
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
      (∀ r, r ≠ .v0 → r ≠ .v16 → r ≠ .v17 → t.v r = s.v r)) := by
  apply WP.of_runBlock
  simp only [endStore, runBlock_cons, runStep_some, runBlock_nil, exec, VOp.eval, AArch64.addr, State.store, hw,
      and_self, ↓reduceIte, Option.bind_some, Option.map_some, Nat.reduceMul, Nat.reduceLT,
      VArr.esize, reduceCtorEq, Option.some.injEq, exists_eq_left', RegUpd.v_setV, RegUpd.gpr_setV, RegUpd.mem_setV,
      RegUpd.rd_setV, RegUpd.wr_setV, RegUpd.sp_setV, true_and, VShiftOp.ok,
      BitVec.add_zero, Nat.reduceLeDiff, decide_true, Bool.and_self]
  intro r h0 h16 h17
  simp only [h0, h16, h17, ↓reduceIte]

theorem lo32_ushr (A : Int) : ((word A) >>> 30).setWidth 32 = BitVec.ofInt 32 (A / 2 ^ 30) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, word, BitVec.toNat_ofInt, BitVec.toNat_ofInt,
    Nat.shiftRight_eq_div_pow]
  omega

theorem uzp1_plain (a b c d : BitVec 64) :
    VPermOp.uzp1.eval .s4 (ofVDwords a b) (ofVDwords c d) =
      ofVWords (a.setWidth 32) (b.setWidth 32) (c.setWidth 32) (d.setWidth 32) := by
  have := uzp1_and a b c d (BitVec.allOnes 32)
  simp only [BitVec.and_allOnes] at this
  rw [← this, show ofVWords (BitVec.allOnes 32) (BitVec.allOnes 32) (BitVec.allOnes 32) (BitVec.allOnes 32) =
    BitVec.allOnes 128 by decide, BitVec.and_allOnes]

theorem carry_val (A B C D : Int) :
    VPermOp.uzp1.eval .s4
        (VArr.d2.map2 (fun w x y => VShiftOp.ushr.eval 30 w x y) (ofVDwords (word A) (word B)) (ofVDwords (word A) (word B)))
        (VArr.d2.map2 (fun w x y => VShiftOp.ushr.eval 30 w x y) (ofVDwords (word C) (word D)) (ofVDwords (word C) (word D))) =
      ofLimb (A / 2 ^ 30) (B / 2 ^ 30) (C / 2 ^ 30) (D / 2 ^ 30) := by
  simp only [VArr.map2, VShiftOp.eval, vdword_ofVDwords_0, vdword_ofVDwords_1, uzp1_plain, lo32_ushr, ofLimb]

theorem movz_val : BitVec.setWidth 64 (16384 : BitVec 16) <<< 16 = 0x40000000#64 := by decide

def endX : List Instr :=
  [.movz .x .x7 0x4000 1, .add .x .x13 .x7 .x5, .addShift .lsl .x .x15 .x6 .x7 2,
    .lsl .x .x12 .x5 30, .lsl .x .x14 .x6 28, .asr .x .x13 .x13 31, .asr .x .x15 .x15 33,
    .mul .x .x7 .x13 .x11, .sub .x .x12 .x12 .x7, .mul .x .x7 .x15 .x11, .sub .x .x14 .x14 .x7,
    .mul .w .x12 .x12 .x9, .mul .w .x14 .x14 .x9,
    .lsl .x .x12 .x12 32, .asr .x .x12 .x12 32, .lsl .x .x14 .x14 32, .asr .x .x14 .x14 32,
    .subImm .x .x2 .x2 1]

theorem endX_ok (s : State) :
    WP isa (.block endX) s (fun t =>
      t.gpr .x13 = (0x40000000#64 + s.gpr .x5).sshiftRight 31 ∧
      t.gpr .x15 = (s.gpr .x6 + 0x40000000#64 <<< 2).sshiftRight 33 ∧
      t.gpr .x12 = sext32 ((s.gpr .x5 <<< 30 - (0x40000000#64 + s.gpr .x5).sshiftRight 31 * s.gpr .x11).setWidth 32 *
        (s.gpr .x9).setWidth 32) ∧
      t.gpr .x14 = sext32 ((s.gpr .x6 <<< 28 - (s.gpr .x6 + 0x40000000#64 <<< 2).sshiftRight 33 * s.gpr .x11).setWidth 32 *
        (s.gpr .x9).setWidth 32) ∧
      t.gpr .x2 = s.gpr .x2 - 1 ∧
      (∀ r, r ≠ .x2 → r ≠ .x7 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → t.gpr r = s.gpr r) ∧
      t.v = s.v ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp) := by
  apply WP.of_runBlock
  simp only [endX, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, ↓reduceIte, Nat.reduceLT,
    reduceCtorEq, Option.some.injEq, exists_eq_left', sext32, Nat.reduceMul, movz_val,
    RegUpd.gpr_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.mem_write, RegUpd.v_write, RegUpd.sp_write,
    Size.bits, BitVec.setWidth_eq, RegShift.eval, true_and, and_true]
  refine ⟨rfl, fun r h2 h7 h12 h13 h14 h15 => ?_⟩
  simp only [h2, h7, h12, h13, h14, h15, ↓reduceIte]

theorem groupEnd_split : groupEnd = endStore ++ endX := rfl

theorem word_or61 {g : Int} (h0 : 0 ≤ g) (h1 : g < 2 ^ 30) : word g ||| 0x2000000000000000#64 = word (g + 2 ^ 61) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, word, word, BitVec.toNat_ofInt, BitVec.toNat_ofInt, show (0x2000000000000000#64).toNat = 1 <<< 61 from rfl,
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
  rw [Nat.shiftLeft_eq]; omega

theorem word_bit2 (g : Int) : (word g <<< 2).getLsbD 2 = decide ((g + 2 ^ 61) % 2 = 1) := by
  rw [BitVec.getLsbD_shiftLeft]
  simp only [show (2 : Nat) < 64 by decide, decide_true, Bool.true_and, show ¬ (2 : Nat) < 2 by decide,
    decide_false, Bool.not_false, Nat.sub_self, BitVec.getLsbD, Nat.testBit_zero, word, BitVec.toNat_ofInt]
  exact decide_eq_decide.mpr (by omega)

theorem rep0 {P : Pass} {s t : State} {y : Int} (h : GStart P s t) (hy : s.gpr .x4 = word (-y)) :
    Rep 0 (rowsOf t) (gstart y (f0Of P) (g0Of P)) := by
  have g0 : 0 ≤ g0Of P ∧ g0Of P < 2 ^ 30 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  refine ⟨?_, ?_, ?_, fun h => absurd h (by decide)⟩
  · show t.gpr .x5 = _; rw [h.x5, h.x10]; rfl
  · simp only [↓reduceIte, rowsOf, gstart]
    refine ⟨?_, ?_⟩
    · rw [h.x8, h.x11, word_or61 g0.1 g0.2]
    · rw [h.x6, h.x11]; exact word_bit2 _
  · simp only [Nat.zero_mod, ↓reduceIte, rowsOf, gstart]
    rw [h.frame .x4 (by decide), hy]


/-! ## A whole group -/

open VG.Proof.Divstep.Periodic (run periodThree mat mat_spec mat_rowsLe mat_abs_qr_lt Mat)

/-- The rows and the matrix of a group's 30 steps. -/
def gS (P : Pass) (y : Int) : VG.Proof.Divstep.Periodic.State := run periodThree (gstart y (f0Of P) (g0Of P)) 30
def gT (P : Pass) (y : Int) : Mat := mat periodThree (gstart y (f0Of P) (g0Of P)) 30

/-- The registers a group may change. -/
abbrev groupClob : List Reg :=
  [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

/-- After a group. -/
structure GOut (P : Pass) (y : Int) (s t : State) : Prop where
  low : ∀ i < P.L, t.mem.read (slotA P.B i) 16 =
    ofLimb (acc P.pF i % 2 ^ 30) (acc P.pG i % 2 ^ 30) (acc P.pD i % 2 ^ 30) (acc P.pE i % 2 ^ 30) ^^^ V128
  top : t.mem.read (slotA P.B P.L) 16 = ofLimb (acc P.pF (P.L - 1) / 2 ^ 30) (acc P.pG (P.L - 1) / 2 ^ 30)
    (acc P.pD (P.L - 1) / 2 ^ 30) (acc P.pE (P.L - 1) / 2 ^ 30) ^^^ V128
  mods : ∀ c, 4 * c < P.L → t.mem.read (slotA P.B (P.L + 1 + c)) 16 = P.mblock c
  x12 : t.gpr .x12 = word (gT P y).u
  x13 : t.gpr .x13 = word (gT P y).v
  x14 : t.gpr .x14 = word (gT P y).q
  x15 : t.gpr .x15 = word (gT P y).r
  x4 : t.gpr .x4 = word (-(gS P y).y)
  x2 : t.gpr .x2 = s.gpr .x2 - 1
  x0 : t.gpr .x0 = s.gpr .x0
  v25 : t.v .v25 = V128
  v31 : t.v .v31 = ofVWords 0x3fffffff#32 0x3fffffff#32 0x3fffffff#32 0x3fffffff#32
  v30 : t.v .v30 = s.v .v30
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  frame : ∀ r, r ∉ groupClob → t.gpr r = s.gpr r
  slots : SlotFrame P.B P.L s.mem t.mem

theorem group_ok {P : Pass} {lo mo minv c : Nat} {s : State} {y : Int} (hP : PassOk P) (hin : GIn P lo minv s)
    (hmo : mo = lo + 16 * (P.L + 1)) (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (hL : P.L = 4 * c + 4)
    (hy : s.gpr .x4 = word (-y)) (hyb : |y| + 30 < 2 ^ 62) (hodd : f0Of P % 2 = 1) :
    WP isa (group lo mo c) s (GOut P y s) := by
  have hw := hin.regions
  unfold group
  rw [List.append_assoc]
  refine WP.seq_iff.mpr (WP.block_append_iff.mpr (WP.mono (groupStart_ok hmo hin) fun t1 h1 =>
    WP.mono (step0_ok hP h1 hw c) fun t2 h2 => ?_))
  refine group_mid hP (by rw [h1.wr]; exact hw) hc1 hc4 hL h2 (rest := groupEnd) fun t3 h3 => ?_
  obtain ⟨c3r, c3l, c3c, c3g, c33, c3rd, c3wr, c3sp, c3v, c3f⟩ := h3
  obtain ⟨l16, l17, -, lslots, -, lmods, lp1, lp2⟩ := c3l
  obtain ⟨k25, k29, -, -, -, -, -, -⟩ := c3c
  obtain ⟨hlane, hm, hA, hL4, hN⟩ := hP
  have hw16 : InRegions t3.wr (t3.gpr .x16) 16 := by
    rw [l16, c3wr, h1.wr]; exact hw _ (by omega)
  rw [groupEnd_split, WP.block_append_iff]
  refine WP.mono (endStore_ok t3 hw16) fun t4 ⟨m4, g4, rd4, wr4, sp4, v4⟩ => WP.mono (endX_ok t4)
    fun t5 ⟨x13e, x15e, x12e, x14e, x2e, g5, v5, m5, rd5, wr5, sp5⟩ => ?_
  -- the rows after 30 steps
  have f0r : 0 ≤ f0Of P ∧ f0Of P < 2 ^ 30 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have g0r : 0 ≤ g0Of P ∧ g0Of P < 2 ^ 30 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have R30 := rep_run f0r g0r hodd hyb (rep0 h1 hy) 30 (Nat.le_refl _)
  rw [← c3r] at R30
  obtain ⟨rF, rG, rY, -⟩ := R30
  simp only [Nat.reduceMod, ↓reduceIte, OfNat.ofNat_ne_zero] at rG rY
  -- registers kept through the end
  have k5 : ∀ r, r ≠ .x2 → r ≠ .x7 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → t5.gpr r = t3.gpr r :=
    fun r a b c d e f => by rw [g5 r a b c d e f, g4]
  have x5e : t4.gpr .x5 = word (gS P y).f := by rw [g4]; exact rF
  have x6e : t4.gpr .x6 = word (4 * (gS P y).g) := by rw [g4]; exact rG
  have x11e : t4.gpr .x11 = word (g0Of P) := by
    rw [g4, c3g .x11 (by decide) (by decide), h1.x11]
  have x9e : t4.gpr .x9 = t1.gpr .x9 := by rw [g4, c3g .x9 (by decide) (by decide)]
  -- the matrix
  have hS := mat_spec periodThree (gstart y (f0Of P) (g0Of P)) (by simpa [gstart] using hodd) 30
  have hinv : (f0Of P * (t4.gpr .x9).toNat - 1) % 2 ^ 32 = 0 := by
    have := newton3 (word (f0Of P)) (by rw [word, BitVec.toNat_ofInt]; omega)
    rw [x9e, h1.x9, h1.x10]
    rwa [show ((word (f0Of P)).toNat : Int) = f0Of P by rw [word, BitVec.toNat_ofInt]; omega] at this
  obtain ⟨ev, er, eu, eq⟩ := extract (T := gT P y) f0r g0r hS.1 hS.2 (mat_rowsLe _ _ 30)
    (mat_abs_qr_lt periodThree (gstart y (f0Of P) (g0Of P)) 29).2 hinv
  -- the carry store
  have pr : ∀ p : Nat → Int, prev p P.L = acc p (P.L - 1) := fun p => by simp only [prev]; split <;> omega
  have p3 : pairOf (P.L + 3) = (.v16, .v17) := by unfold pairOf; rw [show (P.L + 3) % 4 = 3 by omega]; rfl
  rw [p3] at lp1 lp2
  simp only at lp1 lp2
  rw [lp1, lp2, k25, pr, pr, pr, pr, carry_val] at m4
  have hn : 16 * (P.L + 1 + P.L / 4) ≤ 2 ^ 64 := by omega
  refine ⟨fun i hi => ?_, ?_, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_,
    by rw [m5, m4, l16, ← h1.mem]; exact c3f.trans (SlotFrame.write _ _ (Nat.le_refl _) _)⟩
  · rw [m5, m4, l16, read_slot_write _ _ (n := P.L + 1 + P.L / 4) (by omega) (by omega) hn]
    simp only [show i ≠ P.L by omega, ↓reduceIte]
    exact lslots i hi
  · rw [m5, m4, l16, read_write16]
  · rw [m5, m4, l16, read_slot_write _ _ (n := P.L + 1 + P.L / 4) (by omega) (by omega) hn]
    simp only [show P.L + 1 + c ≠ P.L by omega, ↓reduceIte]
    exact lmods c hc
  · rw [x12e, x5e, x11e, show (0x40000000#64 + word (gS P y).f).sshiftRight 31 = word (gT P y).v from ev]; exact eu
  · rw [x13e, x5e]; exact ev
  · rw [x14e, x6e, x11e, show (word (4 * (gS P y).g) + 0x40000000#64 <<< 2).sshiftRight 33 = word (gT P y).r from er]
    exact eq
  · rw [x15e, x6e]; exact er
  · rw [k5 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact rY
  · rw [x2e, g4, c3g .x2 (by decide) (by decide), h1.frame .x2 (by decide)]
  · rw [k5 .x0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), c3g .x0 (by decide) (by decide),
      h1.frame .x0 (by decide)]
  · rw [v5, v4 _ (by decide) (by decide) (by decide), k25]
  · rw [v5, v4 _ (by decide) (by decide) (by decide), k29]
  · rw [v5, v4 _ (by decide) (by decide) (by decide), c3v, h1.v30]
  · rw [rd5, rd4, c3rd, h1.rd]
  · rw [wr5, wr4, c3wr, h1.wr]
  · rw [sp5, sp4, c3sp, h1.sp]
  · have ne : ∀ r', r' ∈ groupClob → r ≠ r' := fun r' h e => hr (e ▸ h)
    have nu : r ∉ unitRegs := by
      intro h
      simp only [unitRegs, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h <;> exact ne _ (by decide) h
    have ns : r ∉ [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x16, .x17] := by
      intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h <;> exact ne _ (by decide) h
    rw [k5 r (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
        (ne _ (by decide)), c3g r nu (ne _ (by decide)), h1.frame r ns]

end VG.Proof.Weierstrass.AArch64.Neon
