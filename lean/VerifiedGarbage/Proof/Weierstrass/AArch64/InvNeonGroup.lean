module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvNeonSteps
public import VerifiedGarbage.Proof.Framework.CountedLoop
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Ed25519.AArch64.Step
import Mathlib.Tactic.Ring

/-! # A group of the NEON inversion's core

A group's steps and limbs, interleaved: each step keeps the pass's limbs, and
each limb keeps the rows (`unit_ok`); a list of them (`stepsLimbs_ok`); the
group's counted loops (`loop_ok`). -/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.Neon

open VG VG.AArch64 VG.Impl.Weierstrass.AArch64.Neon
open VG.Proof.Ed25519.AArch64 (read_x)
/-- The registers a group's steps and limbs change. -/
abbrev unitRegs : List Reg := [.x1, .x4, .x5, .x6, .x7, .x8, .x16, .x17]

/-- A group after `K` steps and `i` limbs, from the rows `w0` and the state `s0`. -/
def GInv (P : Pass) (veil : BitVec 128) (w0 : Rows) (s0 : State) (K i : Nat) (s : State) : Prop :=
  rowsOf s = wrun K w0 ∧ LimbInv P veil i s ∧ PassConsts P veil s ∧
  (∀ r, r ∉ unitRegs → s.gpr r = s0.gpr r) ∧ s.rd = s0.rd ∧ s.wr = s0.wr ∧ s.sp = s0.sp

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
  obtain ⟨hr, hl, hc, hg, hrd, hwr, hsp⟩ := h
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
    exact WP.block_nil ⟨hr1, hl1, hc1, hg1, by rw [k1rd, hrd], by rw [k1wr, hwr], by rw [k1sp, hsp]⟩
  | some j =>
    show WP isa (.block (limbCode j)) s1 _
    obtain ⟨rfl, hi⟩ := hj j rfl
    refine WP.mono (limb_step P veil s1 hi hP (by rw [k1wr, hwr]; exact hw) hc1 hl1) fun s2 ⟨h2l, h2c, h2g, h2rd, h2wr, h2sp⟩ => ?_
    refine ⟨?_, h2l, h2c, ?_, by rw [h2rd, k1rd, hrd], by rw [h2wr, k1wr, hwr], by rw [h2sp, k1sp, hsp]⟩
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
  s.rd = s00.rd ∧ s.wr = s00.wr ∧ s.sp = s00.sp

/-- A loop body's steps and limbs, then `x3 - 1`. -/
theorem body_ok {P : Pass} {veil : BitVec 128} {w0 : Rows} {s00 : State} (hP : PassOk P)
    (hw : ∀ t < P.L + 1 + P.L / 4, InRegions s00.wr (slotA P.B t) 16) {ks : List Nat} {after : Nat → Option Nat}
    {K i : Nat} (hf : Fits P.L after ks K i) {x3v : BitVec 64} {s : State} (h : CInv P veil w0 s00 K i x3v s) :
    WP isa (.block (stepsLimbs ks after ++ ([.subImm .x .x3 .x3 1] : List Instr))) s
      (CInv P veil w0 s00 (K + ks.length) (endI after ks i) (x3v - 1)) := by
  obtain ⟨hr, hl, hc, hg, h3, hrd, hwr, hsp⟩ := h
  apply WP.block_append
  refine WP.mono (stepsLimbs_ok (s0 := s) hP (by rw [hwr]; exact hw) after ks K i s hf
    ⟨hr, hl, hc, fun _ _ => rfl, rfl, rfl, rfl⟩) fun s1 ⟨h1r, h1l, h1c, h1g, h1rd, h1wr, h1sp⟩ => ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, Size.bits,
    show 1 < 4096 from by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ?_, fun r hr h3' => ?_, ?_, h1rd.trans hrd, h1wr.trans hwr, h1sp.trans hsp⟩
  · simpa only [rowsOf, RegUpd.gpr_write, reduceCtorEq, ite_false] using h1r
  · simpa only [LimbInv, RegUpd.gpr_write, RegUpd.mem_write, RegUpd.v_write, reduceCtorEq, ite_false] using h1l
  · simpa only [PassConsts, RegUpd.v_write] using h1c
  · simp only [RegUpd.gpr_write, h3', ite_false]
    exact (h1g r hr).trans (hg r hr h3')
  · simp only [RegUpd.gpr_write, ite_true]
    rw [BitVec.setWidth_eq, h1g .x3 (by decide), h3]; rfl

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

end VG.Proof.Weierstrass.AArch64.Neon
