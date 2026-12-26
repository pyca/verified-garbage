module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Sel
public import VerifiedGarbage.Proof.Fe48.X86_64.Joint
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Fe48.X86_64.FldS

-- separate module: the lookup's masks and selection, built in parallel with the constants' set-up

/-!
# P-384 on x86-64 with AVX512_IFMA: the choice of table entries by digits

`selCode tb j mk` leaves in lane `l` of `zmm0`–`zmm7` lane `j` of entry `f l`'s limbs, when the mask bytes at `mk`
say which lanes each entry is for (`MaskOk`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Sel

open VG VG.X86_64
open VG.Impl.Fe48.X86_64.P384Sel
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)
open VG.Proof.Bignum.X86_64.Ifma (qv)
open VG.Proof.Fe48.X86_64 (Q1 q1_wp v_inj wbcast wld wpsb)
open VG.Impl.Fe48.X86_64 (v)

/-- Quadword `k` of a register from its 128-bit lanes. -/
theorem qv_vz (s : State) (r : VReg) {k : Nat} (hk : k < 4) : qv s r k = qword (s.vz r (k / 2)) (k % 2) := by
  rw [vz_lo s r (by omega)]
  show qword256 _ _ = _
  rw [VG.Proof.Poly1305.X86_64.Avx2.qword256_eq]; rfl

theorem ex0 (x y : BitVec 64) : (x ++ y).extractLsb' 0 64 = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, Nat.zero_add]
  rw [BitVec.getLsbD_append]; simp [hj]

theorem ex1 (x y : BitVec 64) : (x ++ y).extractLsb' 64 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append]; simp [hj]

/-- `vpblendmq`: lane `k` from `b` where bit `k` of the mask is set, else from `a`. -/
theorem wblk {s : State} {d a b : Nat} {is : List Instr} {Q : State → Prop} (hd : d < 32)
    (c : ∀ t, Q1 d (fun k => if (s.kreg .k1).getLsbD k then qv s (v b) k else qv s (v a) k) s t →
      t.kreg = s.kreg → WP isa (.block is) t Q) :
    WP isa (.block (.vpblendmq (v d) .k1 (v a) (v b) :: is)) s Q := by
  refine WP.block_cons_iff.2 ⟨_, rfl, c _ ⟨by cases v d <;> rfl, by cases v d <;> rfl, by cases v d <;> rfl,
    by cases v d <;> rfl, fun k hk => ?_, fun r hr hrd k => ?_⟩ (by cases v d <;> rfl)⟩
  · rw [qv_vz _ _ hk, vz_setVz _ _ _ (fun i => maskBlendQ (s.kreg KReg.k1) (s.vz (v a) i) (s.vz (v b) i) i)
      (by omega), qv_vz _ _ hk, qv_vz _ _ hk]
    simp only [↓reduceIte]
    rcases cases4 hk with rfl | rfl | rfl | rfl <;>
      simp only [maskBlendQ, qword, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, ex0, ex1]
  · have hne : v r ≠ v d := fun h => hrd ((v_inj hr hd).1 h)
    show qword256 _ _ = qword256 _ _
    refine congrArg (qword256 · k) ?_
    generalize v r = R at hne
    generalize v d = D at hne
    cases D <;> cases R <;> simp_all [State.setVz, State.vy, State.setZ, State.setZH, State.ymm]

theorem ea_at (s : State) (d : Nat) : s.ea (at_ .rdi d) = s.gpr .rdi + BitVec.ofNat 64 d := by
  simp only [State.ea, at_, BitVec.ofInt_natCast]

/-- The address of limb `r`, lane `j`, of entry `e`. -/
def adr (s₀ : State) (tb j e r : Nat) : Addr := s₀.gpr .rdi + BitVec.ofNat 64 (tb + 256 * e + 32 * r + 8 * j)

/-- After a step of the choice: `zmm0`–`zmm7` hold, in lane `l`, entry `g l`'s limbs, and nothing else changed but
`rax`, `k1` and `zmm8`. -/
structure SI (tb j : Nat) (s₀ t : State) (g : Nat → Nat) : Prop where
  gpr : ∀ r, r ≠ .rax → t.gpr r = s₀.gpr r
  mem : t.mem = s₀.mem
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  lim : ∀ r < 8, ∀ l < 4, qv t (v r) l = s₀.mem.readW (adr s₀ tb j (g l) r) 64
  old : ∀ r, 9 ≤ r → r < 32 → ∀ k, qv t (v r) k = qv s₀ (v r) k

/-- The reads of the choice are permitted. -/
def RdOk (s₀ : State) (tb j mk : Nat) : Prop :=
  (∀ e < 8, ∀ r < 8, InRegions (s₀.rd ++ s₀.wr) (adr s₀ tb j e r) 8) ∧
    ∀ i < 7, InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdi + BitVec.ofNat 64 (mk + i)) 1

/-- The masks: bit `l` of byte `mk + i - 1` is set when `f l = i`. -/
def MaskOk (s₀ : State) (mk : Nat) (f : Nat → Nat) : Prop :=
  ∀ i, 1 ≤ i → i < 8 → ∀ l < 4, (s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (mk + i - 1))).getLsbD l = decide (f l = i)

/-- The first step: entry 0 in every lane. -/
theorem selFirst_ok {tb j mk : Nat} {s₀ : State} (hr : RdOk s₀ tb j mk) : ∀ n ≤ 8,
    WP isa (.block ((List.range n).map fun t => .evBroadcastLoad (vreg t) (at_ .rdi (tb + 32 * t + 8 * j)))) s₀ fun t =>
      t.gpr = s₀.gpr ∧ t.mem = s₀.mem ∧ t.rd = s₀.rd ∧ t.wr = s₀.wr ∧
      (∀ r < n, ∀ l < 4, qv t (v r) l = s₀.mem.readW (adr s₀ tb j 0 r) 64) ∧
      ∀ r, n ≤ r → r < 32 → ∀ k, qv t (v r) k = qv s₀ (v r) k
  | 0, _ => WP.block_nil ⟨rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (selFirst_ok hr n (by omega)) fun t ⟨tg, tm, td, tw, hL, ho⟩ => ?_
    have e : t.ea (at_ .rdi (tb + 32 * n + 8 * j)) = adr s₀ tb j 0 n := by
      rw [ea_at, tg]; simp only [adr, Nat.mul_zero, Nat.add_zero]
    refine wbcast (show n < 32 by omega) (by rw [e, td, tw]; exact hr.1 0 (by decide) n (by omega)) fun u q =>
      WP.block_nil ?_
    refine ⟨q.gpr.trans tg, q.mem.trans tm, q.rd.trans td, q.wr.trans tw, fun r hr' l hl => ?_, fun r hr1 hr2 k => ?_⟩
    · by_cases h : r = n
      · subst h; rw [q.new l hl, e, tm]
      · rw [q.old r (by omega) h]; exact hL r (by omega) l hl
    · rw [q.old r hr2 (by omega)]; exact ho r (by omega) hr2 k

/-- `evBroadcastLoad`, keeping the opmask registers. -/
theorem wbc {s : State} {d : Nat} {is : List Instr} {Q : State → Prop} (hd : d < 32) {m : MemOp}
    (hr : InRegions (s.rd ++ s.wr) (s.ea m) 8)
    (k : ∀ t, Q1 d (fun _ => s.mem.readW (s.ea m) 64) s t → t.kreg = s.kreg → WP isa (.block is) t Q) :
    WP isa (.block (.evBroadcastLoad (v d) m :: is)) s Q :=
  WP.block_cons_iff.2 ⟨_, by simp only [exec, State.load64, hr, ite_true, Option.map_some],
    k _ (q1_set hd fun _ hk => VG.Proof.Bignum.X86_64.Ifma.qword256_bcast _ hk) (by cases v d <;> rfl)⟩

/-- Entry `i`'s limbs `0`–`n - 1` blended in where bit `l` of `k1` is set. -/
theorem pairs_ok {tb j i mk : Nat} {s₀ : State} (hr : RdOk s₀ tb j mk) (hi : i < 8) : ∀ n ≤ 8, ∀ t : State,
    t.gpr .rdi = s₀.gpr .rdi → t.rd = s₀.rd → t.wr = s₀.wr → t.mem = s₀.mem →
    WP isa (.block ((List.range n).flatMap fun r =>
      [.evBroadcastLoad (vreg 8) (at_ .rdi (tb + 256 * i + 32 * r + 8 * j)), .vpblendmq (vreg r) .k1 (vreg r) (vreg 8)])) t
      fun u => u.gpr = t.gpr ∧ u.mem = t.mem ∧ u.rd = t.rd ∧ u.wr = t.wr ∧ u.kreg = t.kreg ∧
        (∀ r < n, ∀ l < 4, qv u (v r) l =
          if (t.kreg .k1).getLsbD l then s₀.mem.readW (adr s₀ tb j i r) 64 else qv t (v r) l) ∧
        ∀ r, n ≤ r → r < 32 → r ≠ 8 → ∀ k, qv u (v r) k = qv t (v r) k
  | 0, _, t, _, _, _, _ => WP.block_nil ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
  | n + 1, hn, t, hg, hd, hw, hm => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (pairs_ok hr hi n (by omega) t hg hd hw hm) fun u ⟨ug, um, ud, uw, uk, hl, ho⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have e : u.ea (at_ .rdi (tb + 256 * i + 32 * n + 8 * j)) = adr s₀ tb j i n := by rw [ea_at, ug, hg]; rfl
    refine wbc (show 8 < 32 by omega) (by rw [e, ud, uw, hd, hw]; exact hr.1 i hi n (by omega)) fun w q wk => ?_
    refine wblk (show n < 32 by omega) fun x q' xk => WP.block_nil ?_
    refine ⟨q'.gpr.trans (q.gpr.trans ug), q'.mem.trans (q.mem.trans um), q'.rd.trans (q.rd.trans ud),
      q'.wr.trans (q.wr.trans uw), xk.trans (wk.trans uk), fun r hr' l hl' => ?_, fun r hr1 hr2 hr8 k => ?_⟩
    · by_cases h : r = n
      · subst h
        rw [q'.new l hl', wk, uk, q.new l hl', q.old r (by omega) (by omega), e, um, hm, ho r (by omega) (by omega) (by omega)]
      · rw [q'.old r (by omega) h, q.old r (by omega) (by omega)]; exact hl r (by omega) l hl'
    · rw [q'.old r hr2 (by omega), q.old r hr2 hr8]; exact ho r (by omega) hr2 hr8 k

theorem kmovw_bit (b : BitVec 8) {l : Nat} (hl : l < 8) : (kmovw (b.setWidth 64)).getLsbD l = b.getLsbD l := by
  simp only [kmovw, BitVec.getLsbD_setWidth]
  have : l < 16 := by omega
  simp only [this, decide_true, Bool.true_and]
  have : l < 64 := by omega
  simp [this]

theorem qv_setReg (t : State) (r : Reg) (x : BitVec 64) (d : VReg) (k : Nat) : qv (t.setReg r x) d k = qv t d k := by
  cases d <;> rfl

theorem qv_setK (t : State) (kr : KReg) (x : BitVec 64) (d : VReg) (k : Nat) : qv (t.setK kr x) d k = qv t d k := by
  cases d <;> rfl

/-- A step of the choice: entry `i` where `f` chooses it. -/
theorem selEntry_ok {tb j mk i : Nat} {s₀ t : State} {f g : Nat → Nat} (hr : RdOk s₀ tb j mk) (hm : MaskOk s₀ mk f)
    (hi1 : 1 ≤ i) (hi : i < 8) (h : SI tb j s₀ t g) :
    WP isa (.block (selEntry tb j mk i)) t fun u => SI tb j s₀ u fun l => if f l = i then i else g l := by
  have ea1 : t.ea (at_ .rdi (mk + i - 1)) = s₀.gpr .rdi + BitVec.ofNat 64 (mk + (i - 1)) := by
    rw [ea_at, h.gpr _ (by decide)]; congr 2; omega
  have rd1 : InRegions (t.rd ++ t.wr) (t.ea (at_ .rdi (mk + i - 1))) 1 := by
    rw [ea1, h.rd, h.wr]; exact hr.2 (i - 1) (by omega)
  simp only [selEntry, List.cons_append, List.nil_append]
  refine WP.block_cons_iff.2 ⟨_, by simp only [exec, State.load8, rd1, ite_true, Option.map_some]; rfl, ?_⟩
  refine WP.block_cons_iff.2 ⟨_, rfl, ?_⟩
  generalize ht2 : (t.setReg .rax ((t.mem (t.ea (at_ .rdi (mk + i - 1)))).setWidth 64)).setK .k1
    (kmovw ((t.setReg .rax ((t.mem (t.ea (at_ .rdi (mk + i - 1)))).setWidth 64)).gpr .rax)) = t2
  have g2 : ∀ r, r ≠ .rax → t2.gpr r = s₀.gpr r := fun r hr' => by
    rw [← ht2]; show (t.setReg .rax _).gpr r = _
    simp only [State.setReg, hr', ite_false]; exact h.gpr r hr'
  have m2 : t2.mem = s₀.mem := by rw [← ht2]; exact h.mem
  have d2 : t2.rd = s₀.rd := by rw [← ht2]; exact h.rd
  have w2 : t2.wr = s₀.wr := by rw [← ht2]; exact h.wr
  have q2 : ∀ d k, qv t2 d k = qv t d k := fun d k => by rw [← ht2, qv_setK, qv_setReg]
  have k2 : ∀ l < 4, (t2.kreg .k1).getLsbD l = decide (f l = i) := fun l hl => by
    rw [← ht2]
    show (kmovw ((t.setReg .rax _).gpr .rax)).getLsbD l = _
    simp only [State.setReg, ite_true]
    rw [kmovw_bit _ (by omega), ea1, h.mem, show mk + (i - 1) = mk + i - 1 by omega]
    exact hm i hi1 hi l hl
  refine WP.mono (pairs_ok hr hi 8 (Nat.le_refl 8) t2 (g2 _ (by decide)) d2 w2 m2) fun u ⟨ug, um, ud, uw, _, hl, ho⟩ => ?_
  refine ⟨fun r hr' => by rw [ug]; exact g2 r hr', um.trans m2, ud.trans d2, uw.trans w2, fun r hr' l hl' => ?_,
    fun r hr1 hr2 k => ?_⟩
  · rw [hl r hr' l hl', k2 l hl']
    by_cases e : f l = i
    · simp only [e, decide_true, ↓reduceIte]
    · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [q2]; exact h.lim r hr' l hl'
  · rw [ho r (by omega) hr2 (by omega), q2]; exact h.old r hr1 hr2 k

theorem entries_ok {tb j mk : Nat} {s₀ : State} {f : Nat → Nat} (hr : RdOk s₀ tb j mk) (hm : MaskOk s₀ mk f) :
    ∀ n ≤ 7, ∀ t, SI tb j s₀ t (fun _ => 0) →
      WP isa (.block ((List.range n).flatMap fun i => selEntry tb j mk (i + 1))) t fun u =>
        SI tb j s₀ u fun l => if f l ≤ n then f l else 0
  | 0, _, t, h => WP.block_nil (by
      refine ⟨h.gpr, h.mem, h.rd, h.wr, fun r hr' l hl => ?_, h.old⟩
      rw [h.lim r hr' l hl]; split <;> simp_all)
  | n + 1, hn, t, h => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (entries_ok hr hm n (by omega) t h) fun u hu => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.mono (selEntry_ok hr hm (by omega) (by omega) hu) fun w hw => ?_
    refine ⟨hw.gpr, hw.mem, hw.rd, hw.wr, fun r hr' l hl => ?_, hw.old⟩
    rw [hw.lim r hr' l hl]
    congr 2
    by_cases e : f l = n + 1
    · simp [e]
    · by_cases e' : f l ≤ n
      · simp [e, e', show f l ≤ n + 1 by omega]
      · simp [e, e', show ¬ f l ≤ n + 1 by omega]

/-- The choice: lane `l` of `zmm0`–`zmm7` holds lane `j` of entry `f l`'s limbs. -/
theorem sel_ok {tb j mk : Nat} {s₀ : State} {f : Nat → Nat} (hr : RdOk s₀ tb j mk) (hm : MaskOk s₀ mk f)
    (hf : ∀ l < 4, f l < 8) :
    WP isa (.block (selCode tb j mk)) s₀ fun u => SI tb j s₀ u f := by
  rw [selCode, WP.block_append_iff]
  refine WP.mono (selFirst_ok hr 8 (Nat.le_refl 8)) fun t ⟨tg, tm, td, tw, hl, ho⟩ => ?_
  refine WP.mono (entries_ok hr hm 7 (Nat.le_refl 7) t ⟨fun r _ => by rw [tg], tm, td, tw, hl,
    fun r hr1 hr2 k => ho r (by omega) hr2 k⟩) fun u hu => ?_
  refine ⟨hu.gpr, hu.mem, hu.rd, hu.wr, fun r hr' l hl => ?_, hu.old⟩
  rw [hu.lim r hr' l hl]
  simp only [show f l ≤ 7 by have := hf l hl; omega, ↓reduceIte]

/-- The bias's limbs minus `zmm0`–`zmm7`, into `zmm9`–`zmm16`. -/
theorem negs_ok {pb : Nat} {s₀ : State} (hb : ∀ r < 8, InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdi + BitVec.ofNat 64 (pb + 32 * r)) 32) :
    ∀ n ≤ 8, WP isa (.block ((List.range n).flatMap fun r =>
      [.evLoad (vreg (9 + r)) (at_ .rdi (pb + 32 * r)), VG.Impl.Fe48.X86_64.psb (9 + r) (9 + r) r])) s₀ fun t =>
      t.gpr = s₀.gpr ∧ t.mem = s₀.mem ∧ t.rd = s₀.rd ∧ t.wr = s₀.wr ∧
      (∀ r < n, ∀ k < 4, qv t (v (9 + r)) k =
        s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (pb + 32 * r) + BitVec.ofNat 64 (8 * k)) 64 - qv s₀ (v r) k) ∧
      ∀ r < 32, (r < 9 ∨ 9 + n ≤ r) → ∀ k, qv t (v r) k = qv s₀ (v r) k
  | 0, _ => WP.block_nil ⟨rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (negs_ok hb n (by omega)) fun t ⟨tg, tm, td, tw, hl, ho⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have e : t.ea (at_ .rdi (pb + 32 * n)) = s₀.gpr .rdi + BitVec.ofNat 64 (pb + 32 * n) := by rw [ea_at, tg]
    refine wld (show 9 + n < 32 by omega) (by rw [e, td, tw]; exact hb n (by omega)) fun u q => ?_
    refine wpsb (show 9 + n < 32 by omega) fun w q' => WP.block_nil ?_
    refine ⟨q'.gpr.trans (q.gpr.trans tg), q'.mem.trans (q.mem.trans tm), q'.rd.trans (q.rd.trans td),
      q'.wr.trans (q.wr.trans tw), fun r hr' k hk => ?_, fun r hr1 hr2 k => ?_⟩
    · by_cases h : r = n
      · subst h
        rw [q'.new k hk, q.new k hk, q.old r (by omega) (by omega), e, tm, ho r (by omega) (by omega)]
      · rw [q'.old (9 + r) (by omega) (by omega), q.old (9 + r) (by omega) (by omega)]; exact hl r (by omega) k hk
    · rw [q'.old r hr1 (by omega), q.old r hr1 (by omega)]; exact ho r hr1 (by omega) k

theorem blends_ok {t : State} : ∀ n ≤ 8,
    WP isa (.block ((List.range n).map fun r => .vpblendmq (vreg r) .k1 (vreg (9 + r)) (vreg r))) t fun u =>
      u.gpr = t.gpr ∧ u.mem = t.mem ∧ u.rd = t.rd ∧ u.wr = t.wr ∧ u.kreg = t.kreg ∧
      (∀ r < n, ∀ k < 4, qv u (v r) k = if (t.kreg .k1).getLsbD k then qv t (v r) k else qv t (v (9 + r)) k) ∧
      ∀ r < 32, n ≤ r → ∀ k, qv u (v r) k = qv t (v r) k
  | 0, _ => WP.block_nil ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (blends_ok n (by omega)) fun u ⟨ug, um, ud, uw, uk, hl, ho⟩ => ?_
    simp only [List.map_cons, List.map_nil]
    refine wblk (show n < 32 by omega) fun w q wk => WP.block_nil ?_
    refine ⟨q.gpr.trans ug, q.mem.trans um, q.rd.trans ud, q.wr.trans uw, wk.trans uk, fun r hr' k hk => ?_,
      fun r hr1 hr2 k => ?_⟩
    · by_cases h : r = n
      · subst h
        rw [q.new k hk, uk, ho r (by omega) (by omega), ho (9 + r) (by omega) (by omega)]
      · rw [q.old r (by omega) h]; exact hl r (by omega) k hk
    · rw [q.old r hr1 (by omega)]; exact ho r hr1 (by omega) k

/-- The sign: lane `l` of `zmm0`–`zmm7` kept where bit `l` of byte `mk + 7` is set, else the bias minus it. -/
theorem selSign_ok {pb mk : Nat} {s₀ : State}
    (hb : ∀ r < 8, InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdi + BitVec.ofNat 64 (pb + 32 * r)) 32)
    (hk : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdi + BitVec.ofNat 64 (mk + 7)) 1) :
    WP isa (.block (selSign pb mk)) s₀ fun u =>
      (∀ r, r ≠ .rax → u.gpr r = s₀.gpr r) ∧ u.mem = s₀.mem ∧ u.rd = s₀.rd ∧ u.wr = s₀.wr ∧
      (∀ r < 8, ∀ k < 4, qv u (v r) k =
        if (s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (mk + 7))).getLsbD k then qv s₀ (v r) k
        else s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (pb + 32 * r) + BitVec.ofNat 64 (8 * k)) 64 - qv s₀ (v r) k) ∧
      ∀ r, 17 ≤ r → r < 32 → ∀ k, qv u (v r) k = qv s₀ (v r) k := by
  rw [selSign, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (negs_ok hb 8 (Nat.le_refl 8)) fun t ⟨tg, tm, td, tw, hl, ho⟩ => ?_
  have ea1 : t.ea (at_ .rdi (mk + 7)) = s₀.gpr .rdi + BitVec.ofNat 64 (mk + 7) := by rw [ea_at, tg]
  have rd1 : InRegions (t.rd ++ t.wr) (t.ea (at_ .rdi (mk + 7))) 1 := by rw [ea1, td, tw]; exact hk
  refine WP.block_cons_iff.2 ⟨_, by simp only [exec, State.load8, rd1, ite_true, Option.map_some]; rfl, ?_⟩
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩
  generalize ht2 : (t.setReg .rax ((t.mem (t.ea (at_ .rdi (mk + 7)))).setWidth 64)).setK .k1
    (kmovw ((t.setReg .rax ((t.mem (t.ea (at_ .rdi (mk + 7)))).setWidth 64)).gpr .rax)) = t2
  have q2 : ∀ d k, qv t2 d k = qv t d k := fun d k => by rw [← ht2, qv_setK, qv_setReg]
  have k2 : ∀ l < 4, (t2.kreg .k1).getLsbD l = (s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (mk + 7))).getLsbD l :=
    fun l hl => by
      rw [← ht2]
      show (kmovw ((t.setReg .rax _).gpr .rax)).getLsbD l = _
      simp only [State.setReg, ite_true]
      rw [kmovw_bit _ (by omega), ea1, tm]
  refine WP.mono (blends_ok 8 (Nat.le_refl 8)) fun u ⟨ug, um, ud, uw, _, hl', ho'⟩ => ?_
  refine ⟨fun r hr => ?_, by rw [um, ← ht2]; exact tm, by rw [ud, ← ht2]; exact td, by rw [uw, ← ht2]; exact tw,
    fun r hr k hk => ?_, fun r hr1 hr2 k => ?_⟩
  · rw [ug, ← ht2]; show (t.setReg .rax _).gpr r = _; simp only [State.setReg, hr, ite_false]; rw [tg]
  · rw [hl' r hr k hk, k2 k hk, q2, q2, hl r hr k hk, ho r (by omega) (by omega)]
  · rw [ho' r hr2 (by omega), q2, ho r hr2 (by omega)]

section Hd
variable {m : Nat} [NeZero m]
open VG.Proof.Fe48.X86_64 (HdS EntS pl numL)
open VG.Proof.P256.X86_64.Ifma (envOf)

theorem numL8S (f : Nat → Int) : numL f 8 =
    f 0 + 2 ^ 48 * (f 1 + 2 ^ 48 * (f 2 + 2 ^ 48 * (f 3 + 2 ^ 48 * (f 4 + 2 ^ 48 * (f 5 + 2 ^ 48 * (f 6 + 2 ^ 48 *
      (f 7 + 2 ^ 48 * 0))))))) := rfl

theorem numL_congrS {f g : Nat → Int} (h : ∀ j < 8, f j = g j) : numL f 8 = numL g 8 := by
  rw [numL8S, numL8S, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem pl_regS (s : State) {r : Nat} (hr : r < 32) (k : Nat) : pl 0 s r k = (qv s (v r) k).toInt := by
  rw [VG.Proof.Fe48.X86_64.pl_reg 0 s hr]; rfl

theorem pl_memS (s : State) {p : Nat} (hp : 32 ≤ p) (k : Nat) :
    pl 0 s p k = (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (32 * (p - 32) + 8 * k)) 64).toInt := by
  unfold pl VG.Proof.Fe48.X86_64.leafP
  rw [show Nat.blt p 32 = false from Bool.eq_false_iff.2 fun h => absurd (Nat.blt_eq.mp h) (by omega)]
  show (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (0 + 32 * (p - 32) + 8 * k)) 64).toInt = _
  rw [Nat.zero_add]

/-- The chosen limbs, as elements in the registers: lane `l` of place 0 is entry `f l` of lane `j` of the table at
byte `tb`, an element every 256 bytes. -/
theorem sel_hd {U : Nat} {tb j : Nat} (htb : tb % 32 = 0) {s₀ u : State} {f : Nat → Nat} (h : SI tb j s₀ u f)
    {x : Nat → Fin m} {hi lo : Int} (hT : ∀ e < 8, HdS U 0 8 s₀ ⟨32 + tb / 32 + 8 * e, j, hi, lo⟩ (x e))
    (hf : ∀ l < 4, f l < 8) {l : Nat} (hl : l < 4) : HdS U 0 8 u ⟨0, l, hi, lo⟩ (x (f l)) := by
  have key : ∀ r < 8, pl 0 u (0 + r) l = pl 0 s₀ (32 + tb / 32 + 8 * f l + r) j := fun r hr => by
    rw [Nat.zero_add, pl_regS u (by omega), h.lim r hr l hl, pl_memS s₀ (by omega)]
    simp only [adr]
    congr 4; omega
  have hT' := hT (f l) (hf l hl)
  exact ⟨fun r hr => by rw [key r hr]; exact hT'.bd r hr, by rw [numL_congrS key]; exact hT'.val⟩

theorem toInt_subS (x y : BitVec 64) (h : (x.toInt - y.toInt).natAbs < 2 ^ 63) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The sign, as elements: lane `l` of place 0 is `y` where bit `l` of the mask byte is set, else `-y`, from the bias
(limbs in `[cU, dU]`, value 0) at place `pB`, for `y`'s limbs in `[0, aU]` with `a ≤ c` and `a ≤ d`. -/
theorem sign_hd {U : Nat} (hU : U < 2 ^ 58) {a c d : Nat} (hac : a ≤ c) (had : a ≤ d) (hd : d ≤ 16)
    {pB mk : Nat} (hpB : 32 ≤ pB) {s₀ u : State} {y : Fin m} {l : Nat} (hl : l < 4)
    (hu : (∀ r < 8, ∀ k < 4, qv u (v r) k =
        if (s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (mk + 7))).getLsbD k then qv s₀ (v r) k
        else s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (32 * (pB - 32) + 32 * r) + BitVec.ofNat 64 (8 * k)) 64 -
          qv s₀ (v r) k))
    (hy : HdS U 0 8 s₀ ⟨0, l, a, 0⟩ y) (hb : HdS U 0 8 s₀ ⟨pB, l, d, -c⟩ (0 : Fin m)) :
    HdS U 0 8 u ⟨0, l, d, 0⟩
      (if (s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (mk + 7))).getLsbD l then y else -y) := by
  have yr : ∀ r < 8, pl 0 s₀ (0 + r) l = (qv s₀ (v r) l).toInt := fun r hr => by rw [Nat.zero_add, pl_regS s₀ (by omega)]
  have br : ∀ r < 8, pl 0 s₀ (pB + r) l =
      (s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (32 * (pB - 32) + 32 * r) + BitVec.ofNat 64 (8 * l)) 64).toInt :=
    fun r hr => by
      rw [pl_memS s₀ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 4; omega
  have ur : ∀ r < 8, pl 0 u (0 + r) l = (qv u (v r) l).toInt := fun r hr => by rw [Nat.zero_add, pl_regS u (by omega)]
  have m1 : (a : Int) * U ≤ c * U := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have m2 : (a : Int) * U ≤ d * U := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have m3 : (d : Int) * U ≤ 16 * 2 ^ 58 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have m0 : 0 ≤ (a : Int) * U := Int.mul_nonneg (by omega) (by omega)
  split
  · rename_i hb1
    refine ⟨fun r hr => ?_, ?_⟩
    · rw [ur r hr, hu r hr l hl]; simp only [hb1, ↓reduceIte]; rw [← yr r hr]
      have := hy.bd r hr
      simp only at this ⊢
      constructor <;> omega
    · rw [numL_congrS (g := fun r => pl 0 s₀ (0 + r) l) fun r hr => by
        rw [ur r hr, hu r hr l hl]; simp only [hb1, ↓reduceIte]; rw [← yr r hr]]
      exact hy.val
  · rename_i hb1
    simp only [Bool.not_eq_true] at hb1
    have e : ∀ r < 8, pl 0 u (0 + r) l = pl 0 s₀ (pB + r) l - pl 0 s₀ (0 + r) l := fun r hr => by
      have h1 := hy.bd r hr; have h2 := hb.bd r hr
      simp only [Int.neg_mul, Int.neg_neg] at h1 h2
      rw [ur r hr, hu r hr l hl]; simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      rw [toInt_subS, ← br r hr, ← yr r hr]
      rw [← br r hr, ← yr r hr]; omega
    refine ⟨fun r hr => ?_, ?_⟩
    · rw [e r hr]
      have h1 := hy.bd r hr; have h2 := hb.bd r hr
      simp only [Int.neg_mul, Int.neg_neg] at h1 h2 ⊢
      constructor <;> omega
    · rw [numL_congrS e]
      have hs : ∀ A B : Nat → Int, numL (fun r => A r - B r) 8 = numL A 8 - numL B 8 := fun A B => by
        simp only [numL8S]; omega
      rw [hs, VG.Proof.P256.X86_64.Ifma.ofI_sub, hb.val, hy.val]
      grind

end Hd

/-! ## The digits' masks -/

section Dig

/-- The entry of a column whose four bits are `b0 … b3`. -/
def dIxB (b0 b1 b2 b3 : Bool) : Nat := (b0.toNat + 2 * b1.toNat + 4 * b2.toNat) ^^^ (if b3 then 0 else 7)

theorem ea_bAt (s : State) (d : Nat) : s.ea (bAt d) = s.gpr .rdi + s.gpr .rbx + BitVec.ofNat 64 d := by
  simp only [State.ea, bAt, BitVec.mul_one, BitVec.ofInt_natCast]

theorem ea_idx (s : State) (b i : Reg) (k : Nat) :
    s.ea { base := b, index := some i, scale := k } = s.gpr b + s.gpr i * BitVec.ofNat 64 k := by
  simp only [State.ea, BitVec.ofInt_ofNat, BitVec.add_zero]

theorem ea_m1 (s : State) (b : Reg) : s.ea { base := b, disp := -1 } = s.gpr b + BitVec.ofInt 64 (-1) := rfl

/-- One lane: bit `8 e + l` of `rax` and the sign at bit `56 + l` of `r11`. -/
theorem digLane_ok {s : State} {d l : Nat} (hl : l < 4) {B : Nat → Bool}
    (hR : ∀ k < 4, InRegions (s.rd ++ s.wr) (s.gpr .rdi + s.gpr .rbx + BitVec.ofNat 64 (d + k)) 1)
    (hM : ∀ k < 4, s.mem (s.gpr .rdi + s.gpr .rbx + BitVec.ofNat 64 (d + k)) = if B k then 1 else 0)
    (h10 : s.gpr .r10 = 1) :
    WP isa (.block (digLane d l)) s fun t =>
      t.gpr .rax = s.gpr .rax ||| (1 : BitVec 64) <<< (8 * dIxB (B 0) (B 1) (B 2) (B 3) + l) ∧
      t.gpr .r11 = s.gpr .r11 ||| (if B 3 then 1 else 0 : BitVec 64) <<< (56 + l) ∧ t.mem = s.mem := by
  have r0 := hR 0 (by decide); have r1 := hR 1 (by decide); have r2 := hR 2 (by decide); have r3 := hR 3 (by decide)
  have m0 := hM 0 (by decide); have m1 := hM 1 (by decide); have m2 := hM 2 (by decide); have m3 := hM 3 (by decide)
  simp only [Nat.add_zero] at r0 m0
  have hs : 1 ≤ 56 + l ∧ 56 + l ≤ 63 := by omega
  unfold digLane
  xrun [ea_bAt, ea_idx, ea_m1, hs, r0, r1, r2, r3, m0, m1, m2, m3, execShiftx, h10]
  refine ⟨congrArg (s.gpr .rax ||| ·) ?_, congrArg (s.gpr .r11 ||| ·) ?_⟩
  · generalize B 0 = b0; generalize B 1 = b1; generalize B 2 = b2; generalize B 3 = b3
    obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := (by omega)
    all_goals cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  · cases B 3 <;> rfl

/-- The entries' bits of a part's first `n` lanes. -/
def accA (E : Nat → Nat) (n : Nat) : BitVec 64 := (List.range n).foldl (fun a l => a ||| (1 : BitVec 64) <<< (8 * E l + l)) 0

/-- The signs of a part's first `n` lanes. -/
def accS (S : Nat → Bool) (n : Nat) : BitVec 64 :=
  (List.range n).foldl (fun a l => a ||| (if S l then 1 else 0 : BitVec 64) <<< (56 + l)) 0

/-- The entry of lane `l` of a part whose bits are `B l k`. -/
def eOf (B : Nat → Nat → Bool) (l : Nat) : Nat := dIxB (B l 0) (B l 1) (B l 2) (B l 3)

/-- A part's lanes, from `rax = r11 = 0`. -/
theorem digLanes_ok {d : Nat} {B : Nat → Nat → Bool} : ∀ n ≤ 4, ∀ s : State,
    (∀ l < 4, ∀ k < 4, InRegions (s.rd ++ s.wr) (s.gpr .rdi + s.gpr .rbx + BitVec.ofNat 64 (d + 4 * l + k)) 1) →
    (∀ l < 4, ∀ k < 4, s.mem (s.gpr .rdi + s.gpr .rbx + BitVec.ofNat 64 (d + 4 * l + k)) = if B l k then 1 else 0) →
    s.gpr .r10 = 1 → s.gpr .rax = 0 → s.gpr .r11 = 0 →
    WP isa (.block ((List.range n).flatMap fun l => digLane (d + 4 * l) l)) s fun t =>
      t.gpr .rax = accA (eOf B) n ∧ t.gpr .r11 = accS (fun l => B l 3) n ∧ t.mem = s.mem ∧
      VG.Proof.MlKem.X86_64.Keep [.rax, .rcx, .rdx, .r8, .r9, .r11] s t
  | 0, _, s, _, _, _, ha, h11 => by
    apply WP.of_runBlock
    exact ⟨_, rfl, ha, h11, rfl, VG.Proof.MlKem.X86_64.Keep.refl _ _⟩
  | n + 1, hn, s, hR, hM, h10, ha, h11 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (digLanes_ok n (by omega) s hR hM h10 ha h11) fun t ⟨ta, t11, tm, tk⟩ => ?_
    have k1 := tk.1 .rdi (by decide); have k2 := tk.1 .rbx (by decide); have k3 := tk.1 .r10 (by decide)
    refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rax, .rcx, .rdx, .r8, .r9, .r11]
      (digLane_ok (s := t) (d := d + 4 * n) (l := n) (B := B n) (by omega)
        (fun k hk => by rw [k1, k2, tk.2.1, tk.2.2]; exact hR n (by omega) k hk)
        (fun k hk => by rw [k1, k2, tm]; exact hM n (by omega) k hk) (by rw [k3, h10])) rfl)
      fun u ⟨⟨ua, u11, um⟩, uk⟩ => ?_
    refine ⟨?_, ?_, um.trans tm, ?_⟩
    · rw [ua, ta, accA, accA, List.range_succ, List.foldl_append]; rfl
    · rw [u11, t11, accS, accS, List.range_succ, List.foldl_append]; rfl
    · have := tk.trans uk
      exact this.mono (by decide)

theorem z0bit (k : Nat) : (0 : BitVec 64).getLsbD k = false := BitVec.getLsbD_zero

theorem one_shl_bit (n i : Nat) : ((1 : BitVec 64) <<< n).getLsbD i = (decide (i < 64) && decide (i = n)) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h : i < 64 <;> by_cases h' : i < n <;> simp [h, h', BitVec.getLsbD_one] <;> omega

theorem b_shl_bit (b : Bool) (n i : Nat) :
    ((if b then 1 else 0 : BitVec 64) <<< n).getLsbD i = (b && decide (i < 64) && decide (i = n)) := by
  cases b
  · simp
  · exact (one_shl_bit n i).trans (by simp)

/-- The masks of a part's word: entry `i`'s in byte `i - 1`, the signs in byte 7. -/
theorem word_mask {E : Nat → Nat} (hE : ∀ l < 4, E l < 8) (S : Nat → Bool) {i l : Nat} (hi : 1 ≤ i) (hi' : i < 8)
    (hl : l < 4) : (accA E 4 >>> 8 ||| accS S 4).getLsbD (8 * (i - 1) + l) = decide (E l = i) := by
  have h0 := hE 0 (by decide); have h1 := hE 1 (by decide); have h2 := hE 2 (by decide); have h3 := hE 3 (by decide)
  simp only [accA, accS, List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, one_shl_bit, b_shl_bit, z0bit]
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := (by omega)
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_or]
    constructor <;> intro h <;> omega

theorem word_sign (E : Nat → Nat) (S : Nat → Bool) {l : Nat} (hl : l < 4) :
    (accA E 4 >>> 8 ||| accS S 4).getLsbD (56 + l) = S l := by
  simp only [accA, accS, List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, one_shl_bit, b_shl_bit, z0bit]
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := (by omega)
  all_goals cases S 0 <;> cases S 1 <;> cases S 2 <;> cases S 3 <;> simp

theorem ea_st (s : State) (d : Nat) :
    s.ea { base := .rdi, index := some .rbx, scale := 2, disp := (d : Int) } =
      s.gpr .rdi + s.gpr .rbx * BitVec.ofNat 64 2 + BitVec.ofNat 64 d := by
  simp only [State.ea, BitVec.ofInt_natCast]

/-- Part `j`'s word of the group at `rbx`. -/
theorem digPart_ok {s : State} {wb mk j : Nat} {B : Nat → Nat → Bool}
    (hR : ∀ l < 4, ∀ k < 4,
      InRegions (s.rd ++ s.wr) (s.gpr .rdi + s.gpr .rbx + BitVec.ofNat 64 (wb + 1 + 96 * j + 4 * l + k)) 1)
    (hM : ∀ l < 4, ∀ k < 4,
      s.mem (s.gpr .rdi + s.gpr .rbx + BitVec.ofNat 64 (wb + 1 + 96 * j + 4 * l + k)) = if B l k then 1 else 0)
    (h10 : s.gpr .r10 = 1)
    (hW : InRegions s.wr (s.gpr .rdi + s.gpr .rbx * BitVec.ofNat 64 2 + BitVec.ofNat 64 (mk + 8 * j)) 8) :
    WP isa (.block (digPart wb mk j)) s fun t =>
      t.mem = s.mem.writeW (s.gpr .rdi + s.gpr .rbx * BitVec.ofNat 64 2 + BitVec.ofNat 64 (mk + 8 * j))
        (accA (eOf B) 4 >>> 8 ||| accS (fun l => B l 3) 4) ∧
      VG.Proof.MlKem.X86_64.Keep [.rax, .rcx, .rdx, .r8, .r9, .r11] s t := by
  unfold digPart
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rax, .r11]
    (show WP isa (.block [.alu32 .xor .rax (.reg .rax), .alu32 .xor .r11 (.reg .r11)]) s
      (fun t => t.gpr .rax = 0 ∧ t.gpr .r11 = 0 ∧ t.mem = s.mem) by xrun) rfl) fun t ⟨⟨ta, t11, tm⟩, tk⟩ => ?_
  have k1 := tk.1 .rdi (by decide); have k2 := tk.1 .rbx (by decide); have k3 := tk.1 .r10 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (digLanes_ok (d := wb + 1 + 96 * j) (B := B) 4 (Nat.le_refl _) t
    (fun l hl k hk => by rw [k1, k2, tk.2.1, tk.2.2]; exact hR l hl k hk)
    (fun l hl k hk => by rw [k1, k2, tm]; exact hM l hl k hk) (by rw [k3, h10]) ta t11) fun u ⟨ua, u11, um, uk⟩ => ?_
  have j1 := uk.1 .rdi (by decide); have j2 := uk.1 .rbx (by decide)
  have hW' : InRegions u.wr (u.gpr .rdi + u.gpr .rbx * BitVec.ofNat 64 2 + BitVec.ofNat 64 (mk + 8 * j)) 8 := by
    rw [j1, j2, k1, k2, uk.2.2, tk.2.2]; exact hW
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rax]
    (show WP isa (.block [.shift .shr .rax 8, .alu .or .rax (.reg .r11),
      .store { base := .rdi, index := some .rbx, scale := 2, disp := ((mk + 8 * j : Nat) : Int) } .rax]) u
      (fun w => w.mem = u.mem.writeW (u.gpr .rdi + u.gpr .rbx * BitVec.ofNat 64 2 + BitVec.ofNat 64 (mk + 8 * j))
        (u.gpr .rax >>> 8 ||| u.gpr .r11)) by xrun [ea_st, hW']) rfl) fun w ⟨wm, wk⟩ => ⟨?_, ?_⟩
  · rw [wm, ua, u11, um, tm, j1, j2, k1, k2]
  · exact (tk.trans (uk.trans wk)).mono (by decide)

theorem adr1 (B : Addr) (a x : Nat) : B + BitVec.ofNat 64 a + BitVec.ofNat 64 x = B + BitVec.ofNat 64 (a + x) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem adr2 (B : Addr) (v x : Nat) :
    B + BitVec.ofNat 64 (16 * v) * BitVec.ofNat 64 2 + BitVec.ofNat 64 x = B + BitVec.ofNat 64 (32 * v + x) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, show 16 * v * 2 = 32 * v by omega]

/-- A byte after a word's write, at an offset below `2^62`. -/
theorem wbyte (m : Mem) (B : Addr) (w : BitVec 64) {d d' : Nat} (hd : d < 2 ^ 62) (hd' : d' < 2 ^ 64) :
    (m.writeW (B + BitVec.ofNat 64 d) w) (B + BitVec.ofNat 64 d') =
      if d ≤ d' ∧ d' < d + 8 then w.extractLsb' (8 * (d' - d)) 8 else m (B + BitVec.ofNat 64 d') := by
  have e : (B + BitVec.ofNat 64 d' - (B + BitVec.ofNat 64 d)).toNat = (2 ^ 64 - d + d') % 2 ^ 64 := by
    rw [Offset.add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d' < 2 ^ 64)]
  simp only [Mem.writeW, Mem.write, e]
  by_cases h : d ≤ d' ∧ d' < d + 8
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true h),
      show (2 ^ 64 - d + d') % 2 ^ 64 = d' - d by omega]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Bit `k` of lane `l` of part `j` in group `v`. -/
def Bg (b : Nat → Bool) (v j l k : Nat) : Bool := b (1 + 96 * j + 16 * v + 4 * l + k)

/-- The masks' word of part `j` in group `v`. -/
def mw (b : Nat → Bool) (v j : Nat) : BitVec 64 := accA (eOf (Bg b v j)) 4 >>> 8 ||| accS (fun l => Bg b v j l 3) 4

theorem wbOff {wb v j l k : Nat} (hv : v < 6) (hj : j < 4) (hl : l < 4) (hk : k < 4) :
    16 * v + (wb + 1 + 96 * j + 4 * l + k) = wb + (1 + 96 * j + 16 * v + 4 * l + k) ∧
      1 + 96 * j + 16 * v + 4 * l + k < 385 := by omega

/-- A group's first `n` parts. -/
theorem digParts_ok {wb mk v : Nat} {b : Nat → Bool} {B0 : Addr} (hv : v < 6) (hwb : wb + 385 < 2 ^ 62)
    (hmk : mk + 192 < 2 ^ 62) (hsep : wb + 385 ≤ mk ∨ mk + 192 ≤ wb) : ∀ n ≤ 4, ∀ s : State,
    s.gpr .rdi = B0 → s.gpr .rbx = BitVec.ofNat 64 (16 * v) → s.gpr .r10 = 1 →
    (∀ t < 385, 1 ≤ t → InRegions (s.rd ++ s.wr) (B0 + BitVec.ofNat 64 (wb + t)) 1) →
    (∀ t < 385, 1 ≤ t → s.mem (B0 + BitVec.ofNat 64 (wb + t)) = if b t then 1 else 0) →
    (∀ j < 4, InRegions s.wr (B0 + BitVec.ofNat 64 (32 * v + (mk + 8 * j))) 8) →
    WP isa (.block ((List.range n).flatMap fun j => digPart wb mk j)) s fun t =>
      VG.Proof.MlKem.X86_64.Keep [.rax, .rcx, .rdx, .r8, .r9, .r11] s t ∧
      (∀ d < 2 ^ 64, (d < mk + 32 * v ∨ mk + 32 * v + 8 * n ≤ d) →
        t.mem (B0 + BitVec.ofNat 64 d) = s.mem (B0 + BitVec.ofNat 64 d)) ∧
      ∀ j < n, ∀ k < 8, t.mem (B0 + BitVec.ofNat 64 (32 * v + (mk + 8 * j) + k)) = (mw b v j).extractLsb' (8 * k) 8
  | 0, _, s, _, _, _, _, _, _ => by
    apply WP.of_runBlock
    exact ⟨_, rfl, VG.Proof.MlKem.X86_64.Keep.refl _ _, fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn, s, hd, hx, h10, hR, hM, hW => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (digParts_ok hv hwb hmk hsep n (by omega) s hd hx h10 hR hM hW) fun t ⟨tk, tu, tw⟩ => ?_
    have k1 := tk.1 .rdi (by decide); have k2 := tk.1 .rbx (by decide); have k3 := tk.1 .r10 (by decide)
    have ad : ∀ l < 4, ∀ k < 4, t.gpr .rdi + t.gpr .rbx + BitVec.ofNat 64 (wb + 1 + 96 * n + 4 * l + k) =
        B0 + BitVec.ofNat 64 (wb + (1 + 96 * n + 16 * v + 4 * l + k)) := fun l hl k hk => by
      rw [k1, k2, hd, hx, adr1, (wbOff hv (by omega) hl hk).1]
    refine WP.mono (digPart_ok (s := t) (wb := wb) (mk := mk) (j := n) (B := Bg b v n)
      (fun l hl k hk => by rw [ad l hl k hk, tk.2.1, tk.2.2]; exact hR _ (wbOff (wb := wb) hv (by omega) hl hk).2 (by omega))
      (fun l hl k hk => by
        rw [ad l hl k hk, tu _ (by omega) (by omega), hM _ (wbOff (wb := wb) hv (by omega) hl hk).2 (by omega)]; rfl)
      (by rw [k3, h10])
      (by rw [k1, k2, hd, hx, adr2, tk.2.2]; exact hW n (by omega))) fun u ⟨um, uk⟩ => ?_
    rw [k1, k2, hd, hx, adr2] at um
    refine ⟨(tk.trans uk).mono (by decide), fun d hd' hout => ?_, fun j hj k hk => ?_⟩
    · rw [um, wbyte _ _ _ (by omega) hd', ite_eq_right_of_eq_false _ _ (eq_false (by omega)), tu d hd' (by omega)]
    · rw [um, wbyte _ _ _ (by omega) (by omega)]
      rcases Nat.lt_or_ge j n with h | h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), tw j h k hk]
      · obtain rfl : j = n := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show 32 * v + (mk + 8 * j) + k - (32 * v + (mk + 8 * j)) = k by omega]
        rfl

/-- The loop's invariant after `v` groups. -/
structure DInv (wb mk : Nat) (b : Nat → Bool) (B0 : Addr) (s₀ s : State) (v : Nat) : Prop where
  rdi : s.gpr .rdi = B0
  rbx : s.gpr .rbx = BitVec.ofNat 64 (16 * v)
  r10 : s.gpr .r10 = 1
  keep : VG.Proof.MlKem.X86_64.Keep [.rax, .rcx, .rdx, .r8, .r9, .r11, .rbx, .r10] s₀ s
  unch : ∀ d < 2 ^ 64, (d < mk ∨ mk + 32 * v ≤ d) → s.mem (B0 + BitVec.ofNat 64 d) = s₀.mem (B0 + BitVec.ofNat 64 d)
  done : ∀ v' < v, ∀ j < 4, ∀ k < 8,
    s.mem (B0 + BitVec.ofNat 64 (32 * v' + (mk + 8 * j) + k)) = (mw b v' j).extractLsb' (8 * k) 8

theorem zf96 : ∀ v < 6, BitVec.ofNat 64 (16 * v) + 16 = BitVec.ofNat 64 (16 * (v + 1)) ∧
    (BitVec.ofNat 64 (16 * v) + 16 - BitVec.signExtend 64 (96 : BitVec 32) == 0) = decide (v + 1 = 6) := by decide

/-- One group: its masks, then `rbx` to the next and `zf` for the last. -/
theorem digBody_ok {wb mk v : Nat} {b : Nat → Bool} {B0 : Addr} {s₀ s : State} (hv : v < 6) (hwb : wb + 385 < 2 ^ 62)
    (hmk : mk + 192 < 2 ^ 62) (hsep : wb + 385 ≤ mk ∨ mk + 192 ≤ wb)
    (hR : ∀ t < 385, 1 ≤ t → InRegions (s₀.rd ++ s₀.wr) (B0 + BitVec.ofNat 64 (wb + t)) 1)
    (hM : ∀ t < 385, 1 ≤ t → s₀.mem (B0 + BitVec.ofNat 64 (wb + t)) = if b t then 1 else 0)
    (hW : ∀ v < 6, ∀ j < 4, InRegions s₀.wr (B0 + BitVec.ofNat 64 (32 * v + (mk + 8 * j))) 8)
    (h : DInv wb mk b B0 s₀ s v) :
    WP isa (.block (digBody wb mk)) s fun t => DInv wb mk b B0 s₀ t (v + 1) ∧ t.zf = some (decide (v + 1 = 6)) := by
  unfold digBody
  rw [WP.block_append_iff]
  have rd := h.keep.2.1; have wr := h.keep.2.2
  refine WP.mono (digParts_ok (b := b) hv hwb hmk hsep 4 (Nat.le_refl _) s h.rdi h.rbx h.r10
    (fun t ht h1 => by rw [rd, wr]; exact hR t ht h1)
    (fun t ht h1 => by rw [h.unch _ (by omega) (by omega)]; exact hM t ht h1)
    (fun j hj => by rw [wr]; exact hW v hv j hj)) fun t ⟨tk, tu, tw⟩ => ?_
  have k1 := tk.1 .rdi (by decide); have k2 := tk.1 .rbx (by decide); have k3 := tk.1 .r10 (by decide)
  have z := zf96 v hv
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rbx]
    (show WP isa (.block [.alu .add .rbx (.imm 16), .alu .cmp .rbx (.imm 96)]) t
      (fun u => u.gpr .rbx = BitVec.ofNat 64 (16 * (v + 1)) ∧ u.zf = some (decide (v + 1 = 6)) ∧ u.mem = t.mem) by
      xrun [k2, h.rbx]; exact z) rfl) fun u ⟨⟨ux, uz, um⟩, uk⟩ => ⟨⟨?_, ux, ?_, ?_, ?_, ?_⟩, uz⟩
  · rw [uk.1 .rdi (by decide), k1, h.rdi]
  · rw [uk.1 .r10 (by decide), k3, h.r10]
  · exact (h.keep.trans (tk.trans uk)).mono (by decide)
  · intro d hd hout
    rw [um, tu d hd (by omega), h.unch d hd (by omega)]
  · intro v' hv' j hj k hk
    rw [um]
    rcases Nat.lt_or_ge v' v with hlt | hge
    · rw [tu _ (by omega) (by omega), h.done v' hlt j hj k hk]
    · obtain rfl : v' = v := by omega
      exact tw j hj k hk

/-- Every group's masks: the word of part `j` in group `v` at `mk + 32 v + 8 j` is `mw b v j`. -/
theorem digits_ok {wb mk : Nat} {b : Nat → Bool} {s₀ : State} (hwb : wb + 385 < 2 ^ 62)
    (hmk : mk + 192 < 2 ^ 62) (hsep : wb + 385 ≤ mk ∨ mk + 192 ≤ wb)
    (hR : ∀ t < 385, 1 ≤ t → InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdi + BitVec.ofNat 64 (wb + t)) 1)
    (hM : ∀ t < 385, 1 ≤ t → s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (wb + t)) = if b t then 1 else 0)
    (hW : ∀ v < 6, ∀ j < 4, InRegions s₀.wr (s₀.gpr .rdi + BitVec.ofNat 64 (32 * v + (mk + 8 * j))) 8) :
    WP isa (digits wb mk) s₀ fun s => DInv wb mk b (s₀.gpr .rdi) s₀ s 6 := by
  unfold digits
  refine WP.seq (WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rbx, .r10]
    (show WP isa (.block [.alu32 .xor .rbx (.reg .rbx), .mov32 .r10 (.imm 1)]) s₀
      (fun u => u.gpr .rbx = 0 ∧ u.gpr .r10 = 1 ∧ u.mem = s₀.mem) by xrun) rfl)
    fun s₁ ⟨⟨h1, h2, h3⟩, k⟩ => ?_)
  have h₁ : DInv wb mk b (s₀.gpr .rdi) s₀ s₁ 0 := ⟨k.1 .rdi (by decide), h1, h2, k.mono (by decide),
    fun d _ _ => by rw [h3], fun _ h => absurd h (Nat.not_lt_zero _)⟩
  refine WP.loop (M := isa) (body := .block (digBody wb mk)) (c := .ne)
    (Q := fun s => DInv wb mk b (s₀.gpr .rdi) s₀ s 6)
    (fun m (s : State) => ∃ v, m = 6 - v ∧ v < 6 ∧ DInv wb mk b (s₀.gpr .rdi) s₀ s v) ?_ 6 s₁ ⟨0, rfl, by decide, h₁⟩
  rintro m s ⟨v, rfl, hv, hb⟩
  refine WP.mono (digBody_ok hv hwb hmk hsep hR hM hW hb) fun t ⟨ti, tz⟩ => ?_
  simp only [eval, tz, Option.map_some]
  rcases Nat.lt_or_ge (v + 1) 6 with h | h
  · exact .inr ⟨by simp only [decide_eq_false (by omega : ¬v + 1 = 6), Bool.not_false],
      6 - (v + 1), by omega, v + 1, rfl, h, ti⟩
  · have h' : v + 1 = 6 := by omega
    exact .inl ⟨by simp only [h', decide_true, Bool.not_true], h' ▸ ti⟩

theorem dIxB_lt (b0 b1 b2 b3 : Bool) : dIxB b0 b1 b2 b3 < 8 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- The masks that `selCode` and `selSign` read, after the digits: part `j` of group `v`. -/
theorem DInv.mask {wb mk : Nat} {b : Nat → Bool} {s₀ s : State} (h : DInv wb mk b (s₀.gpr .rdi) s₀ s 6)
    (hmk : mk + 192 < 2 ^ 62) {v j : Nat} (hv : v < 6) (hj : j < 4) :
    MaskOk s (32 * v + (mk + 8 * j)) (eOf (Bg b v j)) ∧
      ∀ l < 4, (s.mem (s.gpr .rdi + BitVec.ofNat 64 (32 * v + (mk + 8 * j) + 7))).getLsbD l = Bg b v j l 3 := by
  have byte : ∀ k < 8, ∀ l < 8, (s.mem (s.gpr .rdi + BitVec.ofNat 64 (32 * v + (mk + 8 * j) + k))).getLsbD l =
      (mw b v j).getLsbD (8 * k + l) := fun k hk l hl => by
    rw [h.rdi, h.done v hv j hj k hk, BitVec.getLsbD_extractLsb']
    simp only [hl, decide_true, Bool.true_and]
  refine ⟨fun i hi hi' l hl => ?_, fun l hl => ?_⟩
  · rw [show 32 * v + (mk + 8 * j) + i - 1 = 32 * v + (mk + 8 * j) + (i - 1) by omega, byte _ (by omega) _ (by omega)]
    exact word_mask (fun l _ => dIxB_lt _ _ _ _) _ hi hi' hl
  · rw [byte 7 (by decide) l (by omega), show 8 * 7 + l = 56 + l by omega]
    exact word_sign _ _ hl

end Dig

end VG.Proof.Fe48.X86_64.P384Sel
