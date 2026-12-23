module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Sel
public import VerifiedGarbage.Proof.Fe48.X86_64.Joint
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Fe48.X86_64.FldS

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
(limbs in `[7U, 8U]`, value 0) at place `pB`. -/
theorem sign_hd {U : Nat} (hU : U < 2 ^ 58) {pB mk : Nat} (hpB : 32 ≤ pB) {s₀ u : State} {y : Fin m} {l : Nat} (hl : l < 4)
    (hu : (∀ r < 8, ∀ k < 4, qv u (v r) k =
        if (s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (mk + 7))).getLsbD k then qv s₀ (v r) k
        else s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (32 * (pB - 32) + 32 * r) + BitVec.ofNat 64 (8 * k)) 64 -
          qv s₀ (v r) k))
    (hy : HdS U 0 8 s₀ ⟨0, l, 1, 0⟩ y) (hb : HdS U 0 8 s₀ ⟨pB, l, 8, -7⟩ (0 : Fin m)) :
    HdS U 0 8 u ⟨0, l, 8, 0⟩
      (if (s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (mk + 7))).getLsbD l then y else -y) := by
  have yr : ∀ r < 8, pl 0 s₀ (0 + r) l = (qv s₀ (v r) l).toInt := fun r hr => by rw [Nat.zero_add, pl_regS s₀ (by omega)]
  have br : ∀ r < 8, pl 0 s₀ (pB + r) l =
      (s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (32 * (pB - 32) + 32 * r) + BitVec.ofNat 64 (8 * l)) 64).toInt :=
    fun r hr => by
      rw [pl_memS s₀ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 4; omega
  have ur : ∀ r < 8, pl 0 u (0 + r) l = (qv u (v r) l).toInt := fun r hr => by rw [Nat.zero_add, pl_regS u (by omega)]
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
      simp only at h1 h2
      rw [ur r hr, hu r hr l hl]; simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      rw [toInt_subS, ← br r hr, ← yr r hr]
      rw [← br r hr, ← yr r hr]; omega
    refine ⟨fun r hr => ?_, ?_⟩
    · rw [e r hr]
      have h1 := hy.bd r hr; have h2 := hb.bd r hr
      simp only at h1 h2 ⊢
      constructor <;> omega
    · rw [numL_congrS e]
      have hs : ∀ A B : Nat → Int, numL (fun r => A r - B r) 8 = numL A 8 - numL B 8 := fun A B => by
        simp only [numL8S]; omega
      rw [hs, VG.Proof.P256.X86_64.Ifma.ofI_sub, hb.val, hy.val]
      grind

end Hd

end VG.Proof.Fe48.X86_64.P384Sel
