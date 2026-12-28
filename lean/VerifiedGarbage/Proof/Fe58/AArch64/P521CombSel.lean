module

-- separate module: the selections' proofs, which a change to the columns or to what is proven of them does not check again

public import VerifiedGarbage.Proof.Fe58.AArch64.CombTable
public import VerifiedGarbage.Impl.Fe58.AArch64.P521Comb
public import VerifiedGarbage.Proof.Framework.Interleave
public import VerifiedGarbage.Proof.Framework.AArch64.InterleaveTable
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# The P-521 comb's selections (AArch64)

The parts of `Impl/Fe58/AArch64/P521Comb.lean` that read its table: a selection's start, nine of its entries with a
product or without (`stepS`, `scan`), and its end (`pick`).
-/

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.Fe58.AArch64.Comb

open VG VG.AArch64 VG.AArch64.Interleave VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Comb
open VG.Proof.Mont (off word ofs)
open Spec.Weierstrass VG.Proof.Weierstrass

variable {b : Wide}

theorem scal_mul : (mulC false).all (scal OP) = true := by decide +kernel

theorem vec_sel : sel9.all (vecOk .x30 1296) = true := by decide +kernel

/-! ## Entries of a table -/

/-- The pair of words `i` of entry `x`, once `e` entries are read. -/
def tq (E : Env) (τ : Addr) (x : BitVec 64) (e i : Nat) : BitVec 128 := if x.toNat < e then E.o.read (τ + BitVec.ofNat 64 (144 * x.toNat + 16 * i)) 16 else 0

/-- A selection after `e` entries. -/
structure Se (τ : Addr) (x : BitVec 64) (e : Nat) (m : M) : Prop where
  a : m.v .v24 = dup2 x
  c : m.v .v19 = dup2 (BitVec.ofNat 64 e)
  o : m.v .v20 = dup2 1
  q : ∀ i < 9, m.v (Q i) = tq m.e τ x e i

theorem sel1_ok {τ : Addr} {x : BitVec 64} {e t : Nat} {m : M} (H : Tn 9216 b m.e τ) (ht : t < 9) (he : e + 9 ≤ 64) (hn : m.g .x30 = τ + BitVec.ofNat 64 (144 * e)) (I : Se τ x (e + t) m) :
    T b (.block (([.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] : List Instr) ++
      ((List.range 9).flatMap fun i => [.ldrq .v17 .x30 (144 * t + 16 * i), .vop (.bsel .bit (Q i) .v17 .v18)]))) m fun m' => Se τ x (e + t + 1) m' ∧ Vs selV m m' := by
  have hj : x = BitVec.ofNat 64 (e + t) ↔ x.toNat = e + t := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e18 : VArr.d2.map2 (fun w x y => if x = y then BitVec.allOnes w else 0) (m.v .v19) (m.v .v24) = if x.toNat = e + t then BitVec.allOnes 128 else 0 := by
    rw [I.c, I.a, cmeq_dup2]
    exact ite_congr (propext (eq_comm.trans hj)) (fun _ => rfl) fun _ => rfl
  have e19 : VArr.d2.map2 (fun _ x y => x + y) (m.v .v19) (m.v .v20) = dup2 (BitVec.ofNat 64 (e + t + 1)) := by
    rw [I.c, I.o]
    simp only [VArr.map2, vdword_ofVDwords_0, vdword_ofVDwords_1, BitVec.ofNat_add]
    rfl
  let m1 := (m.setV .v18 (if x.toNat = e + t then BitVec.allOnes 128 else 0)).setV .v19 (dup2 (BitVec.ofNat 64 (e + t + 1)))
  refine T.app (T.run (m' := m1) ?_ ?_)
  · simp only [run, ex, VOp.eval, M.st, Option.map_some, Option.bind_some, e18]
    rw [show (m.setV .v18 (if x.toNat = e + t then BitVec.allOnes 128 else 0)).v .v19 = m.v .v19 from rfl, show (m.setV .v18 (if x.toNat = e + t then BitVec.allOnes 128 else 0)).v .v20 = m.v .v20 from rfl, e19]
  have k1 : Vs selV m m1 := (Vs.set ⟨rfl, rfl, rfl, fun _ _ => rfl⟩ (by decide) _).set (by decide) _
  refine T.mono (T.each (fun i m' => (∀ n < 9, m'.v (Q n) = tq m.e τ x (e + t + (if n < i then 1 else 0)) n) ∧ m'.v .v18 = m1.v .v18 ∧
    m'.v .v19 = m1.v .v19 ∧ m'.v .v20 = m1.v .v20 ∧ m'.v .v24 = m1.v .v24 ∧ Vs selV m m') (fun i hi m2 ⟨q2, a2, c2, o2, d2, k2⟩ => ?_)
    ⟨fun n hn => ?_, rfl, rfl, rfl, rfl, k1⟩) fun m2 ⟨q2, a2, c2, o2, d2, k2⟩ => ?_
  · have hq := Q_nq i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨y, hy⟩ : ∃ y, m.e.o.read (τ + BitVec.ofNat 64 (144 * e + (144 * t + 16 * i))) 16 = y := ⟨_, rfl⟩
    refine T.cons (m' := m2.setV .v17 y) ?_ (T.cons (m' := (m2.setV .v17 y).setV (Q i) (if x.toNat = e + t then y else m2.v (Q i))) ?_ (T.nil ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, ?_⟩))
    · rw [ldq_ok (τ := τ) (u := 144 * e) (by rw [k2.e]; exact H) (by rw [k2.g]; exact hn) (by omega) (by omega), k2.e, hy]
    · simp only [ex, VOp.eval, M.st, Option.map_some, M.setV, ite_true, hq.1, ite_false]
      rw [show (if VReg.v18 = VReg.v17 then y else m2.v .v18) = if x.toNat = e + t then BitVec.allOnes 128 else 0 from a2, bit_mask]
    · have en : ∀ r, r ≠ Q i → r ≠ .v17 → ((m2.setV .v17 y).setV (Q i) (if x.toNat = e + t then y else m2.v (Q i))).v r = m2.v r := fun r h1 h2 => (ite_eq_right h1).trans (ite_eq_right h2)
      by_cases e' : n = i
      · subst e'
        refine (ite_eq_left rfl).trans ?_
        rw [q2 n hi, ite_eq_right (Nat.lt_irrefl n), ite_eq_left (Nat.lt_succ_self n)]
        unfold tq
        by_cases hx' : x.toNat = e + t
        · rw [ite_eq_left hx', ite_eq_left (by omega), ← hy]
          exact congrArg (fun k => m.e.o.read (τ + BitVec.ofNat 64 k) 16) (by omega)
        · rw [ite_eq_right hx']
          exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
      · have h17 := Q_nq n hn
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h17
        rw [en _ (Q_ne n hn i hi e') h17.1, q2 n hn]
        exact congrArg (fun k => tq m.e τ x (e + t + k) n) (by split <;> split <;> omega)
    · exact ((M.vn _ _ (Ne.symm hq.2.1)).trans (M.vn _ _ (by decide))).trans a2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.1)).trans (M.vn _ _ (by decide))).trans c2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.2.1)).trans (M.vn _ _ (by decide))).trans o2
    · exact ((M.vn _ _ (Ne.symm hq.2.2.2.2.1)).trans (M.vn _ _ (by decide))).trans d2
    · exact (k2.set (by decide) _).set (Q_mem hi) _
  · have hq := Q_nq n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact ((ite_eq_right hq.2.2.1).trans (ite_eq_right hq.2.1)).trans (I.q n hn)
  · refine ⟨⟨d2.trans ?_, c2.trans (M.vs _ _ _), o2.trans ?_, fun i hi => ?_⟩, k2⟩
    · exact ((M.vn _ _ (by decide)).trans (M.vn _ _ (by decide))).trans I.a
    · exact ((M.vn _ _ (by decide)).trans (M.vn _ _ (by decide))).trans I.o
    · rw [q2 i hi, ite_eq_left hi, k2.e]

/-- Nine entries. -/
theorem sel9_ok {τ : Addr} {x : BitVec 64} {e : Nat} {m : M} (H : Tn 9216 b m.e τ) (he : e + 9 ≤ 64) (hn : m.g .x30 = τ + BitVec.ofNat 64 (144 * e)) (I : Se τ x e m) :
    T b (.block sel9) m fun m' => Se τ x (e + 9) m' ∧ Vs selV m m' :=
  T.each (fun t m' => Se τ x (e + t) m' ∧ Vs selV m m') (fun t ht m' ⟨I', k⟩ => T.mono (sel1_ok (by rw [k.e]; exact H) ht he (by rw [k.g]; exact hn) I') fun _ ⟨J, k'⟩ => ⟨J, k.trans k'⟩)
    ⟨I, rfl, rfl, rfl, fun _ _ => rfl⟩

/-! ## Steps that select -/

/-- A selection after `e` entries, and where the next one is. -/
structure Sp (b : Wide) (τ : Addr) (x : BitVec 64) (e : Nat) (m : M) : Prop where
  s : Se τ x e m
  p : (m.v .v29).extractLsb' (64 * 1) 64 = τ + BitVec.ofNat 64 (144 * e)
  H : Tn 9216 b m.e τ

theorem Sp.kv {τ : Addr} {x : BitVec 64} {e : Nat} {m m' : M} (h : Sp b τ x e m) (hv : m'.v = m.v) (he : m'.e = m.e) : Sp b τ x e m' := by
  obtain ⟨⟨a, c, o, q⟩, p, H⟩ := h
  exact ⟨⟨by rw [hv]; exact a, by rw [hv]; exact c, by rw [hv]; exact o, fun i hi => by rw [hv, he]; exact q i hi⟩, by rw [hv]; exact p, by rw [he]; exact H⟩

theorem ap_of {τ : Addr} {e u : Nat} {s : State} (H : Tn 9216 b (look b s).e τ) (h0 : (look b s).g .x0 = b.base) (ho : (look b s).g OP = b.base + BitVec.ofNat 64 u) (hu : u + 512 ≤ 2624)
    (he : e + 9 ≤ 64) (hn : (look b s).g .x30 = τ + BitVec.ofNat 64 (144 * e)) : Ap OP 1296 s := by
  have k (v : Nat) (hv : v < 2624) (t : Nat) (ht : t < 1296) : b.base + BitVec.ofNat 64 v ≠ s.gpr .x30 + BitVec.ofNat 64 t := fun c => by
    have a := H.ap (144 * e + t) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← hn] at a
    have a' : 2624 ≤ (s.gpr .x30 + BitVec.ofNat 64 t - b.base).toNat := Nat.le_trans (Nat.mul_le_mul_left 8 b.wide) a
    rw [← c, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at a'
    omega
  refine ⟨fun o ho t ht c => k o (by omega) t ht ?_, fun o ho' t ht c => k (u + o) (by omega) t ht ?_⟩
  · rw [← c]; exact congrArg (· + _) h0.symm
  · rw [← c, BitVec.ofNat_add, ← BitVec.add_assoc]; exact congrArg (· + _) ho.symm

theorem weave_t {τ : Addr} {e u : Nat} {m : M} (H : Tn 9216 b m.e τ) (h0 : m.g .x0 = b.base) (ho : m.g OP = b.base + BitVec.ofNat 64 u) (hu : u + 512 ≤ 2624)
    (he : e + 9 ≤ 64) (hn : m.g .x30 = τ + BitVec.ofNat 64 (144 * e)) {Q : M → Prop} (h : T b (.block (sel9 ++ mulC false)) m Q) :
    T b (.block (Impl.Weave.weave (mulC false) sel9)) m Q := fun s hs hm => by
  subst hm
  exact weave_ok scal_mul vec_sel (ap_of H h0 ho hu he hn) (h s hs rfl)

theorem num0 : num (fun _ => 0) = 0 := by simp only [num, sumN, Nat.zero_mul, Nat.add_zero]

/-- A product with nine entries' selection. -/
theorem mulS_ok {τ : Addr} {x : BitVec 64} {e u : Nat} (hu : Rng u) (hu' : 8 * u + 512 ≤ 2624) {a c : Nat → Nat} (ha : ∀ i < 9, a i < 2 ^ 61) (hc : ∀ i < 9, c i < 2 ^ 61)
    {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) {m : M} (h : Opd b u a c m) (I : Sp b τ x e m) (he : e + 9 ≤ 64) :
    T b mulS m fun m' => Res Z u (num a * num c) m' ∧ Sp b τ x (e + 9) m' ∧ Kv (.x30 :: mulR) (.v29 :: selV) (fun j => j < 36 ∨ u ≤ j ∧ j < u + 9) m m' := by
  refine T.callE fun n gn vn wn en => ?_
  have In := I.kv vn en
  have k0 : Kv [.x30, .x16, .x17] [] nW m n := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact gn r hr.1 hr.2.1 hr.2.2, fun _ _ => by rw [vn], fun i _ => by rw [wn]⟩
  rw [List.append_assoc]
  obtain ⟨n1, hn1⟩ : ∃ n1, (n.setV .v29 (setLane (n.v .v29) 64 0 (n.g .x30))).set .x30 ((setLane (n.v .v29) 64 0 (n.g .x30)).extractLsb' (64 * 1) 64) = n1 := ⟨_, rfl⟩
  refine T.app (T.cons (ins_ex (by decide)) (T.cons (m' := n1) (by rw [← hn1]; rfl) (T.nil ?_)))
  have p1 : n1.g .x30 = τ + BitVec.ofNat 64 (144 * e) := by rw [← hn1]; exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_right (by decide))).trans In.p
  have l1 : (n1.v .v29).extractLsb' (64 * 0) 64 = n.g .x30 := by rw [← hn1]; exact (ln29 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)
  have e1 : n1.e = m.e := by rw [← hn1]; exact en
  have k1 : Kv [.x30] [.v29] nW n n1 := by
    rw [← hn1]
    exact ⟨fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun _ _ => rfl⟩
  clear hn1
  have v1 : ∀ r, r ≠ .v29 → n1.v r = n.v r := fun r hr => k1.v r (by simp [hr])
  have S1 : Se τ x e n1 := ⟨(v1 _ (by decide)).trans In.s.a, (v1 _ (by decide)).trans In.s.c, (v1 _ (by decide)).trans In.s.o,
    fun i hi => by rw [v1 _ ((by decide : ∀ i < 9, Q i ≠ .v29) i hi), e1, ← en]; exact In.s.q i hi⟩
  have k1' : Kv [.x30, .x16, .x17] [.v29] nW m n1 := (k0.mono (by simp)).trans k1 (by decide) (by simp) fun _ h => h
  have H1 : Tn 9216 b n1.e τ := by rw [e1]; exact I.H
  have O1 : Opd b u a c n1 := ⟨fun i hi => by rw [k1'.g _ ((by decide : ∀ i < 9, A i ∉ [.x30, .x16, .x17]) i hi)]; exact h.a i hi,
    fun i hi => by rw [k1'.g _ ((by decide : ∀ i < 9, B i ∉ [.x30, .x16, .x17]) i hi)]; exact h.c i hi, (k1'.g _ (by decide)).trans h.x0, (k1'.g _ (by decide)).trans h.op, .inl rfl⟩
  refine T.app (weave_t (e := e) H1 O1.x0 O1.op hu' he p1 ?_)
  refine T.app (T.mono (sel9_ok H1 he p1 S1) fun n2 ⟨S2, k2⟩ => ?_)
  have O2 : Opd b u a c n2 := ⟨by rw [k2.g]; exact O1.a, by rw [k2.g]; exact O1.c, by rw [k2.g]; exact O1.x0, by rw [k2.g]; exact O1.op, .inl rfl⟩
  refine T.mono (T.env' (mulC_ok (e := fun _ => 0) hu ha hc hZ false O2 fun _ _ => rfl)) fun n3 ⟨⟨q3, k3⟩, e3⟩ => ?_
  have g3 : n3.g .x30 = τ + BitVec.ofNat 64 (144 * e) := (k3.g _ (by decide)).trans ((congrFun k2.g _).trans p1)
  have v29 : n3.v .v29 = n1.v .v29 := by rw [k3.v]; exact k2.v _ (by decide)
  obtain ⟨n4, hn4⟩ : ∃ n4, ((n3.set .x30 (n3.g .x30 + 1296#64)).setV .v29 (setLane (n3.v .v29) 64 1 (n3.g .x30 + 1296#64))).set .x30 ((setLane (n3.v .v29) 64 1 (n3.g .x30 + 1296#64)).extractLsb' (64 * 0) 64) = n4 := ⟨_, rfl⟩
  refine T.run (m' := n4) (by rw [← hn4]; rfl) ?_
  have p4 : (n4.v .v29).extractLsb' (64 * 1) 64 = τ + BitVec.ofNat 64 (144 * (e + 9)) := by
    rw [← hn4]
    refine ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)).trans ?_
    rw [g3, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
  have g4 : n4.g .x30 = n.g .x30 := by
    rw [← hn4]
    exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_right (by decide))).trans (by rw [v29]; exact l1)
  have k4 : Kv [.x30] [.v29] nW n3 n4 := by
    rw [← hn4]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun _ _ => rfl⟩
  have e4 : n4.e = n2.e := by rw [← hn4]; exact e3
  have w4 : n4.w = n3.w := funext fun i => k4.w i id
  clear hn4
  have v4 : ∀ r, r ≠ .v29 → n4.v r = n2.v r := fun r hr => (k4.v r (by simp [hr])).trans (by rw [k3.v])
  refine ⟨g4, ⟨fun i hi => ?_, ?_⟩, ⟨⟨(v4 _ (by decide)).trans S2.a, (v4 _ (by decide)).trans S2.c, (v4 _ (by decide)).trans S2.o,
    fun i hi => by rw [v4 _ ((by decide : ∀ i < 9, Q i ≠ .v29) i hi), e4]; exact S2.q i hi⟩, p4, by rw [e4, k2.e]; exact H1⟩, ?_⟩
  · rw [M.l, w4]; exact q3.lt i hi
  · rw [show n4.l u = n3.l u by unfold M.l; rw [w4]]
    obtain ⟨K, K', q⟩ := q3.eq
    exact ⟨K, K', by rw [q, num0]; exact congrArg (· + _) (Nat.add_zero _)⟩
  · have k12 : Kv [.x30, .x16, .x17] (.v29 :: selV) nW m n2 := (k1'.mono (by simp)).trans ⟨fun _ _ => by rw [k2.g], k2.v, fun _ _ => by rw [k2.w]⟩ (rs' := []) (by simp) (fun _ h => .tail _ h) fun _ h => h
    exact ((k12.mono' (by decide) fun _ h => absurd h id).trans (k3.kv []) (by decide) (by simp) fun _ h => h).trans k4 (by decide) (by simp) fun _ h => absurd h id

variable {p : Nat} [NeZero p]

abbrev spV : List VReg := .v29 :: selV

/-- A step with nine entries' selection. -/
theorem stepS_ok {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) (hp : Z = 2 * p) {τ : Addr} {x : BitVec 64} {k : Nat} (hk : k + 9 ≤ 64) {E : Nat → Fin p} {V : List Nat} {m : M} (c : Cx b m)
    (hV : Sv E V m) (I : Sp b τ x k m) {o : Nat} {e f : Fo} (hs : okS ⟨o, e, some f, .no⟩ = true) (ho' : o < 28) (hr : ∀ n ∈ rdS ⟨o, e, some f, .no⟩, n ∈ V) :
    T b (stepS ⟨o, e, some f, .no⟩) m fun m' => Sv (upd E o (Step.ev E ⟨o, e, some f, .no⟩)) (o :: V) m' ∧ Sp b τ x (k + 9) m' ∧ Kv stepR spV (wrS o) m m' := by
  have rd : ∀ n ∈ rdS ⟨o, e, some f, .no⟩, okN n = true ∧ ∀ i < 9, m.sl n i < lm n := fun n hn => ⟨hV.ok n (hr n hn), hV.lt n (hr n hn)⟩
  refine T.seq (T.mono (T.env' (pre_ok c.x0 hs rd)) fun m₁ ⟨h, e1⟩ => ?_)
  simp only [okS, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨ho, h14⟩, he⟩, hf⟩, -⟩ := hs
  have re : ∀ n ∈ rdF e, n ∈ rdS ⟨o, e, some f, .no⟩ := fun n hn => List.mem_append_left _ (List.mem_append_left _ hn)
  have rf : ∀ n ∈ rdF f, n ∈ rdS ⟨o, e, some f, .no⟩ := fun n hn => List.mem_append_left _ (List.mem_append_right _ hn)
  have Ee : el p (limF m.sl e) = Fo.ev E e := (el_form hZ hp he fun n hn => (rd n (re n hn)).2).trans (evF hV fun n hn => hr n (re n hn))
  have Ef : el p (limF m.sl f) = Fo.ev E f := (el_form hZ hp hf fun n hn => (rd n (rf n hn)).2).trans (evF hV fun n hn => hr n (rf n hn))
  refine T.mono (mulS_ok (okN_rng ho) (by omega) (limF_lt he fun n hn => (rd n (re n hn)).2) (limF_lt hf fun n hn => (rd n (rf n hn)).2) hZ
    ⟨h.a, h.f f rfl, (h.kp.g _ (by decide)).trans c.x0, h.op, .inl rfl⟩ (I.kv h.kp.v e1) hk) fun m₂ ⟨q, I2, k2⟩ => ?_
  have k1 : Kv stepR spV (wrS o) m m₁ := (h.kp.kv spV).mono' (by decide) fun _ h => .inr (.inl h)
  have kk : Kv stepR spV (wrS o) m m₂ := k1.trans k2 (by decide) (fun _ h => h) fun j hj => hj.elim .inl fun h => .inr (.inr h)
  refine ⟨hV.out hp ho h14 q kk.w ?_, I2, kk⟩
  rw [fm]
  exact (congr (congrArg HMul.hMul Ee) Ef).trans (add_0 _).symm

variable {C : Curve}

/-! ## An entry's selection -/

/-- Table `j`. -/
abbrev tau (E : Env) (j : Nat) : Addr := E.sy "VG_P521_COMB" + BitVec.ofNat 64 (9216 * j)

theorem tau_eq (E : Env) (cb : Nat) : BitVec.ofNat 64 cb * 9216#64 + E.sy "VG_P521_COMB" = tau E cb := by
  rw [BitVec.add_comm]
  refine congrArg (E.sy "VG_P521_COMB" + ·) (BitVec.eq_of_toNat_eq ?_)
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

/-- The first entry. -/
theorem start_ok {m : M} {τ : Addr} {x : BitVec 64} (H : Tn 9216 b m.e τ) (hT : m.g T0 = τ) (hx : m.g (B 1) = x) :
    T b (.block start) m fun m' => Sp b τ x 1 m' ∧ Kv [T0, T1] (.v24 :: spV) nW m m' := by
  unfold start
  rw [List.append_assoc]
  have hzx : x.toNat < 1 ↔ 0#64 = x := by rw [← BitVec.toNat_inj]; simp only [BitVec.toNat_ofNat]; omega
  have e18 : VArr.d2.map2 (fun w x y => if x = y then BitVec.allOnes w else 0) 0 (dup2 x) = if x.toNat < 1 then BitVec.allOnes 128 else 0 :=
    (congrArg (VArr.d2.map2 _ · _) (by decide : (0 : BitVec 128) = dup2 0)).trans ((cmeq_dup2 0 x).trans (ite_congr (propext hzx.symm) (fun _ => rfl) fun _ => rfl))
  obtain ⟨m1, hm⟩ : ∃ m1, (((((m.set T1 1#64).setV .v24 (dup2 x)).setV .v20 (dup2 1)).setV .v19 0).setV .v18 (if x.toNat < 1 then BitVec.allOnes 128 else 0)).setV .v19 (dup2 1) = m1 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m1) ?_ ?_)
  · rw [← hm, ← e18, ← hx]; rfl
  have k1 : Kv [T0, T1] (.v24 :: spV) nW m m1 := by
    rw [← hm]
    refine ⟨fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun r hr => ?_, fun _ _ => rfl⟩
    simp only [List.cons_append, List.mem_cons, not_or] at hr
    simp only [M.setV, hr.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, ite_false]
    rfl
  have t1 : m1.g T0 = τ + BitVec.ofNat 64 0 := by rw [← hm, ← hT]; exact (BitVec.add_zero _).symm
  have a1 : m1.v .v24 = dup2 x := by rw [← hm]; rfl
  have b1 : m1.v .v20 = dup2 1 := by rw [← hm]; rfl
  have c1 : m1.v .v19 = dup2 1 := by rw [← hm]; rfl
  have d1 : m1.v .v18 = if x.toNat < 1 then BitVec.allOnes 128 else 0 := by rw [← hm]; rfl
  have e1 : m1.e = m.e := by rw [← hm]; rfl
  clear hm
  refine T.app (T.mono (T.each (fun i m' => (∀ n < i, m'.v (Q n) = tq m.e τ x 1 n) ∧ (∀ r, (∀ n < 9, r ≠ Q n) → m'.v r = m1.v r) ∧ m'.g = m1.g ∧ m'.w = m1.w ∧ m'.e = m.e)
    (fun i hi m2 ⟨q2, v2, g2, w2, e2⟩ => ?_) ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl, rfl, e1⟩) fun m2 ⟨q2, v2, g2, w2, e2⟩ => ?_)
  · have hq := Q_nq i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    refine T.cons (ldq_ok (τ := τ) (u := 0) (by rw [e2]; exact H) (by rw [g2]; exact t1) (by omega) (by omega) _)
      (T.cons (m' := (m2.setV (Q i) (m2.e.o.read (τ + BitVec.ofNat 64 (0 + 16 * i)) 16)).setV (Q i) (tq m.e τ x 1 i)) ?_ (T.nil ⟨fun n hn => ?_, fun r hr => ?_, g2, w2, e2⟩))
    · have e : m2.v .v18 = if x.toNat < 1 then BitVec.allOnes 128 else 0 := (v2 _ fun n hn e => (by decide : ∀ n < 9, VReg.v18 ≠ Q n) n hn e).trans d1
      simp only [ex, VOp.eval, M.st, M.vs, M.vn _ _ (Ne.symm hq.2.1), e, Option.map_some, Option.some.injEq]
      refine congrArg (M.setV _ _) ?_
      unfold tq
      by_cases h : x.toNat < 1
      · rw [ite_eq_left h, ite_eq_left h, e2, show x.toNat = 0 by omega]
        exact BitVec.and_allOnes
      · rw [ite_eq_right h, ite_eq_right h]
        exact BitVec.and_zero
    · by_cases h : n = i
      · subst h; exact M.vs _ _ _
      · exact ((M.vn _ _ (Q_ne n (by omega) i hi h)).trans (M.vn _ _ (Q_ne n (by omega) i hi h))).trans (q2 n (by omega))
    · exact ((M.vn _ _ (hr i hi)).trans (M.vn _ _ (hr i hi))).trans (v2 r hr)
  · have qn : ∀ r, r ∈ [VReg.v24, .v20, .v19] → ∀ n < 9, r ≠ Q n := by decide
    have g0 : m2.g T0 + 144#64 = τ + BitVec.ofNat 64 (144 * 1) := by rw [g2, t1]; exact congrArg (· + _) (BitVec.add_zero _)
    refine T.run (m' := (m2.set T0 (m2.g T0 + 144#64)).setV .v29 (setLane (m2.v .v29) 64 1 (m2.g T0 + 144#64))) rfl
      ⟨⟨⟨((M.vn _ _ (by decide)).trans (v2 _ (qn _ (by decide)))).trans a1, ((M.vn _ _ (by decide)).trans (v2 _ (qn _ (by decide)))).trans c1,
        ((M.vn _ _ (by decide)).trans (v2 _ (qn _ (by decide)))).trans b1, fun i hi => ((M.vn _ _ ((by decide : ∀ i < 9, Q i ≠ .v29) i hi)).trans (q2 i hi)).trans (by rw [← e2]; rfl)⟩,
        (congrArg (BitVec.extractLsb' (64 * 1) 64) (M.vs _ _ _)).trans ((ln29 _ _ (by decide) (by decide)).trans ((ite_eq_left rfl).trans g0)), by rw [← e2] at H; exact H⟩, ?_⟩
    refine k1.trans (rs' := [T0]) (vs' := spV) (W' := nW) ⟨fun r hr => ?_, fun r hr => ?_, fun _ _ => by show m2.w _ = _; rw [w2]⟩ (by decide) (fun _ h => .tail _ h) fun _ h => h
    · exact (ite_eq_right fun e => hr (by rw [e]; decide)).trans (by rw [g2])
    · exact (M.vn _ _ fun e => hr (by rw [e]; decide)).trans (v2 r fun n hn e => hr (by rw [e]; exact .tail _ (Q_mem hn)))

/-- The number at `u` in the table, in nine limbs of 58 bits. -/
abbrev tw (C : Curve) (E : Env) (τ : Addr) (u : Nat) : Fe C := Fin.ofNat C.p (num fun i => (E.o.readW (τ + BitVec.ofNat 64 (u + 8 * i)) 64).toNat)

/-- The table's words at `τ` are limbs, of 58 bits. -/
def Lt (E : Env) (τ : Addr) : Prop := ∀ e < 64, ∀ i < 18, (E.o.readW (τ + BitVec.ofNat 64 (144 * e + 8 * i)) 64).toNat < 2 ^ 58

theorem tq_w {E : Env} {τ : Addr} {x : BitVec 64} {e i : Nat} (h : x.toNat < e) :
    vdword (tq E τ x e i) 0 = E.o.readW (τ + BitVec.ofNat 64 (144 * x.toNat + 8 * (2 * i))) 64 ∧
    vdword (tq E τ x e i) 1 = E.o.readW (τ + BitVec.ofNat 64 (144 * x.toNat + 8 * (2 * i + 1))) 64 := by
  unfold tq
  rw [ite_eq_left h, read16_dwords, vdword_ofVDwords_0, vdword_ofVDwords_1, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨by rw [← Nat.mul_assoc], by rw [Nat.mul_add 8, ← Nat.mul_assoc, ← Nat.add_assoc]⟩

/-! ## An entry's end -/

/-- A pair's words in the registers of the selection. -/
def qw (m : M) (i : Nat) : BitVec 64 := vdword (m.v (Q (i / 2))) (i % 2)

/-- The count with `n` selections started. -/
abbrev cn (n : Nat) : BitVec 64 := 77#64 - BitVec.ofNat 64 n

theorem cn_addr : ∀ n < 81, 2552#64 - cn n <<< 3 = BitVec.ofNat 64 (8 * (242 + n)) := by decide +kernel
theorem cn_slot : ∀ n < 81, ((0#64 - cn n) &&& 3#64) <<< 7 + ((0#64 - cn n) &&& 3#64) <<< 4 + 1080#64 = BitVec.ofNat 64 (8 * (135 + 18 * ((n + 3) % 4))) := by decide +kernel
theorem cn_tab : ∀ n < 81, (0#64 - (cn n - 1#64)) &&& 3#64 = BitVec.ofNat 64 (n % 4) := by decide +kernel
theorem cn_next (n : Nat) : cn n - 1#64 = cn (n + 1) := by
  show 77#64 - BitVec.ofNat 64 n - 1#64 = 77#64 - BitVec.ofNat 64 (n + 1)
  rw [BitVec.ofNat_add, BitVec.sub_sub]
theorem dbm1 : decodeBitMask 1 0 1 = 3#64 := by decide
theorem dbm5 : decodeBitMask 1 0 5 = 63#64 := by decide

theorem pickA_ok {m : M} (h0 : m.g .x0 = b.base) {n : Nat} (hn : n < 81) (hl : m.ln 0 = cn n) :
    T b (.block pickA) m fun m' => m'.g (B 0) = m.w (242 + n) ∧ m'.g (B 1) = m.w (243 + n) ∧ m'.g T1 = cn n ∧
      m'.g OP = b.base + BitVec.ofNat 64 (8 * (135 + 18 * ((n + 3) % 4))) ∧ Kp [T0, T1, OP, B 0, B 1, B 2, B 3] nW m m' := by
  obtain ⟨m1, h1⟩ : ∃ m1, (((m.set T1 (m.ln 0)).set (B 0) (m.ln 0 <<< 3)).set (B 0) (m.g .x0 - m.ln 0 <<< 3)).set (B 0) (m.g .x0 - m.ln 0 <<< 3 + 2552#64) = m1 := ⟨_, rfl⟩
  have a1 : m1.g (B 0) = b.base + BitVec.ofNat 64 (8 * (242 + n)) := by
    rw [← h1]
    show m.g .x0 - m.ln 0 <<< 3 + 2552#64 = _
    rw [h0, hl, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-_), ← BitVec.sub_eq_add_neg, cn_addr n hn]
  have t1 : m1.g T1 = cn n := by rw [← h1]; exact hl
  have k1 : Kp [T0, T1, OP, B 0, B 1, B 2, B 3] nW m m1 := by
    rw [← h1]
    refine ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false]
  unfold pickA
  refine T.cons (m' := m.set T1 (m.ln 0)) rfl (T.cons (m' := (m.set T1 (m.ln 0)).set (B 0) (m.ln 0 <<< 3)) rfl
    (T.cons (m' := ((m.set T1 (m.ln 0)).set (B 0) (m.ln 0 <<< 3)).set (B 0) (m.g .x0 - m.ln 0 <<< 3)) rfl (T.cons (m' := m1) (by rw [← h1]; rfl) ?_)))
  clear h1
  obtain ⟨m2, h2⟩ : ∃ m2, (m1.set (B 0) (m1.w (242 + n))).set (B 1) (m1.w (243 + n)) = m2 := ⟨_, rfl⟩
  have x2 : m2.g .x0 = b.base := by rw [← h2]; exact (k1.g _ (by decide)).trans h0
  have t2 : m2.g T1 = cn n := by rw [← h2]; exact t1
  let s := (0#64 - m2.g T1) &&& decodeBitMask 1 0 1
  let m3 := (((((m2.set T0 0#64).set T0 (0#64 - m2.g T1)).set T0 s).set (B 2) (s <<< 7)).set (B 3) (s <<< 4)).set (B 2) (s <<< 7 + s <<< 4)
  let m4 := (m3.set OP (m2.g .x0 + (s <<< 7 + s <<< 4))).set OP (m2.g .x0 + (s <<< 7 + s <<< 4) + 1080#64)
  refine T.cons (m' := m2) ?_ (T.run (m' := m4) rfl ⟨?_, ?_, t2, ?_, ?_⟩)
  · simp only [ex, ix_atA (o := 0) a1 0 rfl (by omega), ix_atA (o := 0 + 8) a1 1 rfl (by omega), ← h2]
    rw [ite_eq_left (by decide), show 242 + n + 1 = 243 + n by omega]
    rfl
  · show m2.g (B 0) = _; rw [← h2]; exact k1.w _ id
  · show m2.g (B 1) = _; rw [← h2]; exact k1.w _ id
  · show m2.g .x0 + (s <<< 7 + s <<< 4) + 1080#64 = _
    rw [x2, BitVec.add_assoc]
    refine congrArg (b.base + ·) ?_
    rw [← cn_slot n hn]
    simp only [s, t2, dbm1]
  · refine k1.trans (rs' := [T0, T1, OP, B 0, B 1, B 2, B 3]) (W' := nW) ⟨fun r hr => ?_, by show m2.v = _; rw [← h2]; rfl, fun j _ => by show m2.w j = _; rw [← h2]; rfl⟩ (fun _ h => h) fun _ h => h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [m4, m3, ← h2, M.set, hr, ite_false]

/-- The entry's numbers `x` and `y` as words, `y` negated unless `s` is zero, at the word `u`. -/
structure Put (u : Nat) (s : BitVec 64) (q : Nat → BitVec 64) (m' : M) : Prop where
  x : ∀ i < 9, m'.w (u + i) = q i
  y : ∀ i < 9, m'.w (u + 9 + i) = if s = 0 then q (9 + i) else BitVec.ofNat 64 (bi 1 i) - q (9 + i)

abbrev pbR : List Reg := [B 0, B 2, AL, AH] ++ XR A

theorem pickB_ok {m : M} {u : Nat} (hu : u + 18 ≤ 328) (hp : m.g OP = b.base + BitVec.ofNat 64 (8 * u)) :
    T b (.block pickB) m fun m' => Put u (m.g (B 0) >>> 7) (qw m) m' ∧ Kp pbR (fun j => u ≤ j ∧ j < u + 18) m m' := by
  unfold pickB
  refine T.app (T.mono (T.eachI (fun i m' => m'.g = m.g ∧ m'.v = m.v ∧ (∀ j, ¬ (u ≤ j ∧ j < u + 18) → m'.w j = m.w j) ∧
      (∀ n < 2 * i, m'.w (u + n) = qw m n))
    (fun i hi m' ⟨g, v, w, q⟩ => ⟨(m'.put (u + 2 * i) (vdword (m'.v (Q i)) 0)).put (u + (2 * i + 1)) (vdword (m'.v (Q i)) 1), ?_, g, v, fun j hj => ?_, fun n hn => ?_⟩)
    ⟨rfl, rfl, fun j _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun m1 ⟨g1, v1, w1, q1⟩ => ?_)
  · have t := (congrFun g OP).trans hp
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_atA (o := 16 * i) t (2 * i) (by omega) (by omega), ix_atA (o := 16 * i + 8) t (2 * i + 1) (by omega) (by omega)]
  · exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (w j hj))
  · rw [v]
    by_cases h1 : n = 2 * i + 1
    · subst h1
      refine (ite_eq_left rfl).trans ?_
      rw [qw, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]
    · refine (ite_eq_right (by omega)).trans ?_
      by_cases h2 : n = 2 * i
      · subst h2
        refine (ite_eq_left rfl).trans ?_
        rw [qw, show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega]
      · exact (ite_eq_right (by omega)).trans (q n (by omega))
  have p1 : m1.g OP = b.base + BitVec.ofNat 64 (8 * u) := (congrFun g1 OP).trans hp
  refine T.app (T.mono (ld9_ok xA.inj (n := OP) (by decide) p1 (k := 9) rfl (by have := b.wide; omega)) fun m2 ⟨a2, k2⟩ => ?_)
  let m3 := (((m2.set AL (~~~1#64)).set AL ((~~~1#64 &&& 0xFFFFFFFFFFFF) ||| 1023#64 <<< 48)).set AH (~~~0#64)).set AH ((~~~0#64 &&& 0xFFFFFFFFFFFF) ||| 1023#64 <<< 48)
  refine T.app (T.run (m' := m3) rfl ?_)
  have b3 : ∀ i, m3.g (biasR i) = BitVec.ofNat 64 (bi 1 i) := fun i => by
    unfold biasR bi
    split <;> rfl
  have k3 : Kp [AL, AH] nW m2 m3 := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [m3, M.set, hr, ite_false], rfl, fun _ _ => rfl⟩
  clear_value m3
  let s := m3.g (B 0) >>> 7
  let m4 := ((m3.set (B 0) s).set (B 2) 0#64).awc (B 0) 0#64 (~~~s) true
  refine T.app (T.run (m' := m4) rfl ?_)
  have es : s = m.g (B 0) >>> 7 := by
    simp only [s]; rw [k3.g _ (by decide), k2.g _ (by decide), g1]
  have c4 : m4.c = decide (s = 0) := by
    show decide (2 ^ 64 ≤ (0#64).toNat + (~~~s).toNat + true.toNat) = _
    refine decide_eq_decide.mpr ?_
    rw [← BitVec.toNat_inj, BitVec.toNat_not]
    have := s.isLt
    simp only [BitVec.toNat_ofNat, Bool.toNat_true, Nat.zero_mod, show (0 : BitVec 64).toNat = 0 from rfl]
    omega
  have k4 : Kp [B 0, B 2] nW m3 m4 := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [m4, M.awc, M.set, hr, ite_false], rfl, fun _ _ => rfl⟩
  clear_value m4
  have a4 (j : Nat) (hj : j < 9) : m4.g (A j) = qw m (9 + j) := by
    rw [k4.g _ ((by decide : ∀ j < 9, A j ∉ [B 0, B 2]) j hj), k3.g _ ((by decide : ∀ j < 9, A j ∉ [AL, AH]) j hj), a2 j hj, Nat.add_assoc, q1 _ (by omega)]
  have b4 (j : Nat) : m4.g (biasR j) = BitVec.ofNat 64 (bi 1 j) := by
    rw [k4.g _ (by unfold biasR; split <;> decide), b3]
  let v (j : Nat) : BitVec 64 := if s = 0 then qw m (9 + j) else BitVec.ofNat 64 (bi 1 j) - qw m (9 + j)
  refine T.app (T.mono (T.each (fun i m' => (∀ j < 9, m'.g (A j) = if j < i then v j else qw m (9 + j)) ∧ m'.c = m4.c ∧ Kp (B 2 :: XR A) nW m4 m')
    (fun i hi m5 ⟨a5, c5, k5⟩ => ?_) ⟨fun j hj => by rw [ite_eq_right (Nat.not_lt_zero j)]; exact a4 j hj, rfl, Kp.refl _ _ _⟩) fun m5 ⟨a5, _, k5⟩ => ?_)
  · refine T.run rfl ⟨fun j hj => ?_, c5, ?_⟩
    · simp only [M.set, ite_true, (by decide : ∀ i < 9, A i ≠ B 2) i hi, ite_false, c5, c4]
      by_cases h : j = i
      · subst h
        rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self j), a5 j hj, ite_eq_right (Nat.lt_irrefl j),
          k5.g _ ((by decide : ∀ j < 9, biasR j ∉ (B 2 :: XR A)) j hj), b4]
        simp only [v, decide_eq_true_eq]
      · rw [ite_eq_right (A_ne hj hi h), ite_eq_right ((by decide : ∀ i < 9, A i ≠ B 2) j hj), a5 j hj]
        exact ite_congr (propext ⟨fun h => by omega, fun h => by omega⟩) (fun _ => rfl) fun _ => rfl
    · exact (k5.trans (kp_set _ _ _) (fun r hr => List.mem_singleton.mp hr ▸ by decide) fun _ h => h).trans (kp_set _ _ _) (fun r hr => List.mem_singleton.mp hr ▸ List.mem_cons_of_mem _ (mem_XR hi)) fun _ h => h
  · have p5 : m5.g OP = b.base + BitVec.ofNat 64 (8 * u) := by rw [k5.g _ (by decide), k4.g _ (by decide), k3.g _ (by decide), k2.g _ (by decide), p1]
    refine T.mono (st9_ok p5 (k := 9) rfl (by have := b.wide; omega)) fun m6 ⟨a6, k6⟩ => ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
    · rw [k6.w _ (by omega), k5.w _ id, k4.w _ id, k3.w _ id, k2.w _ id, q1 i (by omega)]
    · rw [a6 i hi, a5 i hi, ite_eq_left hi, ← es]
    · have k1 : Kp pbR (fun j => u ≤ j ∧ j < u + 18) m m1 := ⟨fun _ _ => by rw [g1], v1, w1⟩
      exact ((((k1.trans k2 (by decide) fun _ h => absurd h id).trans k3 (by decide) fun _ h => absurd h id).trans k4 (by decide) fun _ h => absurd h id).trans k5 (by decide) fun _ h => absurd h id).trans k6 (by simp) (by omega)

theorem pickC_ok {m : M} {n : Nat} (hn : n < 81) (h1 : m.g T1 = cn n) :
    T b (.block pickC) m fun m' => m'.g T0 = tau m.e (n % 4) ∧ m'.g (B 1) = m.g (B 1) &&& 63#64 ∧ m'.ln 0 = cn (n + 1) ∧ m'.ln 1 = m.ln 1 ∧
      Kv [T0, T1, B 1] [.v30] nW m m' := by
  unfold pickC
  let c := m.g T1 - 1#64
  let m1 := (m.set T1 c).setV .v30 (setLane (m.v .v30) 64 0 c)
  let s := (0#64 - c) &&& decodeBitMask 1 0 1
  let m2 := ((((((m1.set T0 0#64).set T0 (0#64 - c)).set T0 s).set T1 9216#64).set T0 (s * 9216#64)).set T1 (m.e.sy "VG_P521_COMB")).set T0 (s * 9216#64 + m.e.sy "VG_P521_COMB")
  have hc : c = cn (n + 1) := by simp only [c]; rw [h1, cn_next]
  refine T.cons (m' := m.set T1 c) rfl (T.cons (m' := m1) (ins_ex (by decide)) (T.run (m' := m2.set (B 1) (m.g (B 1) &&& decodeBitMask 1 0 5)) rfl ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩))
  · show s * 9216#64 + m.e.sy "VG_P521_COMB" = _
    simp only [s, c]
    rw [h1, dbm1, cn_tab n hn, tau_eq]
  · show m.g (B 1) &&& decodeBitMask 1 0 5 = _
    rw [dbm5]
  · exact ((ln_set (m.set T1 c) (i := 0) (j := 0) (by decide) (by decide) c).trans (ite_eq_left rfl)).trans hc
  · exact (ln_set (m.set T1 c) (i := 0) (j := 1) (by decide) (by decide) c).trans (ite_eq_right (by decide))
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [m2, m1, M.set, M.setV, hr, ite_false]
  · intro r hr
    exact M.vn _ _ fun e => hr (by rw [e]; decide)

/-- What the selections need of the tables: that they can be read, away from the area; that their numbers have limbs of
58 bits; and that no `y` has the modulus's limb 0. -/
structure Tg (b : Wide) (E : Env) : Prop where
  tn : ∀ j < 4, Tn 9216 b E (tau E j)
  lt : ∀ j < 4, Lt E (tau E j)
  ne : ∀ j < 4, ∀ e < 64, (E.o.readW (tau E j + BitVec.ofNat 64 (144 * e + 72)) 64).toNat < 2 ^ 58 - 1

/-- With `n` selections started, `e` entries read in the last one, for the digits' words `W`. -/
structure Sl (b : Wide) (W : Nat → BitVec 64) (n e : Nat) (m : M) : Prop where
  c : m.ln 0 = cn n
  w : ∀ j, 243 ≤ j → j < 325 → m.w j = W j
  s : 1 ≤ n → Sp b (tau m.e ((n + 3) % 4)) (W (242 + n) &&& 63#64) e m

/-- The entry that the word `w` of a digit selects from the table at `τ`. -/
def entV (C : Curve) (E : Env) (τ : Addr) (w : BitVec 64) : Fe C × Fe C :=
  (tw C E τ (144 * (w &&& 63#64).toNat), if w >>> 7 = 0 then tw C E τ (144 * (w &&& 63#64).toNat + 72) else -tw C E τ (144 * (w &&& 63#64).toNat + 72))

theorem num_bi1 : num (bi 1) = 2 ^ 522 - 2 := by decide +kernel

theorem el_neg (H : Crv C) {y l : Nat → Nat} (h : ∀ i < 9, l i + y i = bi 1 i) : el C.p l = -el C.p y := by
  have e : num l + num y = 2 * C.p := by
    rw [← num_add, num_congr h, num_bi1]
    have := H.z
    omega
  have e' : el C.p l + el C.p y = 0 := by
    refine (fa _ _).symm.trans ?_
    rw [e]
    exact Fin.ext (Nat.mul_mod_left _ _)
  grind

/-- A slot holds `x`, with limbs of 59 bits. -/
abbrev Hs (C : Curve) (m : M) (n : Nat) (x : Fe C) : Prop := ev C.p m n = x ∧ ∀ i < 9, m.sl n i < 2 ^ 59

theorem put_ok (H : Crv C) {τ : Addr} {w : BitVec 64} {k : Nat} {m m' : M} (hL : Lt m.e τ)
    (hN : ∀ e < 64, (m.e.o.readW (τ + BitVec.ofNat 64 (144 * e + 72)) 64).toNat < 2 ^ 58 - 1)
    (hq : ∀ i < 9, m.v (Q i) = tq m.e τ (w &&& 63#64) 64 i) (P : Put (135 + 18 * k) (w >>> 7) (qw m) m') :
    Hs C m' (15 + 2 * k) (entV C m.e τ w).1 ∧ Hs C m' (16 + 2 * k) (entV C m.e τ w).2 := by
  have hx : (w &&& 63#64).toNat < 64 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  unfold entV
  generalize w &&& 63#64 = x at *
  have q1 (i : Nat) (hi : i < 18) : qw m i = m.e.o.readW (τ + BitVec.ofNat 64 (144 * x.toNat + 8 * i)) 64 := by
    unfold qw
    rw [hq _ (by omega)]
    have t := tq_w (E := m.e) (τ := τ) (x := x) (e := 64) (i := i / 2) hx
    by_cases h2 : i % 2 = 0
    · rw [h2, t.1, show 2 * (i / 2) = i by omega]
    · rw [show i % 2 = 1 by omega, t.2, show 2 * (i / 2) + 1 = i by omega]
  have q2 (i : Nat) (hi : i < 9) : qw m (9 + i) = m.e.o.readW (τ + BitVec.ofNat 64 (144 * x.toNat + 72 + 8 * i)) 64 := by
    rw [q1 _ (by omega), Nat.mul_add, ← Nat.add_assoc]
  have sx (i : Nat) (hi : i < 9) : m'.sl (15 + 2 * k) i = (qw m i).toNat :=
    congrArg BitVec.toNat ((congrArg m'.w (by omega)).trans (P.x i hi))
  have sy (i : Nat) (hi : i < 9) : m'.sl (16 + 2 * k) i = (if w >>> 7 = 0 then qw m (9 + i) else BitVec.ofNat 64 (bi 1 i) - qw m (9 + i)).toNat :=
    congrArg BitVec.toNat ((congrArg m'.w (by omega)).trans (P.y i hi))
  have ly (i : Nat) (hi : i < 9) : (qw m (9 + i)).toNat ≤ bi 1 i := by
    have l := hL x.toNat hx (9 + i) (by omega)
    rw [← q1 _ (by omega)] at l
    have b : bi 1 0 = 2 ^ 58 - 2 := by decide
    by_cases h : i = 0
    · subst h
      rw [b, q2 0 (by decide), show 144 * x.toNat + 72 + 8 * 0 = 144 * x.toNat + 72 by omega]
      have := hN x.toNat hx
      omega
    · rw [show bi 1 i = 2 ^ 58 - 1 by simp only [bi, h, ite_false, Nat.one_mul]]
      omega
  have bl (i : Nat) : bi 1 i < 2 ^ 58 := by unfold bi; split <;> omega
  refine ⟨⟨congrArg (Fin.ofNat C.p) (num_congr fun i hi => (sx i hi).trans (congrArg BitVec.toNat (q1 i (by omega)))), fun i hi => ?_⟩, ?_, fun i hi => ?_⟩
  · rw [sx i hi, q1 i (by omega)]
    exact Nat.lt_trans (hL _ hx i (by omega)) (by decide)
  · have ey : tw C m.e τ (144 * x.toNat + 72) = el C.p fun i => (qw m (9 + i)).toNat :=
      congrArg (Fin.ofNat C.p) (num_congr fun i hi => congrArg BitVec.toNat (q2 i hi).symm)
    rw [ey]
    by_cases h : w >>> 7 = 0
    · rw [ite_eq_left h]
      exact congrArg (Fin.ofNat C.p) (num_congr fun i hi => by rw [sy i hi, ite_eq_left h])
    · rw [ite_eq_right h]
      refine el_neg H fun i hi => ?_
      rw [sy i hi, ite_eq_right h, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := ly i hi; have := bl i
      omega
  · rw [sy i hi]
    have := ly i hi; have := bl i
    split
    · omega
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega

abbrev itV : List VReg := .v30 :: .v24 :: spV

theorem pick_ok (H : Crv C) {m : M} (cx : Cx b m) (t : Tg b m.e) {W : Nat → BitVec 64} {n e : Nat} (hn : n < 81) (I : Sl b W n e m) :
    T b Comb.pick m fun m' => Sl b W (n + 1) 1 m' ∧
      (1 ≤ n → e = 64 → Hs C m' (15 + 2 * ((n + 3) % 4)) (entV C m.e (tau m.e ((n + 3) % 4)) (W (242 + n))).1 ∧
        Hs C m' (16 + 2 * ((n + 3) % 4)) (entV C m.e (tau m.e ((n + 3) % 4)) (W (242 + n))).2) ∧
      m'.ln 1 = m.ln 1 ∧ Kv stepR itV (fun j => 135 + 18 * ((n + 3) % 4) ≤ j ∧ j < 135 + 18 * ((n + 3) % 4) + 18) m m' := by
  have hk : (n + 3) % 4 < 4 := Nat.mod_lt _ (by decide)
  refine T.callE fun m0 g0 v0 w0 e0 => ?_
  have k0 : Kp stepR nW m m0 := ⟨fun r hr => g0 r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide), v0, fun _ _ => by rw [w0]⟩
  have l0 (i : Nat) : m0.ln i = m.ln i := by unfold M.ln; rw [v0]
  refine T.app (T.mono (T.env' (pickA_ok ((k0.g _ (by decide)).trans cx.x0) hn ((l0 0).trans I.c))) fun m1 ⟨⟨a1, b1, c1, o1, k1⟩, e1⟩ => ?_)
  refine T.app (T.mono (T.env' (pickB_ok (by omega) o1)) fun m2 ⟨⟨P2, k2⟩, e2⟩ => ?_)
  refine T.app (T.mono (T.env' (pickC_ok hn ((k2.g _ (by decide)).trans c1))) fun m3 ⟨⟨t3, b3, l3, l3', k3⟩, e3⟩ => ?_)
  have em3 : m3.e = m.e := e3.trans (e2.trans (e1.trans e0))
  have hw (j : Nat) (h1 : 243 ≤ j) (h2 : j < 325) : m0.w j = W j := by rw [w0]; exact I.w j h1 h2
  have x3 : m3.g (B 1) = W (242 + (n + 1)) &&& 63#64 := by
    rw [b3, k2.g _ (by decide), b1, hw _ (by omega) (by omega), show 242 + (n + 1) = 243 + n by omega]
  have t3' : m3.g T0 = tau m3.e (n % 4) := by rw [t3]; exact congrArg (tau · _) e3.symm
  refine T.mono (T.env' (start_ok (by rw [em3]; exact t.tn _ (Nat.mod_lt _ (by decide))) t3' x3)) fun m4 ⟨⟨S4, k4⟩, e4⟩ => ?_
  have v2 : m2.v = m.v := k2.v.trans (k1.v.trans v0)
  have w4 (j : Nat) : m4.w j = m2.w j := (k4.w _ id).trans (k3.w _ id)
  have v30 : m4.v .v30 = m3.v .v30 := k4.v _ (by decide)
  have ln4 (i : Nat) : m4.ln i = m3.ln i := by unfold M.ln; rw [v30]
  refine ⟨?_, ⟨(ln4 0).trans l3, fun j h1 h2 => ?_, fun _ => ?_⟩, fun h1 he => ?_, ?_, ?_⟩
  · exact (k4.g _ (by decide)).trans ((k3.g _ (by decide)).trans ((k2.g _ (by decide)).trans (k1.g _ (by decide))))
  · rw [w4, k2.w _ (by omega), k1.w _ id]; exact hw j h1 h2
  · rw [e4, show (n + 1 + 3) % 4 = n % 4 by omega]; exact S4
  · subst he
    have s1 : m1.v = m.v := k1.v.trans v0
    have em1 : m1.e = m.e := e1.trans e0
    have S := (I.s h1).s
    have P := put_ok H (C := C) (m := m1) (m' := m2) (w := W (242 + n)) (τ := tau m.e ((n + 3) % 4)) (k := (n + 3) % 4) (by rw [em1]; exact t.lt _ hk) (by rw [em1]; exact t.ne _ hk)
      (fun i hi => by rw [s1, em1]; exact S.q i hi) (by rw [← hw _ (by omega) (by omega), ← a1]; exact P2)
    rw [em1] at P
    have s (o : Nat) : Sm m4 o m2 o := fun i _ => w4 _
    exact ⟨⟨(s _).ev.trans P.1.1, (s _).lt P.1.2⟩, (s _).ev.trans P.2.1, (s _).lt P.2.2⟩
  · rw [ln4, l3']; unfold M.ln; rw [v2]
  · exact ((((k0.mono (W' := fun j => 135 + 18 * ((n + 3) % 4) ≤ j ∧ j < 135 + 18 * ((n + 3) % 4) + 18) (fun _ h => h) fun _ h => absurd h id).trans k1 (by decide) fun _ h => absurd h id).trans k2 (by decide) fun _ h => h).kv itV).trans k3 (by decide) (by decide) (fun _ h => absurd h id) |>.trans k4 (by decide) (fun _ h => .tail _ h) fun _ h => absurd h id

/-- Nine entries without a product. -/
theorem scan_ok {τ : Addr} {x : BitVec 64} {e : Nat} {m : M} (I : Sp b τ x e m) (he : e + 9 ≤ 64) :
    T b scan m fun m' => Sp b τ x (e + 9) m' ∧ m'.w = m.w ∧ Kv [.x30, .x16, .x17] spV nW m m' := by
  refine T.callE fun n gn vn wn en => ?_
  have In := I.kv vn en
  have k0 : Kv [.x30, .x16, .x17] spV nW m n := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact gn r hr.1 hr.2.1 hr.2.2, fun _ _ => by rw [vn], fun i _ => by rw [wn]⟩
  rw [List.append_assoc]
  obtain ⟨n1, hn1⟩ : ∃ n1, (n.setV .v29 (setLane (n.v .v29) 64 0 (n.g .x30))).set .x30 ((setLane (n.v .v29) 64 0 (n.g .x30)).extractLsb' (64 * 1) 64) = n1 := ⟨_, rfl⟩
  refine T.app (T.cons (ins_ex (by decide)) (T.cons (m' := n1) (by rw [← hn1]; rfl) (T.nil ?_)))
  have p1 : n1.g .x30 = τ + BitVec.ofNat 64 (144 * e) := by rw [← hn1]; exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_right (by decide))).trans In.p
  have l1 : (n1.v .v29).extractLsb' (64 * 0) 64 = n.g .x30 := by rw [← hn1]; exact (ln29 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)
  have e1 : n1.e = m.e := by rw [← hn1]; exact en
  have k1 : Kv [.x30, .x16, .x17] spV nW n n1 := by
    rw [← hn1]
    exact ⟨fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun _ _ => rfl⟩
  have v1 : ∀ r, r ≠ .v29 → n1.v r = n.v r := fun r hr => by rw [← hn1]; exact ite_eq_right hr
  clear hn1
  have S1 : Se τ x e n1 := ⟨(v1 _ (by decide)).trans In.s.a, (v1 _ (by decide)).trans In.s.c, (v1 _ (by decide)).trans In.s.o,
    fun i hi => by rw [v1 _ ((by decide : ∀ i < 9, Q i ≠ .v29) i hi), e1, ← en]; exact In.s.q i hi⟩
  refine T.app (T.mono (sel9_ok (by rw [e1]; exact I.H) he p1 S1) fun n2 ⟨S2, k2⟩ => ?_)
  have v29 : n2.v .v29 = n1.v .v29 := k2.v _ (by decide)
  obtain ⟨n4, hn4⟩ : ∃ n4, ((n2.set .x30 (n2.g .x30 + 1296#64)).setV .v29 (setLane (n2.v .v29) 64 1 (n2.g .x30 + 1296#64))).set .x30 ((setLane (n2.v .v29) 64 1 (n2.g .x30 + 1296#64)).extractLsb' (64 * 0) 64) = n4 := ⟨_, rfl⟩
  refine T.run (m' := n4) (by rw [← hn4]; rfl) ?_
  have p4 : (n4.v .v29).extractLsb' (64 * 1) 64 = τ + BitVec.ofNat 64 (144 * (e + 9)) := by
    rw [← hn4]
    refine ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)).trans ?_
    rw [k2.g, p1, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
  have g4 : n4.g .x30 = n.g .x30 := by
    rw [← hn4]
    exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_right (by decide))).trans (by rw [v29]; exact l1)
  have k4 : Kv [.x30, .x16, .x17] spV nW n2 n4 := by
    rw [← hn4]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun _ _ => rfl⟩
  have e4 : n4.e = n2.e := by rw [← hn4]; rfl
  have v4 : ∀ r, r ≠ .v29 → n4.v r = n2.v r := fun r hr => by rw [← hn4]; exact ite_eq_right hr
  clear hn4
  have kk := ((k0.trans k1 (fun _ h => h) (fun _ h => h) fun _ h => h).trans (rs' := []) (vs' := selV) (W' := nW) ⟨fun _ _ => by rw [k2.g], k2.v, fun _ _ => by rw [k2.w]⟩
    (by simp) (fun _ h => .tail _ h) fun _ h => h).trans k4 (fun _ h => h) (fun _ h => h) fun _ h => h
  exact ⟨g4, ⟨⟨(v4 _ (by decide)).trans S2.a, (v4 _ (by decide)).trans S2.c, (v4 _ (by decide)).trans S2.o,
    fun i hi => by rw [v4 _ ((by decide : ∀ i < 9, Q i ≠ .v29) i hi), e4]; exact S2.q i hi⟩, p4, by rw [e4, k2.e, e1]; exact I.H⟩, funext fun i => kk.w i id, kk⟩

end VG.Proof.Fe58.AArch64.Comb
