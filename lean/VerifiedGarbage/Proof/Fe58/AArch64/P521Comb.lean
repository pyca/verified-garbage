module

public import VerifiedGarbage.Proof.Fe58.AArch64.CombTable
public import VerifiedGarbage.Impl.Fe58.AArch64.P521Comb
public import VerifiedGarbage.Proof.Weierstrass.OddCombDbl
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
# P-521's multiples of the generator in nine limbs of 58 bits (AArch64)

`Impl/Fe58/AArch64/P521Comb.lean`.
-/

-- separate module: the comb's proofs, which a change to the function's literal or its checks does not rebuild
@[expose] public section

namespace VG.Proof.Fe58.AArch64.Comb

open VG VG.AArch64 VG.AArch64.Interleave VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Comb
open VG.Proof.Mont (off word ofs)
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.OddComb

variable {b : Addr}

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
structure Sp (b : Addr) (τ : Addr) (x : BitVec 64) (e : Nat) (m : M) : Prop where
  s : Se τ x e m
  p : (m.v .v29).extractLsb' (64 * 1) 64 = τ + BitVec.ofNat 64 (144 * e)
  H : Tn 9216 b m.e τ

theorem Sp.kv {τ : Addr} {x : BitVec 64} {e : Nat} {m m' : M} (h : Sp b τ x e m) (hv : m'.v = m.v) (he : m'.e = m.e) : Sp b τ x e m' := by
  obtain ⟨⟨a, c, o, q⟩, p, H⟩ := h
  exact ⟨⟨by rw [hv]; exact a, by rw [hv]; exact c, by rw [hv]; exact o, fun i hi => by rw [hv, he]; exact q i hi⟩, by rw [hv]; exact p, by rw [he]; exact H⟩

theorem ap_of {τ : Addr} {e u : Nat} {s : State} (H : Tn 9216 b (look b s).e τ) (h0 : (look b s).g .x0 = b) (ho : (look b s).g OP = b + BitVec.ofNat 64 u) (hu : u + 1024 ≤ 4096)
    (he : e + 9 ≤ 64) (hn : (look b s).g .x30 = τ + BitVec.ofNat 64 (144 * e)) : Ap OP 1296 s := by
  have k (v : Nat) (hv : v < 4096) (t : Nat) (ht : t < 1296) : b + BitVec.ofNat 64 v ≠ s.gpr .x30 + BitVec.ofNat 64 t := fun c => by
    have a := H.ap (144 * e + t) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← hn] at a
    have a' : 4096 ≤ (s.gpr .x30 + BitVec.ofNat 64 t - b).toNat := a
    rw [← c, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at a'
    omega
  refine ⟨fun o ho t ht c => k o (by omega) t ht ?_, fun o ho' t ht c => k (u + o) (by omega) t ht ?_⟩
  · rw [← c]; exact congrArg (· + _) h0.symm
  · rw [← c, BitVec.ofNat_add, ← BitVec.add_assoc]; exact congrArg (· + _) ho.symm

theorem weave_t {τ : Addr} {e u : Nat} {m : M} (H : Tn 9216 b m.e τ) (h0 : m.g .x0 = b) (ho : m.g OP = b + BitVec.ofNat 64 u) (hu : u + 1024 ≤ 4096)
    (he : e + 9 ≤ 64) (hn : m.g .x30 = τ + BitVec.ofNat 64 (144 * e)) {Q : M → Prop} (h : T b (.block (sel9 ++ mulC false)) m Q) :
    T b (.block (Impl.Weave.weave (mulC false) sel9)) m Q := fun s hs hm => by
  subst hm
  exact weave_ok scal_mul vec_sel (ap_of H h0 ho hu he hn) (h s hs rfl)

theorem num0 : num (fun _ => 0) = 0 := by simp only [num, sumN, Nat.zero_mul, Nat.add_zero]

/-- A product with nine entries' selection. -/
theorem mulS_ok {τ : Addr} {x : BitVec 64} {e u : Nat} (hu : Rng u) (hu' : 8 * u + 1024 ≤ 4096) {a c : Nat → Nat} (ha : ∀ i < 9, a i < 2 ^ 61) (hc : ∀ i < 9, c i < 2 ^ 61)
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
    fun i hi => by rw [k1'.g _ ((by decide : ∀ i < 9, B i ∉ [.x30, .x16, .x17]) i hi)]; exact h.c i hi, (k1'.g _ (by decide)).trans h.x0, (k1'.g _ (by decide)).trans h.op,
    (congrArg _ (k1'.g _ (by decide))).trans h.msk, .inl rfl⟩
  refine T.app (weave_t (e := e) H1 O1.x0 O1.op hu' he p1 ?_)
  refine T.app (T.mono (sel9_ok H1 he p1 S1) fun n2 ⟨S2, k2⟩ => ?_)
  have O2 : Opd b u a c n2 := ⟨by rw [k2.g]; exact O1.a, by rw [k2.g]; exact O1.c, by rw [k2.g]; exact O1.x0, by rw [k2.g]; exact O1.op, by rw [k2.g]; exact O1.msk, .inl rfl⟩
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
    (hV : Sv E V m) (I : Sp b τ x k m) {o : Nat} {e f : Fo} (hs : okS ⟨o, e, some f, .no⟩ = true) (ho' : o < 42) (hr : ∀ n ∈ rdS ⟨o, e, some f, .no⟩, n ∈ V) :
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
    ⟨h.a, h.f f rfl, (h.kp.g _ (by decide)).trans c.x0, h.op, by rw [h.kp.g _ (by decide)]; exact c.msk, .inl rfl⟩ (I.kv h.kp.v e1) hk) fun m₂ ⟨q, I2, k2⟩ => ?_
  have k1 : Kv stepR spV (wrS o) m m₁ := (h.kp.kv spV).mono' (by decide) fun _ h => .inr (.inl h)
  have kk : Kv stepR spV (wrS o) m m₂ := k1.trans k2 (by decide) (fun _ h => h) fun j hj => hj.elim .inl fun h => .inr (.inr h)
  refine ⟨hV.out hp ho h14 q kk.w ?_, I2, kk⟩
  rw [fm]
  exact (congr (congrArg HMul.hMul Ee) Ef).trans (add_0 _).symm

/-- The steps read only slots with an element, and write slots 8 to 11 and 15 to 19. -/
def okT (V : List Nat) : List (Bool × Step) → Bool
  | [] => true
  | (b, s) :: ss => okS s && (8 ≤ s.o && s.o < 12 || 15 ≤ s.o && s.o < 20) && (rdS s).all V.contains && (!b || s.f.isSome && s.ad == .no) && okT (s.o :: V) ss

/-- How many entries the steps select from. -/
def cntS : List (Bool × Step) → Nat
  | [] => 0
  | (b, _) :: ss => (if b then 9 else 0) + cntS ss

/-- The words that the steps write. -/
abbrev mW : Nat → Prop := fun j => j < 36 ∨ 72 ≤ j ∧ j < 117 ∨ 135 ≤ j ∧ j < 180

theorem stepsS_ok {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) (hp : Z = 2 * p) {τ : Addr} {x : BitVec 64} : ∀ (ss : List (Bool × Step)) {k : Nat} {E : Nat → Fin p} {V : List Nat} {m : M},
    Cx b m → Sv E V m → Sp b τ x k m → okT V ss = true → k + cntS ss ≤ 64 →
    T b (stepsS ss) m fun m' => Sv (evs E (ss.map (·.2))) (outV V (ss.map (·.2))) m' ∧ Sp b τ x (k + cntS ss) m' ∧ Kv stepR spV mW m m'
  | [], _, _, _, _, _, hV, I, _, _ => T.nil ⟨hV, I, Kv.refl _ _ _ _⟩
  | (d, s) :: ss, k, E, V, m, c, hV, I, hs, hk => by
    simp only [okT, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hd⟩, h4⟩ := hs
    have hr : ∀ n ∈ rdS s, n ∈ V := fun n hn => by simpa using List.all_eq_true.mp h3 n hn
    have h42 : s.o < 42 := by omega
    have w : ∀ j, wrS s.o j → mW j := fun j hj => by rcases hj with h | h | h <;> show j < 36 ∨ _ <;> omega
    have hk' : k + (if d then 9 else 0) ≤ 64 ∧ k + (if d then 9 else 0) + cntS ss = k + cntS ((d, s) :: ss) := by
      have e : cntS ((d, s) :: ss) = (if d then 9 else 0) + cntS ss := rfl
      omega
    have one : T b (if d then stepS s else Impl.Fe58.AArch64.step s) m fun m' => Sv (upd E s.o (Step.ev E s)) (s.o :: V) m' ∧ Sp b τ x (k + if d then 9 else 0) m' ∧ Kv stepR spV mW m m' := by
      match d, hd, hk' with
      | false, _, _ => exact T.mono (T.env' (step_ok hZ hp c.x0 c.msk hV h1 hr)) fun m' ⟨⟨q, kk⟩, e⟩ => ⟨q, I.kv kk.v e, (kk.kv spV).mono' (fun _ h => h) w⟩
      | true, hd, hk' =>
        simp only [Bool.not_true, Bool.false_eq_true, false_or, beq_iff_eq] at hd
        obtain ⟨o, e, f, ad⟩ := s
        match f, hd with
        | some f, hd =>
          obtain rfl : ad = .no := hd.2
          exact T.mono (stepS_ok hZ hp hk'.1 c hV I h1 h42 hr) fun m' ⟨q, J, kk⟩ => ⟨q, J, kk.mono' (fun _ h => h) w⟩
    match ss, h4, hk' with
    | [], _, _ => exact one
    | s' :: ss, h4, hk' =>
      refine T.seq (T.mono one fun m₁ ⟨q, J, kk⟩ => T.mono (stepsS_ok hZ hp (s' :: ss) (c.kv kk (by decide) (by decide)) q J h4 (by omega)) fun m₂ ⟨q', J', kk'⟩ =>
        ⟨q', by rw [← hk'.2]; exact J', kk.trans kk' (fun _ h => h) (fun _ h => h) fun _ h => h⟩)

theorem maddS_ev (E : Nat → Fin p) (A : J3 p) (h4 : E 4 = A.X) (h5 : E 5 = A.Y) (h6 : E 6 = A.Z * A.Z) (h7 : E 7 = A.Z * A.Z * A.Z) :
    let B := A.next (A.Z * A.Z * A.Z * E 14 - A.Y) (A.Z * A.Z * E 13 - A.X)
    let E' := evs E (Comb.maddS.map (·.2))
    E' 16 = B.X ∧ E' 17 = B.Y ∧ E' 18 = B.Z * B.Z ∧ E' 19 = B.Z * B.Z * B.Z ∧ E' 8 = A.Z * A.Z * E 13 ∧ E' 9 = A.Z * A.Z * A.Z * E 14 := by
  have o1 : Fin.ofNat p 1 = 1 := rfl
  have o2 : Fin.ofNat p 2 = 2 := rfl
  obtain ⟨X, Y, Z⟩ := A
  simp only [evs, Comb.maddS, List.map_cons, List.map_nil, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1, o2, J3.next, h4, h5, h6, h7]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind -lia

variable {C : Curve}

/-- The accumulator, from slot `n`. -/
structure Acc (n : Nat) (A : J3 C.p) (m : M) : Prop where
  x : ev C.p m n = A.X
  y : ev C.p m (n + 1) = A.Y
  zz : ev C.p m (n + 2) = A.Z * A.Z
  zzz : ev C.p m (n + 3) = A.Z * A.Z * A.Z
  lt : ∀ j < 4, ∀ i < 9, m.sl (n + j) i < 2 ^ 59

theorem madd_ok (H : Crv C) {τ : Addr} {x : BitVec 64} {m : M} (c : Cx b m) (I : Sp b τ x 1 m) {A : J3 C.p} (hA : Acc 4 A m) (hB : Bd [13, 14] m) :
    T b (stepsS Comb.maddS) m fun m' => Acc 16 (A.next (A.Z * A.Z * A.Z * ev C.p m 14 - A.Y) (A.Z * A.Z * ev C.p m 13 - A.X)) m' ∧
      ev C.p m' 8 = A.Z * A.Z * ev C.p m 13 ∧ ev C.p m' 9 = A.Z * A.Z * A.Z * ev C.p m 14 ∧ (∀ i < 9, m'.sl 8 i < 2 ^ 59) ∧ (∀ i < 9, m'.sl 9 i < 2 ^ 59) ∧
      Sp b τ x 64 m' ∧ Kv stepR spV mW m m' := by
  have l4 : ∀ n ∈ [4, 5, 6, 7], ∀ i < 9, m.sl n i < lm n := fun n hn i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact hA.lt 0 (by decide) i hi
    · exact hA.lt 1 (by decide) i hi
    · exact hA.lt 2 (by decide) i hi
    · exact hA.lt 3 (by decide) i hi
  refine T.mono (stepsS_ok H.z rfl Comb.maddS (E := ev C.p m) (V := [4, 5, 6, 7] ++ [13, 14]) c ⟨by decide, fun n hn => (List.mem_append.mp hn).elim (l4 n) (hB n), fun _ _ => rfl⟩ I (by decide) (by decide))
    fun m' ⟨q, J, k⟩ => ?_
  have e := maddS_ev (ev C.p m) A hA.x hA.y hA.zz hA.zzz
  have o8 : (8 ∈ outV ([4, 5, 6, 7] ++ [13, 14]) (Comb.maddS.map (·.2)) ∧ 8 ≠ 14) ∧ (9 ∈ outV ([4, 5, 6, 7] ++ [13, 14]) (Comb.maddS.map (·.2)) ∧ 9 ≠ 14) := by decide
  refine ⟨⟨(q.el 16 (by decide)).trans e.1, (q.el 17 (by decide)).trans e.2.1, (q.el 18 (by decide)).trans e.2.2.1, (q.el 19 (by decide)).trans e.2.2.2.1, fun j hj i hi => ?_⟩,
    (q.el 8 (by decide)).trans e.2.2.2.2.1, (q.el 9 (by decide)).trans e.2.2.2.2.2, fun i hi => (lm_ne (bne_iff_ne.mpr o8.1.2)) ▸ q.lt _ o8.1.1 i hi,
    fun i hi => (lm_ne (bne_iff_ne.mpr o8.2.2)) ▸ q.lt _ o8.2.1 i hi, J, k⟩
  have := (by decide : ∀ j < 4, 16 + j ∈ outV ([4, 5, 6, 7] ++ [13, 14]) (Comb.maddS.map (·.2)) ∧ 16 + j ≠ 14) j hj
  exact (lm_ne (bne_iff_ne.mpr this.2)) ▸ q.lt _ this.1 i hi

/-! ## Digits -/

def shrW (t : Nat) (w : Nat → Nat) (i : Nat) : Nat := (if i = 8 then 0 else w (i + 1) % 2 ^ t * 2 ^ (64 - t)) + w i / 2 ^ t

theorem shrW_7 (w : Nat → Nat) : wnum (shrW 7 w) = wnum w / 128 := by
  simp only [wnum, sumN, shrW, Nat.reduceEqDiff, ite_true, ite_false, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd]
  omega

theorem shrW_14 (w : Nat → Nat) : wnum (shrW 14 w) = wnum w / 16384 := by
  simp only [wnum, sumN, shrW, Nat.reduceEqDiff, ite_true, ite_false, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd]
  omega

theorem shr_ok (m : M) {t : Nat} (ht : t < 64) :
    T b (.block (shr t)) m fun m' => (∀ i < 9, (m'.g (A i)).toNat = shrW t (fun i => (m.g (A i)).toNat) i) ∧ Kp (XR A) nW m m' := by
  unfold shr
  rw [List.map_eq_flatMap]
  refine T.app (T.mono (T.each (fun k m' => (∀ j < 9, (m'.g (A j)).toNat = if j < k then shrW t (fun i => (m.g (A i)).toNat) j else (m.g (A j)).toNat) ∧ Kp (XR A) nW m m')
    (fun k hk m1 ⟨a1, k1⟩ => ?_) ⟨fun j hj => by rw [ite_eq_right (Nat.not_lt_zero j)], Kp.refl _ _ _⟩) fun m1 ⟨a1, k1⟩ => ?_)
  · refine T.run (m' := m1.set (A k) ((m1.g (A (k + 1)) ++ m1.g (A k)).extractLsb' t 64)) ?_
      ⟨fun j hj => ?_, k1.trans (kp_set _ _ _) (fun r hr => List.mem_singleton.mp hr ▸ mem_XR (by omega)) fun _ h => h⟩
    · simp only [run, ex, ht, ite_true, Option.bind_some]
    · simp only [M.set]
      by_cases h : j = k
      · subst h
        rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self j), extr_val ht, a1 _ (by omega), a1 _ hj, ite_eq_right (by omega), ite_eq_right (Nat.lt_irrefl j), shrW, ite_eq_right (by omega)]
      · rw [ite_eq_right (A_ne hj (by omega) h), a1 j hj]
        exact ite_congr (propext ⟨fun h => by omega, fun h => by omega⟩) (fun _ => rfl) fun _ => rfl
  · refine T.run (m' := m1.set (A 8) (m1.g (A 8) >>> t)) (by simp only [run, ex, ht, ite_true, Option.bind_some])
      ⟨fun j hj => ?_, k1.trans (kp_set _ _ _) (fun r hr => List.mem_singleton.mp hr ▸ mem_XR (by omega)) fun _ h => h⟩
    simp only [M.set]
    by_cases h : j = 8
    · subst h
      rw [ite_eq_left rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, a1 8 hj, ite_eq_right (by omega), shrW, ite_eq_left rfl, Nat.zero_add]
    · rw [ite_eq_right (A_ne hj (by decide) h), a1 j hj, ite_eq_left (by omega)]

abbrev dgW : Nat → Prop := fun j => 180 ≤ j ∧ j < 189 ∨ j = 190

/-- A digit's eight bits. -/
theorem digit_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block Comb.digit) m fun m' => m'.g (B 0) = BitVec.ofNat 64 (wnum (m.sl 20) % 256) ∧ m'.w 190 = BitVec.ofNat 64 (wnum (m.sl 20) % 256) ∧
      wnum (m'.sl 20) = wnum (m.sl 20) / 16384 ∧ Kp dgR dgW m m' := by
  unfold Comb.digit
  simp only [List.append_assoc]
  refine T.app (T.mono (lod_ok xA h0 (n := 20) (by decide)) fun m1 ⟨a1, k1⟩ => ?_)
  have eB : m1.g (A 0) &&& 255#64 = BitVec.ofNat 64 (wnum (m.sl 20) % 256) := by
    rw [a1 0 (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (255#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := wnum _ % 256) (by omega)]
    simp only [wnum, sumN, Nat.reducePow]
    show m.sl 20 0 % _ = _
    omega
  obtain ⟨d, hd⟩ : ∃ d, BitVec.ofNat 64 (wnum (m.sl 20) % 256) = d := ⟨_, rfl⟩
  rw [hd] at eB ⊢
  have x1 : m1.g .x0 = b := (k1.g _ (by decide)).trans h0
  obtain ⟨m2, hm⟩ : ∃ m2, ((m1.set T1 255#64).set (B 0) d).put 190 d = m2 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m2) ?_ ?_)
  · rw [← hm]
    refine (Option.bind_some ..).trans ((congrArg (fun x => (some ((m1.set T1 255#64).set (B 0) x)).bind _) eB).trans ?_)
    simp only [Option.bind_some, run, ex, ix_at (b := b) (m := (m1.set T1 255#64).set (B 0) d) (n := .x0) (u := 0) (o := 1520) (x0_at x1) 190 rfl (by decide), Option.map_some]
    rfl
  have k2 : Kp [T1, B 0] (fun j => j = 190) m1 m2 := by
    rw [← hm]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), rfl, fun i hi => ite_eq_right hi⟩
  have b2 : m2.g (B 0) = d := by rw [← hm]; simp only [M.put, M.set, ite_true]
  have w2 : m2.w 190 = d := by rw [← hm]; simp only [M.put, ite_true]
  clear hm
  refine T.app (T.mono (shr_ok m2 (t := 14) (by decide)) fun m3 ⟨a3, k3⟩ => ?_)
  refine T.mono (sto_ok (n := 20) ((k3.g _ (by decide)).trans ((k2.g _ (by decide)).trans x1)) (by decide)) fun m4 ⟨a4, k4⟩ => ⟨?_, ?_, ?_, ?_⟩
  · rw [k4.g _ (by decide), k3.g _ (by decide), b2]
  · rw [k4.w _ (by omega), k3.w _ id, w2]
  · refine ((wnum_congr fun i hi => (congrArg BitVec.toNat (a4 i hi)).trans (a3 i hi)).trans (shrW_14 _)).trans (congrArg (· / 16384) (wnum_congr fun i hi => ?_))
    rw [k2.g _ ((by decide : ∀ i < 9, A i ∉ [T1, B 0]) i hi), a1 i hi]
  · have f1 := (k1.mono (rs' := dgR) (W' := dgW) (by decide) fun _ h => absurd h id).trans k2 (by decide) fun _ h => .inr h
    exact (f1.trans k3 (by decide) fun _ h => absurd h id).trans k4 (by decide) fun j hj => .inl hj

theorem index_ok {m : M} {d : Nat} (hd : d < 256) (h : m.g (B 0) = BitVec.ofNat 64 d) :
    T b (.block index) m fun m' => m'.g (B 1) = BitVec.ofNat 64 (mag d) - 1 ∧ Kp [T0, T1, B 1] nW m m' := by
  refine T.run rfl ⟨?_, ?_⟩
  · show ((((m.g (B 0) ^^^ (0#64 - m.g (B 0) >>> 7)) &&& 255#64) + 1#64) >>> 1) - 1#64 = _
    rw [h]; exact mag_bv d hd
  · refine ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr.1, hr.2.1, hr.2.2, ite_false]

/-- The table of a digit. -/
theorem table_ok {m : M} {c : Nat} (h : m.ln 0 = BitVec.ofNat 64 c) (hc : 1 ≤ c ∧ c ≤ 39) :
    T b (.block table) m fun m' => m'.g T0 = m.e.sy "VG_P521_COMB" + BitVec.ofNat 64 (9216 * min (39 - c) 37) ∧ Kp [T0, T1] nW m m' := by
  have e : ∀ c < 40, 1 ≤ c → (39#64 - (BitVec.ofNat 64 c + (BitVec.ofNat 64 c - 2#64) >>> 63)) * 9216#64 = BitVec.ofNat 64 (9216 * min (39 - c) 37) := by decide +kernel
  refine T.run rfl ⟨?_, ?_⟩
  · show (39#64 - (m.ln 0 + (m.ln 0 - 2#64) >>> 63)) * 9216#64 + m.e.sy "VG_P521_COMB" = _
    rw [h, e c (by omega) hc.1, BitVec.add_comm]
  · refine ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr.1, hr.2, ite_false]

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

/-- The mask for a digit that is zero. -/
theorem zero_ok {m : M} (h0 : m.g .x0 = b) {k : Nat} (hk : k ≤ 64) (h : m.g (B 1) = BitVec.ofNat 64 k - 1) :
    T b (.block zero) m fun m' => m'.w 191 = (if k = 0 then BitVec.allOnes 64 else 0) ∧ Kp [T0, T1] (fun j => j = 191) m m' := by
  have e : ∀ k < 65, 0#64 - (BitVec.ofNat 64 k - 1) >>> 63 = if k = 0 then BitVec.allOnes 64 else 0 := by decide
  obtain ⟨m1, hm⟩ : ∃ m1, (((m.set T0 (m.g (B 1) >>> 63)).set T1 0#64).set T0 (0#64 - m.g (B 1) >>> 63)) = m1 := ⟨_, rfl⟩
  have k1 : Kp [T0, T1] nW m m1 := by
    rw [← hm]
    refine ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr.1, hr.2, ite_false]
  have t1 : m1.g T0 = if k = 0 then BitVec.allOnes 64 else 0 := by rw [← hm, ← e k (by omega), ← h]; rfl
  show T b (.block (([.lsr .x T0 (B 1) 63, .movz .x T1 0 0, .sub .x T0 T1 T0] : List Instr) ++ ([.str .x T0 .x0 1528] : List Instr))) m _
  refine T.app (T.run (m' := m1) (by rw [← hm]; rfl) ?_)
  clear hm
  refine T.run (m' := m1.put 191 (m1.g T0)) ?_ ⟨?_, fun r hr => k1.g r hr, k1.v, fun i hi => ?_⟩
  · simp only [run, ex, ix_at (b := b) (m := m1) (n := .x0) (u := 0) (o := 1528) (x0_at ((k1.g _ (by decide)).trans h0)) 191 rfl (by decide), Option.map_some, Option.bind_some]
  · rw [← t1]; simp only [M.put, ite_true]
  · rw [← k1.w i (fun h => h)]; simp only [M.put, hi, ite_false]

/-- The entry selected, in slots 13 and 14 as words. -/
theorem ent_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block (([.addImm .x T0 .x0 936] : List Instr) ++ (List.range 9).map fun i => .strq (Q i) T0 (16 * i))) m fun m' =>
      (∀ i < 9, m'.w (117 + 2 * i) = vdword (m.v (Q i)) 0 ∧ m'.w (117 + (2 * i + 1)) = vdword (m.v (Q i)) 1) ∧ Kp [T0] entW m m' := by
  obtain ⟨m4, hm⟩ : ∃ m4 : M, m.set T0 (m.g .x0 + 936#64) = m4 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m4) (by rw [← hm]; rfl) ?_)
  have t4 : m4.g T0 = b + BitVec.ofNat 64 (8 * 117) := by rw [← hm, ← h0]; rfl
  have k4 : Kp [T0] nW m m4 := by rw [← hm]; exact kp_set _ _ _
  clear hm
  refine T.mono (T.eachI (fun i m' => m'.g = m4.g ∧ m'.v = m.v ∧ (∀ j, ¬ entW j → m'.w j = m.w j) ∧
      (∀ n < i, m'.w (117 + 2 * n) = vdword (m.v (Q n)) 0 ∧ m'.w (117 + (2 * n + 1)) = vdword (m.v (Q n)) 1))
    (fun i hi m' ⟨g, v, w, q⟩ => ⟨(m'.put (117 + 2 * i) (vdword (m'.v (Q i)) 0)).put (117 + (2 * i + 1)) (vdword (m'.v (Q i)) 1), ?_, g, v, fun j hj => ?_, fun n hn => ?_⟩)
    ⟨rfl, k4.v, fun j _ => k4.w _ id, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun m5 ⟨g5, v5, w5, q5⟩ => ⟨q5, fun r hr => by rw [g5]; exact k4.g r hr, v5, w5⟩
  · have t := (congrFun g T0).trans t4
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) t (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) t (2 * i + 1) (by omega) (by omega)]
  · exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (w j hj))
  · rw [v]
    by_cases h : n = i
    · subst h
      exact ⟨(ite_eq_right (by omega)).trans (ite_eq_left rfl), ite_eq_left rfl⟩
    · exact ⟨(ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (q n (by omega)).1), (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (q n (by omega)).2)⟩

/-- The number at `u` in the table. -/
abbrev tw (C : Curve) (E : Env) (τ : Addr) (u : Nat) : Fe C := Fin.ofNat C.p (wnum fun i => (E.o.readW (τ + BitVec.ofNat 64 (u + 8 * i)) 64).toNat)

theorem tq_w {E : Env} {τ : Addr} {x : BitVec 64} {e i : Nat} (h : x.toNat < e) :
    vdword (tq E τ x e i) 0 = E.o.readW (τ + BitVec.ofNat 64 (144 * x.toNat + 8 * (2 * i))) 64 ∧
    vdword (tq E τ x e i) 1 = E.o.readW (τ + BitVec.ofNat 64 (144 * x.toNat + 8 * (2 * i + 1))) 64 := by
  unfold tq
  rw [ite_eq_left h, read16_dwords, vdword_ofVDwords_0, vdword_ofVDwords_1, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨by rw [← Nat.mul_assoc], by rw [Nat.mul_add 8, ← Nat.mul_assoc, ← Nat.add_assoc]⟩

/-- The digit's point, from the entry selected. -/
structure Entry (C : Curve) (τ : Addr) (d : Nat) (m m' : M) : Prop where
  bd : Bd [13, 14] m'
  x : mag d ≠ 0 → ev C.p m' 13 * R55 C = tw C m.e τ (144 * (mag d - 1))
  y : mag d ≠ 0 → ∃ y, ev C.p m' 14 = sgn (decide (d / 128 = 1)) y ∧ y * R55 C = tw C m.e τ (144 * (mag d - 1) + 72)
  kp : Kp dgR entW m m'

theorem finish_ok (H : Crv C) {m : M} (c : Cx b m) {τ : Addr} {d : Nat} (hd : d < 256) (hw : m.w 190 = BitVec.ofNat 64 d)
    (hq : ∀ i < 9, m.v (Q i) = tq m.e τ (BitVec.ofNat 64 (mag d) - 1) 64 i) : T b (.block finish) m (Entry C τ d m) := by
  unfold finish
  simp only [List.append_assoc]
  rw [← List.append_assoc]
  refine T.app (T.mono (ent_ok c.x0) fun m1 ⟨q1, k1⟩ => ?_)
  have c1 := c.kp k1 (by decide) (by decide)
  refine T.app (T.mono (limbs_ok c1.x0 c1.msk (n := 13) (o := 13) (by decide) (by decide)) fun m2 ⟨q2, k2⟩ => ?_)
  have c2 := c1.kp k2 (by decide) (by decide)
  refine T.app (T.mono (limbs_ok c2.x0 c2.msk (n := 14) (o := 14) (by decide) (by decide)) fun m3 ⟨q3, k3⟩ => ?_)
  have c3 := c2.kp k3 (by decide) (by decide)
  have e2 := limbs_ev H q2
  have e3 := limbs_ev H q3
  have l1 (h : mag d ≠ 0) (i : Nat) (hi : i < 18) : m1.w (117 + i) = m.e.o.readW (τ + BitVec.ofNat 64 (144 * (mag d - 1) + 8 * i)) 64 := by
    have hm := mag_le hd
    have hx : (BitVec.ofNat 64 (mag d) - 1).toNat = mag d - 1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      show (2 ^ 64 - 1 + _) % 2 ^ 64 = _
      omega
    have q := q1 (i / 2) (by omega)
    rw [hq _ (by omega)] at q
    have w := tq_w (E := m.e) (τ := τ) (x := BitVec.ofNat 64 (mag d) - 1) (e := 64) (i := i / 2) (by omega)
    rw [hx] at w
    by_cases h2 : i = 2 * (i / 2)
    · rw [h2]; exact q.1.trans w.1
    · rw [show i = 2 * (i / 2) + 1 by omega]; exact q.2.trans w.2
  have x3 (h : mag d ≠ 0) : ev C.p m3 13 * R55 C = tw C m.e τ (144 * (mag d - 1)) := by
    refine (congrArg (· * R55 C) (k3.sm (n := 13) (by omega)).ev).trans (e2.1.trans (congrArg (Fin.ofNat C.p) (wnum_congr fun i hi => ?_)))
    exact congrArg BitVec.toNat (l1 h i (by omega))
  have y3 (h : mag d ≠ 0) : ev C.p m3 14 * R55 C = tw C m.e τ (144 * (mag d - 1) + 72) := by
    refine e3.1.trans (congrArg (Fin.ofNat C.p) (wnum_congr fun i hi => ?_))
    refine congrArg BitVec.toNat ((k2.w _ (by omega)).trans ((congrArg m1.w (by omega)).trans ((l1 h (9 + i) (by omega)).trans ?_)))
    rw [Nat.add_assoc, Nat.mul_add]
  have l3 : ∀ i < 9, m3.sl 13 i < 2 ^ 59 := fun i hi => (k3.sm (n := 13) (by omega)).lt e2.2 i hi
  have ks : Kp dgR entW m m3 := (((k1.mono (rs' := dgR) (by decide) fun _ h => h).trans k2 (by decide) fun j hj => ⟨hj.1, by omega⟩).trans k3 (by decide) fun j hj => ⟨by omega, hj.2⟩)
  obtain ⟨m4, hm⟩ : ∃ m4, ((((m3.set T0 (BitVec.ofNat 64 d)).set T0 (BitVec.ofNat 64 d >>> 7)).set T1 1#64).set T0 (1#64 - BitVec.ofNat 64 d >>> 7)).set (B 0) ((1#64 - BitVec.ofNat 64 d >>> 7) <<< 3) = m4 := ⟨_, rfl⟩
  have eb : ∀ d < 256, (1#64 - BitVec.ofNat 64 d >>> 7) <<< 3 = BitVec.ofNat 64 (if d / 128 = 1 then 0 else 8) := by decide +kernel
  have w3 : m3.w 190 = BitVec.ofNat 64 d := (ks.w _ (by omega)).trans hw
  refine T.app (T.cons (m' := m3.set T0 (BitVec.ofNat 64 d)) ?_ (T.run (m' := m4) (by rw [← hm]; rfl) ?_))
  · simp only [ex, ix_at (b := b) (m := m3) (n := .x0) (u := 0) (o := 1520) (x0_at c3.x0) 190 rfl (by decide), Option.map_some, w3]
  have k4 : Kp [T0, T1, B 0] nW m3 m4 := by
    rw [← hm]
    refine ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr.1, hr.2.1, hr.2.2, ite_false]
  have b4 : m4.g (B 0) = BitVec.ofNat 64 (if d / 128 = 1 then 0 else 8) := by
    rw [← hm]
    simp only [M.set, ite_true]
    exact eb d hd
  clear hm
  have c4 := c3.kp k4 (by decide) (by decide)
  have s4 (n : Nat) : Sm m4 n m3 n := fun i _ => k4.w _ id
  refine T.mono (neg_ok H c4.x0 (by split <;> decide) b4 ((s4 14).lt e3.2)) fun m5 ⟨l5, e5, k5⟩ => ?_
  have s5 : Sm m5 13 m3 13 := (k5.sm (n := 13) (by omega)).trans (s4 13)
  refine ⟨fun n hn i hi => ?_, fun h => ?_, fun h => ⟨ev C.p m3 14, ?_, y3 h⟩, (ks.trans k4 (by decide) fun _ h => absurd h id).trans k5 (by decide) fun j hj => ⟨by omega, hj.2⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact s5.lt l3 i hi
    · exact l5 i hi
  · exact (congrArg (· * R55 C) s5.ev).trans (x3 h)
  · refine e5.trans ?_
    rw [(s4 14).ev]
    unfold sgn
    by_cases h1 : d / 128 = 1
    · simp [h1]
    · simp [h1]

/-- `2 n` words from word `d` kept where the mask in word `w` is all ones, and those from word `s` where it is zero. -/
theorem selw_ok {m : M} (h0 : m.g .x0 = b) {w d s n : Nat} (hw : w < 512) (hd : d + 2 * n ≤ 512) (hs : s + 2 * n ≤ 512) (hds : s + 2 * n ≤ d ∨ d + 2 * n ≤ s)
    (hd4 : 8 * d < 4096) (hs4 : 8 * s < 4096)
    (z : Prop) [Decidable z] (hz : m.w w = if z then BitVec.allOnes 64 else 0) :
    T b (.block (selw w d s n)) m fun m' => (∀ j < 2 * n, m'.w (d + j) = if z then m.w (d + j) else m.w (s + j)) ∧
      Kv [T0, T1] [.v17, .v18, .v21] (fun j => d ≤ j ∧ j < d + 2 * n) m m' := by
  unfold selw
  obtain ⟨m1, hm⟩ : ∃ m1 : M, (((m.set T0 (m.w w)).setV .v18 (if z then BitVec.allOnes 128 else 0)).set T0 (m.g .x0 + BitVec.ofNat 64 (8 * d))).set T1 (m.g .x0 + BitVec.ofNat 64 (8 * s)) = m1 := ⟨_, rfl⟩
  have ed : dup2 (m.w w) = if z then BitVec.allOnes 128 else 0 := by rw [hz]; split <;> decide
  refine T.app (T.cons (m' := m.set T0 (m.w w)) ?_ (T.run (m' := m1) (by rw [← hm, ← ed]; simp only [run, ex, hd4, hs4, ite_true, Option.bind_some]; rfl) ?_))
  · simp only [ex, ix_at (b := b) (m := m) (n := .x0) (u := 0) (o := 8 * w) (x0_at h0) w rfl (by omega), Option.map_some, Nat.zero_add]
  have k1 : Kv [T0, T1] [.v17, .v18, .v21] nW m m1 := by
    rw [← hm]
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun _ _ => rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [M.set, M.setV, hr.1, hr.2, ite_false]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [M.set, M.setV, hr.2.1, ite_false]
  have t0 : m1.g T0 = b + BitVec.ofNat 64 (8 * d) := by rw [← hm, ← h0]; rfl
  have t1 : m1.g T1 = b + BitVec.ofNat 64 (8 * s) := by rw [← hm, ← h0]; rfl
  have v1 : m1.v .v18 = if z then BitVec.allOnes 128 else 0 := by rw [← hm]; rfl
  clear hm
  refine T.mono (T.each (fun i m' => (∀ j < 2 * n, m'.w (d + j) = if j < 2 * i then (if z then m.w (d + j) else m.w (s + j)) else m.w (d + j)) ∧ m'.g = m1.g ∧ m'.v .v18 = m1.v .v18 ∧
      Kv [T0, T1] [.v17, .v18, .v21] (fun j => d ≤ j ∧ j < d + 2 * n) m m') (fun i hi m' ⟨q, g, v, k⟩ => ?_)
      ⟨fun j _ => by rw [ite_eq_right (Nat.not_lt_zero _)]; exact k1.w _ id, rfl, rfl, k1.mono' (fun _ h => h) fun _ h => absurd h id⟩)
    fun m' ⟨q, _, _, k⟩ => ⟨fun j hj => (q j hj).trans (ite_eq_left hj), k⟩
  have a0 := (congrFun g T0).trans t0
  have a1 := (congrFun g T1).trans t1
  let x := ofVDwords (m'.w (d + 2 * i)) (m'.w (d + (2 * i + 1)))
  let y := ofVDwords (m'.w (s + 2 * i)) (m'.w (s + (2 * i + 1)))
  let m2 := ((m'.setV .v21 x).setV .v17 y).setV .v21 (if z then x else y)
  refine T.cons (m' := m'.setV .v21 x) ?_ (T.cons (m' := (m'.setV .v21 x).setV .v17 y) ?_ (T.cons (m' := m2) ?_
    (T.cons (m' := (m2.put (d + 2 * i) (vdword (if z then x else y) 0)).put (d + (2 * i + 1)) (vdword (if z then x else y) 1)) ?_ (T.nil ⟨fun j hj => ?_, g, ?_, ?_⟩))))
  · simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) a0 (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) a0 (2 * i + 1) (by omega) (by omega)]
    rfl
  · have a1' : (m'.setV .v21 x).g T1 = b + BitVec.ofNat 64 (8 * s) := a1
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) a1' (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) a1' (2 * i + 1) (by omega) (by omega)]
    rfl
  · have e18 : ((m'.setV .v21 x).setV .v17 y).v .v18 = if z then BitVec.allOnes 128 else 0 := (v.trans v1)
    simp only [ex, VOp.eval, M.st, Option.map_some, e18, M.vs, M.vn _ _ (show VReg.v21 ≠ .v17 by decide), bif_mask]
    rfl
  · have a0' : m2.g T0 = b + BitVec.ofNat 64 (8 * d) := a0
    have e21 : m2.v .v21 = if z then x else y := M.vs _ _ _
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) a0' (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) a0' (2 * i + 1) (by omega) (by omega), e21]
  · have o (t : Nat) (ht : 2 * i ≤ t) (ht' : t < 2 * n) : m'.w (d + t) = m.w (d + t) := (q t ht').trans (ite_eq_right (by omega))
    have o' (t : Nat) (ht' : t < 2 * n) : m'.w (s + t) = m.w (s + t) := k.w _ (by omega)
    by_cases h1 : j = 2 * i + 1
    · subst h1
      refine (ite_eq_left rfl).trans (Eq.trans ?_ (ite_eq_left (by omega)).symm)
      rw [← o _ (by omega) (by omega), ← o' _ (by omega)]
      by_cases hc : z
      · simp only [hc, ite_true]; exact vdword_ofVDwords_1 _ _
      · simp only [hc, ite_false]; exact vdword_ofVDwords_1 _ _
    · refine (ite_eq_right (by omega)).trans ?_
      by_cases h2 : j = 2 * i
      · subst h2
        refine (ite_eq_left rfl).trans (Eq.trans ?_ (ite_eq_left (by omega)).symm)
        rw [← o _ (by omega) (by omega), ← o' _ (by omega)]
        by_cases hc : z
        · simp only [hc, ite_true]; exact vdword_ofVDwords_0 _ _
        · simp only [hc, ite_false]; exact vdword_ofVDwords_0 _ _
      · refine (ite_eq_right (by omega)).trans ((q j hj).trans (ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl))
  · exact Eq.trans rfl v
  · refine ⟨k.g, fun r hr => ?_, fun j hj => (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (k.w j hj))⟩
    have h := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    exact (((M.vn _ _ h.2.2).trans (M.vn _ _ h.1)).trans (M.vn _ _ h.2.2)).trans (k.v r hr)

abbrev tkW : Nat → Prop := fun j => 36 ≤ j ∧ j < 72 ∨ 144 ≤ j ∧ j < 180 ∨ j = 207

theorem nmask : ∀ z inf : Bool, ((if z = true then BitVec.allOnes 64 else 0) ^^^ BitVec.allOnes 64) ||| (if inf = true then 0 else BitVec.allOnes 64) =
    if (inf && z) = true then 0 else BitVec.allOnes 64 := by decide

/-- The sum taken, unless the digit is zero (`z`); while the accumulator is the point at infinity (`inf`), the entry, from slots 8 and 9. -/
theorem take_ok {m : M} (h0 : m.g .x0 = b) (z inf : Bool) (hz : m.w 191 = if z = true then BitVec.allOnes 64 else 0)
    (hi : m.w 207 = if inf = true then 0 else BitVec.allOnes 64) :
    T b (.block take) m fun m' => (∀ j < 36, m'.w (36 + j) = if z = true then m.w (36 + j) else if inf = true then (if j < 18 then m.w (72 + j) else m.w (36 + j)) else m.w (144 + j)) ∧
      m'.w 207 = (if (inf && z) = true then 0 else BitVec.allOnes 64) ∧ Kv [T0, T1] [.v17, .v18, .v21] tkW m m' := by
  unfold take
  simp only [List.append_assoc]
  have hn : m.w 207 = if ¬ (inf = true) then BitVec.allOnes 64 else 0 := by rw [hi, ite_not]
  refine T.app (T.mono (selw_ok h0 (w := 207) (d := 144) (s := 72) (n := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ hn) fun m1 ⟨a1, k1⟩ => ?_)
  have x1 : m1.g .x0 = b := (k1.g _ (by decide)).trans h0
  have hn1 : m1.w 207 = if ¬ (inf = true) then BitVec.allOnes 64 else 0 := (k1.w _ (by omega)).trans hn
  refine T.app (T.mono (selw_ok x1 (w := 207) (d := 162) (s := 54) (n := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ hn1) fun m2 ⟨a2, k2⟩ => ?_)
  have x2 : m2.g .x0 = b := (k2.g _ (by decide)).trans x1
  have hz2 : m2.w 191 = if z = true then BitVec.allOnes 64 else 0 := (k2.w _ (by omega)).trans ((k1.w _ (by omega)).trans hz)
  refine T.app (T.mono (selw_ok x2 (w := 191) (d := 36) (s := 144) (n := 18) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ hz2) fun m3 ⟨a3, k3⟩ => ?_)
  have x3 : m3.g .x0 = b := (k3.g _ (by decide)).trans x2
  have z3 : m3.w 191 = if z = true then BitVec.allOnes 64 else 0 := (k3.w _ (by omega)).trans hz2
  have i3 : m3.w 207 = if inf = true then 0 else BitVec.allOnes 64 := (k3.w _ (by omega)).trans ((k2.w _ (by omega)).trans ((k1.w _ (by omega)).trans hi))
  have v (j : Nat) (hj : j < 36) : m3.w (36 + j) = if z = true then m.w (36 + j) else if inf = true then (if j < 18 then m.w (72 + j) else m.w (36 + j)) else m.w (144 + j) := by
    have e36 : m2.w (36 + j) = m.w (36 + j) := (k2.w _ (by omega)).trans (k1.w _ (by omega))
    have e144 : m2.w (144 + j) = if inf = true then (if j < 18 then m.w (72 + j) else m.w (36 + j)) else m.w (144 + j) := by
      by_cases hj' : j < 18
      · rw [k2.w _ (by omega), a1 j (by omega)]
        cases inf <;> simp [hj']
      · have := a2 (j - 18) (by omega)
        rw [show 162 + (j - 18) = 144 + j by omega, show 54 + (j - 18) = 36 + j by omega, k1.w _ (by omega), k1.w _ (by omega)] at this
        rw [this]
        cases inf <;> simp [hj']
    rw [a3 j hj, e36, e144]
  obtain ⟨m4, hm⟩ : ∃ m4, (((m3.set T0 (m3.w 191)).set T1 (BitVec.allOnes 64)).set T0 (m3.w 191 ^^^ BitVec.allOnes 64)).set T1 (m3.w 207) = m4 := ⟨_, rfl⟩
  have x4 : m4.g .x0 = b := by rw [← hm]; exact x3
  have k4 : Kp [T0, T1] nW m3 m4 := by
    rw [← hm]
    refine ⟨fun r hr => ?_, rfl, fun _ _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr.1, hr.2, ite_false]
  have t4 : m4.g T0 ||| m4.g T1 = if (inf && z) = true then 0 else BitVec.allOnes 64 := by
    rw [← hm]; simp only [M.set, ite_true, show T1 ≠ T0 by decide, show T0 ≠ T1 by decide, ite_false, z3, i3]; exact nmask z inf
  obtain ⟨m5, hm5⟩ : ∃ m5, (m4.set T0 (m4.g T0 ||| m4.g T1)).put 207 (m4.g T0 ||| m4.g T1) = m5 := ⟨_, rfl⟩
  have kp : Kp [T0, T1] (fun j => j = 207) m3 m5 := by
    rw [← hm5]
    refine ⟨fun r hr => ?_, k4.v, fun j hj => ?_⟩
    · simp only [M.put, M.set, show r ≠ T0 from fun e => hr (by rw [e]; decide), ite_false]; exact k4.g r hr
    · simp only [M.put, M.set, hj, ite_false]; exact k4.w j id
  refine T.cons (m' := m3.set T0 (m3.w 191)) ?_ (T.cons (m' := (m3.set T0 (m3.w 191)).set T1 (BitVec.allOnes 64)) rfl
    (T.cons (m' := ((m3.set T0 (m3.w 191)).set T1 (BitVec.allOnes 64)).set T0 (m3.w 191 ^^^ BitVec.allOnes 64)) rfl (T.cons (m' := m4) ?_
    (T.cons (m' := m4.set T0 (m4.g T0 ||| m4.g T1)) rfl (T.run (m' := m5) ?_ ⟨fun j hj => ?_, ?_, ?_⟩)))))
  · simp only [ex, ix_at (b := b) (m := m3) (n := .x0) (u := 0) (o := 1528) (x0_at x3) 191 rfl (by decide), Option.map_some]
  · have x' : (((m3.set T0 (m3.w 191)).set T1 (BitVec.allOnes 64)).set T0 (m3.w 191 ^^^ BitVec.allOnes 64)).g .x0 = b := x3
    simp only [ex, ix_at (b := b) (n := .x0) (u := 0) (o := 1656) (x0_at x') 207 rfl (by decide), Option.map_some, ← hm]
    rfl
  · have x' : (m4.set T0 (m4.g T0 ||| m4.g T1)).g .x0 = b := x4
    simp only [run, ex, ix_at (b := b) (n := .x0) (u := 0) (o := 1656) (x0_at x') 207 rfl (by decide), Option.map_some, Option.bind_some, ← hm5]
    rfl
  · rw [← hm5]
    simp only [M.put, M.set, show 36 + j ≠ 207 by omega, ite_false]
    rw [k4.w _ id]; exact v j hj
  · rw [← hm5]; simp only [M.put, ite_true]; exact t4
  · exact (((k1.mono' (rs' := [T0, T1]) (W' := tkW) (fun _ h => h) fun j h => by simp only [tkW]; omega).trans k2 (fun _ h => h) (fun _ h => h) fun j h => by simp only [tkW]; omega).trans
      k3 (fun _ h => h) (fun _ h => h) fun j h => by simp only [tkW]; omega).trans (kp.kv []) (fun _ h => h) (by simp) fun j h => by simp only [tkW]; omega

/-! ## A digit's point -/

/-- Table `j`. -/
abbrev tau (E : Env) (j : Nat) : Addr := E.sy "VG_P521_COMB" + BitVec.ofNat 64 (9216 * j)

abbrev hdR : List Reg := B 1 :: dgR

/-- The next digit, and its selection started. -/
structure Hd (b : Addr) (S c : Nat) (m m' : M) : Prop where
  sp : Sp b (tau m.e (min (39 - c) 37)) (BitVec.ofNat 64 (mag (S % 256)) - 1) 1 m'
  w : m'.w 190 = BitVec.ofNat 64 (S % 256)
  s : wnum (m'.sl 20) = S / 16384
  e : m'.e = m.e
  kp : Kv hdR (.v24 :: spV) dgW m m'

theorem head_ok {m : M} (h0 : m.g .x0 = b) (H : ∀ j < 38, Tn 9216 b m.e (tau m.e j)) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 39) (hl : m.ln 0 = BitVec.ofNat 64 c) :
    T b (.block (Comb.digit ++ index ++ table ++ start)) m (Hd b (wnum (m.sl 20)) c m) := by
  simp only [List.append_assoc]
  have hd : wnum (m.sl 20) % 256 < 256 := Nat.mod_lt _ (by decide)
  refine T.app (T.mono (T.env' (Comb.digit_ok h0)) fun m1 ⟨⟨b1, w1, s1, k1⟩, e1⟩ => ?_)
  refine T.app (T.mono (T.env' (index_ok hd b1)) fun m2 ⟨⟨b2, k2⟩, e2⟩ => ?_)
  have l2 : m2.ln 0 = BitVec.ofNat 64 c := (congrArg (BitVec.extractLsb' (64 * 0) 64) ((congrFun k2.v _).trans (congrFun k1.v _))).trans hl
  refine T.app (T.mono (T.env' (table_ok l2 hc)) fun m3 ⟨⟨t3, k3⟩, e3⟩ => ?_)
  have e3' : m3.e = m.e := e3.trans (e2.trans e1)
  have t3' : m3.g T0 = tau m.e (min (39 - c) 37) := by rw [t3, e2, e1]
  refine T.mono (T.env' (start_ok (by rw [e3']; exact H _ (by omega)) t3' ((k3.g _ (by decide)).trans b2))) fun m4 ⟨⟨I, k4⟩, e4⟩ => ?_
  have f1 := ((k1.mono (rs' := hdR) (by decide) fun _ h => h).trans k2 (by decide) fun _ h => absurd h id).trans k3 (by decide) fun _ h => absurd h id
  exact ⟨I, (k4.w _ id).trans ((k3.w _ id).trans ((k2.w _ id).trans w1)),
    (wnum_congr fun i _ => congrArg BitVec.toNat ((k4.w _ id).trans ((k3.w _ id).trans (k2.w _ id)))).trans s1, e4.trans e3',
    (f1.kv (.v24 :: spV)).trans k4 (by decide) (fun _ h => h) fun _ h => absurd h id⟩

abbrev ptR : List Reg := .x30 :: hdR
abbrev ptW : Nat → Prop := fun j => entW j ∨ dgW j

/-- The digit's point, in slots 13 and 14. -/
structure Pt (b : Addr) (C : Curve) (S c : Nat) (m m' : M) : Prop where
  bd : Bd [13, 14] m'
  x : mag (S % 256) ≠ 0 → ev C.p m' 13 * R55 C = tw C m.e (tau m.e (min (39 - c) 37)) (144 * (mag (S % 256) - 1))
  y : mag (S % 256) ≠ 0 → ∃ y, ev C.p m' 14 = sgn (decide (S % 256 / 128 = 1)) y ∧ y * R55 C = tw C m.e (tau m.e (min (39 - c) 37)) (144 * (mag (S % 256) - 1) + 72)
  w : m'.w 190 = BitVec.ofNat 64 (S % 256)
  s : wnum (m'.sl 20) = S / 16384
  e : m'.e = m.e
  kp : Kv ptR (.v24 :: spV) ptW m m'

/-- The other 63 entries. -/
theorem selL_ok {τ : Addr} {x : BitVec 64} {m2 : M} (hTn : Tn 9216 b m2.e τ) (t2 : m2.g T1 = BitVec.ofNat 64 7) (p2 : m2.g .x30 = τ + BitVec.ofNat 64 (144 * 1)) (S2 : Se τ x 1 m2) :
    T b (.loop (.block (sel9 ++ ([.addImm .x .x30 .x30 1296, .subImm .x T1 T1 1] : List Instr))) (.nonzero .x T1)) m2 fun m' => Se τ x 64 m' ∧ m'.e = m2.e ∧ Kv [.x30, T1] selV nW m2 m' := by
  refine T.loop (fun i m' => i ≤ 7 ∧ m'.g T1 = BitVec.ofNat 64 i ∧ m'.g .x30 = τ + BitVec.ofNat 64 (144 * (64 - 9 * i)) ∧ Se τ x (64 - 9 * i) m' ∧ m'.e = m2.e ∧ Kv [.x30, T1] selV nW m2 m')
    (n := 6) (fun i m' ⟨hi, t, p, I, e, k⟩ => ?_) (fun m3 ⟨_, _, _, S3, e3, k3⟩ => ⟨S3, e3, k3⟩) ⟨by decide, t2, p2, S2, rfl, Kv.refl _ _ _ _⟩
  · refine T.app (T.mono (sel9_ok (by rw [e]; exact hTn) (by omega) p I) fun m'' ⟨J, v⟩ => ?_)
    have t' : m''.g T1 - 1#64 = BitVec.ofNat 64 i := by
      rw [v.g, t]
      exact (by decide : ∀ i < 7, BitVec.ofNat 64 (i + 1) - 1#64 = BitVec.ofNat 64 i) i (by omega)
    obtain ⟨m4, hm⟩ : ∃ m4, (m''.set .x30 (m''.g .x30 + 1296#64)).set T1 (m''.g T1 - 1#64) = m4 := ⟨_, rfl⟩
    refine T.run (m' := m4) (by rw [← hm]; rfl) ?_
    have g4 : m4.g T1 = BitVec.ofNat 64 i := by rw [← hm]; exact t'
    have e5 : 64 - 9 * (i + 1) + 9 = 64 - 9 * i := by omega
    rw [e5] at J
    refine ⟨⟨by omega, g4, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [← hm]
      show m''.g .x30 + BitVec.ofNat 64 (144 * 9) = _
      rw [v.g, p, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, e5]
    · rw [← hm]; exact ⟨J.a, J.c, J.o, J.q⟩
    · rw [← hm]; exact v.e.trans e
    · refine k.trans (rs' := [.x30, T1]) (vs' := selV) (W' := nW) ⟨fun r hr => ?_, fun r hr => ?_, fun j _ => ?_⟩ (fun _ h => h) (fun _ h => h) fun _ h => h
      · rw [← hm]; exact ((ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide))).trans (congrFun v.g r)
      · rw [← hm]; exact v.v r hr
      · rw [← hm]; exact congrFun v.w j
    · rw [g4]
      exact (by decide : ∀ i < 7, BitVec.ofNat 64 i = 0 ↔ i = 0) i (by omega)

theorem point_ok (H : Crv C) {m : M} (cx : Cx b m) (hT : ∀ j < 38, Tn 9216 b m.e (tau m.e j)) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 39) (hl : m.ln 0 = BitVec.ofNat 64 c) :
    T b point m (Pt b C (wnum (m.sl 20)) c m) := by
  refine T.callE fun n gn vn wn en => ?_
  have k0 : Kp ptR nW m n := ⟨fun r hr => gn r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide), vn, fun _ _ => by rw [wn]⟩
  have en20 : wnum (n.sl 20) = wnum (m.sl 20) := wnum_congr fun i _ => by unfold M.sl M.l; rw [wn]
  refine T.seq ?_
  rw [List.append_assoc, ← en20]
  have hd : wnum (n.sl 20) % 256 < 256 := Nat.mod_lt _ (by decide)
  have ln : n.ln 0 = BitVec.ofNat 64 c := by unfold M.ln; rw [vn]; exact hl
  refine T.app (T.mono (head_ok (c := c) ((k0.g _ (by decide)).trans cx.x0) (by rw [en]; exact hT) hc ln) fun m1 h1 => ?_)
  generalize wnum (n.sl 20) = S at *
  generalize hτ : tau n.e (min (39 - c) 37) = τ at *
  have hm' : tau m.e (min (39 - c) 37) = τ := by rw [← hτ, en]
  have hTn : Tn 9216 b n.e τ := by rw [en, ← hm']; exact hT _ (by omega)
  obtain ⟨x, hx⟩ : ∃ x, BitVec.ofNat 64 (mag (S % 256)) - 1 = x := ⟨_, rfl⟩
  obtain ⟨I, w1, s1, e1, k1⟩ := h1
  rw [hτ, hx] at I
  obtain ⟨m2, hm⟩ : ∃ m2, ((m1.setV .v29 (setLane (m1.v .v29) 64 0 (m1.g .x30))).set .x30 ((setLane (m1.v .v29) 64 0 (m1.g .x30)).extractLsb' (64 * 1) 64)).set T1 7#64 = m2 := ⟨_, rfl⟩
  refine T.cons (ins_ex (by decide)) (T.run (m' := m2) (by rw [← hm]; rfl) ?_)
  have p2 : m2.g .x30 = τ + BitVec.ofNat 64 (144 * 1) := by rw [← hm]; exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_right (by decide))).trans I.p
  have l2 : (m2.v .v29).extractLsb' (64 * 0) 64 = n.g .x30 := by rw [← hm]; exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)).trans (k1.g _ (by decide))
  have t2 : m2.g T1 = BitVec.ofNat 64 7 := by rw [← hm]; rfl
  have e2 : m2.e = n.e := by rw [← hm]; exact e1
  have k2 : Kv [.x30, T1] [.v29] nW m1 m2 := by
    rw [← hm]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun _ _ => rfl⟩
  clear hm
  have v2 : ∀ r, r ≠ .v29 → m2.v r = m1.v r := fun r hr => k2.v r (by simp [hr])
  have S2 : Se τ x 1 m2 := ⟨(v2 _ (by decide)).trans I.s.a, (v2 _ (by decide)).trans I.s.c, (v2 _ (by decide)).trans I.s.o,
    fun i hi => by rw [v2 _ ((by decide : ∀ i < 9, Q i ≠ .v29) i hi), e2, ← e1]; exact I.s.q i hi⟩
  refine T.seq (T.mono (selL_ok (by rw [e2]; exact hTn) t2 p2 S2) fun m3 ⟨S3, e3', k3⟩ => ?_)
  have e3 := e3'.trans e2
  obtain ⟨m4, hm⟩ : ∃ m4, m3.set .x30 ((m3.v .v29).extractLsb' (64 * 0) 64) = m4 := ⟨_, rfl⟩
  refine T.cons (m' := m4) (by rw [← hm]; rfl) ?_
  have g4 : m4.g .x30 = n.g .x30 := by rw [← hm]; simp only [M.set, ite_true]; exact (congrArg (BitVec.extractLsb' (64 * 0) 64) (k3.v _ (by decide))).trans l2
  have k4 : Kp [.x30] nW m3 m4 := by rw [← hm]; exact kp_set _ _ _
  have e4 : m4.e = n.e := by rw [← hm]; exact e3
  clear hm
  have f1 : Kv ptR (.v24 :: spV) dgW n m2 := (k1.mono' (rs' := ptR) (fun _ h => .tail _ h) fun _ h => h).trans k2 (by decide) (by decide) fun _ h => absurd h id
  have f2 : Kv ptR (.v24 :: spV) dgW n m4 := (f1.trans k3 (by decide) (fun _ h => .tail _ (.tail _ h)) fun _ h => absurd h id).trans (k4.kv []) (by decide) (by simp) fun _ h => absurd h id
  have w4 (j : Nat) : m4.w j = m1.w j := (k4.w _ id).trans ((k3.w _ id).trans (k2.w _ id))
  refine T.mono (T.env' (finish_ok H (d := S % 256) (τ := τ) ((cx.kp k0 (by decide) (by decide)).kv f2 (by decide) (by decide)) hd ((w4 _).trans w1) fun i hi => ?_)) fun m5 ⟨r, e5⟩ =>
    ⟨(r.kp.g _ (by decide)).trans g4, r.bd, ?_, ?_, (r.kp.w _ (by omega)).trans ((w4 _).trans w1),
    (wnum_congr fun i _ => congrArg BitVec.toNat ((r.kp.w _ (by omega)).trans (w4 _))).trans s1, e5.trans (e4.trans en), ?_⟩
  · rw [k4.v, hx, e4, ← e3]; exact S3.q i hi
  · rw [hm']; intro h; have := r.x h; rwa [e4, en] at this
  · rw [hm']; intro h; have := r.y h; rwa [e4, en] at this
  · exact (((k0.kv (.v24 :: spV)).mono' (W' := ptW) (fun _ h => h) fun _ h => absurd h id).trans f2 (fun _ h => h) (fun _ h => h) fun _ h => .inr h).trans (r.kp.kv []) (by decide) (by simp) fun _ h => .inl h

/-! ## The loop -/

/-- The comb's tables, with the entries `xy`. -/
structure Tbs (b : Addr) (C : Curve) (xy : Nat → Nat → Fe C × Fe C) (E : Env) : Prop where
  tn : ∀ j < 38, Tn 9216 b E (tau E j)
  x : ∀ j < 38, ∀ e < 64, tw C E (tau E j) (144 * e) = (xy j e).1 * R55 C
  y : ∀ j < 38, ∀ e < 64, tw C E (tau E j) (144 * e + 72) = (xy j e).2 * R55 C

/-- Digit `j`'s entry, from table `l`. -/
theorem ent_x (H : Crv C) {xy : Nat → Nat → Fe C × Fe C} {E : Env} (t : Tbs b C xy E) {l k j : Nat} (hl : l < 38) {X Y : Fe C}
    (hX : mag (dS (2 * k) j % 256) ≠ 0 → X * R55 C = tw C E (tau E l) (144 * (mag (dS (2 * k) j % 256) - 1)))
    (hY : mag (dS (2 * k) j % 256) ≠ 0 → ∃ y, Y = sgn (decide (dS (2 * k) j % 256 / 128 = 1)) y ∧ y * R55 C = tw C E (tau E l) (144 * (mag (dS (2 * k) j % 256) - 1) + 72))
    (h0 : bmag 7 k j ≠ 0) : X = (xy l (ei k j)).1 ∧ Y = sgn (decide (bcar 7 k (j + 1) = 1)) (xy l (ei k j)).2 := by
  rw [mag_b] at hX hY
  obtain ⟨y, e1, e2⟩ := hY h0
  have ee : ei k j = bmag 7 k j - 1 := ite_eq_right h0
  have := ei_lt k j
  rw [ee] at this ⊢
  refine ⟨r55 H ((hX h0).trans (t.x l hl _ this)), ?_⟩
  rw [e1, r55 H (e2.trans (t.y l hl _ this)), show dS (2 * k) j % 256 / 128 = bcar 7 k (j + 1) from (dbits_car k j).1.symm]

theorem Acc.sm {n o : Nat} {A : J3 C.p} {m m' : M} (h : Acc n A m) (s : ∀ t < 4, Sm m' (o + t) m (n + t)) : Acc o A m' :=
  ⟨(s 0 (by decide)).ev.trans h.x, (s 1 (by decide)).ev.trans h.y, (s 2 (by decide)).ev.trans h.zz, (s 3 (by decide)).ev.trans h.zzz, fun j hj => (s j hj).lt (h.lt j hj)⟩

abbrev bdV : List VReg := .v30 :: .v21 :: .v24 :: spV
abbrev bdW : Nat → Prop := fun j => j < 189 ∨ j = 190 ∨ j = 191 ∨ j = 207

/-- The step's accumulator, from its entry in slots 13 and 14 while `inf`. -/
theorem J3.step_congr {A : J3 C.p} {z inf : Bool} {x y x' y' : Fe C} (h : z = false → x = x' ∧ y = y') : A.step z inf x y = A.step z inf x' y' := by
  cases z
  · obtain ⟨rfl, rfl⟩ := h rfl; rfl
  · rfl

/-- A pass with `i` rounds left: the stream of digits `S`, `2 k` when `V`, from digit `o`; the pass's sums `a`. -/
structure LI (b : Addr) (C : Curve) (V : Prop) (xy : Nat → Nat → Fe C × Fe C) (S k o : Nat) (a : Nat → Int) (m₀ : M) (i : Nat) (m : M) : Prop where
  cx : Cx b m
  l0 : m.ln 0 = BitVec.ofNat 64 i
  l1 : m.ln 1 = m₀.ln 1
  hi : i ≤ 38
  e : m.e = m₀.e
  a : ∃ (A : J3 C.p) (inf : Bool), Acc 4 A m ∧ m.w 207 = (if inf = true then 0 else BitVec.allOnes 64) ∧ (inf = true → A.Z = 1) ∧ (V → Inv C (a (38 - i)) inf A)
  bd : Bd [13, 14] m
  r : V → 1 ≤ i → bmag 7 k (2 * (38 - i) + o) ≠ 0 → ev C.p m 13 = (xy (38 - i) (ei k (2 * (38 - i) + o))).1 ∧
    ev C.p m 14 = sgn (decide (bcar 7 k (2 * (38 - i) + o + 1) = 1)) (xy (38 - i) (ei k (2 * (38 - i) + o))).2
  z : m.w 191 = if mag (dS S (2 * (38 - i) + o) % 256) = 0 then BitVec.allOnes 64 else 0
  s : wnum (m.sl 20) = dS S (2 * (39 - i) + o)
  fr : Kv stepR bdV bdW m₀ m

theorem dS_two (S j : Nat) : dS S j / 16384 = dS S (j + 2) := by
  rw [show (16384 : Nat) = 128 * 128 from rfl, ← Nat.div_div_eq_div_mul, dS_next, dS_next]

theorem body_ok (H : Crv C) {kmax S k o : Nat} {xy : Nat → Nat → Fe C × Fe C} {a : Nat → Int} {V : Prop}
    (hV : V → HypP C kmax xy k ∧ S = 2 * k ∧ PassOk C xy k o a) {m₀ m : M} (t : Tbs b C xy m₀.e) {i : Nat} (I : LI b C V xy S k o a m₀ (i + 1) m) :
    T b Comb.body m fun m' => LI b C V xy S k o a m₀ i m' ∧ (m'.g T0 = 0 ↔ i = 0) := by
  have hi := I.hi
  refine T.seq (T.mono (head_ok (c := i + 1) I.cx.x0 (by rw [I.e]; exact t.tn) (by omega) I.l0) fun m1 h1 => ?_)
  obtain ⟨A, inf, hA, hinf, hZ, hP⟩ := I.a
  have c1 := I.cx.kv h1.kp (by decide) (by decide)
  have s1 (n : Nat) (hn : n < 20) : Sm m1 n m n := h1.kp.sm fun i hi => by simp only [dgW]; omega
  have hA1 : Acc 4 A m1 := hA.sm fun t _ => s1 _ (by omega)
  have b1 : Bd [13, 14] m1 := fun n hn => (s1 n (by revert n; decide)).lt (I.bd n hn)
  refine T.seq (T.mono (T.env' (madd_ok H c1 h1.sp hA1 b1)) fun m2 ⟨⟨a2, u2, v2, lu2, lv2, I2, k2⟩, e2⟩ => ?_)
  rw [(s1 13 (by decide)).ev, (s1 14 (by decide)).ev] at a2
  rw [(s1 13 (by decide)).ev] at u2
  rw [(s1 14 (by decide)).ev] at v2
  simp only [List.append_assoc]
  have c2 := c1.kv k2 (by decide) (by decide)
  have hj : 38 - (i + 1) = 37 - i := by omega
  obtain ⟨zb, hzb⟩ : ∃ zb, decide (mag (dS S (2 * (37 - i) + o) % 256) = 0) = zb := ⟨_, rfl⟩
  have hz : m2.w 191 = if zb = true then BitVec.allOnes 64 else 0 := by
    rw [k2.w _ (by omega), h1.kp.w _ (by omega), I.z, hj]
    subst hzb
    by_cases hc : mag (dS S (2 * (37 - i) + o) % 256) = 0 <;> simp only [hc, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
  have hi2 : m2.w 207 = if inf = true then 0 else BitVec.allOnes 64 := (k2.w _ (by omega)).trans ((h1.kp.w _ (by omega)).trans hinf)
  refine T.app (T.mono (T.env' (take_ok c2.x0 zb inf hz hi2)) fun m3 ⟨⟨a3, i3, k3⟩, e3⟩ => ?_)
  have c3 := c2.kv k3 (by decide) (by decide)
  have w3 (j : Nat) (h1' : 180 ≤ j) (h2' : j ≠ 207) : m3.w j = m1.w j := (k3.w _ (by omega)).trans (k2.w _ (by omega))
  have hS : wnum (m.sl 20) = dS S (2 * (38 - i) + o) := by rw [I.s]; exact congrArg (dS S) (by omega)
  have hd : dS S (2 * (38 - i) + o) % 256 < 256 := Nat.mod_lt _ (by decide)
  have w1 := h1.w
  have q3 := I2.s.q
  rw [hS] at w1 q3
  obtain ⟨m4, hm⟩ : ∃ m4, m3.set (B 0) (BitVec.ofNat 64 (dS S (2 * (38 - i) + o) % 256)) = m4 := ⟨_, rfl⟩
  refine T.app (T.cons (m' := m4) ?_ (T.nil ?_))
  · simp only [ex, ix_at (b := b) (m := m3) (n := .x0) (u := 0) (o := 1520) (x0_at c3.x0) 190 rfl (by decide), Option.map_some, w3 190 (by decide) (by decide), w1, hm]
  have b4 : m4.g (B 0) = BitVec.ofNat 64 (dS S (2 * (38 - i) + o) % 256) := by rw [← hm]; simp only [M.set, ite_true]
  have k4 : Kp [B 0] nW m3 m4 := by rw [← hm]; exact kp_set _ _ _
  have e4 : m4.e = m3.e := by rw [← hm]; rfl
  clear hm
  refine T.app (T.mono (T.env' (index_ok hd b4)) fun m5 ⟨⟨b5, k5⟩, e5⟩ => ?_)
  have c5 := (c3.kp k4 (by decide) (by decide)).kp k5 (by decide) (by decide)
  refine T.app (T.mono (T.env' (zero_ok c5.x0 (mag_le hd) b5)) fun m6 ⟨⟨z6, k6⟩, e6⟩ => ?_)
  have c6 := c5.kp k6 (by decide) (by decide)
  have e6' : m6.e = m2.e := e6.trans (e5.trans (e4.trans e3))
  have v6 : m6.v = m3.v := k6.v.trans (k5.v.trans k4.v)
  have w6 (j : Nat) (hj : j ≠ 191) : m6.w j = m3.w j := (k6.w _ hj).trans ((k5.w _ id).trans (k4.w _ id))
  refine T.app (T.mono (T.env' (finish_ok H (τ := tau m.e (min (39 - (i + 1)) 37)) c6 hd ((w6 _ (by decide)).trans ((w3 _ (by decide) (by decide)).trans w1)) fun n hn => ?_)) fun m7 ⟨F, e7⟩ => ?_)
  · rw [v6, k3.v _ ((by decide : ∀ n < 9, Q n ∉ [VReg.v17, .v18, .v21]) n hn), e6']
    exact q3 n hn
  have c7 := c6.kp F.kp (by decide) (by decide)
  have v7 : m7.v = m3.v := F.kp.v.trans v6
  have v30 : m7.v .v30 = m.v .v30 := (congrFun v7 _).trans ((k3.v _ (by decide)).trans ((k2.v _ (by decide)).trans (h1.kp.v _ (by decide))))
  have l7 : m7.ln 0 = BitVec.ofNat 64 (i + 1) := (congrArg (BitVec.extractLsb' (64 * 0) 64) v30).trans I.l0
  refine T.mono (T.env' (next_ok m7 l7 (by omega))) fun m8 ⟨⟨n0, n1, nz, k8⟩, e8⟩ => ⟨?_, nz⟩
  have s8 (n : Nat) : Sm m8 n m7 n := fun i _ => k8.w _ id
  have w7 (j : Nat) (hj : ¬ entW j) (hj' : j ≠ 191) : m7.w j = m3.w j := (F.kp.w _ hj).trans (w6 _ hj')
  have em : m6.e = m.e := e6'.trans (e2.trans h1.e)
  have s4 (t : Nat) (ht : t < 4) : Sm m8 (4 + t) m3 (4 + t) := fun i hi => (k8.w _ id).trans (w7 _ (by omega) (by omega))
  -- The step.
  have hA8 : Acc 4 (A.step zb inf (ev C.p m 13) (ev C.p m 14)) m8 := by
    unfold J3.step
    cases zb
    · cases inf
      · simp only [Bool.false_eq_true, ite_false]
        refine a2.sm fun t ht => (s4 t ht).trans fun i hi => ?_
        rw [show 9 * (4 + t) + i = 36 + (9 * t + i) by omega, a3 _ (by omega)]
        simp only [Bool.false_eq_true, ite_false]
        exact congrArg m2.w (by omega)
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        have z1 := hZ rfl
        have w8 (j : Nat) (hj : j < 36) : m8.w (36 + j) = if j < 18 then m2.w (72 + j) else m2.w (36 + j) := by
          rw [k8.w _ id, w7 _ (by omega) (by omega), a3 j hj]; simp only [Bool.false_eq_true, ite_false, ite_true]
        have sx : Sm m8 4 m2 8 := fun i hi => by rw [show 9 * 4 + i = 36 + i by omega, w8 i (by omega), ite_eq_left (by omega)]
        have sy : Sm m8 5 m2 9 := fun i hi => by rw [show 9 * 5 + i = 36 + (9 + i) by omega, w8 _ (by omega), ite_eq_left (by omega)]; exact congrArg m2.w (by omega)
        have sz (t : Nat) (ht : t < 2) : Sm m8 (6 + t) m2 (6 + t) := fun i hi => by
          rw [show 9 * (6 + t) + i = 36 + (18 + 9 * t + i) by omega, w8 _ (by omega), ite_eq_right (by omega)]
        have s2z (t : Nat) (ht : t < 2) : Sm m2 (6 + t) m1 (6 + t) := k2.sm fun i hi => by simp only [mW]; omega
        refine ⟨sx.ev.trans (u2.trans ?_), sy.ev.trans (v2.trans ?_), ((sz 0 (by decide)).trans (s2z 0 (by decide))).ev.trans (hA1.zz.trans ?_),
          ((sz 1 (by decide)).trans (s2z 1 (by decide))).ev.trans (hA1.zzz.trans ?_), fun j hj i hi => ?_⟩
        · rw [z1]; grind
        · rw [z1]; grind
        · rw [z1]
        · rw [z1]
        · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
          · exact sx.lt lu2 i hi
          · exact sy.lt lv2 i hi
          · exact ((sz 0 (by decide)).trans (s2z 0 (by decide))).lt (hA1.lt 2 (by decide)) i hi
          · exact ((sz 1 (by decide)).trans (s2z 1 (by decide))).lt (hA1.lt 3 (by decide)) i hi
    · simp only [ite_true]
      refine hA1.sm fun t ht => (s4 t ht).trans fun i hi => ?_
      rw [show 9 * (4 + t) + i = 36 + (9 * t + i) by omega, a3 _ (by omega)]
      simp only [ite_true]
      exact (k2.w _ (by omega)).trans (congrArg m1.w (by omega))
  refine ⟨c7.kv k8 (by decide) (by decide), n0, n1.trans ((congrArg (BitVec.extractLsb' (64 * 1) 64) v30).trans I.l1), by omega, e8.trans (e7.trans (em.trans I.e)),
    ⟨_, inf && zb, hA8, ?_, ?_, fun v => ?_⟩, fun n hn => (s8 n).lt (F.bd n hn), fun v h1i h0 => ?_, ?_, ?_, ?_⟩
  · rw [k8.w _ id, w7 _ (by omega) (by omega)]; exact i3
  · intro h
    rw [Bool.and_eq_true] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hZ rfl
  · obtain ⟨h, rfl, hp⟩ := hV v
    have hz' : zb = decide (bmag 7 k (2 * (37 - i) + o) = 0) := by rw [← hzb, mag_b]
    have := hp (37 - i) (by omega) (hj ▸ hP v) hz'
    rw [show 37 - i + 1 = 38 - i by omega] at this
    rw [J3.step_congr (x' := (xy (37 - i) (ei k (2 * (37 - i) + o))).1) fun h0 => ?_]
    · exact this
    · have r := I.r v (by omega) (by rw [hj]; rw [h0] at hz'; exact of_decide_eq_false hz'.symm)
      rw [hj] at r
      exact r
  · rw [(s8 13).ev, (s8 14).ev]
    have hj' : min (39 - (i + 1)) 37 = 38 - i := by omega
    rw [hj'] at F
    have F1 := F.x
    have F2 := F.y
    rw [em, I.e] at F1 F2
    obtain ⟨h, rfl, -⟩ := hV v
    exact ent_x H t (by omega) F1 F2 h0
  · rw [k8.w _ id, F.kp.w _ (by omega), z6]
  · refine (wnum_congr fun i hi => congrArg BitVec.toNat ((k8.w _ id).trans ((w7 _ (by omega) (by omega)).trans (w3 _ (by omega) (by omega))))).trans (h1.s.trans ?_)
    rw [hS, dS_two]
    exact congrArg (dS S) (by omega)
  · have f1 := (((I.fr.trans h1.kp (by decide) (by decide) (by omega)).trans k2 (fun _ h => h) (by decide) (by omega)).trans k3 (by decide) (by decide) (by omega)).trans (k4.kv []) (by decide) (by simp) fun _ h => absurd h id
    exact (((f1.trans (k5.kv []) (by decide) (by simp) fun _ h => absurd h id).trans (k6.kv []) (by decide) (by simp) (by omega)).trans (F.kp.kv []) (by decide) (by simp) (by omega)).trans k8 (by decide) (by decide) fun _ h => absurd h id

/-! ## A pass -/

theorem LI.set30 {V : Prop} {xy : Nat → Nat → Fe C × Fe C} {S k o : Nat} {a : Nat → Int} {m₀ m : M} {i : Nat} (I : LI b C V xy S k o a m₀ i m) (x : BitVec 64) :
    LI b C V xy S k o a m₀ i (m.set .x30 x) :=
  ⟨⟨I.cx.x0, I.cx.msk⟩, I.l0, I.l1, I.hi, I.e, let ⟨A, inf, h1, h2, h3, h4⟩ := I.a; ⟨A, inf, h1.sm fun _ _ _ _ => rfl, h2, h3, h4⟩,
    fun n hn i hi => I.bd n hn i hi, fun v h1 h0 => I.r v h1 h0, I.z, I.s, I.fr.trans ((kp_set _ _ _).kv []) (by decide) (by simp) fun _ h => absurd h id⟩

/-- The pass: from the accumulator `A`, with digits from the stream in slot 20. Its sums are those of the loop from a state that
differs only in registers and word 208, where it keeps its return address. -/
theorem pass_ok (H : Crv C) {kmax S k o : Nat} {xy : Nat → Nat → Fe C × Fe C} {a : Nat → Int} {V : Prop}
    (hV : V → HypP C kmax xy k ∧ S = 2 * k ∧ PassOk C xy k o a) {m : M} (cx : Cx b m) (t : Tbs b C xy m.e) {j : Nat} (hj : 1 ≤ j ∧ j ≤ 38) (l0 : m.ln 0 = BitVec.ofNat 64 (j + 1))
    (hs : wnum (m.sl 20) = dS S (2 * (38 - j) + o)) {A : J3 C.p} {inf : Bool} (hA : Acc 4 A m) (hw : m.w 207 = if inf = true then 0 else BitVec.allOnes 64) (hZ : inf = true → A.Z = 1)
    (hP : V → Inv C (a (38 - j)) inf A) :
    T b pass m fun m' => ∃ m₁, Kv stepR [] (fun j => j = 208) m m₁ ∧ m₁.e = m.e ∧ LI b C V xy S k o a m₁ 0 m' := by
  refine T.callE fun n gn vn wn en => ?_
  have k0 : Kv stepR [] nW m n := ⟨fun r hr => gn r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide), fun _ _ => by rw [vn], fun _ _ => by rw [wn]⟩
  have cn := cx.kv k0 (by decide) (by decide)
  have sn (j : Nat) : n.w j = m.w j := by rw [wn]
  obtain ⟨n1, hn1⟩ : ∃ n1, n.put 208 (n.g .x30) = n1 := ⟨_, rfl⟩
  refine T.seq (T.cons (m' := n1) ?_ (T.nil ?_))
  · simp only [ex, ix_at (b := b) (m := n) (n := .x0) (u := 0) (o := 1664) (x0_at cn.x0) 208 rfl (by decide), Option.map_some, hn1]
  have k1 : Kp [] (fun j => j = 208) n n1 := by rw [← hn1]; exact ⟨fun _ _ => rfl, rfl, fun i hi => ite_eq_right hi⟩
  have w1 : n1.w 208 = n.g .x30 := by rw [← hn1]; simp only [M.put, ite_true]
  have c1 := cn.kp k1 (by decide) (by decide)
  have vn1 : n1.v = m.v := k1.v.trans vn
  have ln1 : n1.ln 0 = BitVec.ofNat 64 (j + 1) := by unfold M.ln; rw [vn1]; exact l0
  have en1 : n1.e = m.e := by rw [← hn1]; exact en
  have s1 : wnum (n1.sl 20) = dS S (2 * (38 - j) + o) := (wnum_congr fun i _ => congrArg BitVec.toNat ((k1.w _ (by omega)).trans (sn _))).trans hs
  refine T.seq (T.mono (point_ok H c1 (by rw [en1]; exact t.tn) (c := j + 1) (by omega) ln1) fun m2 p2 => ?_)
  rw [s1] at p2
  have c2 := c1.kv p2.kp (by decide) (by decide)
  have hd : dS S (2 * (38 - j) + o) % 256 < 256 := Nat.mod_lt _ (by decide)
  obtain ⟨m3, hm⟩ : ∃ m3, m2.set (B 0) (BitVec.ofNat 64 (dS S (2 * (38 - j) + o) % 256)) = m3 := ⟨_, rfl⟩
  simp only [List.append_assoc]
  refine T.seq (T.app (T.cons (m' := m3) ?_ (T.nil ?_)))
  · simp only [ex, ix_at (b := b) (m := m2) (n := .x0) (u := 0) (o := 1520) (x0_at c2.x0) 190 rfl (by decide), Option.map_some, p2.w, hm]
  have b3 : m3.g (B 0) = BitVec.ofNat 64 (dS S (2 * (38 - j) + o) % 256) := by rw [← hm]; simp only [M.set, ite_true]
  have k3 : Kp [B 0] nW m2 m3 := by rw [← hm]; exact kp_set _ _ _
  have e3 : m3.e = m2.e := by rw [← hm]; rfl
  clear hm
  refine T.app (T.mono (T.env' (index_ok hd b3)) fun m4 ⟨⟨b4, k4⟩, e4⟩ => ?_)
  have c4 := (c2.kp k3 (by decide) (by decide)).kp k4 (by decide) (by decide)
  refine T.app (T.mono (T.env' (zero_ok c4.x0 (mag_le hd) b4)) fun m5 ⟨⟨z5, k5⟩, e5⟩ => ?_)
  have c5 := c4.kp k5 (by decide) (by decide)
  have v5 : m5.v .v30 = n1.v .v30 := (congrFun k5.v _).trans ((congrFun k4.v _).trans ((congrFun k3.v _).trans (p2.kp.v _ (by decide))))
  refine T.mono (T.env' (next_ok m5 (k := j) ((congrArg (BitVec.extractLsb' (64 * 0) 64) v5).trans ln1) (by omega))) fun m6 ⟨⟨o0, o1, _, k6⟩, e6⟩ => ?_
  have w6 (j : Nat) (hj : j ≠ 191) : m6.w j = m2.w j := (k6.w _ id).trans ((k5.w _ hj).trans ((k4.w _ id).trans (k3.w _ id)))
  have s6 (q : Nat) (hq : q < 21) : Sm m6 q m2 q := fun i hi => w6 _ (by omega)
  have S6 (q : Nat) (hq : q < 12) : Sm m6 q m q := fun i hi => (s6 q (by omega) i hi).trans ((p2.kp.w _ (by omega)).trans ((k1.w _ (by omega)).trans (sn _)))
  have em6 : m6.e = n1.e := e6.trans (e5.trans (e4.trans (e3.trans p2.e)))
  have I0 : LI b C V xy S k o a n1 j m6 := by
    refine ⟨c5.kv k6 (by decide) (by decide), o0, o1.trans (congrArg (BitVec.extractLsb' (64 * 1) 64) v5), hj.2, em6,
      ⟨A, inf, hA.sm fun t ht => S6 _ (by omega), ?_, hZ, hP⟩, fun q hq => (s6 q (by revert q; decide)).lt (p2.bd q hq), fun v _ h0 => ?_, ?_, ?_, ?_⟩
    · rw [w6 _ (by decide), p2.kp.w _ (by omega), k1.w _ (by omega), sn]; exact hw
    · obtain ⟨h, rfl, -⟩ := hV v
      have x := p2.x
      have y := p2.y
      rw [en1, show min (39 - (j + 1)) 37 = 38 - j by omega] at x y
      rw [(s6 13 (by decide)).ev, (s6 14 (by decide)).ev]
      exact ent_x H t (l := 38 - j) (by omega) x y h0
    · exact (k6.w _ id).trans z5
    · exact (wnum_congr fun i hi => congrArg BitVec.toNat (s6 20 (by decide) i hi)).trans (p2.s.trans ((dS_two S _).trans (congrArg (dS S) (by omega))))
    · have f0 : Kv stepR bdV bdW n1 m2 := ⟨fun r hr => p2.kp.g r fun c => hr ((by decide : ∀ r ∈ ptR, r ∈ stepR) r c), fun r hr => p2.kp.v r fun c => hr (.tail _ (.tail _ c)), fun j hj => p2.kp.w j (by omega)⟩
      exact (((f0.trans (k3.kv []) (by decide) (by simp) fun _ h => absurd h id).trans (k4.kv []) (by decide) (by simp) fun _ h => absurd h id).trans (k5.kv []) (by decide) (by simp) (by omega)).trans
        k6 (by decide) (by decide) fun _ h => absurd h id
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  refine T.seq (T.mono (T.loop (LI b C V xy S k o a n1) (fun i m' I => body_ok H hV (by rw [en1]; exact t) I) (fun _ h => h) I0) fun m7 I7 => ?_)
  have w7 : m7.w 208 = n.g .x30 := (I7.fr.w _ (by simp only [bdW]; omega)).trans w1
  refine T.run (m' := m7.set .x30 (m7.w 208)) ?_ ⟨?_, n1, ?_, en1, I7.set30 _⟩
  · simp only [run, ex, ix_at (b := b) (m := m7) (n := .x0) (u := 0) (o := 1664) (x0_at I7.cx.x0) 208 rfl (by decide), Option.map_some, Option.bind_some]
  · simp only [M.set, ite_true]; exact w7
  · exact (k0.mono' (W' := fun j => j = 208) (fun _ h => h) fun _ h => absurd h id).trans (k1.kv []) (by simp) (by simp) fun _ h => h

theorem inv_ok {m : M} (h0 : m.g .x0 = b) (z : Bool) (hz : m.w 191 = if z = true then BitVec.allOnes 64 else 0) :
    T b (.block Comb.inv) m fun m' => m'.w 207 = (if z = true then 0 else BitVec.allOnes 64) ∧ Kp [T0, T1] (fun j => j = 207) m m' := by
  obtain ⟨m3, hm⟩ : ∃ m3, ((m.set T0 (m.w 191)).set T1 (BitVec.allOnes 64)).set T0 (m.w 191 ^^^ BitVec.allOnes 64) = m3 := ⟨_, rfl⟩
  have x3 : m3.g .x0 = b := by rw [← hm]; exact h0
  refine T.cons (m' := m.set T0 (m.w 191)) ?_ (T.cons (m' := (m.set T0 (m.w 191)).set T1 (BitVec.allOnes 64)) rfl
    (T.cons (m' := m3) (by rw [← hm]; rfl) (T.run (m' := m3.put 207 (m3.g T0)) ?_ ⟨?_, ?_⟩)))
  · simp only [ex, ix_at (b := b) (m := m) (n := .x0) (u := 0) (o := 1528) (x0_at h0) 191 rfl (by decide), Option.map_some]
  · simp only [run, ex, ix_at (b := b) (m := m3) (n := .x0) (u := 0) (o := 1656) (x0_at x3) 207 rfl (by decide), Option.map_some, Option.bind_some]
  · rw [← hm]; simp only [M.put, M.set, ite_true, hz]; cases z <;> simp
  · rw [← hm]
    refine ⟨fun r hr => ?_, rfl, fun j hj => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [M.put, M.set, hr.1, hr.2, ite_false]
    · simp only [M.put, M.set, hj, ite_false]

/-- The first pass's first digit, as its accumulator. -/
theorem init_ok (H : Crv C) {kmax S k : Nat} {xy : Nat → Nat → Fe C × Fe C} {V : Prop} (hV : V → HypP C kmax xy k ∧ S = 2 * k) {m : M} (cx : Cx b m)
    (t : Tbs b C xy m.e) (l0 : m.ln 0 = BitVec.ofNat 64 39) (hs : wnum (m.sl 20) = dS S 1) :
    T b Comb.init m fun m' => Cx b m' ∧ m'.ln 0 = BitVec.ofNat 64 38 ∧ m'.ln 1 = m.ln 1 ∧ m'.e = m.e ∧ wnum (m'.sl 20) = dS S 3 ∧
      (∃ (A : J3 C.p) (inf : Bool), Acc 4 A m' ∧ m'.w 207 = (if inf = true then 0 else BitVec.allOnes 64) ∧ (inf = true → A.Z = 1) ∧
        (V → Inv C (p1 k 1) inf A)) ∧ Kv stepR bdV bdW m m' := by
  refine T.seq (T.mono (point_ok H cx t.tn (c := 39) (by decide) l0) fun m1 q1 => ?_)
  rw [hs] at q1
  have c1 := cx.kv q1.kp (by decide) (by decide)
  refine T.seq (T.app (T.mono (T.env' (cp_ok c1.x0 (n := 13) (o := 4) (by decide) (by decide))) fun m2 ⟨⟨s2, k2⟩, e2⟩ => ?_))
  have c2 := c1.kp k2 (by decide) (by decide)
  refine T.app (T.mono (T.env' (one_ok c2.x0 (n := 6) (by decide))) fun m3 ⟨⟨s3, k3⟩, e3⟩ => ?_)
  have c3 := c2.kp k3 (by decide) (by decide)
  refine T.mono (T.env' (one_ok c3.x0 (n := 7) (by decide))) fun m4 ⟨⟨s4, k4⟩, e4⟩ => ?_
  have c4 := c3.kp k4 (by decide) (by decide)
  have a4 : Sm m4 4 m1 13 := (k4.sm (by intro i hi; simp only [slW]; omega)).trans ((k3.sm (by intro i hi; simp only [slW]; omega)).trans s2)
  have a6 : Sm m4 6 m3 6 := k4.sm (by intro i hi; simp only [slW]; omega)
  have a14 : Sm m4 14 m1 14 :=
    (k4.sm (by intro i hi; simp only [slW]; omega)).trans ((k3.sm (by intro i hi; simp only [slW]; omega)).trans (k2.sm (by intro i hi; simp only [slW]; omega)))
  have l1 {m' : M} {n : Nat} (h : ∀ i < 9, m'.sl n i = if i = 0 then 1 else 0) : ev C.p m' n = 1 ∧ ∀ i < 9, m'.sl n i < 2 ^ 59 :=
    ⟨(congrArg (Fin.ofNat C.p) (num_congr h)).trans (by rw [show num (fun i => if i = 0 then 1 else 0) = 1 by decide]; rfl), fun i hi => by rw [h i hi]; split <;> decide⟩
  refine T.seq (T.mono (T.env' (steps_ev H.z rfl [⟨5, .sc 1 14, some (.sc 1 6), .no⟩] (V := [4, 6, 7, 14]) c4.x0 c4.msk (fun n hn => ?_) (by decide)))
    fun m5 ⟨⟨b5, v5, k5⟩, e5⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact a4.lt (q1.bd 13 (by decide))
    · exact a6.lt (l1 s3).2
    · exact (l1 s4).2
    · exact a14.lt (q1.bd 14 (by decide))
  have c5 := c4.kp k5 (by decide) (by decide)
  have v5' : m5.v .v30 = m.v .v30 := (congrFun k5.v _).trans ((congrFun k4.v _).trans ((congrFun k3.v _).trans ((congrFun k2.v _).trans (q1.kp.v _ (by decide)))))
  have A5 : Acc 4 ⟨ev C.p m1 13, ev C.p m1 14, 1⟩ m5 := by
    have o1 : Fin.ofNat C.p 1 = 1 := rfl
    have e7 : ev C.p m5 7 = 1 := (v5 7 (by decide)).trans (l1 s4).1
    have e6 : ev C.p m5 6 = 1 := (v5 6 (by decide)).trans (a6.ev.trans (l1 s3).1)
    refine ⟨(v5 4 (by decide)).trans a4.ev, ?_, ?_, ?_, fun j hj => ?_⟩
    · refine (v5 5 (by decide)).trans ?_
      simp only [evs, upd, Step.ev, Fo.ev, Ad.ev, ite_true, o1, a14.ev, a6.ev, (l1 s3).1]
      grind
    · refine e6.trans ?_
      grind
    · refine e7.trans ?_
      grind
    · have := (by decide : ∀ j < 4, 4 + j ∈ outV [4, 6, 7, 14] [⟨5, .sc 1 14, some (.sc 1 6), .no⟩] ∧ 4 + j ≠ 14) j hj
      exact fun i hi => (lm_ne (bne_iff_ne.mpr this.2)) ▸ b5 _ this.1 i hi
  -- The digit's mask, the accumulator's, and the next count.
  have w5 : m5.w 190 = BitVec.ofNat 64 (dS S 1 % 256) :=
    (k5.w _ (by omega)).trans ((k4.w _ (by simp only [slW]; omega)).trans ((k3.w _ (by simp only [slW]; omega)).trans ((k2.w _ (by simp only [slW]; omega)).trans q1.w)))
  have hd : dS S 1 % 256 < 256 := Nat.mod_lt _ (by decide)
  obtain ⟨m6, hm⟩ : ∃ m6, m5.set (B 0) (BitVec.ofNat 64 (dS S 1 % 256)) = m6 := ⟨_, rfl⟩
  refine T.app (T.cons (m' := m6) ?_ (T.nil ?_))
  · simp only [ex, ix_at (b := b) (m := m5) (n := .x0) (u := 0) (o := 1520) (x0_at c5.x0) 190 rfl (by decide), Option.map_some, w5, hm]
  have b6 : m6.g (B 0) = BitVec.ofNat 64 (dS S 1 % 256) := by rw [← hm]; simp only [M.set, ite_true]
  have k6 : Kp [B 0] nW m5 m6 := by rw [← hm]; exact kp_set _ _ _
  have e6 : m6.e = m5.e := by rw [← hm]; rfl
  clear hm
  have c6 := c5.kp k6 (by decide) (by decide)
  refine T.app (T.mono (T.env' (index_ok hd b6)) fun m7 ⟨⟨b7, k7⟩, e7⟩ => ?_)
  have c7 := c6.kp k7 (by decide) (by decide)
  refine T.app (T.mono (T.env' (zero_ok c7.x0 (mag_le hd) b7)) fun m8 ⟨⟨z8, k8⟩, e8⟩ => ?_)
  have c8 := c7.kp k8 (by decide) (by decide)
  refine T.app (T.mono (T.env' (inv_ok c8.x0 (decide (mag (dS S 1 % 256) = 0)) (by rw [z8]; simp only [decide_eq_true_eq]))) fun m9 ⟨⟨i9, k9⟩, e9⟩ => ?_)
  have c9 := c8.kp k9 (by decide) (by decide)
  have v9 : m9.v .v30 = m.v .v30 := (congrFun k9.v _).trans ((congrFun k8.v _).trans ((congrFun k7.v _).trans ((congrFun k6.v _).trans v5')))
  refine T.mono (T.env' (next_ok m9 (k := 38) ((congrArg (BitVec.extractLsb' (64 * 0) 64) v9).trans l0) (by decide))) fun m10 ⟨⟨o0, o1, _, k10⟩, e10⟩ => ?_
  have w10 (j : Nat) (hj : j ≠ 191 ∧ j ≠ 207) : m10.w j = m5.w j := (k10.w _ id).trans ((k9.w _ hj.2).trans ((k8.w _ hj.1).trans ((k7.w _ id).trans (k6.w _ id))))
  have S10 (n : Nat) (hn : n < 12) : Sm m10 n m5 n := fun i hi => w10 _ (by omega)
  refine ⟨c9.kv k10 (by decide) (by decide), o0, o1.trans (congrArg (BitVec.extractLsb' (64 * 1) 64) v9),
    e10.trans (e9.trans (e8.trans (e7.trans (e6.trans (e5.trans (e4.trans (e3.trans (e2.trans q1.e)))))))), ?_,
    ⟨_, decide (mag (dS S 1 % 256) = 0), A5.sm fun t ht => S10 _ (by omega), (k10.w _ id).trans i9, fun _ => rfl, fun v => ?_⟩, ?_⟩
  · refine (wnum_congr fun i hi => congrArg BitVec.toNat ((w10 _ (by omega)).trans ((k5.w _ (by omega)).trans ((k4.w _ (by simp only [slW]; omega)).trans
      ((k3.w _ (by simp only [slW]; omega)).trans (k2.w _ (by simp only [slW]; omega))))))).trans (q1.s.trans (dS_two S 1))
  · obtain ⟨h, rfl⟩ := hV v
    have I0 : Inv C (p1 k 0) true (⟨ev C.p m1 13, ev C.p m1 14, 1⟩ : J3 C.p) := ⟨fun _ => rfl, fun c => nomatch c⟩
    have := h.pass1 0 (by decide) I0 (z := decide (bmag 7 k 1 = 0)) rfl
    simp only [Nat.mul_zero, Nat.zero_add, Bool.true_and] at this
    rw [mag_b]
    by_cases hz : bmag 7 k 1 = 0
    · simp only [hz, decide_true] at this ⊢
      exact ⟨this.1, fun c => nomatch c⟩
    · have x := q1.x
      have y := q1.y
      rw [show min (39 - 39) 37 = 0 from rfl] at x y
      obtain ⟨ex, ey⟩ := ent_x H t (l := 0) (by decide) x y hz
      simp only [hz, decide_false, J3.step, Bool.false_eq_true, ite_false, ite_true] at this ⊢
      rw [ex, ey]
      exact this
  · have w4 : ∀ n < 12, ∀ j, slW n j → bdW j := fun n hn j hj => by simp only [slW] at hj; omega
    have f0 : Kv stepR bdV bdW m m1 :=
      ⟨fun r hr => q1.kp.g r fun c => hr ((by decide : ∀ r ∈ ptR, r ∈ stepR) r c), fun r hr => q1.kp.v r fun c => hr (.tail _ (.tail _ c)), fun j hj => q1.kp.w j (by omega)⟩
    have f1 := ((f0.trans (k2.kv []) (by decide) (by simp) (w4 4 (by decide))).trans (k3.kv []) (by decide) (by simp) (w4 6 (by decide))).trans
      (k4.kv []) (by decide) (by simp) (w4 7 (by decide))
    have f2 := ((f1.trans (k5.kv []) (fun _ h => h) (by simp) (by omega)).trans (k6.kv []) (by decide) (by simp) fun _ h => absurd h id).trans
      (k7.kv []) (by decide) (by simp) fun _ h => absurd h id
    exact ((f2.trans (k8.kv []) (by decide) (by simp) (by omega)).trans (k9.kv []) (by decide) (by simp) (by omega)).trans k10 (by decide) (by decide) fun _ h => absurd h id

/-! ## The doublings -/

section
variable {p : Nat} [NeZero p]

theorem toJ_ev (E : Nat → Fin p) {X Y Z : Fin p} (h4 : E 4 = X) (h5 : E 5 = Y) (h6 : E 6 = Z * Z) (h7 : E 7 = Z * Z * Z) :
    evs E toJ 4 = X * (Z * Z * (Z * Z)) ∧ evs E toJ 5 = Y * (Z * Z * Z * (Z * Z * Z)) ∧ evs E toJ 7 = Z * Z * Z := by
  have o1 : Fin.ofNat p 1 = 1 := rfl
  simp only [evs, Comb.toJ, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1, h4, h5, h6, h7]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem ofJ_ev (E : Nat → Fin p) : evs E ofJ 4 = E 4 ∧ evs E ofJ 5 = E 5 ∧ evs E ofJ 6 = E 6 ∧ evs E ofJ 8 = E 6 * E 6 ∧
    evs E ofJ 7 = E 6 * E 6 * E 6 := by
  have o1 : Fin.ofNat p 1 = 1 := rfl
  simp only [evs, Comb.ofJ, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

end

abbrev dbW : Nat → Prop := fun j => j < 117

theorem Inv.any {a : Int} {B B' : J3 C.p} (h : Inv C a true B) : Inv C a true B' := ⟨h.1, fun c => nomatch c⟩

theorem one_ev {m : M} {n : Nat} (h : ∀ i < 9, m.sl n i = if i = 0 then 1 else 0) : ev C.p m n = 1 ∧ ∀ i < 9, m.sl n i < 2 ^ 59 :=
  ⟨(congrArg (Fin.ofNat C.p) (num_congr h)).trans (by rw [show num (fun i => if i = 0 then 1 else 0) = 1 by decide]; rfl), fun i hi => by rw [h i hi]; split <;> decide⟩

/-- Seven doublings; for the point at infinity, `ZZ` and `ZZZ` 1 again. -/

theorem dbl7_ok (H : Crv C) {V : Prop} (hG : V → onCurve C (G C) = true) {a : Int} {m : M} (cx : Cx b m) {A : J3 C.p} {inf : Bool} (hA : Acc 4 A m)
    (hw : m.w 207 = if inf = true then 0 else BitVec.allOnes 64) (hP : V → Inv C a inf A) :
    T b dbl7 m fun m' => ∃ A' : J3 C.p, Acc 4 A' m' ∧ (inf = true → A'.Z = 1) ∧ (V → Inv C (2 * (2 * (2 * (2 * (2 * (2 * (2 * a))))))) inf A') ∧
      m'.ln 1 = m.ln 1 ∧ m'.e = m.e ∧ Kv stepR [.v30, .v17, .v18, .v21] dbW m m' := by
  refine T.seq (T.mono (T.env' (cnt_ok m (n := 7) (by decide))) fun m1 ⟨⟨n0, n1, k1⟩, e1⟩ => ?_)
  have c1 := cx.kv k1 (by decide) (by decide)
  have hA1 : Acc 4 A m1 := hA.sm fun t ht => k1.sm fun i hi => id
  -- As Jacobian coordinates.
  refine T.seq (T.mono (T.env' (steps_ev H.z rfl toJ (V := [4, 5, 6, 7]) c1.x0 c1.msk (fun n hn i hi => ?_) (by decide))) fun ma ⟨⟨ba, va, ka⟩, ea⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact hA1.lt 0 (by decide) i hi
    · exact hA1.lt 1 (by decide) i hi
    · exact hA1.lt 2 (by decide) i hi
    · exact hA1.lt 3 (by decide) i hi
  have ca := c1.kp ka (by decide) (by decide)
  refine T.seq (T.mono (T.env' (cp_ok ca.x0 (n := 7) (o := 6) (by decide) (by decide))) fun mb ⟨⟨sb, kb⟩, eb⟩ => ?_)
  have cb := ca.kp kb (by decide) (by decide)
  have oa (n : Nat) (hn : n ∈ [4, 5, 7]) : n ∈ outV [4, 5, 6, 7] toJ := by revert n; decide
  have dj := toJ_ev (ev C.p m1) hA1.x hA1.y hA1.zz hA1.zzz
  have s4 : Sm mb 4 ma 4 := kb.sm (by intro i hi; simp only [slW]; omega)
  have s5 : Sm mb 5 ma 5 := kb.sm (by intro i hi; simp only [slW]; omega)
  refine T.seq (T.mono (T.loop (fun j m' => j ≤ 7 ∧ Cx b m' ∧ m'.ln 0 = BitVec.ofNat 64 j ∧ m'.ln 1 = m.ln 1 ∧ m'.e = m.e ∧
      (∃ B : J3 C.p, ev C.p m' 4 = B.X ∧ ev C.p m' 5 = B.Y ∧ ev C.p m' 6 = B.Z ∧ Bd [4, 5, 6] m' ∧ (V → Inv C (2 ^ (7 - j) * a) inf B)) ∧ Kv stepR [.v30] dbW m m')
    (fun j m' ⟨hj, c, l0, l1, e, ⟨B, bx, by_, bz, hB, hI⟩, k⟩ => ?_) (fun _ h => h) (n := 6)
    ⟨by decide, cb, (congrArg (BitVec.extractLsb' (64 * 0) 64) ((congrFun kb.v _).trans (congrFun ka.v _))).trans n0,
      (congrArg (BitVec.extractLsb' (64 * 1) 64) ((congrFun kb.v _).trans (congrFun ka.v _))).trans n1, eb.trans (ea.trans e1),
      ⟨_, s4.ev.trans ((va 4 (oa 4 (by decide))).trans dj.1), s5.ev.trans ((va 5 (oa 5 (by decide))).trans dj.2.1),
        sb.ev.trans ((va 7 (oa 7 (by decide))).trans dj.2.2), fun n hn i hi => ?_, fun v => by simpa using Inv.toJ H.law (hP v)⟩,
      ((k1.mono' (by decide) fun _ h => absurd h id).trans (ka.kv []) (by decide) (by simp) fun _ h => h).trans (kb.kv []) (by decide) (by simp)
        fun j h => by simp only [slW] at h; omega⟩)
    fun mL ⟨_, cL, _, lL, eL, ⟨B, bx, by_, bz, hB, hI⟩, kL⟩ => ?_)
  · refine T.seq (T.mono (T.env' (steps_ev H.z rfl dblS (V := [4, 5, 6]) c.x0 c.msk hB (by decide))) fun m3 ⟨⟨b3, v3, k3⟩, e3⟩ => ?_)
    have d := (dblS_ev (ev C.p m')).1
    rw [bx, by_, bz] at d
    have l3 : m3.ln 0 = BitVec.ofNat 64 (j + 1) := (congrArg (BitVec.extractLsb' (64 * 0) 64) (congrFun k3.v _)).trans l0
    refine T.mono (T.env' (next_ok m3 l3 (by omega))) fun m4 ⟨⟨o0, o1, oz, k4⟩, e4⟩ => ⟨⟨by omega, (c.kp k3 (by decide) (by decide)).kv k4 (by decide) (by decide), o0,
      o1.trans ((congrArg (BitVec.extractLsb' (64 * 1) 64) (congrFun k3.v _)).trans l1), e4.trans (e3.trans e), ⟨B.dbl, ?_, ?_, ?_, ?_, fun v => ?_⟩, ?_⟩, oz⟩
    · exact (Sm.ev fun i _ => k4.w _ id).trans ((v3 4 (by decide)).trans (congrArg Prod.fst d))
    · exact (Sm.ev fun i _ => k4.w _ id).trans ((v3 5 (by decide)).trans (congrArg (·.2.1) d))
    · exact (Sm.ev fun i _ => k4.w _ id).trans ((v3 6 (by decide)).trans (congrArg (·.2.2) d))
    · intro n hn i hi
      rw [show m4.sl n i = m3.sl n i from congrArg BitVec.toNat (k4.w _ id)]
      exact b3 n ((by decide : ∀ n ∈ [4, 5, 6], n ∈ outV [4, 5, 6] dblS) n hn) i hi
    · have := Inv.dbl H.law H.am3 (hG v) (hI v)
      have e2 : (2 : Int) ^ (7 - j) * a = 2 * (2 ^ (7 - (j + 1)) * a) := by
        rw [show 7 - j = 7 - (j + 1) + 1 by omega, Int.pow_succ, Int.mul_comm ((2 : Int) ^ (7 - (j + 1))) 2, Int.mul_assoc]
      rw [e2]
      exact this
    · exact (k.trans (k3.kv []) (by decide) (by simp) fun _ h => h).trans (k4) (by decide) (by simp) fun _ h => absurd h id
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact s4.lt (ba 4 (oa 4 (by decide))) i hi
    · exact s5.lt (ba 5 (oa 5 (by decide))) i hi
    · exact sb.lt (ba 7 (oa 7 (by decide))) i hi
  -- Back to `(X, Y, Z², Z³)`.
  refine T.seq (T.mono (T.env' (steps_ev H.z rfl ofJ (V := [4, 5, 6]) cL.x0 cL.msk hB (by decide))) fun mo ⟨⟨bo, vo, ko⟩, eo⟩ => ?_)
  have co := cL.kp ko (by decide) (by decide)
  have dj := ofJ_ev (ev C.p mL)
  simp only [List.append_assoc]
  refine T.app (T.mono (T.env' (cp_ok co.x0 (n := 8) (o := 6) (by decide) (by decide))) fun m2 ⟨⟨s2, kc⟩, ec⟩ => ?_)
  have c2 := co.kp kc (by decide) (by decide)
  have oo (n : Nat) (hn : n ∈ [4, 5, 7, 8]) : n ∈ outV [4, 5, 6] ofJ := by revert n; decide
  have t2 (n : Nat) (hn : n ≠ 6) : Sm m2 n mo n := kc.sm (by intro i hi; simp only [slW]; omega)
  have hB : Acc 4 B m2 := by
    refine ⟨(t2 4 (by decide)).ev.trans ((vo 4 (oo 4 (by decide))).trans (dj.1.trans bx)), (t2 5 (by decide)).ev.trans ((vo 5 (oo 5 (by decide))).trans (dj.2.1.trans by_)),
      s2.ev.trans ((vo 8 (oo 8 (by decide))).trans (by rw [dj.2.2.2.1, bz])), (t2 7 (by decide)).ev.trans ((vo 7 (oo 7 (by decide))).trans (by rw [dj.2.2.2.2, bz])),
      fun t ht i hi => ?_⟩
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · exact (t2 4 (by decide)).lt (bo 4 (oo 4 (by decide))) i hi
    · exact (t2 5 (by decide)).lt (bo 5 (oo 5 (by decide))) i hi
    · exact s2.lt (bo 8 (oo 8 (by decide))) i hi
    · exact (t2 7 (by decide)).lt (bo 7 (oo 7 (by decide))) i hi
  have k2 : Kv stepR [.v30] dbW m m2 :=
    (kL.trans (ko.kv []) (by decide) (by simp) fun _ h => h).trans (kc.kv []) (by decide) (by simp) fun j h => by simp only [slW] at h; omega
  have l2 : m2.ln 1 = m.ln 1 := (congrArg (BitVec.extractLsb' (64 * 1) 64) ((congrFun kc.v _).trans (congrFun ko.v _))).trans lL
  have e2 : m2.e = m.e := ec.trans (eo.trans eL)
  -- `ZZ` and `ZZZ` 1 for the point at infinity.
  refine T.app (T.mono (T.env' (one_ok c2.x0 (n := 10) (by decide))) fun m3 ⟨⟨s3, k3⟩, e3⟩ => ?_)
  have c3 := c2.kp k3 (by decide) (by decide)
  refine T.app (T.mono (T.env' (one_ok c3.x0 (n := 11) (by decide))) fun m4 ⟨⟨s4, k4⟩, e4⟩ => ?_)
  have c4 := c3.kp k4 (by decide) (by decide)
  have hw4 : m4.w 207 = if ¬ (inf = true) then BitVec.allOnes 64 else 0 := by
    rw [k4.w _ (by simp only [slW]; omega), k3.w _ (by simp only [slW]; omega), k2.w _ (by omega), ite_not]; exact hw
  refine T.mono (T.env' (selw_ok c4.x0 (w := 207) (d := 54) (s := 90) (n := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ hw4)) fun m5 ⟨⟨a5, k5⟩, e5⟩ => ?_
  have s45 (t : Nat) (ht : t < 2) : Sm m4 (4 + t) m2 (4 + t) := fun i hi => (k4.w _ (by simp only [slW]; omega)).trans (k3.w _ (by simp only [slW]; omega))
  have s5 (t : Nat) (ht : t < 2) : Sm m5 (4 + t) m2 (4 + t) := fun i hi => (k5.w _ (by omega)).trans (s45 t ht i hi)
  have z5 (t : Nat) (ht : t < 2) : ∀ i < 9, m5.w (9 * (6 + t) + i) = if ¬ (inf = true) then m4.w (9 * (6 + t) + i) else m4.w (9 * (10 + t) + i) := fun i hi => by
    rw [show 9 * (6 + t) + i = 54 + (9 * t + i) by omega, show 9 * (10 + t) + i = 90 + (9 * t + i) by omega]; exact a5 _ (by omega)
  have u10 := one_ev (C := C) ((by intro i hi; rw [show m4.sl 10 i = m3.sl 10 i from congrArg BitVec.toNat (k4.w _ (by simp only [slW]; omega))]; exact s3 i hi) : ∀ i < 9, m4.sl 10 i = if i = 0 then 1 else 0)
  have u11 := one_ev (C := C) s4
  have fr : Kv stepR [.v30, .v17, .v18, .v21] dbW m m5 :=
    ((((k2.mono (vs' := [.v30, .v17, .v18, .v21]) (by decide)).trans (k3.kv []) (by decide) (by simp) fun j h => by simp only [slW] at h; omega) |>.trans (k4.kv []) (by decide) (by simp) fun j h => by simp only [slW] at h; omega).trans k5 (by decide) (by decide) fun j h => by omega)
  cases inf
  · refine ⟨B, ?_, (fun c => nomatch c), fun v => ?_, ?_, ?_, fr⟩
    · refine ⟨(s5 0 (by decide)).ev.trans hB.x, (s5 1 (by decide)).ev.trans hB.y, ?_, ?_, fun t ht i hi => ?_⟩
      · refine (Sm.ev (n := 6) (o := 6) (m := m2) fun i hi => (z5 0 (by decide) i hi).trans ?_).trans hB.zz
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact (k4.w _ (by simp only [slW]; omega)).trans (k3.w _ (by simp only [slW]; omega))
      · refine (Sm.ev (n := 7) (o := 7) (m := m2) fun i hi => (z5 1 (by decide) i hi).trans ?_).trans hB.zzz
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact (k4.w _ (by simp only [slW]; omega)).trans (k3.w _ (by simp only [slW]; omega))
      · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
        · exact (s5 0 (by decide)).lt (hB.lt 0 (by decide)) i hi
        · exact (s5 1 (by decide)).lt (hB.lt 1 (by decide)) i hi
        · rw [show m5.sl (4 + 2) i = m2.sl 6 i from congrArg BitVec.toNat ((z5 0 (by decide) i hi).trans (by simp only [Bool.false_eq_true, not_false_eq_true, ite_true]; exact (k4.w _ (by simp only [slW]; omega)).trans (k3.w _ (by simp only [slW]; omega))))]
          exact hB.lt 2 (by decide) i hi
        · rw [show m5.sl (4 + 3) i = m2.sl 7 i from congrArg BitVec.toNat ((z5 1 (by decide) i hi).trans (by simp only [Bool.false_eq_true, not_false_eq_true, ite_true]; exact (k4.w _ (by simp only [slW]; omega)).trans (k3.w _ (by simp only [slW]; omega))))]
          exact hB.lt 3 (by decide) i hi
    · have := hI v
      rw [show (2 : Int) ^ (7 - 0) = 128 from rfl] at this
      rw [show 2 * (2 * (2 * (2 * (2 * (2 * (2 * a)))))) = 128 * a by omega]
      exact this
    · exact (congrArg (BitVec.extractLsb' (64 * 1) 64) ((k5.v _ (by decide)).trans ((congrFun k4.v _).trans (congrFun k3.v _)))).trans l2
    · exact e5.trans (e4.trans (e3.trans e2))
  · refine ⟨⟨B.X, B.Y, 1⟩, ?_, fun _ => rfl, fun v => Inv.any (show Inv C (2 * (2 * (2 * (2 * (2 * (2 * (2 * a))))))) true B from ?_), ?_, ?_, fr⟩
    · have z6 : ∀ i < 9, m5.w (9 * 6 + i) = m4.w (9 * 10 + i) := fun i hi => (z5 0 (by decide) i hi).trans (by simp only [not_true_eq_false, ite_false])
      have z7 : ∀ i < 9, m5.w (9 * 7 + i) = m4.w (9 * 11 + i) := fun i hi => (z5 1 (by decide) i hi).trans (by simp only [not_true_eq_false, ite_false])
      refine ⟨(s5 0 (by decide)).ev.trans hB.x, (s5 1 (by decide)).ev.trans hB.y, (Sm.ev z6).trans (u10.1.trans (by grind)), (Sm.ev z7).trans (u11.1.trans (by grind)), fun t ht i hi => ?_⟩
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
      · exact (s5 0 (by decide)).lt (hB.lt 0 (by decide)) i hi
      · exact (s5 1 (by decide)).lt (hB.lt 1 (by decide)) i hi
      · exact (Sm.lt z6 u10.2) i hi
      · exact (Sm.lt z7 u11.2) i hi
    · have := hI v
      rw [show (2 : Int) ^ (7 - 0) = 128 from rfl] at this
      rw [show 2 * (2 * (2 * (2 * (2 * (2 * (2 * a)))))) = 128 * a by omega]
      exact this
    · exact (congrArg (BitVec.extractLsb' (64 * 1) 64) ((k5.v _ (by decide)).trans ((congrFun k4.v _).trans (congrFun k3.v _)))).trans l2
    · exact e5.trans (e4.trans (e3.trans e2))

/-! ## The multiplication -/

/-- Twice the odd scalar, and whether the scalar is odd. -/
theorem odd_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block (odd 18 19)) m fun m' => (wnum (m.sl 18) < wnum (m.sl 19) → wnum (m.sl 19) < (2 ^ 64) ^ 8 * 2 ^ 9 → wnum (m'.sl 20) = 2 * OddWin.oddK (wnum (m.sl 19)) (wnum (m.sl 18))) ∧
      m'.w 189 = BitVec.ofNat 64 (wnum (m.sl 18) % 2) ∧ Kp stepR (fun j => 180 ≤ j ∧ j < 190) m m' := by
  unfold odd
  have e : m.w 162 &&& 1#64 = BitVec.ofNat 64 (wnum (m.sl 18) % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := wnum _ % 2) (by omega), wnum_odd]
  obtain ⟨d, hd⟩ : ∃ d, BitVec.ofNat 64 (wnum (m.sl 18) % 2) = d := ⟨_, rfl⟩
  rw [hd] at e ⊢
  obtain ⟨m1, hm⟩ : ∃ m1, ((m.set T1 1#64).set T0 d).put 189 d = m1 := ⟨_, rfl⟩
  have k1 : Kp [T0, T1] (fun j => j = 189) m m1 := by
    rw [← hm]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), rfl, fun i hi => ite_eq_right hi⟩
  have w1 : m1.w 189 = d := by rw [← hm]; simp only [M.put, ite_true]
  refine T.app (T.cons (m' := m.set T0 (m.w 162)) ?_ (T.run (m' := m1) ?_ ?_))
  · simp only [ex, ix_at (b := b) (m := m) (n := .x0) (u := 0) (o := 72 * 18) (x0_at h0) 162 rfl (by decide), Option.map_some]
  · have x2 : ((m.set T1 1#64).set T0 d).g .x0 = b := h0
    have s2 : ((m.set T0 (m.w 162)).set T1 1#64).set T0 (m.w 162 &&& 1#64) = (m.set T1 1#64).set T0 d := by
      rw [e]
      simp only [M.set, M.mk.injEq, and_true]
      funext r
      by_cases h : r = T0 <;> simp [h]
    refine (Option.bind_some ..).trans ((Option.bind_some ..).trans ?_)
    refine (congrArg (run b [.str .x T0 .x0 1512]) s2).trans ?_
    simp only [Option.bind_some, run, ex, ix_at (b := b) (m := (m.set T1 1#64).set T0 d) (n := .x0) (u := 0) (o := 1512) (x0_at x2) 189 rfl (by decide), Option.map_some, ← hm]
    rfl
  · refine T.mono (digits_ok ((k1.g _ (by decide)).trans h0) (k := 18) (n := 19) (o := 20) (by decide) (by decide) (.inl rfl) (by decide)) fun m2 ⟨q, k2⟩ => ⟨?_, ?_, ?_⟩
    · have s (n : Nat) (hn : n < 20) : wnum (m1.sl n) = wnum (m.sl n) := wnum_congr fun i hi => congrArg BitVec.toNat (k1.w _ (by omega))
      rw [s 18 (by decide), s 19 (by decide)] at q
      exact fun h h' => (q h h').trans (Nat.mul_comm _ _)
    · exact (k2.w _ (by simp only [slW]; omega)).trans w1
    · exact (k1.mono (rs' := stepR) (by decide) (by omega)).trans k2 (fun _ h => h) fun j hj => by simp only [slW] at hj; omega

abbrev muR : List Reg := MK :: stepR
abbrev muW : Nat → Prop := fun j => j < 192 ∨ 198 ≤ j ∧ j < 252

/-- What the multiplication leaves: the result's projective coordinates. -/
structure Mu (C : Curve) (K : Nat) (m m' : M) : Prop where
  ln1 : m'.ln 1 = m.ln 1
  r : ∃ X Y Z, Two C m' 22 X ∧ Two C m' 24 Y ∧ Two C m' 26 Z ∧ (1 ≤ K → K < C.n → Rep C X Y Z (mul K (G C)))
  fr : Kv muR bdV muW m m'

abbrev mfW : Nat → Prop := fun j => j < 189 ∨ 190 ≤ j ∧ j < 192 ∨ 198 ≤ j ∧ j < 252

theorem p1_zero (k : Nat) : p1 k 0 = 0 := rfl

theorem mult_ok (H : Crv C) {kmax : Nat} {xy : Nat → Nat → Fe C × Fe C} (hH : ∀ k, k % 2 = 1 → k < C.n → HypP C kmax xy k) {m : M} (h0 : m.g .x0 = b) (hn : wnum (m.sl 19) = C.n)
    (t : Tbs b C xy m.e) : T b Comb.mult m (Mu C (wnum (m.sl 18)) m) := by
  refine T.seq ?_
  simp only [List.append_assoc]
  refine T.app (T.mono (T.env' (mask_ok m)) fun m1 ⟨⟨q1, k1⟩, e1⟩ => ?_)
  have x1 := (k1.g .x0 (by decide)).trans h0
  have s1 (n : Nat) : wnum (m1.sl n) = wnum (m.sl n) := wnum_congr fun i _ => congrArg BitVec.toNat (k1.w _ id)
  refine T.app (T.mono (T.env' (odd_ok x1)) fun m2 ⟨⟨q2, w2, k2⟩, e2⟩ => ?_)
  rw [s1, s1, hn] at q2
  rw [s1] at w2
  generalize wnum (m.sl 18) = K at *
  have c2 : Cx b m2 := ⟨(k2.g _ (by decide)).trans x1, (congrArg BitVec.toNat (k2.g _ (by decide))).trans q1⟩
  generalize hS : wnum (m2.sl 20) = S at q2
  have hV0 (v : 1 ≤ K ∧ K < C.n) : HypP C kmax xy (OddWin.oddK C.n K) ∧ S = 2 * OddWin.oddK C.n K :=
    ⟨hH _ (OddWin.oddK_odd H.n2 (by omega)) (OddWin.oddK_lt v.1 v.2).2, q2 v.2 H.n4⟩
  -- Twice the odd scalar into slot 22, and the stream from digit 1 into slot 20.
  refine T.app (T.mono (T.env' (cp_ok c2.x0 (n := 20) (o := 22) (by decide) (by decide))) fun m3 ⟨⟨s3, k3⟩, e3⟩ => ?_)
  have c3 := c2.kp k3 (by decide) (by decide)
  refine T.app (T.mono (T.env' (lod_ok xA c3.x0 (n := 20) (by decide))) fun m4 ⟨⟨a4, k4⟩, e4⟩ => ?_)
  have c4 := c3.kp k4 (by decide) (by decide)
  refine T.app (T.mono (T.env' (shr_ok m4 (t := 7) (by decide))) fun m5 ⟨⟨a5, k5⟩, e5⟩ => ?_)
  have c5 := c4.kp k5 (by decide) (by decide)
  refine T.app (T.mono (T.env' (sto_ok c5.x0 (n := 20) (by decide))) fun m6 ⟨⟨a6, k6⟩, e6⟩ => ?_)
  have c6 := c5.kp k6 (by decide) (by decide)
  have st6 : wnum (m6.sl 20) = dS S 1 := by
    refine ((wnum_congr fun i hi => (congrArg BitVec.toNat (a6 i hi)).trans (a5 i hi)).trans (shrW_7 _)).trans ?_
    rw [← hS]
    exact congrArg (· / 128) (wnum_congr fun i hi => congrArg BitVec.toNat ((a4 i hi).trans (k3.w _ (by simp only [slW]; omega))))
  refine T.mono (T.env' (cnt_ok m6 (n := 39) (by decide))) fun m12 ⟨⟨n0, n1, k12⟩, e12⟩ => ?_
  have c12 := c6.kv k12 (by decide) (by decide)
  have em12 : m12.e = m.e := e12.trans (e6.trans (e5.trans (e4.trans (e3.trans (e2.trans e1)))))
  have f12 : Kv muR bdV mfW m2 m12 := by
    have f1 := (((k3.kv bdV).mono' (rs' := muR) (W' := mfW) (by decide) fun j h => by simp only [slW] at h; omega).trans (k4.kv []) (by decide) (by simp) fun _ h => absurd h id).trans (k5.kv []) (by decide) (by simp) fun _ h => absurd h id
    exact (f1.trans (k6.kv []) (by decide) (by simp) fun j (h : 9 * 20 ≤ j ∧ j < 9 * 20 + 9) => by omega).trans k12 (by decide) (by decide) fun _ h => absurd h id
  have s22 : Sm m12 22 m2 20 := fun i hi => (k12.w _ id).trans ((k6.w _ (by omega)).trans ((k5.w _ id).trans ((k4.w _ id).trans (s3 i hi))))
  have st12 : wnum (m12.sl 20) = dS S 1 := (wnum_congr fun i hi => congrArg BitVec.toNat (k12.w _ id)).trans st6
  -- The first digit's entry, the accumulator.
  refine T.seq (T.mono (init_ok H (V := 1 ≤ K ∧ K < C.n) (S := S) (k := OddWin.oddK C.n K) (xy := xy) (kmax := kmax) hV0 c12 (by rw [em12]; exact t) n0 st12)
    fun mi ⟨ci, li0, li1, ei, si, ⟨Ai, infi, hAi, hwi, hZi, hPi⟩, fi⟩ => ?_)
  -- The first pass, of the odd digits.
  refine T.seq (T.mono (pass_ok H (V := 1 ≤ K ∧ K < C.n) (S := S) (k := OddWin.oddK C.n K) (o := 1) (a := p1 (OddWin.oddK C.n K)) (xy := xy) (kmax := kmax) (j := 37)
    (fun v => ⟨(hV0 v).1, (hV0 v).2, (hV0 v).1.pass1⟩) ci (by rw [ei, em12]; exact t) (by decide) li0 si hAi hwi hZi hPi) fun m13 ⟨n₁, kn, en, I13⟩ => ?_)
  obtain ⟨A13, inf, hA13, hw13, hZ13, hP13⟩ := I13.a
  have F13 : Kv stepR bdV (fun j => bdW j ∨ j = 208) m12 m13 :=
    (fi.mono' (W' := fun j => bdW j ∨ j = 208) (fun _ h => h) fun _ h => .inl h).trans
      (((kn.mono (vs' := bdV) (by simp)).mono' (W' := fun j => bdW j ∨ j = 208) (fun _ h => h) fun _ h => .inr h).trans I13.fr (fun _ h => h) (fun _ h => h) fun _ h => .inl h)
      (fun _ h => h) (fun _ h => h) fun _ h => h
  -- Doubled seven times.
  refine T.seq (T.mono (dbl7_ok H (V := 1 ≤ K ∧ K < C.n) (fun v => (hV0 v).1.gen) I13.cx hA13 hw13 hP13) fun m14 ⟨A14, hA14, hZ14, hP14, l14, e14, k14⟩ => ?_)
  have c14 := I13.cx.kv k14 (by decide) (by decide)
  -- The stream of the even digits, and the second pass.
  refine T.seq (T.app (T.mono (T.env' (cp_ok c14.x0 (n := 22) (o := 20) (by decide) (by decide))) fun m15 ⟨⟨s15, k15⟩, e15⟩ => ?_))
  have c15 := c14.kp k15 (by decide) (by decide)
  refine T.mono (T.env' (cnt_ok m15 (n := 39) (by decide))) fun m16 ⟨⟨g0, g1, k16⟩, e16⟩ => ?_
  have c16 := c15.kv k16 (by decide) (by decide)
  have w16 (j : Nat) (hj : ¬ slW 20 j) (hj' : ¬ dbW j) : m16.w j = m13.w j := (k16.w _ id).trans ((k15.w _ hj).trans (k14.w _ hj'))
  have s16 : wnum (m16.sl 20) = dS S 0 := by
    refine (wnum_congr fun i hi => congrArg BitVec.toNat (((k16.w _ id).trans (s15 i hi)).trans ((k14.w _ (by omega)).trans ((F13.w _ (by omega)).trans (s22 i hi))))).trans ?_
    rw [← hS]; exact (Nat.div_one _).symm
  have em16 : m16.e = m.e := e16.trans (e15.trans (e14.trans (I13.e.trans (en.trans (ei.trans em12)))))
  have s1614 (j : Nat) (hj : ¬ slW 20 j) : m16.w j = m14.w j := (k16.w _ id).trans (k15.w _ hj)
  have hP16 : 1 ≤ K ∧ K < C.n → Inv C (a2 (OddWin.oddK C.n K) 0) inf A14 := fun v => by
    have := hP14 v
    rwa [show 2 * (2 * (2 * (2 * (2 * (2 * (2 * p1 (OddWin.oddK C.n K) (38 - 0))))))) = a2 (OddWin.oddK C.n K) 0 from (hV0 v).1.p1_dbl] at this
  refine T.seq (T.mono (pass_ok H (V := 1 ≤ K ∧ K < C.n) (S := S) (k := OddWin.oddK C.n K) (o := 0) (a := a2 (OddWin.oddK C.n K)) (xy := xy) (kmax := kmax)
    (j := 38) (fun v => ⟨(hV0 v).1, (hV0 v).2, (hV0 v).1.pass2⟩) c16 (by rw [em16]; exact t) (by decide) g0 s16 (hA14.sm fun t ht i hi => s1614 _ (by simp only [slW]; omega))
    ((s1614 _ (by simp only [slW]; omega)).trans ((k14.w _ (by omega)).trans hw13)) hZ14 hP16) fun m17 ⟨n₂, kn2, en2, I⟩ => ?_)
  obtain ⟨A, inf2, hA, -, -, hP⟩ := I.a
  have F17 : Kv stepR bdV (fun j => bdW j ∨ j = 208) m16 m17 :=
    ((kn2.mono (vs' := bdV) (by simp)).mono' (W' := fun j => bdW j ∨ j = 208) (fun _ h => h) fun _ h => .inr h).trans I.fr (fun _ h => h) (fun _ h => h) fun _ h => .inl h
  have w5 : m17.w 189 = BitVec.ofNat 64 (K % 2) :=
    (F17.w _ (by omega)).trans ((k16.w _ id).trans ((k15.w _ (by simp only [slW]; omega)).trans ((k14.w _ (by omega)).trans ((F13.w _ (by omega)).trans ((f12.w _ (by omega)).trans w2)))))
  have c17 := I.cx
  refine T.seq (T.app (T.mono (cp_ok c17.x0 (n := 5) (o := 14) (by decide) (by decide)) fun qX6 ⟨zX6, jX6⟩ => ?_))
  have yX6 := c17.kp jX6 (by decide) (by decide)
  have eb : ∀ d < 2, BitVec.ofNat 64 d <<< 3 = BitVec.ofNat 64 (8 * d) := by decide
  have hK : K % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨qX7, hm⟩ : ∃ qX7, (qX6.set T0 (BitVec.ofNat 64 (K % 2))).set (B 0) (BitVec.ofNat 64 (8 * (K % 2))) = qX7 := ⟨_, rfl⟩
  refine T.app (T.cons (m' := qX6.set T0 (BitVec.ofNat 64 (K % 2))) ?_ (T.run (m' := qX7) ?_ ?_))
  · simp only [ex, ix_at (b := b) (m := qX6) (n := .x0) (u := 0) (o := 1512) (x0_at yX6.x0) 189 rfl (by decide), Option.map_some, show qX6.w 189 = _ from (jX6.w _ (by simp only [slW]; omega)).trans w5]
  · rw [← hm, ← eb _ hK]; rfl
  have dX7 : qX7.g (B 0) = BitVec.ofNat 64 (8 * (K % 2)) := by rw [← hm]; simp only [M.set, ite_true]
  have jX7 : Kp [T0, B 0] nW qX6 qX7 := by
    rw [← hm]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), rfl, fun _ _ => rfl⟩
  clear hm
  have yX7 := yX6.kp jX7 (by decide) (by decide)
  have zX7 (n : Nat) : Sm qX7 n qX6 n := fun i _ => jX7.w _ id
  have hX7 : ∀ i < 9, qX7.sl 14 i < 2 ^ 59 := ((zX7 14).trans zX6).lt (hA.lt 1 (by decide))
  refine T.mono (neg_ok H yX7.x0 (by omega) dX7 hX7) fun qX8 ⟨hX8, rX8, jX8⟩ => ?_
  have yX8 := yX7.kp jX8 (by decide) (by decide)
  have zX8 (n : Nat) (h : n < 14) : Sm qX8 n m17 n := (jX8.sm (by simp only [slW]; omega)).trans ((zX7 n).trans (jX6.sm (by simp only [slW]; omega)))
  rw [((zX7 14).trans zX6).ev, hA.y] at rX8
  refine T.seq (T.mono (steps_ev H.z rfl proj (V := [4, 6, 7, 14]) yX8.x0 yX8.msk (fun n hn => ?_) (by decide)) fun qX9 ⟨dX9, rX9, jX9⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact (zX8 4 (by decide)).lt (hA.lt 0 (by decide))
    · exact (zX8 6 (by decide)).lt (hA.lt 2 (by decide))
    · exact (zX8 7 (by decide)).lt (hA.lt 3 (by decide))
    · exact hX8
  have yX9 := yX8.kp jX9 (by decide) (by decide)
  have o1 : Fin.ofNat C.p 1 = 1 := rfl
  have e4 : ev C.p qX8 4 = A.X := (zX8 4 (by decide)).ev.trans hA.x
  have rX6 : ev C.p qX8 6 = A.Z * A.Z := (zX8 6 (by decide)).ev.trans hA.zz
  have rX7 : ev C.p qX8 7 = A.Z * A.Z * A.Z := (zX8 7 (by decide)).ev.trans hA.zzz
  refine T.app (T.mono (words_ok yX9.x0 (n := 8) (o := 22) (by decide) (by decide)) fun qX10 ⟨zX10, jX10⟩ => ?_)
  have yX10 := yX9.kp jX10 (by decide) (by decide)
  refine T.app (T.mono (words_ok yX10.x0 (n := 9) (o := 24) (by decide) (by decide)) fun qX11 ⟨zX11, jX11⟩ => ?_)
  have yX11 := yX10.kp jX11 (by decide) (by decide)
  refine T.mono (words_ok yX11.x0 (n := 10) (o := 26) (by decide) (by decide)) fun qX12 ⟨zX12, jX12⟩ => ?_
  have uX10 : Sm qX10 9 qX9 9 := jX10.sm fun i hi => by omega
  have uX11 : Sm qX11 10 qX9 10 := (jX11.sm fun i hi => by omega).trans (jX10.sm fun i hi => by omega)
  have gX10 := words_ev H (dX9 8 (by decide)) zX10
  have gX11 := words_ev H (uX10.lt (dX9 9 (by decide))) zX11
  have gX12 := words_ev H (uX11.lt (dX9 10 (by decide))) zX12
  rw [rX9 8 (by decide)] at gX10
  rw [uX10.ev, rX9 9 (by decide)] at gX11
  rw [uX11.ev, rX9 10 (by decide)] at gX12
  refine ⟨?_, ⟨_, _, _, (gX10.sm (jX11.sm fun i hi => by omega) (jX11.sm fun i hi => by omega)).sm (jX12.sm fun i hi => by omega) (jX12.sm fun i hi => by omega),
    gX11.sm (jX12.sm fun i hi => by omega) (jX12.sm fun i hi => by omega), gX12, fun h1 h2 => ?_⟩, ?_⟩
  · have fX5 : qX12.v = m17.v := jX12.v.trans (jX11.v.trans (jX10.v.trans (jX9.v.trans (jX8.v.trans (jX7.v.trans jX6.v)))))
    have v0 : m2.ln 1 = m.ln 1 := congrArg (BitVec.extractLsb' (64 * 1) 64) ((congrFun k2.v _).trans (congrFun k1.v _))
    have L (x y : M) (h : x.v .v30 = y.v .v30) : x.ln 1 = y.ln 1 := congrArg (BitVec.extractLsb' (64 * 1) 64) h
    have v6 : m6.v = m2.v := k6.v.trans (k5.v.trans (k4.v.trans k3.v))
    exact (L _ _ (congrFun fX5 _)).trans (I.l1.trans ((L _ _ (kn2.v _ (by simp))).trans (g1.trans ((L _ _ (congrFun k15.v _)).trans (l14.trans (I13.l1.trans
      ((L _ _ (kn.v _ (by simp))).trans (li1.trans (n1.trans ((L _ _ (congrFun v6 _)).trans v0))))))))))
  · have hk := (hV0 ⟨h1, h2⟩).1
    have iv := hP ⟨h1, h2⟩
    have ek := a2_end hk
    cases inf2 with
    | true => exact absurd (ek.symm.trans (iv.1 rfl)) (by have := hk.odd; omega)
    | false =>
    refine res_rep2 hk (c := 1) H.law.one_ne_zero H.n2 h1 h2 rfl (by rw [← ek]; exact (iv.2 rfl).2) (y := A.Y * (A.Z * A.Z)) ?_ ?_ ?_ ?_
    · simp only [evs, proj, upd, Step.ev, Fo.ev, Ad.ev, ite_true, ite_false, Nat.reduceEqDiff, o1, e4, rX7]
      grind
    · grind
    · simp only [evs, proj, upd, Step.ev, Fo.ev, Ad.ev, ite_true, ite_false, Nat.reduceEqDiff, o1, rX6, rX7]
      grind
    · simp only [evs, proj, upd, Step.ev, Fo.ev, Ad.ev, ite_true, ite_false, Nat.reduceEqDiff, o1, rX6, rX8]
      by_cases h : K % 2 = 1
      · simp only [h, Nat.mul_one, Nat.le_refl, ite_true]
        grind
      · simp only [h, show ¬ 8 ≤ 8 * (K % 2) by omega, ite_false]
        grind
  · have f1 := ((Kv.refl muR bdV muW m).trans (k1.kv []) (by decide) (by simp) fun _ h => absurd h id).trans (k2.kv []) (fun _ h => .tail _ h) (by simp) (by omega)
    have f1' := ((((f1.trans f12 (fun _ h => h) (fun _ h => h) (by omega)).trans F13 (fun _ h => .tail _ h) (fun _ h => h) (by omega)).trans k14 (fun _ h => .tail _ h) (by decide) (by omega)).trans
      (k15.kv []) (by decide) (by simp) fun j hj => by simp only [slW] at hj; omega).trans k16 (by decide) (by decide) fun _ h => absurd h id
    have f2 := ((f1'.trans F17 (fun _ h => .tail _ h) (fun _ h => h) (by omega)).trans (jX6.kv []) (by decide) (by simp) fun j hj => by simp only [slW] at hj; omega).trans (jX7.kv []) (by decide) (by simp) fun _ h => absurd h id
    have f3 := ((f2.trans (jX8.kv []) (by decide) (by simp) fun j hj => by simp only [slW] at hj; omega).trans (jX9.kv []) (fun _ h => .tail _ h) (by simp) (by omega)).trans (jX10.kv []) (by decide) (by simp) (by omega)
    exact (f3.trans (jX11.kv []) (by decide) (by simp) (by omega)).trans (jX12.kv []) (by decide) (by simp) (by omega)


end VG.Proof.Fe58.AArch64.Comb
