module

public import VerifiedGarbage.Proof.Fe58.AArch64.CombTable
public import VerifiedGarbage.Impl.Fe58.AArch64.P521Comb
public import VerifiedGarbage.Proof.Weierstrass.OddComb
public import VerifiedGarbage.Proof.Weierstrass.HambOne
public import VerifiedGarbage.Proof.Weierstrass.AArch64.HambDigits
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

set_option exponentiation.threshold 1024

namespace VG.Proof.Fe58.AArch64.Comb

open VG VG.AArch64 VG.AArch64.Interleave VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Comb
open VG.Proof.Mont (off word ofs)
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.OddComb
open VG.Proof.Weierstrass.AArch64.HambDigits (T.ldr T.str T.iteZ dec_w hDf hW hW_split hW_v_lt hW_v_idx hW_v_neg hDf_lt)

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
    ⟨h.a, h.f f rfl, (h.kp.g _ (by decide)).trans c.x0, h.op, .inl rfl⟩ (I.kv h.kp.v e1) hk) fun m₂ ⟨q, I2, k2⟩ => ?_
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
      | false, _, _ => exact T.mono (T.env' (step_ok hZ hp c.x0 hV h1 hr)) fun m' ⟨⟨q, kk⟩, e⟩ => ⟨q, I.kv kk.v e, (kk.kv spV).mono' (fun _ h => h) w⟩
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
      refine T.seq (T.mono one fun m₁ ⟨q, J, kk⟩ => T.mono (stepsS_ok hZ hp (s' :: ss) (c.kv kk (by decide)) q J h4 (by omega)) fun m₂ ⟨q', J', kk'⟩ =>
        ⟨q', by rw [← hk'.2]; exact J', kk.trans kk' (fun _ h => h) (fun _ h => h) fun _ h => h⟩)

theorem maddS_ev (E : Nat → Fin p) (A : J3 p) (h4 : E 4 = A.X) (h5 : E 5 = A.Y) (h6 : E 6 = A.Z * A.Z) (h7 : E 7 = A.Z * A.Z * A.Z) :
    let B := A.next (A.Z * A.Z * A.Z * E 14 - A.Y) (A.Z * A.Z * E 13 - A.X)
    let E' := evs E (Comb.maddS.map (·.2))
    E' 16 = B.X ∧ E' 17 = B.Y ∧ E' 18 = B.Z * B.Z ∧ E' 19 = B.Z * B.Z * B.Z := by
  have o1 : Fin.ofNat p 1 = 1 := rfl
  have o2 : Fin.ofNat p 2 = 2 := rfl
  obtain ⟨X, Y, Z⟩ := A
  simp only [evs, Comb.maddS, List.map_cons, List.map_nil, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1, o2, J3.next, h4, h5, h6, h7]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind -lia

variable {C : Curve}

/-- The accumulator, from slot `n`. -/
structure Acc (n : Nat) (A : J3 C.p) (m : M) : Prop where
  x : ev C.p m n = A.X
  y : ev C.p m (n + 1) = A.Y
  zz : ev C.p m (n + 2) = A.Z * A.Z
  zzz : ev C.p m (n + 3) = A.Z * A.Z * A.Z
  lt : ∀ j < 4, ∀ i < 9, m.sl (n + j) i < 2 ^ 59

theorem madd_ok (H : Crv C) {τ : Addr} {x : BitVec 64} {m : M} (c : Cx b m) (I : Sp b τ x 1 m) {A : J3 C.p} (hA : Acc 4 A m) (hB : Bd [13, 14] m) :
    T b (stepsS Comb.maddS) m fun m' => Acc 16 (A.next (A.Z * A.Z * A.Z * ev C.p m 14 - A.Y) (A.Z * A.Z * ev C.p m 13 - A.X)) m' ∧ Sp b τ x 64 m' ∧ Kv stepR spV mW m m' := by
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
  refine ⟨⟨(q.el 16 (by decide)).trans e.1, (q.el 17 (by decide)).trans e.2.1, (q.el 18 (by decide)).trans e.2.2.1, (q.el 19 (by decide)).trans e.2.2.2, fun j hj i hi => ?_⟩, J, k⟩
  have := (by decide : ∀ j < 4, 16 + j ∈ outV ([4, 5, 6, 7] ++ [13, 14]) (Comb.maddS.map (·.2)) ∧ 16 + j ≠ 14) j hj
  exact (lm_ne (bne_iff_ne.mpr this.2)) ▸ q.lt _ this.1 i hi

/-! ## A digit's word -/

/-- Table `j`. -/
abbrev tau (E : Env) (j : Nat) : Addr := E.sy "VG_P521_COMB" + BitVec.ofNat 64 (9216 * j)

theorem tau_eq (E : Env) (cb : Nat) : BitVec.ofNat 64 cb * 9216#64 + E.sy "VG_P521_COMB" = tau E cb := by
  rw [BitVec.add_comm]
  refine congrArg (E.sy "VG_P521_COMB" + ·) (BitVec.eq_of_toNat_eq ?_)
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

theorem DG_ix {m : M} (h0 : m.g .x0 = b) : m.ix b .x0 DG = some 190 := ix_at (b := b) (n := .x0) (u := 0) (o := 1520) (h0.trans (BitVec.add_zero b).symm) 190 rfl (by decide)

theorem hdig_addr : ∀ c < 77, 1 ≤ c → BitVec.ofNat 64 2808 - BitVec.ofNat 64 c <<< 3 = BitVec.ofNat 64 (8 * (351 - c)) := by decide

theorem dbm7 : decodeBitMask 1 0 7 = 255#64 := by decide
theorem dbm5 : decodeBitMask 1 0 5 = 63#64 := by decide

theorem dm76 : ∀ c < 77, 1 ≤ c → (BitVec.ofNat 16 76).setWidth 64 - BitVec.ofNat 64 c - (((BitVec.ofNat 16 76).setWidth 64 - BitVec.ofNat 64 c) * 137#64) >>> 11 * 15#64 = BitVec.ofNat 64 ((76 - c) % 15) := by decide
theorem dm75 : ∀ c < 76, 1 ≤ c → (BitVec.ofNat 16 75).setWidth 64 - BitVec.ofNat 64 c - (((BitVec.ofNat 16 75).setWidth 64 - BitVec.ofNat 64 c) * 137#64) >>> 11 * 15#64 = BitVec.ofNat 64 ((75 - c) % 15) := by decide

/-- The digit's place in its round. -/
theorem dmod_ok {m : M} {n c : Nat} (h2 : m.g T1 = BitVec.ofNat 64 c)
    (hd : (BitVec.ofNat 16 n).setWidth 64 - BitVec.ofNat 64 c - (((BitVec.ofNat 16 n).setWidth 64 - BitVec.ofNat 64 c) * 137#64) >>> 11 * 15#64 = BitVec.ofNat 64 ((n - c) % 15)) :
    T b (.block (dmod n)) m fun m' => m'.g T0 = BitVec.ofNat 64 ((n - c) % 15) ∧ Kp [T0, T1, A 0] nW m m' := by
  let d := (BitVec.ofNat 16 n).setWidth 64 - m.g T1
  let m1 := m.set T0 ((BitVec.ofNat 16 n).setWidth 64)
  let m2 := m1.set T0 d
  let m3 := m2.set (A 0) 137#64
  let m4 := m3.set (A 0) (d * 137#64)
  let m5 := m4.set (A 0) ((d * 137#64) >>> 11)
  let m6 := m5.set T1 (BitVec.ofNat 64 NC)
  let m7 := m6.set T1 ((d * 137#64) >>> 11 * BitVec.ofNat 64 NC)
  let m8 := m7.set T0 (d - (d * 137#64) >>> 11 * BitVec.ofNat 64 NC)
  refine T.cons (m' := m1) rfl (T.cons (m' := m2) rfl (T.cons (m' := m3) rfl (T.cons (m' := m4) rfl (T.cons (m' := m5) rfl
    (T.cons (m' := m6) rfl (T.cons (m' := m7) rfl (T.cons (m' := m8) rfl (T.nil ⟨?_, fun r hr => ?_, rfl, fun _ _ => rfl⟩))))))))
  · show d - (d * 137#64) >>> 11 * 15#64 = _
    simp only [d, h2]
    exact hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr.1, hr.2.1, hr.2.2, ite_false, m8, m7, m6, m5, m4, m3, m2, m1]

theorem kp_put (m : M) (i : Nat) (x : BitVec 64) : Kp [] (fun j => j = i) m (m.put i x) := ⟨fun _ _ => rfl, rfl, fun _ hj => ite_eq_right hj⟩

abbrev hdK : List Reg := [T0, T1, A 0, B 0, B 1]

/-- The word of the digit by the count `c` in lane 0 of `v30`, and its table. -/
theorem hdig_ok {m : M} (h0 : m.g .x0 = b) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 76) (hl : m.ln 0 = BitVec.ofNat 64 c) :
    T b (.block hdig) m fun m' => m'.g (B 1) = m.w (351 - c) &&& 63#64 ∧ m'.w 190 = m.w (351 - c) &&& 255#64 ∧
      m'.g T0 = tau m.e ((76 - c) % 15) ∧ Kp hdK (fun j => j = 190) m m' := by
  let m4 := (((m.set T1 (m.ln 0)).set (B 0) (m.ln 0 <<< 3)).set (B 0) (m.g .x0 - m.ln 0 <<< 3)).set (B 0) (m.g .x0 - m.ln 0 <<< 3 + 2808#64)
  have a4 : m4.g (B 0) = b + BitVec.ofNat 64 (8 * (351 - c)) := by
    show m.g .x0 - m.ln 0 <<< 3 + 2808#64 = _
    rw [h0, hl, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-_), ← BitVec.sub_eq_add_neg, hdig_addr c (by omega) hc.1]
  have i4 : m4.ix b (B 0) 0 = some (351 - c) := (ix_at a4 0 rfl (by omega)).trans (by rw [Nat.add_zero])
  let w := m.w (351 - c)
  let m7 := ((m4.set (B 0) w).set (B 1) (w &&& decodeBitMask 1 0 5)).set (B 0) (w &&& decodeBitMask 1 0 7)
  have x7 : m7.g .x0 = b := h0
  let m8 := m7.put 190 (w &&& decodeBitMask 1 0 7)
  have g8 : m8.g T1 = BitVec.ofNat 64 c := hl
  refine T.cons (m' := m.set T1 (m.ln 0)) rfl (T.cons (m' := (m.set T1 (m.ln 0)).set (B 0) (m.ln 0 <<< 3)) rfl
    (T.cons (m' := ((m.set T1 (m.ln 0)).set (B 0) (m.ln 0 <<< 3)).set (B 0) (m.g .x0 - m.ln 0 <<< 3)) rfl (T.cons (m' := m4) rfl
    (T.ldr i4 (T.cons (m' := (m4.set (B 0) w).set (B 1) (w &&& decodeBitMask 1 0 5)) rfl (T.cons (m' := m7) rfl
    (T.str (DG_ix x7) ?_)))))))
  refine T.app (is := dmod (ND + 1)) (T.mono (T.env' (dmod_ok g8 (dm76 c (by omega) hc.1))) fun m9 ⟨⟨d9, k9⟩, e9⟩ => ?_)
  let n2 := (m9.set T1 9216#64).set T0 (m9.g T0 * 9216#64)
  refine T.cons (m' := m9.set T1 9216#64) rfl (T.cons (m' := n2) rfl (T.cons (m' := n2.set T1 (m9.e.sy "VG_P521_COMB")) rfl
    (T.cons (m' := (n2.set T1 (m9.e.sy "VG_P521_COMB")).set T0 (m9.g T0 * 9216#64 + m9.e.sy "VG_P521_COMB")) rfl (T.nil ⟨?_, ?_, ?_, ?_⟩))))
  · show m9.g (B 1) = _
    rw [k9.g _ (by decide)]
    show w &&& decodeBitMask 1 0 5 = _
    rw [dbm5]
  · show m9.w 190 = _
    rw [k9.w _ id]
    show (m7.put 190 (m7.g (B 0))).w 190 = _
    simp only [M.put, ite_true]
    show w &&& decodeBitMask 1 0 7 = _
    rw [dbm7]
  · show m9.g T0 * 9216#64 + m9.e.sy "VG_P521_COMB" = _
    rw [d9, e9, tau_eq]
    rfl
  · have ks : ∀ {m₁ m₂ : M} (r : Reg) (v : BitVec 64), r ∈ hdK → Kp hdK (fun j => j = 190) m₁ m₂ →
        Kp hdK (fun j => j = 190) m₁ (m₂.set r v) := fun r v hr k =>
      k.trans (kp_set _ r v) (fun r' h' => by rw [List.mem_singleton.mp h']; exact hr) fun _ h => absurd h id
    have k0 : Kp hdK (fun j => j = 190) m m := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
    have k8 : Kp hdK (fun j => j = 190) m (m7.put 190 (m7.g (B 0))) :=
      (ks (B 0) _ (by decide) (ks (B 1) _ (by decide) (ks (B 0) _ (by decide) (ks (B 0) _ (by decide) (ks (B 0) _ (by decide)
        (ks (B 0) _ (by decide) (ks T1 _ (by decide) k0))))))).trans (kp_put m7 190 (m7.g (B 0))) (by simp) fun _ h => h
    exact ks T0 _ (by decide) (ks T1 _ (by decide) (ks T0 _ (by decide) (ks T1 _ (by decide) (k8.trans k9 (by decide) fun _ h => absurd h id))))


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

/-- The entry `u` of table `τ`, in slots 13 and 14, negated for bit `7` of `d`. -/
structure Entry (C : Curve) (τ : Addr) (u d : Nat) (m m' : M) : Prop where
  bd : Bd [13, 14] m'
  x : ev C.p m' 13 * R55 C = tw C m.e τ (144 * u)
  y : ∃ y, ev C.p m' 14 = sgn (decide (d / 128 = 1)) y ∧ y * R55 C = tw C m.e τ (144 * u + 72)
  kp : Kp dgR entW m m'

theorem finish_ok (H : Crv C) {m : M} (c : Cx b m) {τ : Addr} {d : Nat} (hd : d < 256) (hw : m.w 190 = BitVec.ofNat 64 d)
    {u : Nat} (hu : u < 64) (hq : ∀ i < 9, m.v (Q i) = tq m.e τ (BitVec.ofNat 64 u) 64 i) : T b (.block finish) m (Entry C τ u d m) := by
  unfold finish
  simp only [List.append_assoc]
  rw [← List.append_assoc]
  refine T.app (T.mono (ent_ok c.x0) fun m1 ⟨q1, k1⟩ => ?_)
  have c1 := c.kp k1 (by decide)
  refine T.app (T.mono (limbs_ok c1.x0 (n := 13) (o := 13) (by decide) (by decide)) fun m2 ⟨q2, k2⟩ => ?_)
  have c2 := c1.kp k2 (by decide)
  refine T.app (T.mono (limbs_ok c2.x0 (n := 14) (o := 14) (by decide) (by decide)) fun m3 ⟨q3, k3⟩ => ?_)
  have c3 := c2.kp k3 (by decide)
  have e2 := limbs_ev H q2
  have e3 := limbs_ev H q3
  have hx : (BitVec.ofNat 64 u).toNat = u := by rw [BitVec.toNat_ofNat]; omega
  have l1 (i : Nat) (hi : i < 18) : m1.w (117 + i) = m.e.o.readW (τ + BitVec.ofNat 64 (144 * u + 8 * i)) 64 := by
    have q := q1 (i / 2) (by omega)
    rw [hq _ (by omega)] at q
    have w := tq_w (E := m.e) (τ := τ) (x := BitVec.ofNat 64 u) (e := 64) (i := i / 2) (by omega)
    rw [hx] at w
    by_cases h2 : i = 2 * (i / 2)
    · rw [h2]; exact q.1.trans w.1
    · rw [show i = 2 * (i / 2) + 1 by omega]; exact q.2.trans w.2
  have x3 : ev C.p m3 13 * R55 C = tw C m.e τ (144 * u) := by
    refine (congrArg (· * R55 C) (k3.sm (n := 13) (by omega)).ev).trans (e2.1.trans (congrArg (Fin.ofNat C.p) (wnum_congr fun i hi => ?_)))
    exact congrArg BitVec.toNat (l1 i (by omega))
  have y3 : ev C.p m3 14 * R55 C = tw C m.e τ (144 * u + 72) := by
    refine e3.1.trans (congrArg (Fin.ofNat C.p) (wnum_congr fun i hi => ?_))
    refine congrArg BitVec.toNat ((k2.w _ (by omega)).trans ((congrArg m1.w (by omega)).trans ((l1 (9 + i) (by omega)).trans ?_)))
    rw [Nat.add_assoc, Nat.mul_add]
  have l3 : ∀ i < 9, m3.sl 13 i < 2 ^ 59 := fun i hi => (k3.sm (n := 13) (by omega)).lt e2.2 i hi
  have ks : Kp dgR entW m m3 := (((k1.mono (rs' := dgR) (by decide) fun _ h => h).trans k2 (by decide) fun j hj => ⟨hj.1, by omega⟩).trans k3 (by decide) fun j hj => ⟨by omega, hj.2⟩)
  obtain ⟨m4, hm⟩ : ∃ m4, ((((m3.set T0 (BitVec.ofNat 64 d)).set T0 (BitVec.ofNat 64 d >>> 7)).set T1 1#64).set T0 (1#64 - BitVec.ofNat 64 d >>> 7)).set (B 0) ((1#64 - BitVec.ofNat 64 d >>> 7) <<< 3) = m4 := ⟨_, rfl⟩
  have eb : ∀ d < 256, (1#64 - BitVec.ofNat 64 d >>> 7) <<< 3 = BitVec.ofNat 64 (if d / 128 = 1 then 0 else 8) := by decide +kernel
  have w3 : m3.w 190 = BitVec.ofNat 64 d := (ks.w _ (by omega)).trans hw
  refine T.app (T.cons (m' := m3.set T0 (BitVec.ofNat 64 d)) ?_ (T.run (m' := m4) (by rw [← hm]; rfl) ?_))
  · simp only [ex, DG_ix c3.x0, Option.map_some, w3]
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
  have c4 := c3.kp k4 (by decide)
  have s4 (n : Nat) : Sm m4 n m3 n := fun i _ => k4.w _ id
  refine T.mono (neg_ok H c4.x0 (by split <;> decide) b4 ((s4 14).lt e3.2)) fun m5 ⟨l5, e5, k5⟩ => ?_
  have s5 : Sm m5 13 m3 13 := (k5.sm (n := 13) (by omega)).trans (s4 13)
  refine ⟨fun n hn i hi => ?_, (congrArg (· * R55 C) s5.ev).trans x3, ⟨ev C.p m3 14, ?_, y3⟩, (ks.trans k4 (by decide) fun _ h => absurd h id).trans k5 (by decide) fun j hj => ⟨by omega, hj.2⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact s5.lt l3 i hi
    · exact l5 i hi
  · refine e5.trans ?_
    rw [(s4 14).ev]
    unfold sgn
    by_cases h1 : d / 128 = 1
    · simp [h1]
    · simp [h1]

/-! ## A digit's point -/

abbrev hdR : List Reg := B 1 :: dgR
abbrev hdW : Nat → Prop := fun j => j = 190

/-- The selection of the entry `v % 64` of table `cb` started; the byte `v` stored. -/
structure Hd (b : Addr) (v cb : Nat) (m m' : M) : Prop where
  sp : Sp b (tau m.e cb) (BitVec.ofNat 64 (v % 64)) 1 m'
  dg : m'.w 190 = BitVec.ofNat 64 v
  e : m'.e = m.e
  kp : Kv hdR (.v24 :: spV) hdW m m'

/-- The word of the digit by the count `c`, `v + 2⁸ (f + 2⁸ g)`, and the selection started in the table of its place
in the round. -/
theorem head_ok {m : M} (h0 : m.g .x0 = b) (H : ∀ j < 15, Tn 9216 b m.e (tau m.e j)) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 76) (hl : m.ln 0 = BitVec.ofNat 64 c)
    {v f g : Nat} (hv : v < 256) (hf : f < 2) (hg : g < 2 ^ 16) (hw : m.w (351 - c) = BitVec.ofNat 64 (v + 256 * (f + 256 * g))) :
    T b (.block (hdig ++ start)) m (Hd b v ((76 - c) % 15) m) := by
  obtain ⟨d1, d2, -, -⟩ := dec_w hv hf hg
  refine T.app (T.mono (T.env' (hdig_ok h0 hc hl)) fun m1 ⟨⟨a1, b1, t1, k1⟩, e1⟩ => ?_)
  rw [hw, d2] at a1
  rw [hw, d1] at b1
  refine T.mono (T.env' (start_ok (by rw [e1]; exact H _ (Nat.mod_lt _ (by decide))) t1 a1)) fun m4 ⟨⟨I, k4⟩, e4⟩ => ?_
  exact ⟨I, (k4.w _ (by decide)).trans b1, e4.trans e1,
    ((k1.mono (rs' := hdR) (by decide) fun _ h => h).kv (.v24 :: spV)).trans k4 (by decide) (fun _ h => h) fun _ h => absurd h id⟩

abbrev ptR : List Reg := .x30 :: hdR
abbrev ptW : Nat → Prop := fun j => entW j ∨ hdW j

/-- The digit's point, in slots 13 and 14. -/
structure Pt (b : Addr) (C : Curve) (v cb : Nat) (m m' : M) : Prop where
  bd : Bd [13, 14] m'
  x : ev C.p m' 13 * R55 C = tw C m.e (tau m.e cb) (144 * (v % 64))
  y : ∃ y, ev C.p m' 14 = sgn (decide (v / 128 = 1)) y ∧ y * R55 C = tw C m.e (tau m.e cb) (144 * (v % 64) + 72)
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

theorem point_ok (H : Crv C) {m : M} (h0 : m.g .x0 = b) (hT : ∀ j < 15, Tn 9216 b m.e (tau m.e j)) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 76)
    (hl : m.ln 0 = BitVec.ofNat 64 c) {v f g : Nat} (hv : v < 256) (hf : f < 2) (hg : g < 2 ^ 16) (hw : m.w (351 - c) = BitVec.ofNat 64 (v + 256 * (f + 256 * g)))
    {cb : Nat} (hcbe : (76 - c) % 15 = cb) : T b point m (Pt b C v cb m) := by
  have hcb : cb < 15 := hcbe ▸ Nat.mod_lt _ (by decide)
  have cx : Cx b m := ⟨h0⟩
  refine T.callE fun n gn vn wn en => ?_
  have k0 : Kp ptR nW m n := ⟨fun r hr => gn r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide), vn, fun _ _ => by rw [wn]⟩
  refine T.seq ?_
  rw [List.append_assoc]
  have ln : n.ln 0 = BitVec.ofNat 64 c := by unfold M.ln; rw [vn]; exact hl
  refine T.app (T.mono (head_ok (c := c) ((k0.g _ (by decide)).trans h0) (by rw [en]; exact hT) hc ln hv hf hg (by rw [wn]; exact hw)) fun m1 h1 => ?_)
  rw [hcbe] at h1
  obtain ⟨I, w1, e1, k1⟩ := h1
  generalize hτ : tau n.e cb = τ at *
  have hm' : tau m.e cb = τ := by rw [← hτ, en]
  have hTn : Tn 9216 b n.e τ := by rw [en, ← hm']; exact hT _ hcb
  obtain ⟨x, hx⟩ : ∃ x, BitVec.ofNat 64 (v % 64) = x := ⟨_, rfl⟩
  rw [hx] at I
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
  have f1 : Kv ptR (.v24 :: spV) hdW n m2 := (k1.mono' (rs' := ptR) (fun _ h => .tail _ h) fun _ h => h).trans k2 (by decide) (by decide) fun _ h => absurd h id
  have f2 : Kv ptR (.v24 :: spV) hdW n m4 := (f1.trans k3 (by decide) (fun _ h => .tail _ (.tail _ h)) fun _ h => absurd h id).trans (k4.kv []) (by decide) (by simp) fun _ h => absurd h id
  have w4 (j : Nat) : m4.w j = m1.w j := (k4.w _ id).trans ((k3.w _ id).trans (k2.w _ id))
  refine T.mono (T.env' (finish_ok H (d := v) (τ := τ) (u := v % 64) ((cx.kp k0 (by decide)).kv f2 (by decide)) hv ((w4 _).trans w1) (Nat.mod_lt _ (by decide))
    fun i hi => ?_)) fun m5 ⟨r, e5⟩ =>
    ⟨(r.kp.g _ (by decide)).trans g4, r.bd, ?_, ?_, e5.trans (e4.trans en), ?_⟩
  · rw [k4.v, hx, e4, ← e3]; exact S3.q i hi
  · rw [hm']; have := r.x; rwa [e4, en] at this
  · rw [hm']; have := r.y; rwa [e4, en] at this
  · exact (((k0.kv (.v24 :: spV)).mono' (W' := ptW) (fun _ h => h) fun _ h => absurd h id).trans f2 (fun _ h => h) (fun _ h => h) fun _ h => .inr h).trans (r.kp.kv []) (by decide) (by simp) fun _ h => .inl h

/-! ## The loop -/

/-- The comb's tables, with the entries `xy`. -/
structure Tbs (b : Addr) (C : Curve) (xy : Nat → Nat → Fe C × Fe C) (E : Env) : Prop where
  tn : ∀ j < 15, Tn 9216 b E (tau E j)
  x : ∀ j < 15, ∀ e < 64, tw C E (tau E j) (144 * e) = (xy j e).1 * R55 C
  y : ∀ j < 15, ∀ e < 64, tw C E (tau E j) (144 * e + 72) = (xy j e).2 * R55 C

/-- What the multiplication needs of the curve, of `P` and of the table's entries `xy`. -/
structure Hy (C : Curve) (P : Point C) (xy : Nat → Nat → Fe C × Fe C) : Prop where
  one : OneHyp C P 15 7 5 c0 ord
  rep : ∀ j < 15, ∀ e < 64, Rep C (xy j e).1 (xy j e).2 1 (zmul (hVal 7 5 (ord.getD j 0) e) P)

/-- The incomplete additions are exact for every scalar below `n` (`oneOk`, evaluated by the kernel). -/
theorem one_cert : oneOk Spec.P521.curve.n 15 7 5 c0 ord = true := by decide +kernel

theorem ord_lt : ∀ x < 15, ord.getD x 0 < 15 := by decide

theorem ord_zero : ord.getD 0 0 = 0 := rfl

/-- The point of a digit of comb `c`, from its word, in the table at `x`, `c`'s place in the round. -/
theorem ent_r (H : Crv C) {P : Point C} {xy : Nat → Nat → Fe C × Fe C} (h : Hy C P xy) {E : Env} (t : Tbs b C xy E) (B : Nat) {x c r : Nat} (hx : x < 15)
    (hcx : ord.getD x 0 = c) {X Y : Fe C}
    (hX : X * R55 C = tw C E (tau E x) (144 * ((hIdx B 7 5 c r + 128 * (if hTop B 7 5 c r then 0 else 1)) % 64)))
    (hY : ∃ y, Y = sgn (decide ((hIdx B 7 5 c r + 128 * (if hTop B 7 5 c r then 0 else 1)) / 128 = 1)) y ∧
      y * R55 C = tw C E (tau E x) (144 * ((hIdx B 7 5 c r + 128 * (if hTop B 7 5 c r then 0 else 1)) % 64) + 72)) :
    Rep C X Y 1 (zmul (hDig B 7 5 c r) P) := by
  rw [hW_v_idx] at hX hY
  have hi : hIdx B 7 5 c r < 64 := hIdx_lt B 7 5 c r
  obtain ⟨y, e1, e2⟩ := hY
  have e := h.rep x hx _ hi
  rw [hcx, ← r55 H (hX.trans (t.x x hx _ hi)), ← r55 H (e2.trans (t.y x hx _ hi))] at e
  rw [hDig_eq (by decide), e1]
  have hn := hW_v_neg B 5 c r
  cases ht : hTop B 7 5 c r
  · rw [ht] at hn
    rw [decide_eq_true (hn.2 rfl)]
    simp only [sgn, Bool.false_eq_true, ↓reduceIte, Int.neg_one_mul, zmul_neg]
    exact e.negY
  · rw [ht] at hn
    rw [decide_eq_false (fun h' => absurd (hn.1 h') (by decide))]
    simp only [sgn, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    exact e

theorem Acc.sm {n o : Nat} {A : J3 C.p} {m m' : M} (h : Acc n A m) (s : ∀ t < 4, Sm m' (o + t) m (n + t)) : Acc o A m' :=
  ⟨(s 0 (by decide)).ev.trans h.x, (s 1 (by decide)).ev.trans h.y, (s 2 (by decide)).ev.trans h.zz, (s 3 (by decide)).ev.trans h.zzz, fun j hj => (s j hj).lt (h.lt j hj)⟩

/-! ## The doubling -/

section
variable {q : Nat} [NeZero q]

/-- The doubling, `dblJF`. -/
def dblF (A : J3 q) : J3 q := ⟨(dblJF A.X A.Y A.Z).1, (dblJF A.X A.Y A.Z).2.1, (dblJF A.X A.Y A.Z).2.2⟩

theorem dbl_ev (E : Nat → Fin q) (A : J3 q) (h4 : E 4 = A.X) (h5 : E 5 = A.Y) (h6 : E 6 = A.Z * A.Z) (h7 : E 7 = A.Z * A.Z * A.Z) :
    let B := dblF A
    let E' := evs E Comb.dbl
    E' 4 = B.X ∧ E' 5 = B.Y ∧ E' 6 = B.Z * B.Z ∧ E' 7 = B.Z * B.Z * B.Z := by
  have o1 : Fin.ofNat q 1 = 1 := rfl
  have o2 : Fin.ofNat q 2 = 2 := rfl
  have o3 : Fin.ofNat q 3 = 3 := rfl
  obtain ⟨X, Y, Z⟩ := A
  simp only [evs, Comb.dbl, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1, o2, o3, dblF, dblJF, h4, h5, h6, h7]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind -lia

end

/-- Steps that write slots 4 to 11 and 15. -/
def okD (V : List Nat) : List Step → Bool
  | [] => true
  | s :: ss => okS s && (s.o < 12 || s.o == 15) && (rdS s).all V.contains && okD (s.o :: V) ss

abbrev dW : Nat → Prop := fun j => j < 117 ∨ 135 ≤ j ∧ j < 144

theorem stepsD_ok {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) (hp : Z = 2 * p) : ∀ (ss : List Step) {E : Nat → Fin p} {V : List Nat} {m : M}, m.g .x0 = b →
    Sv E V m → okD V ss = true →
    T b (steps ss) m fun m' => Sv (evs E ss) (outV V ss) m' ∧ Kp stepR dW m m'
  | [], _, _, _, _, hV, _ => T.nil ⟨hV, Kp.refl _ _ _⟩
  | s :: ss, E, V, m, h0, hV, hs => by
    simp only [okD, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
    have one : T b (Impl.Fe58.AArch64.step s) m fun m' => Sv (upd E s.o (Step.ev E s)) (s.o :: V) m' ∧ Kp stepR dW m m' :=
      T.mono (step_ok hZ hp h0 hV h1 fun n hn => by simpa using List.all_eq_true.mp h3 n hn) fun m' ⟨q, k⟩ =>
        ⟨q, k.mono (fun _ h => h) fun j hj => by rcases hj with h | h | h <;> show j < 117 ∨ _ <;> omega⟩
    match ss, h4 with
    | [], _ => exact one
    | s' :: ss, h4 =>
      refine T.seq (T.mono one fun m₁ ⟨q, k⟩ => T.mono (stepsD_ok hZ hp (s' :: ss) ((k.g _ (by decide)).trans h0) q h4) fun m₂ ⟨q', k'⟩ =>
        ⟨q', k.trans k' (fun _ h => h) fun _ h => h⟩)

theorem dbl_ok (H : Crv C) {m : M} (c : Cx b m) {A : J3 C.p} (hA : Acc 4 A m) :
    T b (steps Comb.dbl) m fun m' => Acc 4 (dblF A) m' ∧ Kp stepR dW m m' := by
  have l4 : ∀ n ∈ [4, 5, 6, 7], ∀ i < 9, m.sl n i < lm n := fun n hn i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact hA.lt 0 (by decide) i hi
    · exact hA.lt 1 (by decide) i hi
    · exact hA.lt 2 (by decide) i hi
    · exact hA.lt 3 (by decide) i hi
  refine T.mono (stepsD_ok H.z rfl Comb.dbl (E := ev C.p m) (V := [4, 5, 6, 7]) c.x0 ⟨by decide, l4, fun _ _ => rfl⟩ (by decide)) fun m' ⟨q, k⟩ => ?_
  have e := dbl_ev (ev C.p m) A hA.x hA.y hA.zz hA.zzz
  refine ⟨⟨(q.el 4 (by decide)).trans e.1, (q.el 5 (by decide)).trans e.2.1, (q.el 6 (by decide)).trans e.2.2.1, (q.el 7 (by decide)).trans e.2.2.2, fun j hj i hi => ?_⟩, k⟩
  have := (by decide : ∀ j < 4, 4 + j ∈ outV [4, 5, 6, 7] Comb.dbl ∧ 4 + j ≠ 14) j hj
  exact (lm_ne (bne_iff_ne.mpr this.2)) ▸ q.lt _ this.1 i hi

/-! ## The sum's copy -/

abbrev accW : Nat → Prop := fun j => 36 ≤ j ∧ j < 72

/-- Slots 16 to 19 into slots 4 to 7. -/
theorem copy_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block copyAcc) m fun m' => (∀ j < 36, m'.w (36 + j) = m.w (144 + j)) ∧ Kv [T0, T1] [.v21] accW m m' := by
  unfold copyAcc
  let m1 := (m.set T0 (m.g .x0 + 288#64)).set T1 (m.g .x0 + 1152#64)
  refine T.cons (m' := m.set T0 (m.g .x0 + 288#64)) rfl (T.cons (m' := m1) rfl ?_)
  have t0 : m1.g T0 = b + BitVec.ofNat 64 (8 * 36) := by show m.g .x0 + 288#64 = _; rw [h0]
  have t1 : m1.g T1 = b + BitVec.ofNat 64 (8 * 144) := by show m.g .x0 + 1152#64 = _; rw [h0]
  refine T.mono (VG.Proof.Fe58.AArch64.T.each (fun i m' => (∀ j < 36, m'.w (36 + j) = if j < 2 * i then m.w (144 + j) else m.w (36 + j)) ∧
      m'.g = m1.g ∧ Kv [T0, T1] [.v21] accW m m') (fun i hi m' ⟨q, g, k⟩ => ?_)
      ⟨fun j _ => by rw [ite_eq_right (Nat.not_lt_zero _)]; rfl, rfl,
        ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), fun _ _ => rfl, fun _ _ => rfl⟩⟩)
    fun m' ⟨q, _, k⟩ => ⟨fun j hj => (q j hj).trans (ite_eq_left (by omega)), k⟩
  have a0 : m'.g T0 = b + BitVec.ofNat 64 (8 * 36) := (congrFun g T0).trans t0
  have a1 : m'.g T1 = b + BitVec.ofNat 64 (8 * 144) := (congrFun g T1).trans t1
  let y := ofVDwords (m'.w (144 + 2 * i)) (m'.w (144 + (2 * i + 1)))
  let m2 := m'.setV .v21 y
  have a0' : m2.g T0 = b + BitVec.ofNat 64 (8 * 36) := a0
  refine T.cons (m' := m2) ?_ (T.cons (m' := (m2.put (36 + 2 * i) (vdword y 0)).put (36 + (2 * i + 1)) (vdword y 1)) ?_ (T.nil ⟨fun j hj => ?_, g, ?_⟩))
  · simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) a1 (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) a1 (2 * i + 1) (by omega) (by omega)]
    rfl
  · have e21 : m2.v .v21 = y := M.vs _ _ _
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) a0' (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) a0' (2 * i + 1) (by omega) (by omega), e21]
  · have o' (n : Nat) (hn' : n < 36) : m'.w (144 + n) = m.w (144 + n) := k.w _ (by omega)
    have e : ((m2.put (36 + 2 * i) (vdword y 0)).put (36 + (2 * i + 1)) (vdword y 1)).w (36 + j) =
      if 36 + j = 36 + (2 * i + 1) then vdword y 1 else if 36 + j = 36 + 2 * i then vdword y 0 else m'.w (36 + j) := by simp only [M.put]; rfl
    rw [e]
    by_cases h1 : j = 2 * i + 1
    · subst h1
      refine (ite_eq_left rfl).trans (Eq.trans ?_ (ite_eq_left (by omega)).symm)
      rw [← o' _ (by omega)]; exact vdword_ofVDwords_1 _ _
    · refine (ite_eq_right (by omega)).trans ?_
      by_cases h2 : j = 2 * i
      · subst h2
        refine (ite_eq_left rfl).trans (Eq.trans ?_ (ite_eq_left (by omega)).symm)
        rw [← o' _ (by omega)]; exact vdword_ofVDwords_0 _ _
      · exact (ite_eq_right (by omega)).trans ((q j hj).trans (ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl))
  · refine ⟨k.g, fun r hr => ?_, fun j hj => (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (k.w j hj))⟩
    exact (M.vn _ _ fun e => hr (by rw [e]; decide)).trans (k.v r hr)


/-! ## The loop -/

abbrev bdV : List VReg := .v30 :: .v21 :: .v24 :: spV
abbrev bdW : Nat → Prop := fun j => j < 180 ∨ j = 190

/-- The digits' words, for `B`. -/
structure Dw (B : Nat) (m : M) : Prop where
  w : ∀ d < 75, m.w (275 + d) = BitVec.ofNat 64 (hW B 5 15 ord d)
  z : m.w 350 = 0

/-- The word by the count `c`: digit `76 - c`'s, or the end's. -/
theorem word_of {B : Nat} {m : M} (D : Dw B m) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 76) :
    ∃ v f g, m.w (351 - c) = BitVec.ofNat 64 (v + 256 * (f + 256 * g)) ∧ v < 256 ∧ f < 2 ∧ g < 2 ^ 16 ∧
      (2 ≤ c → v = hIdx B 7 5 (ord.getD ((76 - c) % 15) 0) (4 - (76 - c) / 15) + 128 * (if hTop B 7 5 (ord.getD ((76 - c) % 15) 0) (4 - (76 - c) / 15) then 0 else 1)) := by
  by_cases h1 : c = 1
  · subst h1
    exact ⟨0, 0, 0, D.z, by decide, by decide, by decide, fun h => absurd h (by decide)⟩
  · have e := D.w (76 - c) (by omega)
    rw [show 275 + (76 - c) = 351 - c by omega, hW_split _ _ _ _ _ ord_zero] at e
    exact ⟨_, _, _, e, hW_v_lt _ _ _ _, hDf_lt _ _, Nat.lt_trans (ord_lt _ (Nat.mod_lt _ (by decide))) (by decide), fun _ => rfl⟩

/-- With `i` digits to read, digit `75 - i`'s point in slots 13 and 14. -/
structure LI (b : Addr) (C : Curve) (P : Point C) (V : Prop) (B : Nat) (m₀ : M) (i : Nat) (m : M) : Prop where
  cx : Cx b m
  l0 : m.ln 0 = BitVec.ofNat 64 i
  l1 : m.ln 1 = m₀.ln 1
  hi : i ≤ 74
  e : m.e = m₀.e
  a : ∃ A : J3 C.p, Acc 4 A m ∧ (V → InvJ C A.X A.Y A.Z (zmul (hAccN ord B 7 5 15 (75 - i)) P))
  bd : Bd [13, 14] m
  r : V → 1 ≤ i → Rep C (ev C.p m 13) (ev C.p m 14) 1 (zmul (hDig B 7 5 (ord.getD ((75 - i) % 15) 0) (4 - (75 - i) / 15)) P)
  fr : Kv stepR bdV bdW m₀ m

/-- Before digit `j`'s addition: the accumulator, doubled at the first position of a round. -/
abbrev Dq (b : Addr) (C : Curve) (P : Point C) (V : Prop) (B j : Nat) (m m' : M) : Prop :=
  Cx b m' ∧ (∃ A : J3 C.p, Acc 4 A m' ∧ (V → InvJ C A.X A.Y A.Z (zmul (hAcc1 ord B 7 5 15 (5 - 1 - j / 15) (j % 15)) P))) ∧
    Kp stepR dW m m'

theorem dq_ok (H : Crv C) {P : Point C} {V : Prop} (hP : V → OneHyp C P 15 7 5 c0 ord) {B j : Nat} (hj : 1 ≤ j) (hjs : j < 75) {m : M} (c : Cx b m)
    {A : J3 C.p} (hA : Acc 4 A m) (hI : V → InvJ C A.X A.Y A.Z (zmul (hAccN ord B 7 5 15 j) P)) (hf : m.g T0 = BitVec.ofNat 64 (j % 15)) :
    T b (.ite (.zero .x T0) (steps Comb.dbl) (.block [])) m (Dq b C P V B j m) := by
  refine T.iteZ (fun hz => T.mono (dbl_ok H c hA) fun m' ⟨a, k⟩ => ⟨c.kp k (by decide), ⟨_, a, fun v => ?_⟩, k⟩) (fun hz => T.nil ⟨c, ⟨A, hA, fun v => ?_⟩, Kp.refl _ _ _⟩)
  · have hx : j % 15 = 0 := (by decide : ∀ x < 15, BitVec.ofNat 64 x = 0 → x = 0) _ (Nat.mod_lt _ (by decide)) (hf ▸ hz)
    have hp : ord.Perm (List.range 15) := List.Perm.refl _
    have O := hP v
    rw [hx, hAccN_dbl hp B 7 5 hx hj hjs]
    exact O.dbl2 (hI v)
  · have hx : j % 15 ≠ 0 := fun h' => hz (by rw [hf, h']; rfl)
    rw [hAccN_mid ord B 7 5 (nc := 15) (by decide) hx]
    exact hI v

theorem body_ok (H : Crv C) {P : Point C} {xy : Nat → Nat → Fe C × Fe C} {V : Prop} {K : Nat} (hV : V → Hy C P xy ∧ 1 ≤ K ∧ K < C.n) {m₀ m : M}
    (t : Tbs b C xy m₀.e) (D : Dw (K + c0) m₀) {i : Nat} (I : LI b C P V (K + c0) m₀ (i + 1) m) :
    T b Comb.body m fun m' => LI b C P V (K + c0) m₀ i m' ∧ (m'.g T0 = 0 ↔ i = 0) := by
  have hi := I.hi
  obtain ⟨Ac, hA, hP⟩ := I.a
  have j1 : 1 ≤ 75 - (i + 1) := by omega
  -- Whether to double.
  refine T.seq (T.cons (m' := m.set T1 (m.ln 0)) rfl (T.mono (T.env' (dmod_ok (c := i + 1) I.l0 (dm75 (i + 1) (by omega) (by omega)))) fun m1 ⟨⟨d1, k1'⟩, e1⟩ => ?_))
  have k1 : Kp [T0, T1, A 0] nW m m1 := ((kp_set m T1 _).mono (by decide) fun _ h => h).trans k1' (fun _ h => h) fun _ h => h
  have e1' : m1.e = m.e := e1
  refine T.seq (T.mono (T.env' (dq_ok H (fun v => (hV v).1.one) j1 (by omega) (I.cx.kp k1 (by decide)) (A := Ac)
    (hA.sm fun t _ i _ => k1.w _ id) hP d1)) fun m2 ⟨⟨c2, ⟨A2, hA2, hP2⟩, k2⟩, e2⟩ => ?_)
  have hw2 (j : Nat) (hj : 144 ≤ j) : m2.w j = m.w j := (k2.w j (by omega)).trans (k1.w j id)
  have v2 : m2.v = m.v := k2.v.trans k1.v
  have e2' : m2.e = m.e := e2.trans e1'
  have l2 : m2.ln 0 = BitVec.ofNat 64 (i + 1) := by unfold M.ln; rw [v2]; exact I.l0
  have em : m.e = m₀.e := I.e
  -- The next digit's word.
  obtain ⟨v, f, g, hw, hv, hf, hg, hd⟩ := word_of D (c := i + 1) (by omega)
  have hw' : m2.w (351 - (i + 1)) = BitVec.ofNat 64 (v + 256 * (f + 256 * g)) := (hw2 _ (by omega)).trans ((I.fr.w _ (by omega)).trans hw)
  refine T.seq (T.mono (head_ok c2.x0 (by rw [e2', em]; exact t.tn) (by omega) l2 hv hf hg hw') fun m3 h3 => ?_)
  have hcb : (76 - (i + 1)) % 15 < 15 := Nat.mod_lt _ (by decide)
  generalize hcbe : (76 - (i + 1)) % 15 = cb at h3 hcb
  have c3 : Cx b m3 := c2.kv h3.kp (by decide)
  have s3 (n : Nat) (hn : n = 13 ∨ n = 14) : Sm m3 n m n := fun i hi => (h3.kp.w _ (by omega)).trans ((k2.w _ (by omega)).trans (k1.w _ id))
  have hA3 : Acc 4 A2 m3 := hA2.sm fun t ht i hi => h3.kp.w _ (by omega)
  have b3 : Bd [13, 14] m3 := fun n hn => (s3 n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; omega)).lt (I.bd n hn)
  refine T.seq (T.mono (T.env' (madd_ok H c3 h3.sp hA3 b3)) fun m4 ⟨⟨a4, I4, k4⟩, e4⟩ => ?_)
  rw [(s3 13 (.inl rfl)).ev, (s3 14 (.inr rfl)).ev] at a4
  have c4 := c3.kv k4 (by decide)
  rw [List.append_assoc]
  refine T.app (T.mono (T.env' (copy_ok c4.x0)) fun m5 ⟨⟨a5, k5⟩, e5⟩ => ?_)
  have c5 := c4.kv k5 (by decide)
  have e5' : m5.e = m.e := e5.trans (e4.trans (h3.e.trans e2'))
  have dg5 : m5.w 190 = BitVec.ofNat 64 v := (k5.w _ (by omega)).trans ((k4.w _ (by omega)).trans h3.dg)
  have q5 (n : Nat) (hn : n < 9) : m5.v (Q n) = tq m5.e (tau m.e cb) (BitVec.ofNat 64 (v % 64)) 64 n := by
    rw [k5.v _ ((by decide : ∀ n < 9, Q n ∉ [VReg.v21]) n hn), e5]
    have := I4.s.q n hn
    rwa [e2'] at this
  refine T.app (T.mono (T.env' (finish_ok H (τ := tau m.e cb) (u := v % 64) c5 hv dg5 (Nat.mod_lt _ (by decide)) q5)) fun m6 ⟨F, e6⟩ => ?_)
  have c6 := c5.kp F.kp (by decide)
  have v6 : m6.v .v30 = m.v .v30 := (congrFun F.kp.v _).trans ((k5.v _ (by decide)).trans ((k4.v _ (by decide)).trans ((h3.kp.v _ (by decide)).trans (congrFun v2 _))))
  have l6 : m6.ln 0 = BitVec.ofNat 64 (i + 1) := (congrArg (BitVec.extractLsb' (64 * 0) 64) v6).trans I.l0
  refine T.mono (T.env' (next_ok m6 l6 (by omega))) fun m7 ⟨⟨n0, n1, nz, k7⟩, e7⟩ => ⟨?_, nz⟩
  have s7 (n : Nat) : Sm m7 n m6 n := fun i _ => k7.w _ id
  have w76 (j : Nat) (hj : ¬ entW j) : m7.w j = m5.w j := (k7.w _ id).trans (F.kp.w _ hj)
  have e7' : m7.e = m₀.e := e7.trans (e6.trans (e5'.trans em))
  refine ⟨c6.kv k7 (by decide), n0, n1.trans ((congrArg (BitVec.extractLsb' (64 * 1) 64) v6).trans I.l1), by omega, e7', ⟨_, a4.sm fun t ht i hi => ?_, fun hv' => ?_⟩,
    fun n hn => (s7 n).lt (F.bd n hn), fun hv' h1i => ?_, ?_⟩
  · exact (w76 _ (by omega)).trans ((congrArg m5.w (by omega)).trans ((a5 (9 * t + i) (by omega)).trans (congrArg m4.w (by omega))))
  · obtain ⟨hy, hk1, hk⟩ := hV hv'
    have R := I.r hv' (by omega)
    have e := J3.next_eq A2 (ev C.p m 13) (ev C.p m 14)
    have S := hy.one.add hk1 hk j1 (by omega) (hP2 hv') R
    rw [← e, show 75 - (i + 1) + 1 = 75 - i by omega] at S
    exact S
  · obtain ⟨hy, -, -⟩ := hV hv'
    have rv := hd (by omega)
    rw [show 76 - (i + 1) = 75 - i by omega] at rv hcbe
    rw [(s7 13).ev, (s7 14).ev]
    refine ent_r H hy t _ hcb (by rw [← hcbe]) ?_ ?_
    · rw [← rv]; have := F.x; rwa [e5', em] at this
    · rw [← rv]; have := F.y; rwa [e5', em] at this
  · have f1 := ((I.fr.trans (k1.kv []) (by decide) (by simp) fun _ h => absurd h id).trans (k2.kv []) (by decide) (by simp) (by omega)).trans h3.kp (by decide) (by decide) (by omega)
    have f2 := ((f1.trans k4 (fun _ h => h) (by decide) (by omega)).trans k5 (by decide) (by decide) (by omega)).trans (F.kp.kv []) (by decide) (by simp) (by omega)
    exact f2.trans k7 (by decide) (by decide) fun _ h => absurd h id


/-- What is before the loop. -/
theorem init_ok (H : Crv C) {P : Point C} {xy : Nat → Nat → Fe C × Fe C} {V : Prop} {K : Nat} (hV : V → Hy C P xy ∧ 1 ≤ K ∧ K < C.n) {m : M} (cx : Cx b m)
    (D : Dw (K + c0) m) (t : Tbs b C xy m.e) (l0 : m.ln 0 = BitVec.ofNat 64 76) {Q : M → Prop} {c : Prog isa} (hQ : ∀ m', LI b C P V (K + c0) m 74 m' → T b c m' Q) :
    T b (.seq point <| .seq (.block (cp 13 4 ++ (one 6 ++ one 7))) <| .seq (steps [⟨5, .sc 1 14, some (.sc 1 6), .no⟩]) <| .seq (.block next) <| .seq point <|
      .seq (.block next) c) m Q := by
  obtain ⟨v, f, g, hw, hv, hf, hg, hd⟩ := word_of D (c := 76) (by decide)
  have rv : v = hIdx (K + c0) 7 5 (ord.getD 0 0) 4 + 128 * (if hTop (K + c0) 7 5 (ord.getD 0 0) 4 then 0 else 1) := hd (by decide)
  subst rv
  refine T.seq (T.mono (point_ok H cx.x0 t.tn (c := 76) (by decide) l0 hv hf hg hw (cb := 0) rfl) fun m1 p1 => ?_)
  have c1 := cx.kv p1.kp (by decide)
  refine T.seq (T.app (T.mono (T.env' (cp_ok c1.x0 (n := 13) (o := 4) (by decide) (by decide))) fun m2 ⟨⟨s2, k2⟩, e2⟩ => ?_))
  have c2 := c1.kp k2 (by decide)
  refine T.app (T.mono (T.env' (one_ok c2.x0 (n := 6) (by decide))) fun m3 ⟨⟨s3, k3⟩, e3⟩ => ?_)
  have c3 := c2.kp k3 (by decide)
  refine T.mono (T.env' (one_ok c3.x0 (n := 7) (by decide))) fun m4 ⟨⟨s4, k4⟩, e4⟩ => ?_
  have c4 := c3.kp k4 (by decide)
  have a4 : Sm m4 4 m1 13 := (k4.sm (by intro i hi; simp only [slW]; omega)).trans ((k3.sm (by intro i hi; simp only [slW]; omega)).trans s2)
  have a6 : Sm m4 6 m3 6 := k4.sm (by intro i hi; simp only [slW]; omega)
  have a14 : Sm m4 14 m1 14 := (k4.sm (by intro i hi; simp only [slW]; omega)).trans ((k3.sm (by intro i hi; simp only [slW]; omega)).trans (k2.sm (by intro i hi; simp only [slW]; omega)))
  have l1 {m' : M} {n : Nat} (h : ∀ i < 9, m'.sl n i = if i = 0 then 1 else 0) : ev C.p m' n = 1 ∧ ∀ i < 9, m'.sl n i < 2 ^ 59 :=
    ⟨(congrArg (Fin.ofNat C.p) (num_congr h)).trans (by rw [show num (fun i => if i = 0 then 1 else 0) = 1 by decide]; rfl), fun i hi => by rw [h i hi]; split <;> decide⟩
  refine T.seq (T.mono (T.env' (steps_ev H.z rfl [⟨5, .sc 1 14, some (.sc 1 6), .no⟩] (V := [4, 6, 7, 14]) c4.x0 (fun n hn => ?_) (by decide))) fun m5 ⟨⟨b5, v5, k5⟩, e5⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact a4.lt (p1.bd 13 (by decide))
    · exact a6.lt (l1 s3).2
    · exact (l1 s4).2
    · exact a14.lt (p1.bd 14 (by decide))
  have c5 := c4.kp k5 (by decide)
  have v5' : m5.v .v30 = m.v .v30 := (congrFun k5.v _).trans ((congrFun k4.v _).trans ((congrFun k3.v _).trans ((congrFun k2.v _).trans (p1.kp.v _ (by decide)))))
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
  refine T.seq (T.mono (T.env' (next_ok m5 (k := 75) ((congrArg (BitVec.extractLsb' (64 * 0) 64) v5').trans l0) (by decide))) fun m6 ⟨⟨n0, n1, _, k6⟩, e6⟩ => ?_)
  have c6 := c5.kv k6 (by decide)
  have em6 : m6.e = m.e := e6.trans (e5.trans (e4.trans (e3.trans (e2.trans p1.e))))
  obtain ⟨v', f', g', hw', hv', hf', hg', hd'⟩ := word_of D (c := 75) (by decide)
  have rv' : v' = hIdx (K + c0) 7 5 (ord.getD 1 0) 4 + 128 * (if hTop (K + c0) 7 5 (ord.getD 1 0) 4 then 0 else 1) := hd' (by decide)
  subst rv'
  have hw6 : m6.w (351 - 75) = _ := (k6.w _ id).trans ((k5.w _ (by omega)).trans ((k4.w _ (by simp only [slW]; omega)).trans ((k3.w _ (by simp only [slW]; omega)).trans
    ((k2.w _ (by simp only [slW]; omega)).trans ((p1.kp.w _ (by omega)).trans hw')))))
  refine T.seq (T.mono (point_ok H c6.x0 (by rw [em6]; exact t.tn) (c := 75) (by decide) n0 hv' hf' hg' hw6 (cb := 1) rfl) fun m7 p7 => ?_)
  have c7 := c6.kv p7.kp (by decide)
  have v7 : m7.v .v30 = m6.v .v30 := p7.kp.v _ (by decide)
  refine T.seq (T.mono (T.env' (next_ok m7 (k := 74) ((congrArg (BitVec.extractLsb' (64 * 0) 64) v7).trans n0) (by decide))) fun m8 ⟨⟨o0, o1', _, k8⟩, e8⟩ => hQ m8 ?_)
  have s8 (n : Nat) : Sm m8 n m7 n := fun i _ => k8.w _ id
  have S8 (n : Nat) (hn : n < 12) : Sm m8 n m5 n := fun i hi => (k8.w _ id).trans ((p7.kp.w _ (by omega)).trans (k6.w _ id))
  refine ⟨c7.kv k8 (by decide), o0, ?_, by decide, ?_, ⟨_, A5.sm fun t ht => S8 _ (by omega), fun hv'' => ?_⟩, fun n hn => (s8 n).lt (p7.bd n hn), fun hv'' _ => ?_, ?_⟩
  · exact o1'.trans ((congrArg (BitVec.extractLsb' (64 * 1) 64) v7).trans (n1.trans (congrArg (BitVec.extractLsb' (64 * 1) 64) v5')))
  · exact e8.trans (p7.e.trans em6)
  · obtain ⟨hy, -, -⟩ := hV hv''
    have R := ent_r H hy t (K + c0) (x := 0) (c := ord.getD 0 0) (r := 4) (by decide) rfl (X := ev C.p m1 13) (Y := ev C.p m1 14) p1.x p1.y
    have := InvJ.of_rep hy.one.law R
    rw [show (75 - 74 : Nat) = 1 from rfl, hAccN_one ord _ 7 5 15 (by decide)]
    simpa only [Lean.Grind.Semiring.mul_one] using this
  · obtain ⟨hy, -, -⟩ := hV hv''
    have p7x := p7.x
    have p7y := p7.y
    rw [em6] at p7x p7y
    rw [(s8 13).ev, (s8 14).ev]
    exact ent_r H hy t (K + c0) (x := 1) (c := ord.getD 1 0) (r := 4) (by decide) rfl p7x p7y
  · have w4 : ∀ n < 12, ∀ j, slW n j → bdW j := fun n hn j hj => by simp only [slW] at hj; omega
    have f0 : Kv stepR bdV bdW m m1 := ⟨fun r hr => p1.kp.g r fun c => hr ((by decide : ∀ r ∈ ptR, r ∈ stepR) r c), fun r hr => p1.kp.v r fun c => hr (.tail _ (.tail _ c)), fun j hj => p1.kp.w j (by omega)⟩
    have f1 := ((f0.trans (k2.kv []) (by decide) (by simp) (w4 4 (by decide))).trans (k3.kv []) (by decide) (by simp) (w4 6 (by decide))).trans (k4.kv []) (by decide) (by simp) (w4 7 (by decide))
    have f2 := ((f1.trans (k5.kv []) (fun _ h => h) (by simp) (by omega)).trans k6 (by decide) (by decide) fun _ h => absurd h id).trans p7.kp (by decide) (fun _ h => .tail _ (.tail _ h)) (by omega)
    exact f2.trans k8 (by decide) (by decide) fun _ h => absurd h id

abbrev muR : List Reg := stepR
abbrev muW : Nat → Prop := fun j => j < 180 ∨ j = 190 ∨ 198 ≤ j ∧ j < 252 ∨ 275 ≤ j ∧ j ≤ 350

/-- What the multiplication leaves: the result's projective coordinates. -/
structure Mu (C : Curve) (K : Nat) (m m' : M) : Prop where
  ln1 : m'.ln 1 = m.ln 1
  r : ∃ X Y Z, Two C m' 22 X ∧ Two C m' 24 Y ∧ Two C m' 26 Z ∧ (1 ≤ K → K < C.n → Rep C X Y Z (mul K (G C)))
  fr : Kv muR bdV muW m m'

theorem wvl_lt (w : Nat → BitVec 64) : ∀ u k, VG.Proof.Weierstrass.AArch64.HambDigits.wvl w u k < 2 ^ (64 * k)
  | _, 0 => by simp [VG.Proof.Weierstrass.AArch64.HambDigits.wvl]
  | u, k + 1 => by
    have := wvl_lt w (u + 1) k
    have := (w u).isLt
    rw [VG.Proof.Weierstrass.AArch64.HambDigits.wvl, show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add]
    omega

theorem wvl_wnum (m : M) : VG.Proof.Weierstrass.AArch64.HambDigits.wvl m.w 162 9 = wnum (m.sl 18) := by
  simp only [VG.Proof.Weierstrass.AArch64.HambDigits.wvl, wnum, sumN, M.sl, M.l, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow, Nat.add_zero, Nat.pow_zero, Nat.mul_one, Nat.pow_one]
  omega

theorem mult_ok (H : Crv C) {P : Point C} {xy : Nat → Nat → Fe C × Fe C} (hy : Hy C P xy) {m : M} (h0 : m.g .x0 = b) (t : Tbs b C xy m.e) :
    T b Comb.mult m (Mu C (wnum (m.sl 18)) m) := by
  have hk := wvl_lt m.w 162 9
  refine T.seq (T.mono (T.env' (VG.Proof.Weierstrass.AArch64.HambDigits.prog_ok (b := b) (m := m) (n := 9) (kat := 1296) (c0 := c0) (DW := DW)
    ⟨by decide⟩ (by decide) (by unfold VG.Proof.Weierstrass.AArch64.HambDigits.Fits; decide) h0 (by decide) (by decide) (by show 1296 / 8 + 9 ≤ 512; decide)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add hk (show c0 < 2 ^ 524 by unfold c0 NC NT NS; simp only [Nat.reduceMul, Nat.reducePow]; omega)) (by decide))
    (by decide) (by show DW / 8 + NC * NS < 512; decide) (by decide) (by decide) (by decide) (by decide) (by decide))) fun m1 ⟨⟨d1, z1, k1⟩, e1⟩ => ?_)
  rw [show 1296 / 8 = 162 from rfl, wvl_wnum] at d1
  have v0 : m1.ln 1 = m.ln 1 := congrArg (BitVec.extractLsb' (64 * 1) 64) (congrFun k1.v _)
  generalize wnum (m.sl 18) = K at *
  refine T.seq (T.mono (T.env' (cnt_ok m1 (n := 76) (by decide))) fun m3 ⟨⟨n0, n1, k3⟩, e3⟩ => ?_)
  have c3 : Cx b m3 := ⟨(k3.g _ (by decide)).trans ((k1.g _ (by decide)).trans h0)⟩
  have em : m3.e = m.e := e3.trans e1
  have D : Dw (K + c0) m3 := ⟨fun d hd => (k3.w _ id).trans (d1 d (by show d < 15 * 5; omega)), (k3.w _ id).trans z1⟩
  have hV (v : 1 ≤ K ∧ K < C.n) : Hy C P xy ∧ 1 ≤ K ∧ K < C.n := ⟨hy, v⟩
  simp only [List.append_assoc]
  refine init_ok H hV c3 D (by rw [em]; exact t) n0 fun m4 I4 => ?_
  refine T.seq (T.mono (T.loop (LI b C P (1 ≤ K ∧ K < C.n) (K + c0) m3) (fun i m' I => body_ok H hV (by rw [em]; exact t) D I) (fun _ h => h) I4) fun m5 I => ?_)
  obtain ⟨A, hA, hP⟩ := I.a
  have c5 := I.cx
  refine T.seq (T.mono (steps_ev H.z rfl proj (V := [4, 5, 6, 7]) c5.x0 (fun n hn => ?_) (by decide)) fun m9 ⟨b9, e9, k9⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact hA.lt 0 (by decide)
    · exact hA.lt 1 (by decide)
    · exact hA.lt 2 (by decide)
    · exact hA.lt 3 (by decide)
  have c9 := c5.kp k9 (by decide)
  have o1 : Fin.ofNat C.p 1 = 1 := rfl
  refine T.app (T.mono (words_ok c9.x0 (n := 8) (o := 22) (by decide) (by decide)) fun m10 ⟨s10, k10⟩ => ?_)
  have c10 := c9.kp k10 (by decide)
  refine T.app (T.mono (words_ok c10.x0 (n := 9) (o := 24) (by decide) (by decide)) fun m11 ⟨s11, k11⟩ => ?_)
  have c11 := c10.kp k11 (by decide)
  refine T.mono (words_ok c11.x0 (n := 10) (o := 26) (by decide) (by decide)) fun m12 ⟨s12, k12⟩ => ?_
  have t10 : Sm m10 9 m9 9 := k10.sm fun i hi => by omega
  have t11 : Sm m11 10 m9 10 := (k11.sm fun i hi => by omega).trans (k10.sm fun i hi => by omega)
  have x10 := words_ev H (b9 8 (by decide)) s10
  have x11 := words_ev H (t10.lt (b9 9 (by decide))) s11
  have x12 := words_ev H (t11.lt (b9 10 (by decide))) s12
  rw [e9 8 (by decide)] at x10
  rw [t10.ev, e9 9 (by decide)] at x11
  rw [t11.ev, e9 10 (by decide)] at x12
  refine ⟨?_, ⟨_, _, _, (x10.sm (k11.sm fun i hi => by omega) (k11.sm fun i hi => by omega)).sm (k12.sm fun i hi => by omega) (k12.sm fun i hi => by omega),
    x11.sm (k12.sm fun i hi => by omega) (k12.sm fun i hi => by omega), x12, fun h1 h2 => ?_⟩, ?_⟩
  · have v5 : m12.v = m5.v := k12.v.trans (k11.v.trans (k10.v.trans k9.v))
    exact (congrArg (BitVec.extractLsb' (64 * 1) 64) (congrFun v5 _)).trans (I.l1.trans (n1.trans v0))
  · have O := hy.one
    have F := O.last h2 (by decide)
    rw [show (15 * 5 : Nat) = 75 - 0 from rfl] at F
    rw [F] at hP
    refine out_rep O.law (c := 1) O.law.one_ne_zero (hP ⟨h1, h2⟩) (O.mul_ne h1 h2) ?_ ?_ ?_
    · simp only [evs, proj, upd, Step.ev, Fo.ev, Ad.ev, ite_true, ite_false, Nat.reduceEqDiff, o1, hA.x, hA.zzz]
      grind
    · simp only [evs, proj, upd, Step.ev, Fo.ev, Ad.ev, ite_true, ite_false, Nat.reduceEqDiff, o1, hA.y, hA.zz]
      grind
    · simp only [evs, proj, upd, Step.ev, Fo.ev, Ad.ev, ite_true, ite_false, Nat.reduceEqDiff, o1, hA.zz, hA.zzz]
      grind
  · have f1 := ((k1.kv bdV).mono' (rs' := muR) (W' := muW) (by decide) fun j hj => by
      have e : DW / 8 + NC * NS = 350 := rfl
      have e' : DW / 8 = 275 := rfl
      omega).trans k3 (by decide) (by decide) fun _ h => absurd h id
    have f2 := (f1.trans I.fr (fun _ h => h) (fun _ h => h) (by omega)).trans (k9.kv []) (fun _ h => h) (by simp) (by omega)
    exact ((f2.trans (k10.kv []) (by decide) (by simp) (by omega)).trans (k11.kv []) (by decide) (by simp) (by omega)).trans (k12.kv []) (by decide) (by simp) (by omega)


end VG.Proof.Fe58.AArch64.Comb
