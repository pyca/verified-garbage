module

public import VerifiedGarbage.Proof.P384.AArch64.Window
public import VerifiedGarbage.Proof.Fe58.AArch64.CombTable
public import VerifiedGarbage.Impl.P384.AArch64.Comb
public import VerifiedGarbage.Proof.Weierstrass.HambOne
public import VerifiedGarbage.Proof.Weierstrass.AArch64.HambDigits
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64

/-! # Multiples of P-384's generator on AArch64 -/

-- separate module: the multiplication, which a change to the functions around it does not rebuild

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.P384.AArch64.Comb

open VG VG.AArch64 VG.AArch64.Interleave VG.Impl.P384.AArch64 VG.Impl.P384.AArch64.Comb
open VG.Impl.Mont.AArch64.P384Field (tl th adds subs shl)
open VG.Impl.Fe58.AArch64 (cnt next)
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Mont.AArch64.P384Field
open VG.Proof.Ed25519.AArch64 (Keeps read_x)
open VG.Proof.Fe58.AArch64 (T M Env Ar Fr look Kp Kv ex run ix_at nW M.set M.setV M.put M.ln M.vs M.vn ins_ex kp_set cmeq_dup2 bit_mask cnt_ok next_ok)
open VG.Proof.Fe58.AArch64.Comb (Tn Vs ldq_ok Ap ln29 bif_mask weave_ok mag mag_le dS dS_next mag_b)
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.OddComb
open VG.Proof.Weierstrass.AArch64.HambDigits (T.ldr T.str T.iteZ dec_w hDf hW hW_split hW_v_lt hW_v_idx hW_v_neg hDf_lt)

variable {b : Addr}

/-! ## The selection -/

/-- The pair of words `i` of entry `x`, once `e` entries are read. -/
def tq (E : Env) (τ : Addr) (x : BitVec 64) (e i : Nat) : BitVec 128 := if x.toNat < e then E.o.read (τ + BitVec.ofNat 64 (96 * x.toNat + 16 * i)) 16 else 0

/-- A selection after `e` entries. -/
structure Se (τ : Addr) (x : BitVec 64) (e : Nat) (m : M) : Prop where
  a : m.v .v24 = dup2 x
  c : m.v .v19 = dup2 (BitVec.ofNat 64 e)
  o : m.v .v20 = dup2 1
  q : ∀ i < 6, m.v (Q i) = tq m.e τ x e i

theorem sel1_ok {τ : Addr} {x : BitVec 64} {e t : Nat} {p : Reg} {m : M} (H : Tn 6144 b m.e τ) (ht : t < 10) (he : e + t < 64) (hn : m.g p = τ + BitVec.ofNat 64 (96 * e)) (I : Se τ x (e + t) m) :
    T b (.block (([.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] : List Instr) ++
      ((List.range 6).flatMap fun i => [.ldrq .v17 p (96 * t + 16 * i), .vop (.bsel .bit (Q i) .v17 .v18)]))) m fun m' => Se τ x (e + t + 1) m' ∧ Vs selV m m' := by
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
  refine T.mono (T.each (fun i m' => (∀ n < 6, m'.v (Q n) = tq m.e τ x (e + t + (if n < i then 1 else 0)) n) ∧ m'.v .v18 = m1.v .v18 ∧
    m'.v .v19 = m1.v .v19 ∧ m'.v .v20 = m1.v .v20 ∧ m'.v .v24 = m1.v .v24 ∧ Vs selV m m') (fun i hi m2 ⟨q2, a2, c2, o2, d2, k2⟩ => ?_)
    ⟨fun n hn => ?_, rfl, rfl, rfl, rfl, k1⟩) fun m2 ⟨q2, a2, c2, o2, d2, k2⟩ => ?_
  · have hq := Q_nq i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨y, hy⟩ : ∃ y, m.e.o.read (τ + BitVec.ofNat 64 (96 * e + (96 * t + 16 * i))) 16 = y := ⟨_, rfl⟩
    refine T.cons (m' := m2.setV .v17 y) ?_ (T.cons (m' := (m2.setV .v17 y).setV (Q i) (if x.toNat = e + t then y else m2.v (Q i))) ?_ (T.nil ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, ?_⟩))
    · rw [ldq_ok (τ := τ) (u := 96 * e) (by rw [k2.e]; exact H) (by rw [k2.g]; exact hn) (by omega) (by omega), k2.e, hy]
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

/-- `n` entries. -/
theorem sel_ok {τ : Addr} {x : BitVec 64} {e n : Nat} {p : Reg} {m : M} (H : Tn 6144 b m.e τ) (he : e + n ≤ 64) (hn : m.g p = τ + BitVec.ofNat 64 (96 * e)) (I : Se τ x e m) (h : n ≤ 10 := by decide) :
    T b (.block (sel p n)) m fun m' => Se τ x (e + n) m' ∧ Vs selV m m' :=
  VG.Proof.Fe58.AArch64.T.each (fun t m' => Se τ x (e + t) m' ∧ Vs selV m m')
    (fun t ht m' ⟨I', k⟩ => T.mono (sel1_ok (by rw [k.e]; exact H) (by omega) (by omega) (by rw [k.g]; exact hn) I') fun _ ⟨J, k'⟩ => ⟨J, k.trans k'⟩)
    ⟨I, rfl, rfl, rfl, fun _ _ => rfl⟩

/-! ## Steps that select -/

/-- A selection after `e` entries, and where the next one is. -/
structure Sp (b : Addr) (τ : Addr) (x : BitVec 64) (e : Nat) (m : M) : Prop where
  s : Se τ x e m
  p : (m.v .v29).extractLsb' (64 * 1) 64 = τ + BitVec.ofNat 64 (96 * e)
  H : Tn 6144 b m.e τ

theorem Sp.kv {τ : Addr} {x : BitVec 64} {e : Nat} {m m' : M} (h : Sp b τ x e m) (hv : m'.v = m.v) (he : m'.e = m.e) : Sp b τ x e m' := by
  obtain ⟨⟨a, c, o, q⟩, p, H⟩ := h
  exact ⟨⟨by rw [hv]; exact a, by rw [hv]; exact c, by rw [hv]; exact o, fun i hi => by rw [hv, he]; exact q i hi⟩, by rw [hv]; exact p, by rw [he]; exact H⟩

theorem Sp.kvo {τ : Addr} {x : BitVec 64} {e : Nat} {m m' : M} (h : Sp b τ x e m) (hv : ∀ r, r ∉ [OV] → m'.v r = m.v r) (he : m'.e = m.e) : Sp b τ x e m' := by
  obtain ⟨⟨a, c, o, q⟩, p, H⟩ := h
  exact ⟨⟨by rw [hv _ (by decide)]; exact a, by rw [hv _ (by decide)]; exact c, by rw [hv _ (by decide)]; exact o,
    fun i hi => by rw [hv _ ((by decide : ∀ i < 6, Q i ∉ [OV]) i hi), he]; exact q i hi⟩, by rw [hv _ (by decide)]; exact p, by rw [he]; exact H⟩

theorem ap_of {τ : Addr} {e u : Nat} {s : State} (H : Tn 6144 b (look b s).e τ) (h0 : (look b s).g .x0 = b) (ho : (look b s).g .x0 = b + BitVec.ofNat 64 u) (hu : u + 1024 ≤ 4096)
    (he : e + 10 ≤ 64) (hn : (look b s).g .x30 = τ + BitVec.ofNat 64 (96 * e)) : Ap .x0 960 s := by
  have k (v : Nat) (hv : v < 4096) (t : Nat) (ht : t < 960) : b + BitVec.ofNat 64 v ≠ s.gpr .x30 + BitVec.ofNat 64 t := fun c => by
    have a := H.ap (96 * e + t) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← hn] at a
    have a' : 4096 ≤ (s.gpr .x30 + BitVec.ofNat 64 t - b).toNat := a
    rw [← c, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at a'
    omega
  refine ⟨fun o ho t ht c => k o (by omega) t ht ?_, fun o ho' t ht c => k (u + o) (by omega) t ht ?_⟩
  · rw [← c]; exact congrArg (· + _) h0.symm
  · rw [← c, BitVec.ofNat_add, ← BitVec.add_assoc]; exact congrArg (· + _) ho.symm

/-- The products that select. -/
def sK (k : Op) : Bool := k == .mul || k == .muln

theorem scal_code : ∀ k : Op, sK k = true → k.body.all (Fe58.AArch64.Comb.scal .x0) = true := by
  intro k h; cases k <;> first | exact absurd h (by decide) | decide +kernel

theorem vec_sel : (sel .x30 10).all (vecOk .x30 960) = true := by decide +kernel

theorem weave_t {τ : Addr} {e u : Nat} {m : M} {k : Op} (hk : sK k = true) (H : Tn 6144 b m.e τ) (h0 : m.g .x0 = b) (ho : m.g .x0 = b + BitVec.ofNat 64 u) (hu : u + 1024 ≤ 4096)
    (he : e + 10 ≤ 64) (hn : m.g .x30 = τ + BitVec.ofNat 64 (96 * e)) {Q : M → Prop} (h : T b (.block (sel .x30 10 ++ k.body)) m Q) :
    T b (.block (Impl.Weave.weave k.body (sel .x30 10))) m Q := fun s hs hm => by
  subst hm
  exact weave_ok (scal_code k hk) vec_sel (ap_of H h0 ho hu he hn) (h s hs rfl)

abbrev spV : List VReg := .v29 :: OV :: selV

section
variable {q : Nat} [NeZero q]

/-- A step with ten entries' selection. -/
theorem stepS_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {τ : Addr} {x : BitVec 64} {k : Nat} (hk : k + 10 ≤ 64) {E : Nat → Fin q} {V : List Nat} {m : M} (h0 : m.g .x0 = b)
    (hV : Sv E V m) (I : Sp b τ x k m) {s : Step} (hs : okS s = true) (ho' : s.o < 60) (hk' : sK s.k = true) (hr : ∀ n ∈ rdS s, n ∈ V) :
    T b (stepS s) m fun m' => Sv (upd E s.o (evS h E s)) (s.o :: V) m' ∧ Sp b τ x (k + 10) m' ∧ Kv stepR spV (wrS s.o) m m' := by
  have hw : s.k.wide = false := by revert hk'; cases s.k <;> decide
  have h2 : s.k.two = true := by revert hk'; cases s.k <;> decide
  have h8 : s.k ≠ .mulw := fun e => by rw [e] at hk'; cases hk'
  simp only [okS, Bool.and_eq_true, hw, Bool.false_eq_true, ite_false] at hs
  obtain ⟨⟨ho, ha⟩, hb⟩ := hs
  have nN : ∀ {n}, okN n = true → n < 85 ∧ n ≠ 8 ∧ n ≠ 9 := fun {n} h => by
    simp only [okN, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h; omega
  have hA := nN ha
  have hB := nN hb
  have hO := nN ho
  have ma : s.a ∈ V := hr _ (by simp [rdS])
  have mb : s.b ∈ V := hr _ (by simp [rdS, h2])
  have e48 : ∀ n, b + BitVec.ofNat 64 (48 * n) = b + BitVec.ofNat 64 (8 * (6 * n)) := fun n => by rw [show 48 * n = 8 * (6 * n) by omega]
  refine T.seq (T.cons (by simp only [ex, show 48 * s.o < 4096 by omega, ite_true]; rfl) <| T.cons (ins_ex (by decide)) <|
    T.cons (by simp only [ex, show 48 * s.a < 4096 by omega, ite_true]; rfl) <|
    T.cons (by simp only [ex, show 48 * s.b < 4096 by omega, ite_true]; rfl) <| T.nil <| T.callE fun n g2 v2 w2 e2 => ?_)
  have en : n.e = m.e := e2
  have kn : Kv [PA, PB, .x30, .x16, .x17] [OV] nW m n := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g2 r hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2]
    simp only [M.set, M.setV, hr.1, hr.2.1, ite_false], fun r hr => by
    rw [v2]; simp only [List.mem_singleton] at hr; simp only [M.set, M.setV, hr, ite_false], fun i _ => congrFun w2 i⟩
  have In := I.kvo kn.v en
  have gO : (n.v OV).extractLsb' (64 * 0) 64 = b + BitVec.ofNat 64 (8 * (6 * s.o)) := by
    rw [v2]; simp only [M.set, M.setV, ite_true]
    rw [extract_setLane64 _ _ (by decide) (by decide), ite_eq_left rfl, ← e48, ← h0]
  have gA : Args b n (6 * s.a) (6 * s.b) := by
    refine ⟨?_, ?_, (kn.g _ (by decide)).trans h0, by omega, by omega⟩
    · rw [g2 _ (by decide) (by decide) (by decide), ← e48, ← h0]; rfl
    · rw [g2 _ (by decide) (by decide) (by decide), ← e48, ← h0]; rfl
  have wn : n.w = m.w := w2
  clear g2 v2 w2 e2
  rw [List.append_assoc, List.append_assoc]
  obtain ⟨n1, hn1⟩ : ∃ n1, (n.setV .v29 (setLane (n.v .v29) 64 0 (n.g .x30))).set .x30 ((setLane (n.v .v29) 64 0 (n.g .x30)).extractLsb' (64 * 1) 64) = n1 := ⟨_, rfl⟩
  refine T.app (T.cons (ins_ex (by decide)) (T.cons (m' := n1) (by rw [← hn1]; rfl) (T.nil ?_)))
  have p1 : n1.g .x30 = τ + BitVec.ofNat 64 (96 * k) := by rw [← hn1]; exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_right (by decide))).trans In.p
  have l1 : (n1.v .v29).extractLsb' (64 * 0) 64 = n.g .x30 := by rw [← hn1]; exact (ln29 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)
  have e1 : n1.e = m.e := by rw [← hn1]; exact en
  have k1 : Kv [.x30] [.v29] nW n n1 := by
    rw [← hn1]
    exact ⟨fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun _ _ => rfl⟩
  have w1 : n1.w = m.w := by rw [← hn1]; exact wn
  clear hn1
  have v1 : ∀ r, r ≠ .v29 → n1.v r = n.v r := fun r hr => k1.v r (by simp [hr])
  have S1 : Se τ x k n1 := ⟨(v1 _ (by decide)).trans In.s.a, (v1 _ (by decide)).trans In.s.c, (v1 _ (by decide)).trans In.s.o,
    fun i hi => by rw [v1 _ ((by decide : ∀ i < 6, Q i ≠ .v29) i hi), e1, ← en]; exact In.s.q i hi⟩
  have H1 : Tn 6144 b n1.e τ := by rw [e1]; exact I.H
  have x1 : n1.g .x0 = b := (k1.g _ (by decide)).trans gA.x0
  refine T.app (weave_t hk' H1 x1 (x1.trans (BitVec.add_zero b).symm) (u := 0) (by omega) hk p1 ?_)
  refine T.app (T.mono (sel_ok (n := 10) H1 hk p1 S1) fun n2 ⟨S2, k2⟩ => ?_)
  have A2 : Args b n2 (6 * s.a) (6 * s.b) := ⟨by rw [k2.g]; exact (k1.g _ (by decide)).trans gA.pa, by rw [k2.g]; exact (k1.g _ (by decide)).trans gA.pb, by rw [k2.g]; exact x1, gA.hu, gA.hv⟩
  have w2 : n2.w = m.w := k2.w.trans w1
  refine T.mono (T.env' (body_ok hw A2 (by rw [w2, ← sl6 m hA.2.1]; exact hV.le _ ma hA.2.1) fun _ => by rw [w2, ← sl6 m hB.2.1]; exact hV.le _ mb hB.2.1)) fun n3 ⟨⟨⟨l3, r3⟩, k3⟩, e3⟩ => ?_
  rw [Op.tail, hw, ite_eq_right Bool.false_ne_true, List.cons_append]
  -- The result's address, from lane 0 of `OV`, which the selection and the body keep.
  have O3 : (n3.v OV).extractLsb' (64 * 0) 64 = b + BitVec.ofNat 64 (8 * (6 * s.o)) := by
    rw [k3.v, k2.v _ (by decide), k1.v _ (by decide)]; exact gO
  obtain ⟨n3', hn3⟩ : ∃ n3', n3.set PA (b + BitVec.ofNat 64 (8 * (6 * s.o))) = n3' := ⟨_, rfl⟩
  refine T.cons (m' := n3') (by rw [← hn3, ← O3]; simp only [ex, show 0 < 2 by decide, ite_true]) ?_
  have kP : Kp [PA] nW n3 n3' := hn3 ▸ kp_setPA n3 _
  have gP : n3'.g PA = b + BitVec.ofNat 64 (8 * (6 * s.o)) := by rw [← hn3]; simp only [M.set, ite_true]
  have eP : n3'.e = n3.e := by rw [← hn3]; rfl
  clear hn3
  refine T.app (T.mono (T.env' (st2_ok (u := 6 * s.o) tl (k := 0) rfl gP rfl (by have : tl.length = 6 := rfl; omega) (by decide))) fun n4 ⟨⟨q4, k4⟩, e4⟩ => ?_)
  have hl : tl.length = 6 := rfl
  rw [hl, Nat.add_zero] at q4 k4
  have q4 : wv n4.w (6 * s.o) 6 = rv n3.g tl := q4.trans (rv_congr fun r hr => kP.g r fun c => by
    simp only [List.mem_singleton] at c; subst c; exact absurd hr (by decide))
  have e4 : n4.e = n3.e := e4.trans eP
  have g4 : n4.g .x30 = τ + BitVec.ofNat 64 (96 * k) := (k4.g _ (by simp)).trans ((kP.g _ (by decide)).trans ((k3.g _ (by decide)).trans ((congrFun k2.g _).trans p1)))
  have v4 : n4.v = n2.v := k4.v.trans (kP.v.trans k3.v)
  obtain ⟨n5, hn5⟩ : ∃ n5, ((n4.set .x30 (n4.g .x30 + 960#64)).setV .v29 (setLane (n4.v .v29) 64 1 (n4.g .x30 + 960#64))).set .x30 ((setLane (n4.v .v29) 64 1 (n4.g .x30 + 960#64)).extractLsb' (64 * 0) 64) = n5 := ⟨_, rfl⟩
  refine T.run (m' := n5) (by rw [← hn5]; rfl) ?_
  have p5 : (n5.v .v29).extractLsb' (64 * 1) 64 = τ + BitVec.ofNat 64 (96 * (k + 10)) := by
    rw [← hn5]
    refine ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_left rfl)).trans ?_
    rw [g4, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
  have g5 : n5.g .x30 = n.g .x30 := by
    rw [← hn5]
    exact ((ln29 _ _ (by decide) (by decide)).trans (ite_eq_right (by decide))).trans (by rw [v4, k2.v _ (by decide)]; exact l1)
  have k5 : Kv [.x30] [.v29] nW n4 n5 := by
    rw [← hn5]
    exact ⟨fun r hr => (ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide)), fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun _ _ => rfl⟩
  have e5 : n5.e = n2.e := by rw [← hn5]; exact e4.trans e3
  clear hn5
  have v5 : ∀ r, r ≠ .v29 → n5.v r = n2.v r := fun r hr => (k5.v r (by simp [hr])).trans (by rw [v4])
  have s5 : sl n5 s.o = rv n3.g tl := ((sl6 _ hO.2.1).trans (VG.Proof.P384.AArch64.wv_congr fun i _ _ => k5.w i id)).trans q4
  have k12 : Kv stepR spV (wrS s.o) m n2 := (((kn.mono (vs' := spV) (by decide)).mono' (rs' := stepR) (W' := wrS s.o) (by decide) fun _ h => absurd h id).trans k1 (by decide) (by decide) fun _ h => absurd h id).trans
    (rs' := []) (vs' := selV) (W' := nW) ⟨fun _ _ => by rw [k2.g], k2.v, fun _ _ => by rw [k2.w]⟩ (by simp) (by decide) fun _ h => absurd h id
  have K : Kv stepR spV (wrS s.o) m n5 := (((k12.trans (k3.kv []) (by decide) (by simp) fun _ h => h.elim).trans (kP.kv []) (by decide) (by simp) fun _ h => h.elim).trans (k4.kv []) (by simp) (by simp) fun i hi => by
    simp only [wrS, hO.2.1, ite_false]; exact hi).trans k5 (by decide) (by simp) fun _ h => absurd h id
  refine ⟨g5, hV.out (.inr ho) K.w (fun _ => s5 ▸ l3) ?_, ⟨⟨(v5 _ (by decide)).trans S2.a, (v5 _ (by decide)).trans S2.c, (v5 _ (by decide)).trans S2.o,
    fun i hi => by rw [v5 _ ((by decide : ∀ i < 6, Q i ≠ .v29) i hi), e5]; exact S2.q i hi⟩, p5, by rw [e5, k2.e]; exact H1⟩, K⟩
  rw [s5]
  rw [w2] at r3
  exact rel_ev hq hh ((sl6 m hA.2.1) ▸ hV.el _ ma) (fun _ => (sl6 m hB.2.1) ▸ hV.el _ mb) (fun h => absurd h h8) r3

/-- The steps read only slots with an element, and write slots 4 to 8, 12 and 13. -/
def okT (V : List Nat) : List (Bool × Step) → Bool
  | [] => true
  | (b, s) :: ss => okS s && (4 ≤ s.o && s.o < 9 || 12 ≤ s.o && s.o < 14) && (rdS s).all V.contains && (!b || sK s.k) && okT (s.o :: V) ss

/-- How many entries the steps select from. -/
def cntS : List (Bool × Step) → Nat
  | [] => 0
  | (b, _) :: ss => (if b then 10 else 0) + cntS ss

/-- The words that the steps write. -/
abbrev mW : Nat → Prop := fun j => 24 ≤ j ∧ j < 60 ∨ 72 ≤ j ∧ j < 84

theorem stepsS_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {τ : Addr} {x : BitVec 64} : ∀ (ss : List (Bool × Step)) {k : Nat} {E : Nat → Fin q} {V : List Nat} {m : M},
    m.g .x0 = b → Sv E V m → Sp b τ x k m → okT V ss = true → k + cntS ss ≤ 64 →
    T b (stepsS ss) m fun m' => Sv (evs h E (ss.map (·.2))) (outV V (ss.map (·.2))) m' ∧ Sp b τ x (k + cntS ss) m' ∧ Kv stepR spV mW m m'
  | [], _, _, _, _, _, hV, I, _, _ => T.nil ⟨hV, I, Kv.refl _ _ _ _⟩
  | (d, s) :: ss, k, E, V, m, h0, hV, I, hs, hk => by
    simp only [okT, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hd⟩, h4⟩ := hs
    have hr : ∀ n ∈ rdS s, n ∈ V := fun n hn => by simpa using List.all_eq_true.mp h3 n hn
    have w : ∀ j, wrS s.o j → mW j := fun j hj => by
      obtain ⟨h, h'⟩ := hj
      show _ ∨ _
      split at h' <;> omega
    have hk' : k + (if d then 10 else 0) ≤ 64 ∧ k + (if d then 10 else 0) + cntS ss = k + cntS ((d, s) :: ss) := by
      have e : cntS ((d, s) :: ss) = (if d then 10 else 0) + cntS ss := rfl
      omega
    have one : T b (if d then stepS s else Impl.P384.AArch64.step s) m fun m' => Sv (upd E s.o (evS h E s)) (s.o :: V) m' ∧ Sp b τ x (k + if d then 10 else 0) m' ∧ Kv stepR spV mW m m' := by
      match d, hd, hk' with
      | false, _, _ => exact T.mono (T.env' (step_ok hq hh h0 hV h1 hr)) fun m' ⟨⟨q, kk, _⟩, e⟩ => ⟨q, I.kvo kk.v e, (kk.mono (vs' := spV) (by decide)).mono' (fun _ h => h) w⟩
      | true, hd, hk' =>
        exact T.mono (stepS_ok hq hh hk'.1 h0 hV I h1 (by omega) (by simpa using hd) hr) fun m' ⟨q, J, kk⟩ => ⟨q, J, kk.mono' (fun _ h => h) w⟩
    match ss, h4, hk' with
    | [], _, _ => exact one
    | s' :: ss, h4, hk' =>
      refine T.seq (T.mono one fun m₁ ⟨q, J, kk⟩ => T.mono (stepsS_ok hq hh (s' :: ss) ((kk.g _ (by decide)).trans h0) q J h4 (by omega)) fun m₂ ⟨q', J', kk'⟩ =>
        ⟨q', by rw [← hk'.2]; exact J', kk.trans kk' (fun _ h => h) (fun _ h => h) fun _ h => h⟩)

theorem maddS_ev {h : Fin q} (E : Nat → Fin q) (A : J3 q) (h0 : E 0 = A.X) (h1 : E 1 = A.Y) (h2 : E 2 = A.Z * A.Z) (h3 : E 3 = A.Z * A.Z * A.Z) :
    let B := A.next (A.Z * A.Z * A.Z * E 11 - A.Y) (A.Z * A.Z * E 10 - A.X)
    let E' := evs h E (Comb.maddS.map (·.2))
    E' 4 = B.X ∧ E' 5 = B.Y ∧ E' 6 = B.Z * B.Z ∧ E' 7 = B.Z * B.Z * B.Z := by
  obtain ⟨X, Y, Z⟩ := A
  simp only [evs, Comb.maddS, List.map_cons, List.map_nil, upd, evS, Nat.reduceEqDiff, ite_true, ite_false, J3.next, h0, h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind -lia

end

variable {C : Curve}

/-- The accumulator, from slot `n`. -/
structure Acc (n : Nat) (A : J3 C.p) (m : M) : Prop where
  x : ev C.p m n = A.X
  y : ev C.p m (n + 1) = A.Y
  zz : ev C.p m (n + 2) = A.Z * A.Z
  zzz : ev C.p m (n + 3) = A.Z * A.Z * A.Z
  le : ∀ j < 4, sl m (n + j) ≤ p

theorem madd_ok (H : Crv C) {τ : Addr} {x : BitVec 64} {m : M} (h0 : m.g .x0 = b) (I : Sp b τ x 4 m) {A : J3 C.p} (hA : Acc 0 A m) (hB : Bd [10, 11] m) :
    T b (stepsS Comb.maddS) m fun m' => Acc 4 (A.next (A.Z * A.Z * A.Z * ev C.p m 11 - A.Y) (A.Z * A.Z * ev C.p m 10 - A.X)) m' ∧ Sp b τ x 64 m' ∧ Kv stepR spV mW m m' := by
  have l4 : ∀ n ∈ [0, 1, 2, 3] ++ [10, 11], n ≠ 8 → sl m n ≤ p := fun n hn h8 => by
    rcases List.mem_append.mp hn with hn | hn
    · have := hA.le n (by revert hn; revert n; decide)
      rwa [Nat.zero_add] at this
    · exact hB n hn h8
  refine T.mono (stepsS_ok H.p (half_ok H) Comb.maddS (E := ev C.p m) (V := [0, 1, 2, 3] ++ [10, 11]) h0 ⟨by decide, l4, fun _ _ => rfl⟩ I (by decide) (by decide))
    fun m' ⟨q, J, k⟩ => ?_
  have e := maddS_ev (h := hf C) (ev C.p m) A hA.x hA.y hA.zz hA.zzz
  refine ⟨⟨(q.el 4 (by decide)).trans e.1, (q.el 5 (by decide)).trans e.2.1, (q.el 6 (by decide)).trans e.2.2.1, (q.el 7 (by decide)).trans e.2.2.2, fun j hj => ?_⟩, J, k⟩
  have := (by decide : ∀ j < 4, 4 + j ∈ outV ([0, 1, 2, 3] ++ [10, 11]) (Comb.maddS.map (·.2)) ∧ 4 + j ≠ 8) j hj
  exact q.le _ this.1 this.2

/-! ## Digits -/

theorem ld2_vec (n : Reg) : ∀ (rs : List Reg) (o : Nat), ∀ i ∈ ld2 n rs o, (vdstOf i).isNone = true
  | [], _, _, h => absurd h List.not_mem_nil
  | [_], _, _, h => absurd h List.not_mem_nil
  | _ :: _ :: rs, o, i, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact ld2_vec n rs _ i h

/-- A slot in registers. -/
theorem lod_ok {m : M} (h0 : m.g .x0 = b) (rs : List Reg) {n : Nat} (hn : n < 85) (hr : rs.length = 6 ∧ rs.Nodup ∧ PA ∉ rs := by decide) :
    T b (.block (lod rs n)) m fun m' => rv m'.g rs = wv m.w (6 * n) 6 ∧ Kp (PA :: rs) nW m m' :=
  T.keep (P := fun g => rv g rs = wv m.w (6 * n) 6) (fun i hi => by
    rcases List.mem_cons.mp hi with rfl | hi
    · rfl
    · exact ld2_vec _ _ _ i hi) fun s hs hm => by
    subst hm
    exact WP.mono (lods_ok hs h0 rs hn hr) fun t ⟨e, k⟩ => ⟨(regsVal_rv t rs).symm.trans e, k⟩

abbrev nR : List Reg := PA :: oR

theorem DG_ix {m : M} (h0 : m.g .x0 = b) : m.ix b .x0 DG = some 96 := ix_at (b := b) (n := .x0) (u := 0) (o := 768) (h0.trans (BitVec.add_zero b).symm) 96 rfl (by decide)

/-! ## A digit's word -/

/-- Table `j`. -/
abbrev tau (E : Env) (j : Nat) : Addr := E.sy "VG_P384_COMB" + BitVec.ofNat 64 (6144 * j)

theorem tau_eq (E : Env) (cb : Nat) : BitVec.ofNat 64 cb * 6144#64 + E.sy "VG_P384_COMB" = tau E cb := by
  rw [BitVec.add_comm]
  refine congrArg (E.sy "VG_P384_COMB" + ·) (BitVec.eq_of_toNat_eq ?_)
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]


theorem hdig_addr : ∀ c < 57, 1 ≤ c → BitVec.ofNat 64 1472 - BitVec.ofNat 64 c <<< 3 = BitVec.ofNat 64 (8 * (184 - c)) := by decide

theorem dbm7 : decodeBitMask 1 0 7 = 255#64 := by decide
theorem dbm5 : decodeBitMask 1 0 5 = 63#64 := by decide

theorem dm56 : ∀ c < 57, 1 ≤ c → (BitVec.ofNat 16 56).setWidth 64 - BitVec.ofNat 64 c - (((BitVec.ofNat 16 56).setWidth 64 - BitVec.ofNat 64 c) * 373#64) >>> 12 * 11#64 = BitVec.ofNat 64 ((56 - c) % 11) := by decide
theorem dm55 : ∀ c < 56, 1 ≤ c → (BitVec.ofNat 16 55).setWidth 64 - BitVec.ofNat 64 c - (((BitVec.ofNat 16 55).setWidth 64 - BitVec.ofNat 64 c) * 373#64) >>> 12 * 11#64 = BitVec.ofNat 64 ((55 - c) % 11) := by decide

/-- The digit's place in its round. -/
theorem dmod_ok {m : M} {n c : Nat} (h2 : m.g .x2 = BitVec.ofNat 64 c)
    (hd : (BitVec.ofNat 16 n).setWidth 64 - BitVec.ofNat 64 c - (((BitVec.ofNat 16 n).setWidth 64 - BitVec.ofNat 64 c) * 373#64) >>> 12 * 11#64 = BitVec.ofNat 64 ((n - c) % 11)) :
    T b (.block (dmod n)) m fun m' => m'.g .x16 = BitVec.ofNat 64 ((n - c) % 11) ∧ Kp [.x2, .x16, .x17] nW m m' := by
  let d := (BitVec.ofNat 16 n).setWidth 64 - m.g .x2
  let m1 := m.set .x16 ((BitVec.ofNat 16 n).setWidth 64)
  let m2 := m1.set .x16 d
  let m3 := m2.set .x17 373#64
  let m4 := m3.set .x17 (d * 373#64)
  let m5 := m4.set .x17 ((d * 373#64) >>> 12)
  let m6 := m5.set .x2 (BitVec.ofNat 64 NC)
  let m7 := m6.set .x2 ((d * 373#64) >>> 12 * BitVec.ofNat 64 NC)
  let m8 := m7.set .x16 (d - (d * 373#64) >>> 12 * BitVec.ofNat 64 NC)
  refine T.cons (m' := m1) rfl (T.cons (m' := m2) rfl (T.cons (m' := m3) rfl (T.cons (m' := m4) rfl (T.cons (m' := m5) rfl
    (T.cons (m' := m6) rfl (T.cons (m' := m7) rfl (T.cons (m' := m8) rfl (T.nil ⟨?_, fun r hr => ?_, rfl, fun _ _ => rfl⟩))))))))
  · show d - (d * 373#64) >>> 12 * 11#64 = _
    simp only [d, h2]
    exact hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr.1, hr.2.1, hr.2.2, ite_false, m8, m7, m6, m5, m4, m3, m2, m1]

theorem kp_put (m : M) (i : Nat) (x : BitVec 64) : Kp [] (fun j => j = i) m (m.put i x) := ⟨fun _ _ => rfl, rfl, fun _ hj => ite_eq_right hj⟩

/-- The word of the digit by the count `c` in lane 0 of `v30`, and its table. -/
theorem hdig_ok {m : M} (h0 : m.g .x0 = b) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 56) (hl : m.ln 0 = BitVec.ofNat 64 c) :
    T b (.block hdig) m fun m' => m'.g .x1 = m.w (184 - c) &&& 63#64 ∧ m'.w 96 = m.w (184 - c) &&& 255#64 ∧
      m'.g .x16 = tau m.e ((56 - c) % 11) ∧ Kp [.x1, .x2, .x3, .x16, .x17] (fun j => j = 96) m m' := by
  let m4 := (((m.set .x2 (m.ln 0)).set .x3 (m.ln 0 <<< 3)).set .x3 (m.g .x0 - m.ln 0 <<< 3)).set .x3 (m.g .x0 - m.ln 0 <<< 3 + 1472#64)
  have a4 : m4.g .x3 = b + BitVec.ofNat 64 (8 * (184 - c)) := by
    show m.g .x0 - m.ln 0 <<< 3 + 1472#64 = _
    rw [h0, hl, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-_), ← BitVec.sub_eq_add_neg, hdig_addr c (by omega) hc.1]
  have i4 : m4.ix b .x3 0 = some (184 - c) := (ix_at a4 0 rfl (by omega)).trans (by rw [Nat.add_zero])
  let w := m.w (184 - c)
  let m7 := ((m4.set .x3 w).set .x1 (w &&& decodeBitMask 1 0 5)).set .x3 (w &&& decodeBitMask 1 0 7)
  have x7 : m7.g .x0 = b := h0
  let m8 := m7.put 96 (w &&& decodeBitMask 1 0 7)
  have g8 : m8.g .x2 = BitVec.ofNat 64 c := hl
  refine T.cons (m' := m.set .x2 (m.ln 0)) rfl (T.cons (m' := (m.set .x2 (m.ln 0)).set .x3 (m.ln 0 <<< 3)) rfl
    (T.cons (m' := ((m.set .x2 (m.ln 0)).set .x3 (m.ln 0 <<< 3)).set .x3 (m.g .x0 - m.ln 0 <<< 3)) rfl (T.cons (m' := m4) rfl
    (T.ldr i4 (T.cons (m' := (m4.set .x3 w).set .x1 (w &&& decodeBitMask 1 0 5)) rfl (T.cons (m' := m7) rfl
    (T.str (DG_ix x7) ?_)))))))
  refine T.app (is := dmod (ND + 1)) (T.mono (T.env' (dmod_ok g8 (dm56 c (by omega) hc.1))) fun m9 ⟨⟨d9, k9⟩, e9⟩ => ?_)
  let n2 := (m9.set .x2 6144#64).set .x16 (m9.g .x16 * 6144#64)
  refine T.cons (m' := m9.set .x2 6144#64) rfl (T.cons (m' := n2) rfl (T.cons (m' := n2.set .x2 (m9.e.sy "VG_P384_COMB")) rfl
    (T.cons (m' := (n2.set .x2 (m9.e.sy "VG_P384_COMB")).set .x16 (m9.g .x16 * 6144#64 + m9.e.sy "VG_P384_COMB")) rfl (T.nil ⟨?_, ?_, ?_, ?_⟩))))
  · show m9.g .x1 = _
    rw [k9.g _ (by decide)]
    show w &&& decodeBitMask 1 0 5 = _
    rw [dbm5]
  · show m9.w 96 = _
    rw [k9.w _ id]
    show (m7.put 96 (m7.g .x3)).w 96 = _
    simp only [M.put, ite_true]
    show w &&& decodeBitMask 1 0 7 = _
    rw [dbm7]
  · show m9.g .x16 * 6144#64 + m9.e.sy "VG_P384_COMB" = _
    rw [d9, e9, tau_eq]
    rfl
  · have ks : ∀ {m₁ m₂ : M} (r : Reg) (v : BitVec 64), r ∈ [Reg.x1, .x2, .x3, .x16, .x17] → Kp [.x1, .x2, .x3, .x16, .x17] (fun j => j = 96) m₁ m₂ →
        Kp [.x1, .x2, .x3, .x16, .x17] (fun j => j = 96) m₁ (m₂.set r v) := fun r v hr k =>
      k.trans (kp_set _ r v) (fun r' h' => by rw [List.mem_singleton.mp h']; exact hr) fun _ h => absurd h id
    have k0 : Kp [.x1, .x2, .x3, .x16, .x17] (fun j => j = 96) m m := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
    have k8 : Kp [.x1, .x2, .x3, .x16, .x17] (fun j => j = 96) m (m7.put 96 (m7.g .x3)) :=
      (ks .x3 _ (by decide) (ks .x1 _ (by decide) (ks .x3 _ (by decide) (ks .x3 _ (by decide) (ks .x3 _ (by decide)
        (ks .x3 _ (by decide) (ks .x2 _ (by decide) k0))))))).trans (kp_put m7 96 (m7.g .x3)) (by simp) fun _ h => h
    exact ks .x16 _ (by decide) (ks .x2 _ (by decide) (ks .x16 _ (by decide) (ks .x2 _ (by decide) (k8.trans k9 (by decide) fun _ h => absurd h id))))

/-- The first four entries. -/
theorem start_ok {m : M} {τ : Addr} {x : BitVec 64} (H : Tn 6144 b m.e τ) (hT : m.g .x16 = τ) (hx : m.g .x1 = x) :
    T b (.block Comb.start) m fun m' => Sp b τ x 4 m' ∧ m'.g .x16 = τ + BitVec.ofNat 64 (96 * 4) ∧ Kv [.x16, .x2] (.v24 :: spV) nW m m' := by
  unfold Comb.start
  simp only [List.append_assoc]
  obtain ⟨m1, hm⟩ : ∃ m1, (((m.set .x2 1#64).setV .v24 (dup2 x)).setV .v20 (dup2 1)).setV .v19 0 = m1 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m1) (by rw [← hm, ← hx]; rfl) ?_)
  have k1 : Kv [.x16, .x2] (.v24 :: spV) nW m m1 := by
    rw [← hm]
    refine ⟨fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun r hr => ?_, fun _ _ => rfl⟩
    simp only [List.cons_append, List.mem_cons, not_or] at hr
    simp only [M.setV, hr.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, ite_false]
    rfl
  have t1 : m1.g .x16 = τ + BitVec.ofNat 64 (96 * 0) := by rw [← hm, ← hT]; exact (BitVec.add_zero _).symm
  have a1 : m1.v .v24 = dup2 x := by rw [← hm]; rfl
  have b1 : m1.v .v20 = dup2 1 := by rw [← hm]; rfl
  have c1 : m1.v .v19 = dup2 (BitVec.ofNat 64 0) := by rw [← hm]; exact (M.vs _ _ _).trans (by decide : (0 : BitVec 128) = dup2 (BitVec.ofNat 64 0))
  have e1 : m1.e = m.e := by rw [← hm]; rfl
  clear hm
  refine T.app (T.mono (VG.Proof.Fe58.AArch64.T.eachI (fun i m' => m'.g = m1.g ∧ (∀ r, (∀ n < 6, r ≠ Q n) → m'.v r = m1.v r) ∧ (∀ n < i, m'.v (Q n) = 0) ∧ m'.w = m1.w ∧ m'.e = m1.e ∧ i ≤ 6)
    (fun i hi m' ⟨g, v, q, w, e, _⟩ => ⟨m'.setV (Q i) 0, rfl, g, fun r hr => (M.vn _ _ (hr i hi)).trans (v r hr), fun n hn => ?_, w, e, hi⟩)
      ⟨rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl, rfl, by decide⟩) fun m2 ⟨g2, v2, q2, w2, e2, _⟩ => ?_)
  · by_cases e : n = i
    · subst e; exact M.vs _ _ _
    · exact (M.vn _ _ (Q_ne n (by omega) i hi e)).trans (q n (by omega))
  have I0 : Se τ x 0 m2 := ⟨(v2 _ (by decide)).trans a1, (v2 _ (by decide)).trans c1, (v2 _ (by decide)).trans b1, fun i hi => (q2 i hi).trans (ite_eq_right (Nat.not_lt_zero _)).symm⟩
  refine T.app (T.mono (sel_ok (n := 4) (e := 0) (by rw [e2, e1]; exact H) (by decide) (by rw [g2]; exact t1) I0) fun m3 ⟨I3, k3⟩ => ?_)
  have g0 : m3.g .x16 + 384#64 = τ + BitVec.ofNat 64 (96 * 4) := by rw [k3.g, g2, t1]; exact congrArg (· + _) (BitVec.add_zero _)
  have e3 : m3.e = m.e := k3.e.trans (e2.trans e1)
  refine T.run (m' := (m3.set .x16 (m3.g .x16 + 384#64)).setV .v29 (setLane (m3.v .v29) 64 1 (m3.g .x16 + 384#64))) rfl
    ⟨⟨⟨(M.vn _ _ (by decide)).trans I3.a, (M.vn _ _ (by decide)).trans I3.c, (M.vn _ _ (by decide)).trans I3.o, fun i hi => (M.vn _ _ ((by decide : ∀ i < 6, Q i ≠ .v29) i hi)).trans (I3.q i hi)⟩,
      (congrArg (BitVec.extractLsb' (64 * 1) 64) (M.vs _ _ _)).trans ((ln29 _ _ (by decide) (by decide)).trans ((ite_eq_left rfl).trans g0)), by rw [← e3] at H; exact H⟩, by simp only [M.setV, M.set, ite_true]; exact g0, ?_⟩
  refine k1.trans (rs' := [.x16]) (vs' := spV) (W' := nW) ⟨fun r hr => ?_, fun r hr => ?_, fun _ _ => by show m3.w _ = _; rw [k3.w, w2]⟩ (by decide) (fun _ h => .tail _ h) fun _ h => h
  · exact (ite_eq_right fun e => hr (by rw [e]; decide)).trans (by rw [k3.g, g2])
  · exact (M.vn _ _ fun e => hr (by rw [e]; decide)).trans ((k3.v r fun h => hr (.tail _ (.tail _ h))).trans (v2 r fun n hn e => hr (by rw [e]; exact .tail _ (.tail _ (Q_mem hn)))))

/-! ## The entry -/

/-- The entry selected, in slots 10 and 11. -/
theorem ent_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block (([.addImm .x .x16 .x0 480] : List Instr) ++ (List.range 6).map fun i => .strq (Q i) .x16 (16 * i))) m fun m' =>
      (∀ i < 6, m'.w (60 + 2 * i) = vdword (m.v (Q i)) 0 ∧ m'.w (60 + (2 * i + 1)) = vdword (m.v (Q i)) 1) ∧ Kp [.x16] entW m m' := by
  obtain ⟨m4, hm⟩ : ∃ m4 : M, m.set .x16 (m.g .x0 + 480#64) = m4 := ⟨_, rfl⟩
  refine T.app (T.run (m' := m4) (by rw [← hm]; rfl) ?_)
  have t4 : m4.g .x16 = b + BitVec.ofNat 64 (8 * 60) := by rw [← hm, ← h0]; rfl
  have k4 : Kp [.x16] nW m m4 := by rw [← hm]; exact kp_set _ _ _
  clear hm
  refine T.mono (VG.Proof.Fe58.AArch64.T.eachI (fun i m' => m'.g = m4.g ∧ m'.v = m.v ∧ (∀ j, ¬ entW j → m'.w j = m.w j) ∧
      (∀ n < i, m'.w (60 + 2 * n) = vdword (m.v (Q n)) 0 ∧ m'.w (60 + (2 * n + 1)) = vdword (m.v (Q n)) 1))
    (fun i hi m' ⟨g, v, w, q⟩ => ⟨(m'.put (60 + 2 * i) (vdword (m'.v (Q i)) 0)).put (60 + (2 * i + 1)) (vdword (m'.v (Q i)) 1), ?_, g, v, fun j hj => ?_, fun n hn => ?_⟩)
    ⟨rfl, k4.v, fun j _ => k4.w _ id, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun m5 ⟨g5, v5, w5, q5⟩ => ⟨q5, fun r hr => by rw [g5]; exact k4.g r hr, v5, w5⟩
  · have t := (congrFun g .x16).trans t4
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) t (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) t (2 * i + 1) (by omega) (by omega)]
  · exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (w j hj))
  · rw [v]
    by_cases h : n = i
    · subst h
      exact ⟨(ite_eq_right (by omega)).trans (ite_eq_left rfl), ite_eq_left rfl⟩
    · exact ⟨(ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (q n (by omega)).1), (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (q n (by omega)).2)⟩

/-- The number at `u` in the table. -/
abbrev tw (E : Env) (τ : Addr) (u : Nat) : Nat := wv (fun i => E.o.readW (τ + BitVec.ofNat 64 (u + 8 * i)) 64) 0 6

theorem tq_w {E : Env} {τ : Addr} {x : BitVec 64} {e i : Nat} (h : x.toNat < e) :
    vdword (tq E τ x e i) 0 = E.o.readW (τ + BitVec.ofNat 64 (96 * x.toNat + 8 * (2 * i))) 64 ∧
    vdword (tq E τ x e i) 1 = E.o.readW (τ + BitVec.ofNat 64 (96 * x.toNat + 8 * (2 * i + 1))) 64 := by
  unfold tq
  rw [ite_eq_left h, read16_dwords, vdword_ofVDwords_0, vdword_ofVDwords_1, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨by rw [← Nat.mul_assoc], by rw [Nat.mul_add 8, ← Nat.mul_assoc, ← Nat.add_assoc]⟩

theorem wv_shift {w w' : Nat → BitVec 64} : ∀ {k u v : Nat}, (∀ j < k, w (u + j) = w' (v + j)) → wv w u k = wv w' v k
  | 0, _, _, _ => rfl
  | k + 1, u, v, h => by
    have h0 := h 0 (Nat.succ_pos k)
    rw [Nat.add_zero, Nat.add_zero] at h0
    rw [wv, wv, h0, wv_shift (u := u + 1) (v := v + 1) fun j hj => by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1]; exact h (j + 1) (by omega)]

/-- The numbers of a table are at most `p`. -/
def Le (E : Env) (τ : Addr) : Prop := ∀ e < 64, tw E τ (96 * e) ≤ p ∧ tw E τ (96 * e + 48) ≤ p


/-- The entry `x` of table `τ`, in slots 10 and 11, negated for bit `7` of `d`. -/
structure Entry (C : Curve) (τ : Addr) (u d : Nat) (m m' : M) : Prop where
  bd : Bd [10, 11] m'
  x : ev C.p m' 10 = Fin.ofNat C.p (tw m.e τ (96 * u))
  y : ev C.p m' 11 = sgn (decide (d / 128 = 1)) (Fin.ofNat C.p (tw m.e τ (96 * u + 48)))
  kp : Kp dgR entW m m'

/-- A slot's `y` negated, or not. -/
theorem neg_fe (H : Crv C) {y y' : Nat} {c : Prop} [Decidable c] (hy : y ≤ p) (h : y' = if c then p - y else y) :
    y' ≤ p ∧ Fin.ofNat C.p y' = if c then -Fin.ofNat C.p y else Fin.ofNat C.p y := by
  subst h
  split
  · refine ⟨Nat.sub_le _ _, ?_⟩
    have e : Fin.ofNat C.p (p - y) + Fin.ofNat C.p y = 0 := by
      rw [← fa, Nat.sub_add_cancel hy, ← H.p]
      exact Fin.ext (Nat.mod_self _)
    grind
  · exact ⟨hy, rfl⟩

theorem finish_ok (H : Crv C) {m : M} (h0 : m.g .x0 = b) {τ : Addr} (hL : Le m.e τ) {d : Nat} (hd : d < 256) (hw : m.w 96 = BitVec.ofNat 64 d)
    {x : Nat} (hx : x < 64) (hq : ∀ i < 6, m.v (Q i) = tq m.e τ (BitVec.ofNat 64 x) 64 i) : T b (.block finish) m (Entry C τ x d m) := by
  unfold finish
  rw [List.append_assoc]
  refine T.app (T.mono (ent_ok h0) fun m1 ⟨q1, k1⟩ => ?_)
  have x1 : m1.g .x0 = b := (k1.g _ (by decide)).trans h0
  have hx' : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega
  have l1 (i : Nat) (hi : i < 12) : m1.w (60 + i) = m.e.o.readW (τ + BitVec.ofNat 64 (96 * x + 8 * i)) 64 := by
    have q := q1 (i / 2) (by omega)
    rw [hq _ (by omega)] at q
    have w := tq_w (E := m.e) (τ := τ) (x := BitVec.ofNat 64 x) (e := 64) (i := i / 2) (by omega)
    rw [hx'] at w
    by_cases h2 : i = 2 * (i / 2)
    · rw [h2]; exact q.1.trans w.1
    · rw [show i = 2 * (i / 2) + 1 by omega]; exact q.2.trans w.2
  have s1 (n : Nat) (hn : n < 2) : sl m1 (10 + n) = tw m.e τ (96 * x + 48 * n) := by
    rw [sl6 _ (by omega)]
    exact wv_shift fun j hj => (congrArg m1.w (by omega)).trans ((l1 (6 * n + j) (by omega)).trans (congrArg (fun k => m.e.o.readW (τ + BitVec.ofNat 64 k) 64) (by omega)))
  have b1 (n : Nat) (hn : n < 2) : sl m1 (10 + n) ≤ p := by
    rw [s1 n hn]
    have := hL x hx
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact this.1
    · exact this.2
  have hz : m1.ix b .x0 DG = some 96 := DG_ix x1
  have w1 : m1.w 96 = BitVec.ofNat 64 d := (k1.w _ (by omega)).trans hw
  refine T.app (T.cons (m' := m1.set .x3 (BitVec.ofNat 64 d)) (by simp only [ex, hz, Option.map_some, w1]) (T.run (m' := (m1.set .x3 (BitVec.ofNat 64 d)).set .x3 (BitVec.ofNat 64 d >>> 7)) rfl ?_))
  obtain ⟨m2, hm2⟩ : ∃ m2, (m1.set .x3 (BitVec.ofNat 64 d)).set .x3 (BitVec.ofNat 64 d >>> 7) = m2 := ⟨_, rfl⟩
  have g2 : (m2.g .x3).toNat = d / 128 := by
    rw [← hm2]
    exact (BitVec.toNat_ushiftRight ..).trans ((Nat.shiftRight_eq_div_pow ..).trans (congrArg (· / 2 ^ 7) (Nat.mod_eq_of_lt (by omega))))
  have k2 : Kp [.x3] nW m1 m2 := by rw [← hm2]; exact (kp_set m1 .x3 _).trans (kp_set (m1.set .x3 (BitVec.ofNat 64 d)) .x3 _) (fun _ h => h) fun _ h => h
  rw [hm2]
  clear hm2
  have s2 (n : Nat) : sl m2 n = sl m1 n := sl_congr (funext fun i => k2.w i id)
  refine T.mono (negY_ok ((k2.g _ (by decide)).trans x1) (by rw [← sl6 m2 (n := 11) (by decide), s2]; exact b1 1 (by decide))) fun m3 ⟨e3, k3⟩ => ?_
  rw [← sl6 m2 (n := 11) (by decide), ← sl6 m3 (n := 11) (by decide), s2, g2] at e3
  have s3 : sl m3 10 = sl m1 10 := (sl_w (by decide) fun i h1 h2 => k3.w i (by omega)).trans (s2 10)
  obtain ⟨f1, f2⟩ := neg_fe H (b1 1 (by decide)) e3
  refine ⟨fun n hn _ => ?_, ?_, ?_, ((k1.mono (by decide) fun _ h => h).trans k2 (by decide) fun _ h => absurd h id).trans k3 (fun _ h => h) fun i hi => by omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · rw [s3]; exact b1 0 (by decide)
    · exact f1
  · exact congrArg (Fin.ofNat C.p) (s3.trans (s1 0 (by decide)))
  · refine f2.trans ?_
    rw [s1 1 (by decide), sgn]
    by_cases c : d / 128 = 1
    · simp [c]
    · simp [c, show ¬ 1 ≤ d / 128 by omega]

/-! ## A digit's point -/

abbrev hdW : Nat → Prop := fun j => j = 96

/-- The selection of the entry `v % 64` of table `cb` started; the byte `v` stored. -/
structure Hd (b : Addr) (v cb : Nat) (m m' : M) : Prop where
  sp : Sp b (tau m.e cb) (BitVec.ofNat 64 (v % 64)) 4 m'
  p : m'.g .x16 = tau m.e cb + BitVec.ofNat 64 (96 * 4)
  dg : m'.w 96 = BitVec.ofNat 64 v
  e : m'.e = m.e
  kp : Kv nR (.v24 :: spV) hdW m m'

/-- The word of the digit by the count `c`, `v + 2⁸ (f + 2⁸ g)`, and the selection started in the table of its place
in the round. -/
theorem head_ok {m : M} (h0 : m.g .x0 = b) (H : ∀ j < 11, Tn 6144 b m.e (tau m.e j)) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 56) (hl : m.ln 0 = BitVec.ofNat 64 c)
    {v f g : Nat} (hv : v < 256) (hf : f < 2) (hg : g < 2 ^ 16) (hw : m.w (184 - c) = BitVec.ofNat 64 (v + 256 * (f + 256 * g))) :
    T b (.block (hdig ++ Comb.start)) m (Hd b v ((56 - c) % 11) m) := by
  obtain ⟨d1, d2, -, -⟩ := dec_w hv hf hg
  refine T.app (T.mono (T.env' (hdig_ok h0 hc hl)) fun m1 ⟨⟨a1, b1, t1, k1⟩, e1⟩ => ?_)
  rw [hw, d2] at a1
  rw [hw, d1] at b1
  refine T.mono (T.env' (Comb.start_ok (by rw [e1]; exact H _ (Nat.mod_lt _ (by decide))) t1 a1)) fun m4 ⟨⟨I, p4, k4⟩, e4⟩ => ?_
  exact ⟨I, p4, (k4.w _ (by decide)).trans b1, e4.trans e1,
    ((k1.mono (rs' := nR) (by decide) fun _ h => h).kv (.v24 :: spV)).trans k4 (by decide) (fun _ h => h) fun _ h => absurd h id⟩

abbrev ptR : List Reg := .x30 :: nR
abbrev ptW : Nat → Prop := fun j => entW j ∨ hdW j

/-- The digit's point, in slots 10 and 11. -/
structure Pt (b : Addr) (C : Curve) (v cb : Nat) (m m' : M) : Prop where
  bd : Bd [10, 11] m'
  x : ev C.p m' 10 = Fin.ofNat C.p (tw m.e (tau m.e cb) (96 * (v % 64)))
  y : ev C.p m' 11 = sgn (decide (v / 128 = 1)) (Fin.ofNat C.p (tw m.e (tau m.e cb) (96 * (v % 64) + 48)))
  e : m'.e = m.e
  kp : Kv ptR (.v24 :: spV) ptW m m'


/-- The other 60 entries. -/
theorem selL_ok {τ : Addr} {x : BitVec 64} {m2 : M} (hTn : Tn 6144 b m2.e τ) (t2 : m2.g .x2 = BitVec.ofNat 64 6) (p2 : m2.g .x16 = τ + BitVec.ofNat 64 (96 * 4)) (S2 : Se τ x 4 m2) :
    T b (.loop (.block (sel .x16 10 ++ ([.addImm .x .x16 .x16 960, .subImm .x .x2 .x2 1] : List Instr))) (.nonzero .x .x2)) m2 fun m' => Se τ x 64 m' ∧ m'.e = m2.e ∧ Kv [.x16, .x2] selV nW m2 m' := by
  refine T.loop (fun i m' => i ≤ 6 ∧ m'.g .x2 = BitVec.ofNat 64 i ∧ m'.g .x16 = τ + BitVec.ofNat 64 (96 * (64 - 10 * i)) ∧ Se τ x (64 - 10 * i) m' ∧ m'.e = m2.e ∧ Kv [.x16, .x2] selV nW m2 m')
    (n := 5) (fun i m' ⟨hi, t, p, I, e, k⟩ => ?_) (fun m3 ⟨_, _, _, S3, e3, k3⟩ => ⟨S3, e3, k3⟩) ⟨by decide, t2, p2, S2, rfl, Kv.refl _ _ _ _⟩
  refine T.app (T.mono (sel_ok (n := 10) (by rw [e]; exact hTn) (by omega) p I) fun m'' ⟨J, v⟩ => ?_)
  have t' : m''.g .x2 - 1#64 = BitVec.ofNat 64 i := by
    rw [v.g, t]
    exact (by decide : ∀ i < 6, BitVec.ofNat 64 (i + 1) - 1#64 = BitVec.ofNat 64 i) i (by omega)
  obtain ⟨m4, hm⟩ : ∃ m4, (m''.set .x16 (m''.g .x16 + 960#64)).set .x2 (m''.g .x2 - 1#64) = m4 := ⟨_, rfl⟩
  refine T.run (m' := m4) (by rw [← hm]; rfl) ?_
  have g4 : m4.g .x2 = BitVec.ofNat 64 i := by rw [← hm]; exact t'
  have e5 : 64 - 10 * (i + 1) + 10 = 64 - 10 * i := by omega
  rw [e5] at J
  refine ⟨⟨by omega, g4, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← hm]
    show m''.g .x16 + BitVec.ofNat 64 (96 * 10) = _
    rw [v.g, p, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, e5]
  · rw [← hm]; exact ⟨J.a, J.c, J.o, J.q⟩
  · rw [← hm]; exact v.e.trans e
  · refine k.trans (rs' := [.x16, .x2]) (vs' := selV) (W' := nW) ⟨fun r hr => ?_, fun r hr => ?_, fun j _ => ?_⟩ (fun _ h => h) (fun _ h => h) fun _ h => h
    · rw [← hm]; exact ((ite_eq_right fun e => hr (by rw [e]; decide)).trans (ite_eq_right fun e => hr (by rw [e]; decide))).trans (congrFun v.g r)
    · rw [← hm]; exact v.v r hr
    · rw [← hm]; exact congrFun v.w j
  · rw [g4]
    exact (by decide : ∀ i < 6, BitVec.ofNat 64 i = 0 ↔ i = 0) i (by omega)

theorem point_ok (H : Crv C) {m : M} (h0 : m.g .x0 = b) (hT : ∀ j < 11, Tn 6144 b m.e (tau m.e j) ∧ Le m.e (tau m.e j)) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 56)
    (hl : m.ln 0 = BitVec.ofNat 64 c) {v f g : Nat} (hv : v < 256) (hf : f < 2) (hg : g < 2 ^ 16) (hw : m.w (184 - c) = BitVec.ofNat 64 (v + 256 * (f + 256 * g)))
    {cb : Nat} (hcbe : (56 - c) % 11 = cb) : T b point m (Pt b C v cb m) := by
  have hcb : cb < 11 := hcbe ▸ Nat.mod_lt _ (by decide)
  refine T.callE fun n gn vn wn en => ?_
  have k0 : Kp ptR nW m n := ⟨fun r hr => gn r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide), vn, fun _ _ => by rw [wn]⟩
  refine T.seq ?_
  have ln : n.ln 0 = BitVec.ofNat 64 c := by unfold M.ln; rw [vn]; exact hl
  refine T.app (T.mono (head_ok (c := c) ((k0.g _ (by decide)).trans h0) (by rw [en]; exact fun j hj => (hT j hj).1) hc ln hv hf hg (by rw [wn]; exact hw)) fun m1 h1 => ?_)
  rw [hcbe] at h1
  obtain ⟨I, p1, w1, e1, k1⟩ := h1
  generalize hτ : tau n.e cb = τ at *
  have hm' : tau m.e cb = τ := by rw [← hτ, en]
  have hTn : Tn 6144 b n.e τ ∧ Le n.e τ := by rw [en, ← hm']; exact hT _ hcb
  obtain ⟨x, hx⟩ : ∃ x, BitVec.ofNat 64 (v % 64) = x := ⟨_, rfl⟩
  rw [hx] at I
  refine T.run (m' := m1.set .x2 6#64) rfl ?_
  have S2 : Se τ x 4 (m1.set .x2 6#64) := ⟨I.s.a, I.s.c, I.s.o, I.s.q⟩
  have k2 : Kp [.x2] nW m1 (m1.set .x2 6#64) := kp_set m1 .x2 6#64
  refine T.seq (T.mono (selL_ok (by rw [show (m1.set .x2 6#64).e = n.e from e1]; exact hTn.1) rfl p1 S2) fun m3 ⟨S3, e3', k3⟩ => ?_)
  have e3 : m3.e = n.e := e3'.trans e1
  have f2 : Kv nR (.v24 :: spV) hdW n m3 := (k1.trans (k2.kv []) (by decide) (by simp) fun _ h => absurd h id).trans k3 (by decide) (fun _ h => .tail _ (.tail _ (.tail _ h))) fun _ h => absurd h id
  have w3 (j : Nat) : m3.w j = m1.w j := (k3.w _ id).trans (k2.w _ id)
  refine T.mono (T.env' (finish_ok H (d := v) (τ := τ) (x := v % 64) ((f2.g _ (by decide)).trans ((k0.g _ (by decide)).trans h0)) (by rw [e3]; exact hTn.2) hv ((w3 _).trans w1)
    (Nat.mod_lt _ (by decide)) fun i hi => ?_)) fun m5 ⟨r, e5⟩ =>
    ⟨(r.kp.g _ (by decide)).trans (f2.g _ (by decide)), r.bd, ?_, ?_, e5.trans (e3.trans en), ?_⟩
  · rw [hx]; exact S3.q i hi
  · rw [hm']; have := r.x; rwa [e3, en] at this
  · rw [hm']; have := r.y; rwa [e3, en] at this
  · exact (((k0.kv (.v24 :: spV)).mono' (W' := ptW) (fun _ h => h) fun _ h => absurd h id).trans f2 (fun _ h => .tail _ h) (fun _ h => h) fun _ h => .inr h).trans (r.kp.kv []) (by decide) (by simp) fun _ h => .inl h

/-! ## The loop -/

/-- The comb's tables, with the entries `xy`. -/
structure Tbs (b : Addr) (C : Curve) (xy : Nat → Nat → Fe C × Fe C) (E : Env) : Prop where
  tn : ∀ j < 11, Tn 6144 b E (tau E j) ∧ Le E (tau E j)
  x : ∀ j < 11, ∀ e < 64, Fin.ofNat C.p (tw E (tau E j) (96 * e)) = (xy j e).1
  y : ∀ j < 11, ∀ e < 64, Fin.ofNat C.p (tw E (tau E j) (96 * e + 48)) = (xy j e).2

/-- What the multiplication needs of the curve, of `P` and of the table's entries `xy`. -/
structure Hy (C : Curve) (P : Point C) (xy : Nat → Nat → Fe C × Fe C) : Prop where
  one : OneHyp C P 11 7 5 c0 ord
  rep : ∀ j < 11, ∀ e < 64, Rep C (xy j e).1 (xy j e).2 1 (zmul (hVal 7 5 (ord.getD j 0) e) P)

/-- The incomplete additions are exact for every scalar below `n` (`oneOk`, evaluated by the kernel). -/
theorem one_cert : oneOk Spec.P384.curve.n 11 7 5 c0 ord = true := by decide +kernel

theorem ord_lt : ∀ x < 11, ord.getD x 0 < 11 := by decide

theorem ord_zero : ord.getD 0 0 = 0 := rfl

/-- The point of a digit of comb `c`, from its word, in the table at `x`, `c`'s place in the round. -/
theorem ent_r {P : Point C} {xy : Nat → Nat → Fe C × Fe C} (h : Hy C P xy) {E : Env} (t : Tbs b C xy E) (B : Nat) {x c r : Nat} (hx : x < 11)
    (hcx : ord.getD x 0 = c) {X Y : Fe C}
    (hX : X = Fin.ofNat C.p (tw E (tau E x) (96 * ((hIdx B 7 5 c r + 128 * (if hTop B 7 5 c r then 0 else 1)) % 64))))
    (hY : Y = sgn (decide ((hIdx B 7 5 c r + 128 * (if hTop B 7 5 c r then 0 else 1)) / 128 = 1))
      (Fin.ofNat C.p (tw E (tau E x) (96 * ((hIdx B 7 5 c r + 128 * (if hTop B 7 5 c r then 0 else 1)) % 64) + 48)))) :
    Rep C X Y 1 (zmul (hDig B 7 5 c r) P) := by
  rw [hW_v_idx] at hX hY
  have hi : hIdx B 7 5 c r < 64 := hIdx_lt B 7 5 c r
  have e := h.rep x hx _ hi
  rw [hcx, ← t.x x hx _ hi, ← hX, ← t.y x hx _ hi] at e
  rw [hDig_eq (by decide), hY]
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

theorem Acc.sm {n o : Nat} {A : J3 C.p} {m m' : M} (h : Acc n A m) (s : ∀ t < 4, sl m' (o + t) = sl m (n + t)) : Acc o A m' :=
  ⟨(ev_w (s 0 (by decide))).trans h.x, (ev_w (s 1 (by decide))).trans h.y, (ev_w (s 2 (by decide))).trans h.zz, (ev_w (s 3 (by decide))).trans h.zzz, fun j hj => s j hj ▸ h.le j hj⟩

theorem Bd.sm {m m' : M} (h : Bd [10, 11] m) (a : ∀ n, 10 ≤ n → n < 12 → sl m' n = sl m n) : Bd [10, 11] m' := fun n hn h8 => by
  rw [a n (by revert n; decide) (by revert n; decide)]
  exact h n hn h8

/-! ## The doubling -/

section
variable {q : Nat} [NeZero q]

/-- The doubling by `Y`, `h` a half: the doubling by `2 Y` with every coordinate divided by the power of `2` that makes it `Y`. -/
def dblH (h : Fin q) (A : J3 q) : J3 q :=
  let V := A.Y * A.Y
  let M := 3 * h * ((A.Z * A.Z - A.X) * (A.X + A.Z * A.Z))
  let X := M * M + 2 * -(A.X * V)
  ⟨X, M * (X + -(A.X * V)) + A.Y * -(A.Y * V), A.Z * A.Y⟩

theorem dbl_ev (h : Fin q) (E : Nat → Fin q) (A : J3 q) (h0 : E 0 = A.X) (h1 : E 1 = A.Y) (h2 : E 2 = A.Z * A.Z) (h3 : E 3 = A.Z * A.Z * A.Z) :
    let B := dblH h A
    let E' := evs h E Comb.dbl
    E' 0 = B.X ∧ E' 1 = B.Y ∧ E' 2 = B.Z * B.Z ∧ E' 3 = B.Z * B.Z * B.Z := by
  obtain ⟨X, Y, Z⟩ := A
  simp only [evs, Comb.dbl, upd, evS, Nat.reduceEqDiff, ite_true, ite_false, dblH, h0, h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind -lia

end

variable {C : Curve}

/-- The doubling by `Y` keeps `InvJ`. -/
theorem invJ_dblH (hC : Law C) (ha : AM3 C) {h : Fe C} (hh : 2 * h = 1) {A : J3 C.p} {Q : Point C} (hQ : onCurve C Q = true)
    (hA : InvJ C A.X A.Y A.Z Q) : InvJ C (dblH h A).X (dblH h A).Y (dblH h A).Z (Spec.Weierstrass.add Q Q) := by
  have h2 : (2 : Fe C) ≠ 0 := fun e => hC.one_ne_zero (by rw [← hh, e]; grind)
  obtain ⟨X, Y, Z⟩ := A
  refine InvJ.rescale hC (InvJ.dbl hC ha hQ hA) (l := 1) (m := 2) hC.one_ne_zero h2 ?_ ?_ ?_ <;>
    simp only [dblH, dblJF] <;> grind -lia

theorem dbl_w (j : Nat) (h : wrSs Comb.dbl j) : j < 60 ∨ 72 ≤ j ∧ j < 84 := by
  obtain ⟨s, hs, h1, h2⟩ := h
  have := (by decide : ∀ s ∈ Comb.dbl, (s.o < 10 ∧ s.o ≠ 8 ∨ 12 ≤ s.o ∧ s.o < 14) ∨ s.o = 8) s hs
  split at h2 <;> omega

theorem dbl_ok (H : Crv C) {m : M} (h0 : m.g .x0 = b) {A : J3 C.p} (hA : Acc 0 A m) :
    T b (steps Comb.dbl) m fun m' => Acc 0 (dblH (hf C) A) m' ∧ Kv stepR [OV] (fun j => j < 60 ∨ 72 ≤ j ∧ j < 84) m m' := by
  refine T.mono (steps_lt H.p (half_ok H) Comb.dbl (V := [0, 1, 2, 3]) h0 (fun n hn _ => ?_) (by decide)) fun m' ⟨l, e, _, k⟩ => ?_
  · have := hA.le n (by revert n; decide)
    rwa [Nat.zero_add] at this
  have E := dbl_ev (hf C) (ev C.p m) A hA.x hA.y hA.zz hA.zzz
  refine ⟨⟨(e 0 (by decide)).trans E.1, (e 1 (by decide)).trans E.2.1, (e 2 (by decide)).trans E.2.2.1, (e 3 (by decide)).trans E.2.2.2, fun j hj => ?_⟩,
    k.mono' (fun _ h => h) fun j hj => dbl_w j hj⟩
  have := (by decide : ∀ j < 4, 0 + j ∈ outV [0, 1, 2, 3] Comb.dbl ∧ 0 + j ≠ 8) j hj
  exact l _ this.1 this.2

/-! ## The sum's copy -/

abbrev accW : Nat → Prop := fun j => j < 24

/-- Slots 4 to 7 into slots 0 to 3. -/
theorem copy_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block copyAcc) m fun m' => (∀ j < 24, m'.w j = m.w (24 + j)) ∧ Kv [.x1] [.v21] accW m m' := by
  unfold copyAcc
  refine T.cons (m' := m.set .x1 (m.g .x0 + 192#64)) rfl ?_
  have t0 : (m.set .x1 (m.g .x0 + 192#64)).g .x0 = b + BitVec.ofNat 64 (8 * 0) := h0.trans (BitVec.add_zero b).symm
  have t1 : (m.set .x1 (m.g .x0 + 192#64)).g .x1 = b + BitVec.ofNat 64 (8 * 24) := by show m.g .x0 + 192#64 = _; rw [h0]
  refine T.mono (VG.Proof.Fe58.AArch64.T.each (fun i m' => (∀ j < 24, m'.w j = if j < 2 * i then m.w (24 + j) else m.w j) ∧
      m'.g = (m.set .x1 (m.g .x0 + 192#64)).g ∧ Kv [.x1] [.v21] accW m m') (fun i hi m' ⟨q, g, k⟩ => ?_)
      ⟨fun j _ => by rw [ite_eq_right (Nat.not_lt_zero _)]; rfl, rfl, ⟨fun r hr => ite_eq_right fun e => hr (by rw [e]; decide), fun _ _ => rfl, fun _ _ => rfl⟩⟩)
    fun m' ⟨q, _, k⟩ => ⟨fun j hj => (q j hj).trans (ite_eq_left (by omega)), k⟩
  have a0 : m'.g .x0 = b + BitVec.ofNat 64 (8 * 0) := (congrFun g .x0).trans t0
  have a1 : m'.g .x1 = b + BitVec.ofNat 64 (8 * 24) := (congrFun g .x1).trans t1
  let y := ofVDwords (m'.w (24 + 2 * i)) (m'.w (24 + (2 * i + 1)))
  let m2 := m'.setV .v21 y
  have a0' : m2.g .x0 = b + BitVec.ofNat 64 (8 * 0) := a0
  refine T.cons (m' := m2) ?_ (T.cons (m' := (m2.put (0 + 2 * i) (vdword y 0)).put (0 + (2 * i + 1)) (vdword y 1)) ?_ (T.nil ⟨fun j hj => ?_, g, ?_⟩))
  · simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) a1 (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) a1 (2 * i + 1) (by omega) (by omega)]
    rfl
  · have e21 : m2.v .v21 = y := M.vs _ _ _
    simp only [ex, show 16 * i % 16 = 0 by omega, ite_true, ix_at (o := 16 * i) a0' (2 * i) (by omega) (by omega), ix_at (o := 16 * i + 8) a0' (2 * i + 1) (by omega) (by omega), e21]
  · have o' (n : Nat) (hn' : n < 24) : m'.w (24 + n) = m.w (24 + n) := k.w _ (by omega)
    have e : ((m2.put (0 + 2 * i) (vdword y 0)).put (0 + (2 * i + 1)) (vdword y 1)).w j =
      if j = 2 * i + 1 then vdword y 1 else if j = 2 * i then vdword y 0 else m'.w j := by simp only [M.put, Nat.zero_add]; rfl
    rw [e]
    by_cases h1 : j = 2 * i + 1
    · subst h1
      refine (ite_eq_left rfl).trans (Eq.trans ?_ (ite_eq_left (by omega)).symm)
      rw [← o' _ (by omega)]; exact vdword_ofVDwords_1 _ _
    · refine (ite_eq_right h1).trans ?_
      by_cases h2 : j = 2 * i
      · subst h2
        refine (ite_eq_left rfl).trans (Eq.trans ?_ (ite_eq_left (by omega)).symm)
        rw [← o' _ (by omega)]; exact vdword_ofVDwords_0 _ _
      · exact (ite_eq_right h2).trans ((q j hj).trans (ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl))
  · refine ⟨k.g, fun r hr => ?_, fun j hj => (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (k.w j hj))⟩
    exact (M.vn _ _ fun e => hr (by rw [e]; decide)).trans (k.v r hr)


/-! ## The loop -/

abbrev bdV : List VReg := .v30 :: .v21 :: .v24 :: spV
abbrev bdW : Nat → Prop := fun j => j < 84 ∨ j = 96

/-- The digits' words, for `B`. -/
structure Dw (B : Nat) (m : M) : Prop where
  w : ∀ d < 55, m.w (128 + d) = BitVec.ofNat 64 (hW B 5 11 ord d)
  z : m.w 183 = 0

/-- The word by the count `c`: digit `56 - c`'s, or the end's. -/
theorem word_of {B : Nat} {m : M} (D : Dw B m) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 56) :
    ∃ v f g, m.w (184 - c) = BitVec.ofNat 64 (v + 256 * (f + 256 * g)) ∧ v < 256 ∧ f < 2 ∧ g < 2 ^ 16 ∧
      (2 ≤ c → v = hIdx B 7 5 (ord.getD ((56 - c) % 11) 0) (4 - (56 - c) / 11) + 128 * (if hTop B 7 5 (ord.getD ((56 - c) % 11) 0) (4 - (56 - c) / 11) then 0 else 1)) := by
  by_cases h1 : c = 1
  · subst h1
    exact ⟨0, 0, 0, D.z, by decide, by decide, by decide, fun h => absurd h (by decide)⟩
  · have e := D.w (56 - c) (by omega)
    rw [show 128 + (56 - c) = 184 - c by omega, hW_split _ _ _ _ _ ord_zero] at e
    exact ⟨_, _, _, e, hW_v_lt _ _ _ _, hDf_lt _ _, Nat.lt_trans (ord_lt _ (Nat.mod_lt _ (by decide))) (by decide), fun _ => rfl⟩

/-- With `i` digits to read, digit `55 - i`'s point in slots 10 and 11. -/
structure LI (b : Addr) (C : Curve) (P : Point C) (V : Prop) (B : Nat) (m₀ : M) (i : Nat) (m : M) : Prop where
  x0 : m.g .x0 = b
  l0 : m.ln 0 = BitVec.ofNat 64 i
  l1 : m.ln 1 = m₀.ln 1
  hi : i ≤ 54
  e : m.e = m₀.e
  a : ∃ A : J3 C.p, Acc 0 A m ∧ (V → InvJ C A.X A.Y A.Z (zmul (hAccN ord B 7 5 11 (55 - i)) P))
  bd : Bd [10, 11] m
  r : V → 1 ≤ i → Rep C (ev C.p m 10) (ev C.p m 11) 1 (zmul (hDig B 7 5 (ord.getD ((55 - i) % 11) 0) (4 - (55 - i) / 11)) P)
  fr : Kv stepR bdV bdW m₀ m

/-- Before digit `j`'s addition: the accumulator, doubled at the first position of a round. -/
abbrev Dq (b : Addr) (C : Curve) (P : Point C) (V : Prop) (B j : Nat) (m m' : M) : Prop :=
  m'.g .x0 = b ∧ (∃ A : J3 C.p, Acc 0 A m' ∧ (V → InvJ C A.X A.Y A.Z (zmul (hAcc1 ord B 7 5 11 (5 - 1 - j / 11) (j % 11)) P))) ∧
    Kv stepR [OV] (fun j => j < 60 ∨ 72 ≤ j ∧ j < 84) m m'

theorem dq_ok (H : Crv C) {P : Point C} {V : Prop} (hP : V → OneHyp C P 11 7 5 c0 ord) {B j : Nat} (hj : 1 ≤ j) (hjs : j < 55) {m : M} (h0 : m.g .x0 = b)
    {A : J3 C.p} (hA : Acc 0 A m) (hI : V → InvJ C A.X A.Y A.Z (zmul (hAccN ord B 7 5 11 j) P)) (hf : m.g .x16 = BitVec.ofNat 64 (j % 11)) :
    T b (.ite (.zero .x .x16) (steps Comb.dbl) (.block [])) m (Dq b C P V B j m) := by
  refine T.iteZ (fun hz => T.mono (dbl_ok H h0 hA) fun m' ⟨a, k⟩ => ⟨(k.g _ (by decide)).trans h0, ⟨_, a, fun v => ?_⟩, k⟩) (fun hz => T.nil ⟨h0, ⟨A, hA, fun v => ?_⟩, Kv.refl _ _ _ _⟩)
  · have hx : j % 11 = 0 := (by decide : ∀ x < 11, BitVec.ofNat 64 x = 0 → x = 0) _ (Nat.mod_lt _ (by decide)) (hf ▸ hz)
    have hp : ord.Perm (List.range 11) := by decide
    have O := hP v
    rw [hx, hAccN_dbl hp B 7 5 hx hj hjs, Int.two_mul, ← O.law.add_zmul O.onP]
    exact invJ_dblH O.law O.am3 (half_ok H) (O.law.onCurve_zmul O.onP _) (hI v)
  · have hx : j % 11 ≠ 0 := fun h' => hz (by rw [hf, h']; rfl)
    rw [hAccN_mid ord B 7 5 (nc := 11) (by decide) hx]
    exact hI v

theorem body_ok (H : Crv C) {P : Point C} {xy : Nat → Nat → Fe C × Fe C} {V : Prop} {K : Nat} (hV : V → Hy C P xy ∧ 1 ≤ K ∧ K < C.n) {m₀ m : M}
    (t : Tbs b C xy m₀.e) (D : Dw (K + c0) m₀) {i : Nat} (I : LI b C P V (K + c0) m₀ (i + 1) m) :
    T b Comb.body m fun m' => LI b C P V (K + c0) m₀ i m' ∧ (m'.g .x16 = 0 ↔ i = 0) := by
  have hi := I.hi
  obtain ⟨A, hA, hP⟩ := I.a
  have j1 : 1 ≤ 55 - (i + 1) := by omega
  -- Whether to double.
  refine T.seq (T.cons (m' := m.set .x2 (m.ln 0)) rfl (T.mono (T.env' (dmod_ok (c := i + 1) (I.l0) (dm55 (i + 1) (by omega) (by omega)))) fun m1 ⟨⟨d1, k1'⟩, e1⟩ => ?_))
  have k1 : Kp [.x2, .x16, .x17] nW m m1 := ((kp_set m .x2 _).mono (by decide) fun _ h => h).trans k1' (fun _ h => h) fun _ h => h
  have e1' : m1.e = m.e := e1
  refine T.seq (T.mono (T.env' (dq_ok H (fun v => (hV v).1.one) j1 (by omega) ((k1.g _ (by decide)).trans I.x0) (A := A)
    (hA.sm fun t _ => sl_congr (funext fun i => k1.w i id)) hP d1)) fun m2 ⟨⟨x2, ⟨A2, hA2, hP2⟩, k2⟩, e2⟩ => ?_)
  have hw2 (j : Nat) (hj : 84 ≤ j) : m2.w j = m.w j := (k2.w j (by omega)).trans (k1.w j id)
  have hs2 (n : Nat) (h1 : 10 ≤ n) (h2 : n < 12) : sl m2 n = sl m n := sl_w (by omega) fun i _ _ => (k2.w i (by omega)).trans (k1.w i id)
  have v2 : m2.v .v30 = m.v .v30 := (k2.v _ (by decide)).trans (congrFun k1.v _)
  have e2' : m2.e = m.e := e2.trans e1'
  have l2 : m2.ln 0 = BitVec.ofNat 64 (i + 1) := (congrArg (BitVec.extractLsb' (64 * 0) 64) v2).trans I.l0
  have em : m.e = m₀.e := I.e
  -- The next digit's word.
  obtain ⟨v, f, g, hw, hv, hf, hg, hd⟩ := word_of D (c := i + 1) (by omega)
  have hw' : m2.w (184 - (i + 1)) = BitVec.ofNat 64 (v + 256 * (f + 256 * g)) := (hw2 _ (by omega)).trans ((I.fr.w _ (by omega)).trans hw)
  refine T.seq (T.mono (head_ok x2 (by rw [e2']; rw [em]; exact fun j hj => (t.tn j hj).1) (by omega) l2 hv hf hg hw') fun m3 h3 => ?_)
  have hcb : (56 - (i + 1)) % 11 < 11 := Nat.mod_lt _ (by decide)
  generalize hcbe : (56 - (i + 1)) % 11 = cb at h3 hcb
  have x3 : m3.g .x0 = b := (h3.kp.g _ (by decide)).trans x2
  have hs3 (n : Nat) (h1 : 10 ≤ n) (h2 : n < 12) : sl m3 n = sl m n := (sl_w (by omega) fun i _ _ => h3.kp.w i (by omega)).trans (hs2 n h1 h2)
  have hA3 : Acc 0 A2 m3 := hA2.sm fun t ht => sl_w (by omega) fun i _ _ => h3.kp.w i (by omega)
  have b3 : Bd [10, 11] m3 := Bd.sm I.bd hs3
  refine T.seq (T.mono (T.env' (madd_ok H x3 h3.sp hA3 b3)) fun m4 ⟨⟨a4, I4, k4⟩, e4⟩ => ?_)
  rw [ev_w (q := C.p) (hs3 10 (by decide) (by decide)), ev_w (q := C.p) (hs3 11 (by decide) (by decide))] at a4
  have x4 : m4.g .x0 = b := (k4.g _ (by decide)).trans x3
  rw [List.append_assoc]
  refine T.app (T.mono (T.env' (copy_ok x4)) fun m5 ⟨⟨a5, k5⟩, e5⟩ => ?_)
  have x5 : m5.g .x0 = b := (k5.g _ (by decide)).trans x4
  have e5' : m5.e = m.e := e5.trans (e4.trans (h3.e.trans e2'))
  have dg5 : m5.w 96 = BitVec.ofNat 64 v := (k5.w _ (by omega)).trans ((k4.w _ (by omega)).trans h3.dg)
  have q5 (n : Nat) (hn : n < 6) : m5.v (Q n) = tq m5.e (tau m2.e cb) (BitVec.ofNat 64 (v % 64)) 64 n := by
    rw [k5.v _ ((by decide : ∀ n < 6, Q n ∉ [VReg.v21]) n hn), e5]
    exact I4.s.q n hn
  rw [e2'] at q5
  refine T.app (T.mono (T.env' (finish_ok H (τ := tau m.e cb) (x := v % 64) x5 (by rw [e5', em]; exact (t.tn cb hcb).2) hv dg5 (Nat.mod_lt _ (by decide)) (by rw [e5'] at q5 ⊢; exact q5)))
    fun m6 ⟨F, e6⟩ => ?_)
  have x6 : m6.g .x0 = b := (F.kp.g _ (by decide)).trans x5
  have v6 : m6.v .v30 = m.v .v30 := (congrFun F.kp.v _).trans ((k5.v _ (by decide)).trans ((k4.v _ (by decide)).trans ((h3.kp.v _ (by decide)).trans v2)))
  have l6 : m6.ln 0 = BitVec.ofNat 64 (i + 1) := (congrArg (BitVec.extractLsb' (64 * 0) 64) v6).trans I.l0
  refine T.mono (T.env' (next_ok m6 l6 (by omega))) fun m7 ⟨⟨n0, n1, nz, k7⟩, e7⟩ => ⟨?_, nz⟩
  have s7 (n : Nat) : sl m7 n = sl m6 n := sl_congr (funext fun i => k7.w i id)
  have w76 (j : Nat) (hj : ¬ entW j) : m7.w j = m5.w j := (k7.w _ id).trans (F.kp.w _ hj)
  have e7' : m7.e = m₀.e := e7.trans (e6.trans (e5'.trans em))
  refine ⟨(k7.g _ (by decide)).trans x6, n0, n1.trans ((congrArg (BitVec.extractLsb' (64 * 1) 64) v6).trans I.l1), by omega, e7', ⟨_, a4.sm fun t ht => ?_, fun hv' => ?_⟩,
    Bd.sm F.bd fun n _ _ => s7 n, fun hv' h1i => ?_, ?_⟩
  · rw [sl6 _ (by omega), sl6 _ (by omega)]
    exact wv_shift fun j hj => (w76 _ (by omega)).trans ((a5 _ (by omega)).trans (congrArg m4.w (by omega)))
  · obtain ⟨hy, hk1, hk⟩ := hV hv'
    have R := I.r hv' (by omega)
    have e := J3.next_eq A2 (ev C.p m 10) (ev C.p m 11)
    have S := hy.one.add hk1 hk j1 (by omega) (hP2 hv') R
    rw [← e, show 55 - (i + 1) + 1 = 55 - i by omega] at S
    exact S
  · obtain ⟨hy, -, -⟩ := hV hv'
    have rv := hd (by omega)
    rw [show 56 - (i + 1) = 55 - i by omega] at rv hcbe
    rw [ev_w (q := C.p) (s7 10), ev_w (q := C.p) (s7 11)]
    refine ent_r hy t _ hcb (by rw [← hcbe]) ?_ ?_
    · rw [F.x, e5', em, rv]
    · rw [F.y, e5', em, rv]
  · have f1 := ((I.fr.trans (k1.kv []) (by decide) (by simp) fun _ h => absurd h id).trans k2 (fun _ h => h) (by decide) (by omega)).trans h3.kp (by decide) (by decide) (by omega)
    have f2 := ((f1.trans k4 (fun _ h => h) (by decide) (by omega)).trans k5 (by decide) (by decide) (by omega)).trans (F.kp.kv []) (by decide) (by simp) (by omega)
    exact f2.trans k7 (by decide) (by decide) fun _ h => absurd h id


theorem one_ok {m : M} (h0 : m.g .x0 = b) :
    T b (.block Comb.one) m fun m' => sl m' 2 = 1 ∧ sl m' 3 = 1 ∧ Kp [PA, .x1, .x2] (fun j => 12 ≤ j ∧ j < 24) m m' := by
  let rs : List Reg := [.x1, .x2, .x2, .x2, .x2, .x2, .x1, .x2, .x2, .x2, .x2, .x2]
  rw [show Comb.one = .movz .x .x1 1 0 :: .movz .x .x2 0 0 :: at_ PA 2 :: st2 PA rs 0 from rfl]
  let m1 := ((m.set .x1 1#64).set .x2 0#64).set PA (m.g .x0 + BitVec.ofNat 64 96)
  refine T.cons rfl (T.cons rfl (T.cons (m' := m1) rfl (T.mono (st2_ok (b := b) (u := 12) rs (o := 0) (k := 0) (by decide) ?_ rfl (by decide) (by decide)) fun m' ⟨e, k⟩ => ?_)))
  · exact congrArg (· + _) h0
  · have l1 := wv6 m'.w 12
    have l2 := wv6 m'.w 18
    have e' : wv m'.w 12 12 = 1 + 2 ^ 384 := e.trans (by
      have g1 : m1.g .x1 = 1#64 := rfl
      have g2 : m1.g .x2 = 0#64 := rfl
      simp only [rs, rv, g1, g2]
      decide)
    have s : wv m'.w 12 12 = wv m'.w 12 6 + 2 ^ 384 * wv m'.w 18 6 := by simp only [wv, Nat.reduceAdd]; omega
    rw [sl6 _ (by decide), sl6 _ (by decide)]
    show wv m'.w 12 6 = 1 ∧ wv m'.w 18 6 = 1 ∧ _
    refine ⟨by omega, by omega, fun r hr => ?_, k.v, fun i hi => k.w i hi⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (k.g r (by simp)).trans (by simp only [m1, M.set, hr, ite_false])

/-- What is before the loop. -/
theorem init_ok (H : Crv C) {P : Point C} {xy : Nat → Nat → Fe C × Fe C} {V : Prop} {K : Nat} (hV : V → Hy C P xy ∧ 1 ≤ K ∧ K < C.n) {m : M} (h0 : m.g .x0 = b)
    (D : Dw (K + c0) m) (t : Tbs b C xy m.e) (l0 : m.ln 0 = BitVec.ofNat 64 56) {Q : M → Prop} {c : Prog isa} (hQ : ∀ m', LI b C P V (K + c0) m 54 m' → T b c m' Q) :
    T b (.seq point <| .seq (.block (lod tl 10 ++ sto tl 0 ++ lod tl 11 ++ sto tl 1 ++ Comb.one ++ next)) <| .seq point <| .seq (.block next) c) m Q := by
  obtain ⟨v, f, g, hw, hv, hf, hg, hd⟩ := word_of D (c := 56) (by decide)
  have rv := hd (by decide)
  refine T.seq (T.mono (point_ok H h0 t.tn (c := 56) (by decide) l0 hv hf hg hw (cb := 0) rfl) fun m1 p1 => ?_)
  have x1 : m1.g .x0 = b := (p1.kp.g _ (by decide)).trans h0
  simp only [List.append_assoc]
  rw [← List.append_assoc (lod tl 10), ← List.append_assoc (lod tl 11)]
  refine T.seq (T.app (T.mono (T.env' (cp_ok x1 (n := 10) (o := 0) (by decide) (by decide))) fun m2 ⟨⟨s2, k2⟩, e2⟩ => ?_))
  have x2 : m2.g .x0 = b := (k2.g _ (by decide)).trans x1
  refine T.app (T.mono (T.env' (cp_ok x2 (n := 11) (o := 1) (by decide) (by decide))) fun m3 ⟨⟨s3, k3⟩, e3⟩ => ?_)
  have x3 : m3.g .x0 = b := (k3.g _ (by decide)).trans x2
  refine T.app (T.mono (T.env' (one_ok x3)) fun m4 ⟨⟨s4, s5, k4⟩, e4⟩ => ?_)
  have x4 : m4.g .x0 = b := (k4.g _ (by decide)).trans x3
  have v4 : m4.v .v30 = m.v .v30 := (congrFun k4.v _).trans ((congrFun k3.v _).trans ((congrFun k2.v _).trans (p1.kp.v _ (by decide))))
  have w4 (j : Nat) (hj : 24 ≤ j) : m4.w j = m1.w j := (k4.w _ (by omega)).trans ((k3.w _ (by omega)).trans (k2.w _ (by omega)))
  have a0 : sl m4 0 = sl m1 10 := (sl_w (by decide) fun i _ _ => (k4.w _ (by omega)).trans (k3.w _ (by omega))).trans s2
  have a1 : sl m4 1 = sl m1 11 := (sl_w (by decide) fun i _ _ => k4.w _ (by omega)).trans (s3.trans (sl_w (by decide) fun i _ _ => k2.w _ (by omega)))
  have o1 : Fin.ofNat C.p 1 = (1 : Fe C) := rfl
  have A4 : Acc 0 ⟨ev C.p m1 10, ev C.p m1 11, 1⟩ m4 := by
    have u2 : ev C.p m4 2 = 1 := congrArg (Fin.ofNat C.p) s4
    have u3 : ev C.p m4 3 = 1 := congrArg (Fin.ofNat C.p) s5
    refine ⟨ev_w a0, ev_w a1, u2.trans (by grind), u3.trans (by grind), fun j hj => ?_⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [a0]; exact p1.bd 10 (by decide) (by decide)
    · rw [a1]; exact p1.bd 11 (by decide) (by decide)
    · rw [s4]; decide
    · rw [s5]; decide
  refine T.mono (T.env' (next_ok m4 (k := 55) ((congrArg (BitVec.extractLsb' (64 * 0) 64) v4).trans l0) (by decide))) fun m6 ⟨⟨n0, n1, _, k6⟩, e6⟩ => ?_
  have x6 : m6.g .x0 = b := (k6.g _ (by decide)).trans x4
  have em6 : m6.e = m.e := e6.trans (e4.trans (e3.trans (e2.trans p1.e)))
  obtain ⟨v', f', g', hw', hv', hf', hg', hd'⟩ := word_of D (c := 55) (by decide)
  have rv' := hd' (by decide)
  have hw6 : m6.w (184 - 55) = BitVec.ofNat 64 (v' + 256 * (f' + 256 * g')) := (k6.w _ id).trans ((w4 _ (by omega)).trans ((p1.kp.w _ (by omega)).trans hw'))
  refine T.seq (T.mono (point_ok H x6 (by rw [em6]; exact t.tn) (c := 55) (by decide) n0 hv' hf' hg' hw6 (cb := 1) rfl) fun m7 p7 => ?_)
  have x7 : m7.g .x0 = b := (p7.kp.g _ (by decide)).trans x6
  have v7 : m7.v .v30 = m6.v .v30 := p7.kp.v _ (by decide)
  refine T.seq (T.mono (T.env' (next_ok m7 (k := 54) ((congrArg (BitVec.extractLsb' (64 * 0) 64) v7).trans n0) (by decide))) fun m8 ⟨⟨o0, o1', _, k8⟩, e8⟩ => hQ m8 ?_)
  have s8 (n : Nat) (hn : n < 14) (h8 : n ≠ 8) : sl m8 n = sl m7 n := sl_w h8 fun i _ _ => k8.w _ id
  have S4 (n : Nat) (hn : n < 4) : sl m8 n = sl m4 n := (s8 n (by omega) (by omega)).trans (sl_w (by omega) fun i _ _ => (p7.kp.w _ (by omega)).trans (k6.w _ id))
  refine ⟨(k8.g _ (by decide)).trans x7, o0, ?_, by decide, ?_, ⟨_, A4.sm fun t ht => S4 _ (by omega), fun hv'' => ?_⟩, Bd.sm p7.bd fun n _ _ => s8 n (by omega) (by omega),
    fun hv'' _ => ?_, ?_⟩
  · exact o1'.trans ((congrArg (BitVec.extractLsb' (64 * 1) 64) v7).trans (n1.trans (congrArg (BitVec.extractLsb' (64 * 1) 64) v4)))
  · exact e8.trans (p7.e.trans em6)
  · obtain ⟨hy, -, -⟩ := hV hv''
    have R := ent_r hy t (K + c0) (x := 0) (c := ord.getD 0 0) (r := 4) (by decide) rfl (X := ev C.p m1 10) (Y := ev C.p m1 11)
      (by rw [p1.x, rv]) (by rw [p1.y, rv])
    have := InvJ.of_rep hy.one.law R
    rw [show (55 - 54 : Nat) = 1 from rfl, hAccN_one ord _ 7 5 11 (by decide)]
    simpa only [Lean.Grind.Semiring.mul_one] using this
  · obtain ⟨hy, -, -⟩ := hV hv''
    rw [ev_w (q := C.p) (s8 10 (by decide) (by decide)), ev_w (q := C.p) (s8 11 (by decide) (by decide))]
    refine ent_r hy t _ (x := 1) (by decide) rfl ?_ ?_
    · rw [p7.x, em6, rv']
    · rw [p7.y, em6, rv']
  · have f0 : Kv stepR bdV bdW m m1 := ⟨fun r hr => p1.kp.g r fun c => hr ((by decide : ∀ r ∈ ptR, r ∈ stepR) r c), fun r hr => p1.kp.v r fun c => hr (.tail _ (.tail _ c)), fun j hj => p1.kp.w j (by omega)⟩
    have f1 := ((f0.trans (k2.kv []) (fun _ h => h) (by simp) (by omega)).trans (k3.kv []) (fun _ h => h) (by simp) (by omega)).trans (k4.kv []) (by decide) (by simp) (by omega)
    have f2 := ((f1.trans k6 (by decide) (by decide) fun _ h => absurd h id).trans p7.kp (by decide) (fun _ h => .tail _ (.tail _ h)) (by omega))
    exact f2.trans k8 (by decide) (by decide) fun _ h => absurd h id

abbrev muW : Nat → Prop := fun j => j < 84 ∨ j = 96 ∨ 128 ≤ j ∧ j < 184

/-- What the multiplication leaves: the result's projective coordinates. -/
structure Mu (C : Curve) (K : Nat) (m m' : M) : Prop where
  ln1 : m'.ln 1 = m.ln 1
  lt : ∀ n < 3, sl m' n < p
  r : 1 ≤ K → K < C.n → Rep C (ev C.p m' 0) (ev C.p m' 1) (ev C.p m' 2) (mul K (G C))
  fr : Kv stepR bdV muW m m'

/-- The last steps. -/
abbrev proj : List Step := [⟨.mul, 0, 0, 3⟩, ⟨.mul, 1, 1, 2⟩, ⟨.mul, 2, 2, 3⟩]

theorem wvl_wv (w : Nat → BitVec 64) : ∀ u k, VG.Proof.Weierstrass.AArch64.HambDigits.wvl w u k = wv w u k
  | _, 0 => rfl
  | u, k + 1 => by rw [VG.Proof.Weierstrass.AArch64.HambDigits.wvl, wv, wvl_wv w (u + 1) k]

theorem wv_lt (w : Nat → BitVec 64) : ∀ u k, wv w u k < 2 ^ (64 * k)
  | _, 0 => by simp [wv]
  | u, k + 1 => by
    have := wv_lt w (u + 1) k
    have := (w u).isLt
    rw [wv, show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add]
    omega

theorem mult_ok (H : Crv C) {P : Point C} {xy : Nat → Nat → Fe C × Fe C} (hy : Hy C P xy) {m : M} (h0 : m.g .x0 = b) (t : Tbs b C xy m.e) :
    T b Comb.mult m (Mu C (sl m 10) m) := by
  have hk := wv_lt m.w 60 6
  refine T.seq (T.mono (T.env' (VG.Proof.Weierstrass.AArch64.HambDigits.prog_ok (b := b) (m := m) (n := 6) (kat := 480) (c0 := c0) (DW := DW)
    ⟨by decide⟩ (by decide) (by unfold VG.Proof.Weierstrass.AArch64.HambDigits.Fits; decide) h0 (by decide) (by decide) (by show 480 / 8 + 6 ≤ 512; decide) (by rw [show 480 / 8 = 60 from rfl, wvl_wv]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add hk (by decide : c0 < 2 ^ 447)) (by decide))
    (by decide) (by show DW / 8 + NC * NS < 512; decide) (by decide) (by decide) (by decide) (by decide) (by decide))) fun m1 ⟨⟨d1, z1, k1⟩, e1⟩ => ?_)
  rw [show 480 / 8 = 60 from rfl, wvl_wv, show wv m.w 60 6 = sl m 10 from (sl6 m (n := 10) (by decide)).symm] at d1
  generalize sl m 10 = K at *
  refine T.seq (T.mono (T.env' (cnt_ok m1 (n := 56) (by decide))) fun m3 ⟨⟨n0, n1, k3⟩, e3⟩ => ?_)
  have x3 : m3.g .x0 = b := (k3.g _ (by decide)).trans ((k1.g _ (by decide)).trans h0)
  have em : m3.e = m.e := e3.trans e1
  have D : Dw (K + c0) m3 := ⟨fun d hd => (k3.w _ id).trans (d1 d (by show d < 11 * 5; omega)), (k3.w _ id).trans z1⟩
  have hV (v : 1 ≤ K ∧ K < C.n) : Hy C P xy ∧ 1 ≤ K ∧ K < C.n := ⟨hy, v⟩
  refine init_ok H hV x3 D (by rw [em]; exact t) n0 fun m4 I4 => ?_
  refine T.seq (T.mono (T.loop (LI b C P (1 ≤ K ∧ K < C.n) (K + c0) m3) (fun i m' I => body_ok H hV (by rw [em]; exact t) D I) (fun _ h => h) I4) fun m5 I => ?_)
  obtain ⟨A, hA, hP⟩ := I.a
  refine T.mono (steps_lt H.p (half_ok H) proj (V := [0, 1, 2, 3]) I.x0 (fun n hn _ => ?_) (by decide)) fun m9 ⟨_, e9, l9, k9⟩ => ?_
  · have := hA.le n (by revert n; decide)
    rwa [Nat.zero_add] at this
  refine ⟨?_, fun n hn => l9 n (by revert n; decide), fun h1 h2 => ?_, ?_⟩
  · have v5 : ∀ r, r ∉ [OV] → m9.v r = m5.v r := k9.v
    exact (congrArg (BitVec.extractLsb' (64 * 1) 64) (v5 _ (by decide))).trans (I.l1.trans (n1.trans (congrArg (BitVec.extractLsb' (64 * 1) 64) (k1.v ▸ rfl))))
  · rw [e9 0 (by decide), e9 1 (by decide), e9 2 (by decide)]
    have O := hy.one
    have F := O.last h2 (by decide)
    rw [show (11 * 5 : Nat) = 55 - 0 from rfl] at F
    rw [F] at hP
    refine out_rep O.law (c := 1) O.law.one_ne_zero (hP ⟨h1, h2⟩) (O.mul_ne h1 h2) ?_ ?_ ?_
    · simp only [evs, upd, evS, ite_true, ite_false, Nat.reduceEqDiff, hA.x, hA.zzz]
      grind
    · simp only [evs, upd, evS, ite_true, ite_false, Nat.reduceEqDiff, hA.y, hA.zz]
      grind
    · simp only [evs, upd, evS, ite_true, ite_false, Nat.reduceEqDiff, hA.zz, hA.zzz]
      grind
  · have f1 := ((k1.kv bdV).mono' (rs' := stepR) (W' := muW) (by decide) fun j hj => by
      have e : DW / 8 + NC * NS = 183 := rfl
      have e' : DW / 8 = 128 := rfl
      omega).trans k3 (by decide) (by decide) fun _ h => absurd h id
    exact (f1.trans I.fr (fun _ h => h) (fun _ h => h) (by omega)).trans k9 (fun _ h => h) (by decide) fun j hj => .inl (Nat.lt_trans (wrSs_blw (n := 3) (by decide) j hj) (by decide))


end VG.Proof.P384.AArch64.Comb
