module

public import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Area
public import VerifiedGarbage.Proof.Weierstrass.PointFacts
public import VerifiedGarbage.Proof.Mont.AArch64.P521
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Ecdh.AArch64.Main
import VerifiedGarbage.Proof.Ecdh.AArch64.WithMul
public import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Contract
public import VerifiedGarbage.Impl.Ecdh.P521.AArch64
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneCaller
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.P521.Verified
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
meta import VerifiedGarbage.Impl.Ecdh.P521.AArch64
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Spec.Ecdh.P521

/-! # `[k]P` in 58-bit limbs -/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.P521.Window

open VG VG.AArch64
open VG.Impl.Fe58.AArch64 VG.Proof.Fe58.AArch64

open VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdh.AArch64.P521Window VG.Impl.Fe58.AArch64.Area
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64.Area
open VG.Spec.Weierstrass
open VG.Impl.Ecdh.AArch64 (PX PY)

theorem main_ok {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ 4096 ∨ 4096 + 8 * 117 ≤ w.1 ∧ w.1 + w.2 ≤ 4096 + 8 * 234)
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base size) {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) (tmv c.C c.n base s (c.sl ONEP)) P) :
    WP isa (multiply c) s fun t => Part (mulW c) base s t ∧ sv c base t RZ < c.C.p ∧ ∃ X Y Z, tmv c.C c.n base t (c.sl RX) = X ∧ tmv c.C c.n base t (c.sl RZ) = Z * Z ∧
      (1 ≤ sv c base s K → sv c base s K < c.C.n → P ≠ .infinity ∧ InvJ c.C X Y Z (mul (OddWin.oddK c.C.n (sv c base s K)) P)) := by
  have hone : tmv c.C c.n base s (c.sl ONEP) = 1 := by
    show toM _ _ (wordsVal s.mem base (c.sl ONEP) c.n) = 1
    rw [F.onep]; exact toM_one (unitMod_pow_two hc.p_odd _)
  rw [hone] at hrep
  have hP0 : P ≠ .infinity := fun e => H.law.one_ne_zero (hrep.z_eq_zero_iff.mpr e)
  have hj := InvJ.of_rep01 hrep (.inl rfl)
  have t9 (t : State) (i : Nat) : toM c.C.p (2 ^ (64 * 9)) (sv c base t i) = tmv c.C c.n base t (c.sl i) := by
    show _ = toM _ (2 ^ (64 * c.n)) (wordsVal _ _ _ c.n); rw [sv, h9]
  rw [multiply]
  refine WP.seq (WP.mono (table_ok hc h9 hp hw H hs F hP hP0 hj) fun s6 ⟨q6, w, f, hi, v6, t3⟩ => ?_)
  -- The scalar and the order.
  refine WP.seq (WP.block_append_iff.2 (WP.mono (cp_ok (W := mulW c) h9 (q6.scr hs) (n := 18) (i := K) (by decide) (by decide) (by decide)) fun s7 ⟨v7, k7, w7⟩ => ?_))
  refine WP.mono (cp_ok (W := mulW c) h9 ((q6.trans k7).scr hs) (n := 19) (i := MN) (by decide) (by decide) (by decide)) fun s8 ⟨v8, k8, w8⟩ => ?_
  have v7 := (sl_w (n := 18) (o := 18) fun i hi => w8 _ (by omega) (by omega)).trans v7
  rw [q6.sv hc (Nat.le_of_eq h9) hs (by decide) (by decide)] at v7
  rw [(q6.trans k7).sv hc (Nat.le_of_eq h9) hs (by decide) (by decide), show sv c base s MN = c.C.n from F.mn] at v8
  have q8 := (q6.trans k7).trans k8
  have g8 (n : Nat) (h : n < 50) (h1 : n ≠ 18) (h2 : n ≠ 19) : Sm (look (base + 4096#64) s8) n (look (base + 4096#64) s6) n := fun i hi => (w8 _ (by omega) (by omega)).trans (w7 _ (by omega) (by omega))
  have v6 := (g8 16 (by decide) (by decide) (by decide)).wv.trans v6
  have t8 := t3.sm fun n h1 h2 => g8 n h2 (by omega) (by omega)
  -- The multiplication.
  refine WP.seq (WP.mono (near_st (W := mulW c) (V := lpV) (Q := fun m => ∃ X Y Z, Two c.C m 16 X ∧ Two c.C m 18 (Z * Z) ∧ (1 ≤ sv c base s K → sv c base s K < c.C.n → InvJ c.C X Y Z (mul (OddWin.oddK c.C.n (sv c base s K)) P))) (q8.scr hs) fun m hx hm _ => ?_)
    fun s9 ⟨⟨m, ⟨X, Y, Z, x9, z9, r9⟩, g9⟩, k9⟩ => ?_)
  · have s8 (n : Nat) (h : n < 50) : Sm m n (look (base + 4096#64) s8) n := fun i hi => hm _ (by omega)
    have t8 := t8.sm fun n _ h => s8 n h
    refine T.seq (T.mono (tback_ok H hx (w := w) ((s8 16 (by decide)).wv.trans v6) hi t8.c t8.tb t8.e) fun m1 ⟨t1, l1, k1⟩ => T.mono (mult_ok H hP hP0 t1 ?_) fun m2 h2 => ⟨?_, h2.ln1.trans l1, ?_⟩)
    · exact ((sl_w (k1.sm fun i hi => by simp only [tW]; omega)).trans (sl_w (s8 19 (by decide)))).trans v8
    · have h := h2.r
      rw [((sl_w (k1.sm fun i hi => by simp only [tW]; omega)).trans (sl_w (s8 18 (by decide)))).trans v7] at h
      exact h
    · exact ((Kv.refl _ _ _ _).trans k1 (fun _ h => h) (by decide) fun j hj => by simp only [tW] at hj; omega).trans h2.fr (fun _ h => h) (fun _ h => h) fun j hj => by simp only [mlW] at hj; omega
  have x9 := x9.sm (m' := look (base + 4096#64) s9) (fun i hi => g9 _ (by omega)) (fun i hi => g9 _ (by omega))
  have z9 := z9.sm (m' := look (base + 4096#64) s9) (fun i hi => g9 _ (by omega)) (fun i hi => g9 _ (by omega))
  have q9 := q8.trans k9
  refine WP.block_append_iff.2 (WP.mono (two_ok (W := mulW c) h9 H hp (q9.scr hs) (by decide) (by simp) x9) fun s10 ⟨⟨_, v10⟩, k10, u10⟩ => ?_)
  have hR := (sl9 (Nat.le_of_eq h9) (i := RX) (by decide) (by decide)).2
  have g10 (n : Nat) (h : n < 56) : Sm (look (base + 4096#64) s10) n (look (base + 4096#64) s9) n := fun i hi => look_keep u10 (by omega) fun w hw => by
    rw [List.mem_singleton.mp hw]; exact .inr (by dsimp only; omega)
  refine WP.mono (two_ok (W := mulW c) h9 H hp ((q9.trans k10).scr hs) (by decide) (by simp) (z9.sm (g10 _ (by decide)) (g10 _ (by decide)))) fun t ⟨⟨lt, vt⟩, kt, ut⟩ =>
    ⟨(q9.trans k10).trans kt, lt, X, Y, Z, ?_, vt, fun h1 h2 => ⟨hP0, r9 h1 h2⟩⟩
  refine Eq.trans ?_ v10
  show toM _ _ (sv c base t RX) = toM _ _ (sv c base s10 RX)
  have e : sv c base t RX = sv c base s10 RX := sv_unch ut hc.n10 hs.nowrap (by decide) (apart_slW (by decide))
  rw [e]

theorem multiply_ok {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ 4096 ∨ 4096 + 8 * 117 ≤ w.1 ∧ w.1 + w.2 ≤ 4096 + 8 * 234)
    (H : Crv c.C) (hK : KilledByN c.C) : MulOk c (multiply c) := by
  intro base s hs g F P hP _ _ hrep rest R h
  refine WP.seq (WP.mono (main_ok hc h9 hp hw H hs F hP hrep) fun s1 ⟨k1, l1, X, Y, Z, x1, z1, r1⟩ => ?_)
  have F1 := F.unch hc.n10 hs.nowrap (mulW_fixed hc (Nat.le_of_eq h9)) k1.mem
  refine WP.seq (WP.mono (pPow_ok hc.toBaseCfgOk (k1.scr hs) (modP_of hc.toBaseCfgOk F1.mp) l1) fun t ⟨K, U, l, v⟩ => h t ?_)
  have k := k1.trans (Part.of K.gpr (by rw [h9]; decide) K.rd K.wr K.sp U fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩)
  have e {i : Nat} (hi : i < 45) (h : i ∉ [ACC, TMP]) : sv c base t i = sv c base s1 i := sv_unch U hc.n10 hs.nowrap hi (apart_chainWc hc.toBaseCfgOk hi h)
  refine ⟨k.scr hs, F.unch hc.n10 hs.nowrap (mulW_fixed hc (Nat.le_of_eq h9)) k.mem, fun r hr => k.gpr r ((by decide : ∀ r ∈ [Reg.x26, .x27, .x28], r ∉ tcombClob 9) r hr), k.gpr _ (by decide), k.rd, k.wr, ?_,
    k.sv hc (Nat.le_of_eq h9) hs (by decide) (by decide), ?_, l, ?_, ?_⟩
  · refine k.mem.word (fun w hw => ?_) (by have := (sl9 (Nat.le_of_eq h9) (i := FLAG) (by decide) (by decide)).2; omega)
    have := mulW_apart hc (Nat.le_of_eq h9) (i := FLAG) (by decide) (by decide) w hw
    omega
  · by_cases hk : 1 ≤ sv c base s Impl.Ecdsa.AArch64.K ∧ sv c base s Impl.Ecdsa.AArch64.K < c.C.n
    · obtain ⟨hP0, h1⟩ := r1 hk.1 hk.2
      obtain ⟨y, h2⟩ := odd_rep H hK hP hP0 hk.1 hk.2 h1
      rw [← x1, ← z1] at h2
      refine ⟨y, fun _ _ => ?_⟩
      show Rep _ (toM _ _ (Ecdsa.AArch64.sv c base t RX)) _ (toM _ _ (Ecdsa.AArch64.sv c base t RZ)) _
      rw [e (by decide) (by decide), e (by decide) (by decide)]
      exact h2
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  · refine v.trans (congrArg (toM _ _ · ^ _) (e (i := RZ) (by decide) (by decide)).symm)
  · exact lt_of_eq_of_lt (e (i := RZ) (by decide) (by decide)) l1

end VG.Proof.Ecdh.AArch64.P521.Window

/-!
# ECDH over P-521 on AArch64: `Verified`

P-521 is a curve the proof supports (`p521_ok`, given the inversions' soundness `InvSounds`, and `Law` for its group
law, which the registration file supplies: `Proof.P521.law` and `invSound_of_toM`), so `exchangeWith_ok'`
gives the contract's postcondition and that the callee-saved registers are
restored; no instruction writes `sp` or a callee-saved SIMD register. Constant time by taint tracking: the only branches are on
loop counters, and every address is an argument plus a constant or a counter,
so not even the peer's key (which the contract would let leak) affects timing.
-/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.P521

attribute [local instance high] instPowNat

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdh.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64.P521

theorem pre_of {s : State} (h : ecdhAArch64.pre s) : EPre p521 s := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h6, h7, h8, h9⟩

theorem post_of {s s' : State} (h : EPost p521 s s') : ecdhAArch64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhAArch64]
  revert h
  generalize hq : ex s.mem (s.gpr .x1) (s.gpr .x2) = q
  rw [show Spec.Ecdh.exchange p521.C (dk p521 s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .x2) (1 + 2 * p521.C.len)) = ex s.mem (s.gpr .x1) (s.gpr .x2) from rfl, hq]
  rcases q with _ | z <;> exact id

theorem ecdh_a64 (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds) (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve)
    (s : State) (hs : ecdhAArch64.pre s) : ∃ t s', Exec isa exchangeP521 s t s' ∧ abiPreserved s s' ∧ ecdhAArch64.post s s' := by
  -- In steps: elaborated in one term, the unifier would compare P-521's
  -- terms before the literals' facts are known.
  have hv : exchangeP521.allInstrs keepsV = true := by lit_decide
  have hmc : CallsKeep (Impl.Ecdh.AArch64.Cfg.middle p521) :=
    callsKeep_ofK (c := Impl.Ecdh.AArch64.Cfg.middle p521) (by lit_decide)
  have hmu : KeepsUntouched (Impl.Ecdh.AArch64.Cfg.middle p521) :=
    keepsUntouched_ofK (c := Impl.Ecdh.AArch64.Cfg.middle p521) (by lit_decide)
  have hc := p521_ok hI
  have hm : Ecdh.AArch64.MulOk p521 (P521Window.multiply p521) := Window.multiply_ok hc rfl (by decide +kernel) (by decide +kernel) (crv hL hO hc.am3) hK
  obtain ⟨t, s', he, hsv, hun, hpost⟩ := exchangeWith_ok' (c := p521) hc hL hm (by decide +kernel) hmc hmu (pre_of hs)
  refine ⟨t, s', he, ⟨fun r hr => ?_, Exec.sp he, Exec.preservedV he hv⟩, post_of hpost⟩
  by_cases h : r ∈ untouched
  · exact hun r h
  · exact hsv r (by revert h; revert r; decide)

theorem ecdh_ct : ConstantTime isa ecdhAArch64.pre ecdhAArch64.pub exchangeP521 :=
  LaneTaint.constantTime (Taint.ofRegs [.x0, .x1, .x2, .x3])
    (fun _ _ _ _ ⟨h0, h1, h2, h3, hsp⟩ => ⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3⟩) (by taint_decide)

theorem ecdh_verified (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hK : Weierstrass.KilledByN Spec.P521.curve) :
    Verified AArch64.target exchangeP521
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi 0 Spec.Ecdh.P521.scratchWords) :=
  verified_wide (Verified.of_correct (ecdh_a64 hL hI hO hK) ecdh_ct implies)

/-- ECDH over P-521 as it is emitted, its cleanup included
(`Impl.Ecdh.AArch64.Fn.exchangeP521`), meets its contract in constant time and
returns without secret residue. -/
theorem exchange_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeP521
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi 0 Spec.Ecdh.P521.scratchWords) 32 :=
  VG.AArch64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P521.exchangeApi)
    { code := exchangeP521, verified := ecdh_verified hL hI hO hK } _
    (VG.Proof.EcKey.AArch64.Scrub.exchangeOk _ Spec.Ecdh.P521.scratchWords) (by dsimp only; lit_decide)

end VG.Proof.Ecdh.AArch64.P521
