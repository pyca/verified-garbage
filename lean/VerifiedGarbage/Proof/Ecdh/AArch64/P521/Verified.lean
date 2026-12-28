module

public import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Area
public import VerifiedGarbage.Proof.Weierstrass.PointFacts
public import VerifiedGarbage.Proof.Mont.AArch64.P521
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Ecdh.AArch64.Main
public import VerifiedGarbage.Proof.Ecdh.AArch64.WithMul
public import VerifiedGarbage.Proof.Fe58.AArch64.Det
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
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
import VerifiedGarbage.Proof.Framework.AArch64.GoEntry
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local
import VerifiedGarbage.Proof.Framework.GetElem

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
    (hk : (instrs (table c 16 666)).all (fun i => !vclobbers i .v25) = true)
    (H : Crv c.C) {A : Area} {D : Prog isa} (hD : DblOk c.C A D) {Ad : Prog isa} (hAd : MaddOk c.C A Ad) {base : Addr} {s : State} (hs : Scr s base size) (hA : A.base = base + 4096#64) (hAn : 666 + 2 < A.n) (hz : Scr s base (4096 + 8 * A.n))
    {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) (tmv c.C c.n base s (c.sl ONEP)) P) :
    WP isa (multiply c D Ad) s fun t => Part (mulWN c A.n) base s t ∧ sv c base t RZ < c.C.p ∧ ∃ X Y Z, tmv c.C c.n base t (c.sl RX) = X ∧ tmv c.C c.n base t (c.sl RZ) = Z * Z ∧
      (1 ≤ sv c base s K → sv c base s K < c.C.n → P ≠ .infinity ∧ InvJ c.C X Y Z (mul (OddWin.oddK c.C.n (sv c base s K)) P)) := by
  have hone : tmv c.C c.n base s (c.sl ONEP) = 1 := by
    show toM _ _ (wordsVal s.mem base (c.sl ONEP) c.n) = 1
    rw [F.onep]; exact toM_one (unitMod_pow_two hc.p_odd _)
  rw [hone] at hrep
  have hP0 : P ≠ .infinity := fun e => H.law.one_ne_zero (hrep.z_eq_zero_iff.mpr e)
  have hj := InvJ.of_rep01 hrep (.inl rfl)
  have t9 (t : State) (i : Nat) : toM c.C.p (2 ^ (64 * 9)) (sv c base t i) = tmv c.C c.n base t (c.sl i) := by
    show _ = toM _ (2 ^ (64 * c.n)) (wordsVal _ _ _ c.n); rw [sv, h9]
  have hW : (4096, 8 * A.n) ∈ mulWN c A.n := List.mem_append_left _ (List.mem_cons_self ..)
  have hL : 2 ≤ 16 ∧ 16 ≤ 16 := by decide
  have hLn : 9 * (26 + 3 * 16) ≤ A.n := by omega
  have hb : 666 ≤ A.n := by omega
  rw [multiply]
  refine WP.seq (WP.mono (tableF_ok hc h9 hp hw hk H hs hA hz hLn hAn F hP hP0 hj) fun s6 ⟨q6, w, f, hi, v6, t3⟩ => ?_)
  -- The scalar and the order.
  refine WP.seq (WP.block_append_iff.2 (WP.mono (cp_okA (W := mulWN c A.n) h9 (q6.scr hs) hA (n := 18) (i := K) (by decide) (by decide) (by decide) hW) fun s7 ⟨v7, k7, w7⟩ => ?_))
  refine WP.mono (cp_okA (W := mulWN c A.n) h9 ((q6.trans k7).scr hs) hA (n := 19) (i := MN) (by decide) (by decide) (by decide) hW) fun s8 ⟨v8, k8, w8⟩ => ?_
  have v7 := (sl_w (n := 18) (o := 18) fun i hi => w8 _ (by omega) (by omega)).trans v7
  rw [q6.svN hc (Nat.le_of_eq h9) hs (by decide) (by decide)] at v7
  rw [(q6.trans k7).svN hc (Nat.le_of_eq h9) hs (by decide) (by decide), show sv c base s MN = c.C.n from F.mn] at v8
  have q8 := (q6.trans k7).trans k8
  have g8 (n : Nat) (h : n < 74) (h1 : n ≠ 18) (h2 : n ≠ 19) : Sm (look A s8) n (look A s6) n := fun i hi => (w8 _ (by omega) (by omega)).trans (w7 _ (by omega) (by omega))
  have v6 := (g8 16 (by decide) (by decide) (by decide)).wv.trans v6
  have t8 := t3.sm (by decide) fun n h1 h2 => g8 n h2 (by omega) (by omega)
  -- The multiplication.
  have z8 : Scr s8 base (4096 + 8 * A.n) := ⟨(q8.gpr _ (by decide)).trans hz.x0, by rw [q8.wr]; exact hz.wr, hz.nowrap, hz.enc⟩
  refine WP.seq (WP.mono (near_stAW (W := mulWN c A.n) (V := lpW) (B := fun j => j < 666 ∨ 672 ≤ j) (Q := fun m => ∃ X Y Z, Two c.C m 16 X ∧ Two c.C m 18 (Z * Z) ∧ (1 ≤ sv c base s K → sv c base s K < c.C.n → InvJ c.C X Y Z (mul (OddWin.oddK c.C.n (sv c base s K)) P))) (q8.scr hs) hA z8 hAn (fun j hj => by omega) (fun m hx hm _ => ?_) hW)
    fun s9 ⟨⟨⟨m, ⟨X, Y, Z, x9, z9, r9⟩, g9⟩, k9⟩, _⟩ => ?_)
  · have s8 (n : Nat) (h : n < 74) : Sm m n (look A s8) n := fun i hi => hm _ (by omega)
    have t8 := t8.sm (by decide) fun n _ h => s8 n h
    refine T.seq (T.mono (tbackL_ok H hL hLn hx (w := w) ((s8 16 (by decide)).wv.trans v6) hi t8.c t8.tb t8.e) fun m1 ⟨t1, l1, k1⟩ => T.mono (mult_ok H hD hAd hP hP0 hb t1 ?_) fun m2 h2 => ⟨?_, h2.ln1.trans l1, ?_⟩)
    · exact ((sl_w (k1.sm fun i hi => by simp only [tW]; omega)).trans (sl_w (s8 19 (by decide)))).trans v8
    · have h := h2.r
      rw [((sl_w (k1.sm fun i hi => by simp only [tW]; omega)).trans (sl_w (s8 18 (by decide)))).trans v7] at h
      exact h
    · exact ((Kv.refl _ _ _ _).trans k1 (fun _ h => h) (by decide) fun j hj => by simp only [tW] at hj; omega).trans h2.fr (fun _ h => h) (fun _ h => h) fun j hj => by simp only [mlW] at hj; omega
  have x9 := x9.sm (m' := look A s9) (fun i hi => g9 _ (by omega)) (fun i hi => g9 _ (by omega))
  have z9 := z9.sm (m' := look A s9) (fun i hi => g9 _ (by omega)) (fun i hi => g9 _ (by omega))
  have q9 := q8.trans k9
  refine WP.block_append_iff.2 (WP.mono (two_okA (W := mulWN c A.n) h9 H hp (q9.scr hs) hA (by decide) (by simp) x9 (by simp [mulWN])) fun s10 ⟨⟨_, v10⟩, k10, u10⟩ => ?_)
  have hR := (sl9 (Nat.le_of_eq h9) (i := RX) (by decide) (by decide)).2
  have g10 (n : Nat) (h : n < 56) : Sm (look A s10) n (look A s9) n := fun i hi => look_keepA hA u10 (by omega) fun w hw => by
    rw [List.mem_singleton.mp hw]; exact .inr (by dsimp only; omega)
  refine WP.mono (two_okA (W := mulWN c A.n) h9 H hp ((q9.trans k10).scr hs) hA (by decide) (by simp) (z9.sm (g10 _ (by decide)) (g10 _ (by decide))) (by simp [mulWN])) fun t ⟨⟨lt, vt⟩, kt, ut⟩ =>
    ⟨(q9.trans k10).trans kt, lt, X, Y, Z, ?_, vt, fun h1 h2 => ⟨hP0, r9 h1 h2⟩⟩
  refine Eq.trans ?_ v10
  show toM _ _ (sv c base t RX) = toM _ _ (sv c base s10 RX)
  have e : sv c base t RX = sv c base s10 RX := sv_unch ut hc.n10 hs.nowrap (by decide) (apart_slW (by decide))
  rw [e]

/-- What the multiplication leaves for the inversion of its `Z`. -/
structure Mulled (c : Cfg) (base : Addr) (P : Point c.C) (s t : State) : Prop where
  part : Part (mulWN c 1536) base s t
  rz_lt : sv c base t RZ < c.C.p
  q : ∃ X Y Z, tmv c.C c.n base t (c.sl RX) = X ∧ tmv c.C c.n base t (c.sl RZ) = Z * Z ∧
    (1 ≤ sv c base s K → sv c base s K < c.C.n → P ≠ .infinity ∧ InvJ c.C X Y Z (mul (OddWin.oddK c.C.n (sv c base s K)) P))

theorem multiply_ok {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ 4096 ∨ 4096 + 8 * 117 ≤ w.1 ∧ w.1 + w.2 ≤ 4096 + 8 * 234)
    (hk : (instrs (table c 16 666)).all (fun i => !vclobbers i .v25) = true)
    (H : Crv c.C) {D : Prog isa} (hD : ∀ A : Area, A.n = 1536 → DblOk c.C A D) {Ad : Prog isa}
    (hAd : ∀ A : Area, A.n = 1536 → MaddOk c.C A Ad) {base : Addr} {s : State} (hs : Scr s base size) (hz : Scr s base 16384)
    {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) (tmv c.C c.n base s (c.sl ONEP)) P) :
    WP isa (multiply c D Ad) s (Mulled c base P s) := by
  obtain ⟨A, hA, hAn⟩ : ∃ A : Area, A.base = base + 4096#64 ∧ A.n = 1536 := ⟨⟨base + 4096#64, 1536, by decide, by decide⟩, rfl, rfl⟩
  have hz : Scr s base (4096 + 8 * A.n) := by rw [hAn]; exact hz
  refine WP.mono (main_ok hc h9 hp hw hk H (hD A hAn) (hAd A hAn) hs hA (by omega) hz F hP hrep) fun s1 ⟨k, l, q⟩ => ⟨?_, l, q⟩
  rw [hAn] at k
  exact k

/-- The inversion after it. -/
theorem invert_ok {c : Cfg} (hc : CfgOk c) (h9 : c.n = 9) (H : Crv c.C) (hK : KilledByN c.C) {base : Addr} {s s1 : State} (hs : Scr s base size)
    {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true) (h : Mulled c base P s s1) :
    WP isa c.pPow s1 (MulPost c base g P (sv c base s K) s) := by
  obtain ⟨k1, l1, X, Y, Z, x1, z1, r1⟩ := h
  have F1 := F.unch hc.n10 hs.nowrap (mulWN_fixed hc (Nat.le_of_eq h9) 1536) k1.mem
  refine WP.mono (pPow_ok hc.toBaseCfgOk (k1.scr hs) (modP_of hc.toBaseCfgOk F1.mp) l1) fun t ⟨K, U, l, v⟩ => ?_
  have k := k1.trans (Part.of K.gpr (by rw [h9]; decide) K.rd K.wr K.sp U fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩)
  have e {i : Nat} (hi : i < 45) (h : i ∉ [ACC, TMP]) : sv c base t i = sv c base s1 i := sv_unch U hc.n10 hs.nowrap hi (apart_chainWc hc.toBaseCfgOk hi h)
  refine ⟨k.scr hs, F.unch hc.n10 hs.nowrap (mulWN_fixed hc (Nat.le_of_eq h9) 1536) k.mem, fun r hr => k.gpr r ((by decide : ∀ r ∈ [Reg.x26, .x27, .x28], r ∉ tcombClob 9) r hr), k.gpr _ (by decide), k.rd, k.wr, ?_,
    k.svN hc (Nat.le_of_eq h9) hs (by decide) (by decide), ?_, l, ?_, ?_⟩
  · refine k.mem.word (fun w hw => ?_) (by have := (sl9 (Nat.le_of_eq h9) (i := FLAG) (by decide) (by decide)).2; omega)
    have := mulWN_apart (N := 1536) hc (Nat.le_of_eq h9) (i := FLAG) (by decide) (by decide) w hw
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

/-! ## The code before the multiplication and after it runs as a function (`part`) -/

section
open VG.Proof.Fe58.AArch64.Joint (Around partIn partIn_around partOut partOut_around partOut_gpr part_ok)
variable {c : Cfg} {s t u : State} {Z : List Nat}

theorem around_pre (a : Around s t) (h : EPreX c Z s) : EPreX c Z t := by
  have e0 := a.gpr .x0 (by decide) (by decide)
  have e1 := a.gpr .x1 (by decide) (by decide)
  have e2 := a.gpr .x2 (by decide) (by decide)
  have e3 := a.gpr .x3 (by decide) (by decide)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  constructor <;> simpa only [a.rd, a.wr, e0, e1, e2, e3]

/-- The end, for the function's caller. -/
theorem around_fin (a : Around s t) (h : EFin c t u) : EFin c s u := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r hr => (h1 r hr).trans (a.gpr r (by revert r; decide) (by revert r; decide)),
    fun r hr => (h2 r hr).trans (a.gpr r (by revert r; decide) (by revert r; decide)), ?_⟩
  have e0 := a.gpr .x0 (by decide) (by decide)
  have e1 := a.gpr .x1 (by decide) (by decide)
  have e2 := a.gpr .x2 (by decide) (by decide)
  unfold EPost at h3 ⊢
  simpa only [dk, a.mem, e0, e1, e2] using h3

theorem around_mid (a : Around s t) {g : Reg → BitVec 64} {P : Point c.C} (h : EMid c Z t u g P) : EMid c Z s (partOut u) g P := by
  have e3 := a.gpr .x3 (by decide) (by decide)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [e3] at h1 h2 h3 h5 h6 h7 h8
  have o := partOut_gpr u
  refine ⟨⟨(o _).trans h1.x0, h1.wr, h1.nowrap, h1.enc⟩, fun z hz => ⟨(o _).trans (h2 z hz).x0, (h2 z hz).wr, (h2 z hz).nowrap, (h2 z hz).enc⟩,
    h3, h4, h5, h6, h7, fun v m => WP.mono (h8 v ?_) fun _ => around_fin a⟩
  exact { m with extra := fun r hr => (m.extra r hr).trans (o r), x20 := m.x20.trans (o _) }

theorem around_mulled (a : Around t u) {base : Addr} {P : Point c.C} (h : Mulled c base P s t) : Mulled c base P s u := by
  obtain ⟨p, l, q⟩ := h
  have e (i : Nat) : sv c base u i = sv c base t i := by show wordsVal u.mem _ _ _ = _; rw [a.mem]
  have e' (i : Nat) : tmv c.C c.n base u (c.sl i) = tmv c.C c.n base t (c.sl i) := by show toM _ _ (wordsVal u.mem _ _ _) = _; rw [a.mem]
  refine ⟨⟨fun r hr => (a.gpr r ?_ ?_).trans (p.gpr r hr), a.rd.trans p.rd, a.wr.trans p.wr, a.sp.trans p.sp, a.mem ▸ p.mem⟩, (e _).symm ▸ l, ?_⟩
  · rintro rfl; exact hr (by decide)
  · rintro rfl; exact hr (by decide)
  · rw [e', e']; exact q

end

end VG.Proof.Ecdh.AArch64.P521.Window

/-!
# ECDH over P-521 on AArch64: `Verified`

P-521 is a curve the proof supports (`p521_ok`, given the inversions' soundness `InvSounds`, and `Law` for its group
law, which the registration file supplies: `Proof.P521.law` and `invSound_of_toM`), so `exchange_ok`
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

/-- The state the proof runs from: `vg_ecdh_p521`'s working space as 8 KiB, which the exchange uses, and as
16 KiB, which the multiplication's table extends into. -/
abbrev nw (s : State) : State :=
  s.withRegions s.rd [⟨s.gpr .x0, 66⟩, ⟨s.gpr .x3, 8192⟩, ⟨s.gpr .x3, 16384⟩]

theorem preX_of {s : State} (h : ecdhAArch64W.pre s) : EPreX p521 [16384] (nw s) := by
  obtain ⟨h1, -, h3, -, -, h6, h7, h8, h9⟩ := h
  have hs : Region.Sub ⟨s.gpr .x3, 8192⟩ ⟨s.gpr .x3, 16384⟩ := Region.sub_prefix (by decide)
  exact ⟨h1, rfl, h3.sub_right hs, h6.sub_right hs, h7.sub_right hs, h8,
    show (s.gpr .x3).toNat + 8192 ≤ 2 ^ 64 by omega,
    fun z hz => by rw [List.mem_singleton.mp hz]; exact h9, fun z hz => by rw [List.mem_singleton.mp hz]; decide⟩

theorem post_of {s s' : State} (h : EPost p521 s s') : ecdhAArch64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhAArch64]
  revert h
  generalize hq : ex s.mem (s.gpr .x1) (s.gpr .x2) = q
  rw [show Spec.Ecdh.exchange p521.C (dk p521 s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .x2) (1 + 2 * p521.C.len)) = ex s.mem (s.gpr .x1) (s.gpr .x2) from rfl, hq]
  rcases q with _ | z <;> exact id

theorem front_v21 : (instrs (Impl.Ecdh.AArch64.Cfg.exchangeFront p521)).all (fun i => !vclobbers i .v21) = true := by
  rw [← Code.allInstrs_eq]; lit_decide

theorem last_v21 : (instrs (.seq p521.pPow (Impl.Ecdh.AArch64.Cfg.middle p521))).all (fun i => !vclobbers i .v21) = true := by
  rw [← Code.allInstrs_eq]; lit_decide

/-- The exchange computes the specification. -/
theorem exchange_ok (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hK : Weierstrass.KilledByN Spec.P521.curve) {D Ad : Prog isa}
    (hD : Fe58.AArch64.Crv Spec.P521.curve → ∀ A : Fe58.AArch64.Area, A.n = 1536 → Fe58.AArch64.DblOk Spec.P521.curve A D)
    (hAd : Fe58.AArch64.Crv Spec.P521.curve → ∀ A : Fe58.AArch64.Area, A.n = 1536 → Fe58.AArch64.MaddOk Spec.P521.curve A Ad)
    (hmc : CallsKeep (Impl.Ecdh.AArch64.Cfg.middle p521)) (hmu : KeepsUntouched (Impl.Ecdh.AArch64.Cfg.middle p521))
    {s : State} (hs : EPreX p521 [16384] s) : WP isa (P521Window.exchange D Ad) s (EFin p521 s) := by
  have hc := p521_ok hI
  have H := crv hL hO hc.am3
  have a := Fe58.AArch64.Joint.partIn_around s
  refine WP.seq (WP.mono (Fe58.AArch64.Joint.part_ok front_v21 (Q := fun t => ∃ g P, EMid p521 [16384] s t g P)
    (WP.mono (exchangeFront_ok (c := p521) hc hL (by decide +kernel) hmc hmu (Window.around_pre a hs)) fun u ⟨g, P, h⟩ =>
      ⟨g, P, Window.around_mid a h⟩)) fun s1 ⟨g, P, h⟩ => ?_)
  refine WP.seq (WP.mono (Window.multiply_ok hc rfl (by decide +kernel) (by decide +kernel) Window.table_v25 H (hD H) (hAd H) h.scr
    (h.z _ (List.mem_singleton_self _)) h.fixed h.onC h.rep) fun s2 m => ?_)
  refine Fe58.AArch64.Joint.part_ok last_v21 (WP.seq (WP.mono (Window.invert_ok hc rfl H hK h.scr h.fixed h.onC
    (Window.around_mulled (Fe58.AArch64.Joint.partIn_around s2) m)) fun t p => WP.mono (h.fin t p) fun u ⟨e1, e2, e3⟩ => ?_))
  have o := Fe58.AArch64.Joint.partOut_gpr u
  refine ⟨fun r hr => (o r).trans (e1 r hr), fun r hr => (o r).trans (e2 r hr), ?_⟩
  unfold EPost at e3 ⊢
  rw [o]
  exact e3

/-- The exchange, with its multiplication's doublings by `D` and mixed additions by `Ad`, which keeps `v8`–`v15` (`hv`). -/
theorem ecdh_with (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hK : Weierstrass.KilledByN Spec.P521.curve) {D Ad : Prog isa}
    (hD : Fe58.AArch64.Crv Spec.P521.curve → ∀ A : Fe58.AArch64.Area, A.n = 1536 → Fe58.AArch64.DblOk Spec.P521.curve A D)
    (hAd : Fe58.AArch64.Crv Spec.P521.curve → ∀ A : Fe58.AArch64.Area, A.n = 1536 → Fe58.AArch64.MaddOk Spec.P521.curve A Ad)
    (hnf : (P521Window.exchange D Ad).noFrames = true)
    (hmc : CallsKeep (Impl.Ecdh.AArch64.Cfg.middle p521)) (hmu : KeepsUntouched (Impl.Ecdh.AArch64.Cfg.middle p521))
    (hv : ∀ {s t s'}, Exec isa (P521Window.exchange D Ad) s t s' →
      ∀ r ∈ preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64)
    (s : State) (hs : ecdhAArch64W.pre s) :
    ∃ t s', Exec isa (P521Window.exchange D Ad) s t s' ∧ abiPreserved s s' ∧ ecdhAArch64W.post s s' := by
  have hc := p521_ok hI
  obtain ⟨hrd, hwr, hrest⟩ := hs
  have hcv : Covers [⟨s.gpr .x0, 66⟩, ⟨s.gpr .x3, 8192⟩, ⟨s.gpr .x3, 16384⟩] s.wr := by
    rw [hwr]
    refine Covers.cons (Covers.of_mem (by simp)) (Covers.cons ?_ (Covers.of_mem (by simp)))
    exact Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨⟨s.gpr .x3, 16384⟩, by simp, 0, by simp, show 0 + 8192 ≤ 16384 by decide⟩
  obtain ⟨t, s', he, hsv, hun, hpost⟩ := regionModel.wp_narrow (s := s) (r := s.rd)
    (w := [⟨s.gpr .x0, 66⟩, ⟨s.gpr .x3, 8192⟩, ⟨s.gpr .x3, 16384⟩])
    (Q := EFin p521 s)
    (exchange_ok hL hI hO hK hD hAd hmc hmu (preX_of ⟨hrd, hwr, hrest⟩))
    ((Covers.refl _).append hcv) hcv hnf (.inr callsKeepMem) fun _ _ _ _ _ _ hp => hp
  refine ⟨t, s', he, ⟨fun r hr => ?_, Exec.sp he, hv he⟩, post_of hpost⟩
  by_cases h : r ∈ untouched
  · exact hun r h
  · exact hsv r (by revert h; revert r; decide)

theorem ecdh_a64 (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds) (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve)
    (s : State) (hs : ecdhAArch64W.pre s) : ∃ t s', Exec isa exchangeP521 s t s' ∧ abiPreserved s s' ∧ ecdhAArch64W.post s s' := by
  -- In steps: elaborated in one term, the unifier would compare P-521's
  -- terms before the literals' facts are known.
  have hv : exchangeP521.allInstrs keepsV = true := by lit_decide
  have hmc : CallsKeep (Impl.Ecdh.AArch64.Cfg.middle p521) :=
    callsKeep_ofK (c := Impl.Ecdh.AArch64.Cfg.middle p521) (by lit_decide)
  have hmu : KeepsUntouched (Impl.Ecdh.AArch64.Cfg.middle p521) :=
    keepsUntouched_ofK (c := Impl.Ecdh.AArch64.Cfg.middle p521) (by lit_decide)
  have hnf : exchangeP521.noFrames = true := by lit_decide
  exact ecdh_with hL hI hO hK (fun H _ _ => VG.Proof.Fe58.AArch64.dbl1_dok H) (fun H _ _ => VG.Proof.Fe58.AArch64.maddF_mok H) hnf hmc hmu (fun he => Exec.preservedV he hv) s hs

theorem ecdh_ct : ConstantTime isa ecdhAArch64W.pre ecdhAArch64W.pub exchangeP521 :=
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
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi 0 Spec.Ecdh.P521.wideScratchWords) :=
  Verified.of_correct (ecdh_a64 hL hI hO hK) ecdh_ct impliesW

/-- `exchange_scrubbed`, before the function is put in its frame. -/
theorem exchange_scrubbed.body (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeP521.body
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi 0 Spec.Ecdh.P521.wideScratchWords) 32 :=
  VG.AArch64.Scrub.verifiedScrubbedAllC (api := Spec.Ecdh.P521.exchangeWideApi)
    { code := exchangeP521, verified := ecdh_verified hL hI hO hK } _
    (VG.Proof.EcKey.AArch64.Scrub.exchangeOk _ Spec.Ecdh.P521.wideScratchWords) (by dsimp only; lit_decide)

/-- ECDH over P-521 as it is emitted, its cleanup included
(`Impl.Ecdh.AArch64.Fn.exchangeP521`), meets its contract in constant time and
returns without secret residue. -/
theorem exchange_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeP521
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi (16 * 3 + 16) Spec.Ecdh.P521.wideScratchWords) 32 :=
  AArch64.framed_recorded (d := 3) (K := fun n => Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi n Spec.Ecdh.P521.wideScratchWords)
    .abi .abi (Proof.EcKey.exchange_local Spec.EcKey.P521.inst Spec.Ecdh.P521.wideScratchWords _)
    (exchange_scrubbed.body hL hI hO hK) (by lit_decide) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `exchange_scrubbed`, for the function as Go's. -/
theorem exchange_scrubbed.go (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeP521.go
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi (0 + 16 * 3 + 48) Spec.Ecdh.P521.wideScratchWords) 32 :=
  AArch64.goCalls_verified (d := 3) (K := fun n => Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst AArch64.abi n Spec.Ecdh.P521.wideScratchWords)
    .abi .abi (Proof.EcKey.exchange_local Spec.EcKey.P521.inst _ AArch64.abi) (ecdh_verified hL hI hO hK)
    (VG.Proof.EcKey.AArch64.Scrub.exchangeOkW _ 48 (by decide) Spec.Ecdh.P521.wideScratchWords) (by decide) (by lit_decide) (by decide) (Nat.le_refl _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.Ecdh.AArch64.P521
