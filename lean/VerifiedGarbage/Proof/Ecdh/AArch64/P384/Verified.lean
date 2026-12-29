module

public import VerifiedGarbage.Proof.Ecdh.AArch64.P384.Area
public import VerifiedGarbage.Proof.P384.AArch64.Window
import VerifiedGarbage.Proof.Ecdh.AArch64.P384.Lit
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Ecdh.AArch64.WithMul
public import VerifiedGarbage.Impl.Ecdh.P384.AArch64
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneCaller
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Verified
meta import VerifiedGarbage.Proof.Ecdh.AArch64.P384.Lit
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
meta import VerifiedGarbage.Impl.Ecdh.P384.AArch64
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.EcKey.P384
public import VerifiedGarbage.Spec.Ecdh.Generic
public import VerifiedGarbage.Proof.EcKey.AArch64.Scrub
public import VerifiedGarbage.Spec.Ecdh.P384
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
import VerifiedGarbage.Proof.Framework.AArch64.GoEntry
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local
import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.EcKey.Local
import VerifiedGarbage.Proof.Framework.GetElem

/-! ### `Ecdh.AArch64.P384.Contract`, which only this module used -/

section

/-!
# ECDH over P-384 on AArch64: the contract the proof is written against

The facts of `Spec.Ecdh.P384.exchangeApi`'s contract for AArch64, by name:
`vg_ecdh_p384(out = x0, d = x1, peer = x2, scratch = x3)`, the result in
`w0`.
-/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.P384

open VG VG.AArch64 Spec.Weierstrass Spec.EcKey

/-- The shared secret of the private key at `d` and the public key at
`peer`, as the specification computes it. -/
abbrev ex (m : Mem) (d peer : Addr) : Option (List Byte) :=
  Spec.Ecdh.exchange Spec.P384.curve (ofBytes (bytesAt m d 48)) (bytesAt m peer 97)

def ecdhAArch64 : Contract AArch64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .x0, 48⟩
    let d : Region := ⟨s.gpr .x1, 48⟩
    let peer : Region := ⟨s.gpr .x2, 97⟩
    let scratch : Region := ⟨s.gpr .x3, 5984⟩
    s.rd = [d, peer] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ out.Disjoint d ∧
      out.Disjoint peer ∧ d.Disjoint scratch ∧ peer.Disjoint scratch ∧
      (s.gpr .x0).toNat + 48 ≤ 2 ^ 64 ∧ (s.gpr .x3).toNat + 5984 ≤ 2 ^ 64
  post s s' :=
    match ex s.mem (s.gpr .x1) (s.gpr .x2) with
    | some z => (s'.gpr .x0).setWidth 32 = 1 ∧ bytesAt s'.mem (s.gpr .x0) 48 = z
    | none => (s'.gpr .x0).setWidth 32 = 0 ∧ bytesAt s'.mem (s.gpr .x0) 48 = List.replicate 48 0
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
    s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.sp = s₂.sp

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x3000 | .x3 => 0x8000 | _ => 0
  sp := 0x20000
  mem _ := 0
  rd := [⟨0x2000, 48⟩, ⟨0x3000, 97⟩]
  wr := [⟨0x1000, 48⟩, ⟨0x8000, 5984⟩]

theorem implies :
    ecdhAArch64.Implies (Spec.Ecdh.Instance.exchangeContract (words := Spec.EcKey.P384.compactScratchWords) Spec.EcKey.P384.inst AArch64.abi) := by
  exact
    { pre := by
        sig_implies_pre [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.P384.compactScratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64, ex]
      post := by
        intro s s' _ h
        sig_post [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.P384.compactScratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64, ex]
        simp only [ecdhAArch64, ex, Spec.P384.curve] at h
        revert h
        generalize Spec.Ecdh.exchange _ _ _ = q
        rcases q with _ | z <;> exact id
      pub := by
        sig_implies_pub [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.P384.compactScratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64, ex]
      sat := by
        sig_implies_sat [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.P384.compactScratchWords, AArch64.abi,
          AArch64.argRegs, satState] [satState] using satState }

end VG.Proof.Ecdh.AArch64.P384

end

end

/-! ## `[k]P` -/

section

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.Ecdh.AArch64.P384.Window

open VG VG.AArch64
open VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdh.AArch64.P384Window
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64.Area
open VG.Proof.Mont.AArch64.P384Field (p)
open VG.Proof.Fe58.AArch64 (T M Area look Kp Kv)
open VG.Proof.P384.AArch64 (sl ev wv sl6 sl_w ev_w Crv Pt Bd tableF_ok tFW mult_ok mul_evK evK tfWW lpV lpW stepR blw)
open VG.Spec.Weierstrass
open VG.Impl.Ecdh.AArch64 (PX PY)

/-- The result's `x`, for a valid scalar. -/
theorem odd_rep {C : Curve} (H : Crv C) (hK : KilledByN C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) {X Y Z : Fe C} {k : Nat} (h1 : 1 ≤ k) (hk : k < C.n)
    (h : InvJ C X Y Z (mul (C.n + evK C.n k) P)) : ∃ y, Rep C X y (Z * Z) (mul k P) := by
  have h0 : mul k P ≠ .infinity := fun e => absurd (Nat.le_of_dvd h1 (H.ord P hP hP0 k e)) (by omega)
  rw [mul_evK H.law hP (hK P hP) hk] at h
  split at h
  · refine (rep_x H.law h fun e => h0 ?_).elim fun _ h => rep_neg h
    revert e
    cases mul k P with
    | infinity => exact fun _ => rfl
    | affine => exact fun e => nomatch e
  · exact rep_x H.law h h0

/-! ### The multiplication -/

/-- The area: 66 slots, and two words for saved registers. -/
abbrev AK (base : Addr) : Area := ⟨base + BitVec.ofNat 64 areaK, 398, by decide, by decide⟩

theorem aK_on {c : Cfg} (hz : areaK + 8 * 398 ≤ size c) (base : Addr) : On c base areaK (AK base) := ⟨rfl, by decide, hz, by decide⟩

theorem main_ok {c : Cfg} (hc : CfgOk c) (h6 : c.n = 6) (hz : areaK + 8 * 398 ≤ size c)
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base (size c)) {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true)
    (lx : sv c base s PX < c.C.p) (ly : sv c base s PY < c.C.p)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) (tmv c.C c.n base s (c.sl ONEP)) P) :
    WP isa (multiply c) s fun t => Part (mulWN c 398 areaK) base s t ∧ sv c base t RZ < c.C.p ∧ P ≠ .infinity ∧ ∃ X Y Z r, r ≠ 0 ∧ tmv c.C c.n base t (c.sl RX) = X * r ∧ tmv c.C c.n base t (c.sl RZ) = Z * Z * r ∧
      (1 ≤ sv c base s K → sv c base s K < c.C.n → InvJ c.C X Y Z (mul (c.C.n + evK c.C.n (sv c base s K)) P)) := by
  have h9 : c.n ≤ 9 := by omega
  have ho : 64 + 360 * c.n ≤ areaK := by rw [h6]; decide
  have hA := aK_on hz base
  obtain ⟨hP0, ht⟩ := point_ok hc h6 hA H hs F lx ly hrep
  rw [multiply]
  refine WP.seq (WP.mono ht fun s1 ⟨q1, t1, _⟩ => ?_)
  -- The scalar and the order.
  refine WP.seq (WP.block_append_iff.2 (WP.mono (cp_ok (W := mulWN c 398 areaK) h6 hA (q1.scr hs) (n := 64) (i := K) (show 6 * 64 + 6 ≤ 398 by decide) (by decide) (by decide) (by decide)) fun s2 ⟨v2, k2, w2⟩ => ?_))
  refine WP.mono (cp_ok (W := mulWN c 398 areaK) h6 hA ((q1.trans k2).scr hs) (n := 65) (i := MN) (show 6 * 65 + 6 ≤ 398 by decide) (by decide) (by decide) (by decide)) fun s3 ⟨v3, k3, w3⟩ => ?_
  have v2 := (sl_w (n := 64) (by decide) fun i h1 h2 => w3 i (show i < 398 by omega) (by omega)).trans v2
  rw [q1.svN hc h9 hs (by decide) (by decide)] at v2
  rw [(q1.trans k2).svN hc h9 hs (by decide) (by decide), show sv c base s MN = c.C.n from F.mn] at v3
  have q3 := (q1.trans k2).trans k3
  have m3 (n : Nat) (h1 : 12 ≤ n) (h : n < 64) : sl (look (AK base) s3) n = sl (look (AK base) s1) n :=
    sl_w (by omega) fun i h1 h2 => (w3 i (show i < 398 by omega) (by omega)).trans (w2 i (show i < 398 by omega) (by omega))
  -- The table and the multiplication.
  refine WP.seq (WP.mono (near_stA (W := mulWN c 398 areaK) (B := 396) (V := lpV) (Q := fun m => ∃ X Y Z, ev c.C.p m 0 = X ∧ ev c.C.p m 1 = Z * Z ∧ sl m 0 ≤ p ∧ sl m 1 < p ∧
      (1 ≤ sv c base s K → sv c base s K < c.C.n → InvJ c.C X Y Z (mul (c.C.n + evK c.C.n (sv c base s K)) P))) hA.at_ (q3.scr hs) (show 396 + 1 < 398 by decide) (Nat.le_refl _) (fun m hx hm _ => ?_) (by simp [mulWN]) (by decide) hz)
    fun s4 ⟨⟨m, ⟨X, Y, Z, x4, z4, _, l4, r4⟩, g4⟩, k4⟩ => ?_)
  · have sm (n : Nat) (h : n < 66) (h8 : n ≠ 8) : sl m n = sl (look (AK base) s3) n := sl_w h8 fun i h1 h2 => hm i (by omega)
    refine T.seq (T.mono (tableF_ok H (show 384 ≤ 398 by decide) hP hP0 hx (pt_w t1 fun n h1 h2 => (sm n (by omega) (by omega)).trans (m3 n (by omega) (by omega)))) fun m1 ⟨t5, l5, n5, k5⟩ => ?_)
    have s5 (n : Nat) (h : 64 ≤ n) (h' : n < 66) : sl m1 n = sl m n := sl_w (by omega) fun i h3 h4 => k5.w i (by simp only [tFW]; omega)
    refine T.mono (mult_ok H (show 6 * 66 ≤ 398 by decide) hP hP0 ((k5.g .x0 (by decide)).trans hx) t5 ⟨l5, rfl, n5⟩
      ((s5 65 (by decide) (by decide)).trans ((sm 65 (by decide) (by decide)).trans v3))) fun m2 h2 => ⟨?_, h2.ln1.trans (by rw [M.ln, M.ln, k5.v _ (by decide)]), ?_⟩
    · have h := h2.r
      rw [(s5 64 (by decide) (by decide)).trans ((sm 64 (by decide) (by decide)).trans v2)] at h
      exact h
    · exact ((Kv.refl _ VG.Proof.P384.AArch64.lpV _ _).trans k5 (by decide) (by decide) fun j hj => by simp only [tFW] at hj; omega).trans h2.fr (by decide) (fun _ h => h) fun j hj => by simp only [lpW] at hj; omega
  have m4 (n : Nat) (h : n < 48) (h8 : n ≠ 8) : sl (look (AK base) s4) n = sl m n := sl_w h8 fun i h1 h2 => g4 i (by omega)
  have q4 := q3.trans k4
  refine WP.block_append_iff.2 (WP.mono (out_ok (W := mulWN c 398 areaK) h6 hA (q4.scr hs) (n := 0) (i := RX) (by decide) (by decide) (by simp)) fun s5 ⟨v5, k5, u5⟩ => ?_)
  refine WP.mono (out_ok (W := mulWN c 398 areaK) h6 hA ((q4.trans k5).scr hs) (n := 1) (i := RZ) (by decide) (by decide) (by simp)) fun t ⟨vt, kt, ut⟩ => ?_
  have u5' (w : Nat × Nat) (hw : w ∈ slW c [RX]) : w.1 + w.2 ≤ areaK + 48 * 0 := by
    rw [List.mem_singleton.mp hw]
    have := sl_last (c := c) (i := RX) (by decide) (by decide)
    dsimp only; omega
  have vt := vt.trans ((Part.look hA u5 0 u5' (by decide) (show 6 * 1 + 6 ≤ 398 by decide) (by decide)).trans (m4 1 (by decide) (by decide)))
  have vx : sv c base t RX = sl m 0 := ((sv_unch ut hc.n10 hs.nowrap (by decide) (apart_slW (by decide))).trans v5).trans (m4 0 (by decide) (by decide))
  have t6 (i : Nat) {x : Fe c.C} {n : Nat} (h : sv c base t i = sl m n) (hx : ev c.C.p m n = x) : tmv c.C c.n base t (c.sl i) = x * rinv c.C.p (2 ^ (64 * 6)) := by
    show toM _ (2 ^ (64 * c.n)) (wordsVal _ _ _ c.n) = _
    rw [← hx, show wordsVal t.mem base (c.sl i) c.n = sl m n from h, h6, toM]
  exact ⟨(q4.trans k5).trans kt, by rw [vt, H.p]; exact l4, hP0, X, Y, Z, _, fun e => H.law.one_ne_zero (by rw [← r6_inv hc.p_odd, e]; grind), t6 RX vx x4, t6 RZ vt z4, r4⟩

theorem multiply_ok {c : Cfg} (hc : CfgOk c) (h6 : c.n = 6) (hz : areaK + 8 * 398 ≤ size c) (H : Crv c.C) (hK : KilledByN c.C) : MulOk c (multiply c) := by
  intro base s hs g F P hP lx ly hrep rest R h
  have h9 : c.n ≤ 9 := by omega
  have ho : 64 + 360 * c.n ≤ areaK := by rw [h6]; decide
  refine WP.seq (WP.mono (main_ok hc h6 hz H hs F hP lx ly hrep) fun s1 ⟨k1, l1, hP0, X, Y, Z, u, hu, x1, z1, r1⟩ => ?_)
  have F1 := F.unch hc.n10 hs.nowrap (mulWN_fixed hc 398) k1.mem
  refine WP.seq (WP.mono (pPow_ok hc.toBaseCfgOk (k1.scr hs) (modP_of hc.toPointCfgOk F1.mp) l1) fun t ⟨K, U, l, v⟩ => h t ?_)
  have k := k1.trans (Part.of K.gpr (by rw [h6]; decide) K.rd K.wr K.sp U fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩)
  have e {i : Nat} (hi : i < 45) (h : i ∉ [ACC, TMP]) : sv c base t i = sv c base s1 i := sv_unch U hc.n10 hs.nowrap hi (apart_chainWc hc.toBaseCfgOk hi h)
  refine ⟨k.scr hs, F.unch hc.n10 hs.nowrap (mulWN_fixed hc 398) k.mem, fun r hr => k.gpr r ((by decide : ∀ r ∈ [Reg.x26, .x27, .x28], r ∉ tcombClob 9) r hr), k.gpr _ (by decide), k.rd, k.wr, ?_,
    k.svN hc h9 hs (by decide) (by decide), ?_, l, ?_, ?_⟩
  · refine k.mem.word (fun w hw => ?_) (by have := (sl9 h9 (i := FLAG) (by decide) (by decide)).2; omega)
    have := mulWN_apart hc h9 (N := 398) (i := FLAG) (by decide) (by decide) ho w hw
    omega
  · by_cases hk : 1 ≤ sv c base s Impl.Ecdsa.AArch64.K ∧ sv c base s Impl.Ecdsa.AArch64.K < c.C.n
    · obtain ⟨y, h2⟩ := odd_rep H hK hP hP0 hk.1 hk.2 (r1 hk.1 hk.2)
      have h2 := rep_scale H.law hu h2
      rw [← x1, ← z1] at h2
      refine ⟨y * u, fun _ _ => ?_⟩
      show Rep _ (toM _ _ (Ecdsa.AArch64.sv c base t RX)) _ (toM _ _ (Ecdsa.AArch64.sv c base t RZ)) _
      rw [e (by decide) (by decide), e (by decide) (by decide)]
      exact h2
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  · refine v.trans (congrArg (toM _ _ · ^ _) (e (i := RZ) (by decide) (by decide)).symm)
  · exact lt_of_eq_of_lt (e (i := RZ) (by decide) (by decide)) l1

end VG.Proof.Ecdh.AArch64.P384.Window

end

end

/-! ## `Verified` -/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.P384

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdh.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64.P384

theorem pre_of {s : State} (h : ecdhAArch64.pre s) : EPre p384 s := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h6, h7, h8, h9⟩

theorem post_of {s s' : State} (h : EPost p384 s s') : ecdhAArch64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhAArch64]
  revert h
  generalize hq : ex s.mem (s.gpr .x1) (s.gpr .x2) = q
  rw [show Spec.Ecdh.exchange p384.C (dk p384 s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .x2) (1 + 2 * p384.C.len)) = ex s.mem (s.gpr .x1) (s.gpr .x2) from rfl, hq]
  rcases q with _ | z <;> exact id

theorem ecdh_a64 (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.AArch64.InvSounds) (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve)
    (s : State) (hs : ecdhAArch64.pre s) : ∃ t s', Exec isa exchangeP384 s t s' ∧ abiPreserved s s' ∧ ecdhAArch64.post s s' := by
  -- In steps: elaborated in one term, the unifier would compare P-384's
  -- terms before the literals' facts are known.
  have hv : exchangeP384.allInstrs keepsV = true := by lit_decide
  have hmc : CallsKeep (Impl.Ecdh.AArch64.Cfg.middle p384) :=
    callsKeep_ofK (c := Impl.Ecdh.AArch64.Cfg.middle p384) (by lit_decide)
  have hmu : KeepsUntouched (Impl.Ecdh.AArch64.Cfg.middle p384) :=
    keepsUntouched_ofK (c := Impl.Ecdh.AArch64.Cfg.middle p384) (by lit_decide)
  have hc := p384_ok hI
  have hm : Ecdh.AArch64.MulOk p384 (P384Window.multiply p384) := Window.multiply_ok hc rfl (by decide) (Window.crv hL hO hc.am3) hK
  obtain ⟨t, s', he, hsv, hun, hpost⟩ := exchangeWith_ok' (c := p384) hc hL hm (by decide +kernel) hmc hmu (pre_of hs)
  refine ⟨t, s', he, ⟨fun r hr => ?_, Exec.sp he, Exec.preservedV he hv⟩, post_of hpost⟩
  by_cases h : r ∈ untouched
  · exact hun r h
  · exact hsv r (by revert h; revert r; decide)

theorem ecdh_ct : ConstantTime isa ecdhAArch64.pre ecdhAArch64.pub exchangeP384 :=
  LaneTaint.constantTime (Taint.ofRegs [.x0, .x1, .x2, .x3])
    (fun _ _ _ _ ⟨h0, h1, h2, h3, hsp⟩ => ⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3⟩) (by taint_decide)

theorem ecdh_verified (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    Verified AArch64.target exchangeP384
      (Spec.Ecdh.Instance.exchangeContract (words := Spec.EcKey.P384.compactScratchWords) Spec.EcKey.P384.inst AArch64.abi) :=
  Verified.of_correct (ecdh_a64 hL hI hO hK) ecdh_ct implies

/-- `exchange_scrubbed`, before the function is put in its frame. -/
theorem exchange_scrubbed.body (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeP384.body
      (Spec.Ecdh.Instance.exchangeContract (words := Spec.EcKey.P384.compactScratchWords) Spec.EcKey.P384.inst AArch64.abi) 32 :=
  VG.AArch64.Scrub.verifiedScrubbedAllC (api := Spec.Ecdh.P384.exchangeApi Spec.EcKey.P384.compactScratchWords)
    { code := exchangeP384, verified := ecdh_verified hL hI hO hK } _
    (VG.Proof.EcKey.AArch64.Scrub.exchangeOk _ Spec.EcKey.P384.compactScratchWords) (by dsimp only; lit_decide)

/-- ECDH over P-384 as it is emitted, its cleanup included
(`Impl.Ecdh.AArch64.Fn.exchangeP384`), meets its contract in constant time and
returns without secret residue. -/
theorem exchange_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeP384
      (Spec.Ecdh.Instance.exchangeContract (words := Spec.EcKey.P384.compactScratchWords) Spec.EcKey.P384.inst AArch64.abi (16 * 1 + 16)) 32 :=
  AArch64.framed_recorded (d := 1) (K := fun n => Spec.Ecdh.Instance.exchangeContract (words := Spec.EcKey.P384.compactScratchWords) Spec.EcKey.P384.inst AArch64.abi n)
    .abi .abi (Proof.EcKey.exchange_local Spec.EcKey.P384.inst _ AArch64.abi)
    (exchange_scrubbed.body hL hI hO hK) (by lit_decide) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `exchange_scrubbed`, for the function as Go's. -/
theorem exchange_scrubbed.go (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeP384.go
      (Spec.Ecdh.Instance.exchangeContract (words := Spec.EcKey.P384.compactScratchWords) Spec.EcKey.P384.inst AArch64.abi (0 + 16 * 1 + 48)) 32 :=
  AArch64.goCalls_verified (d := 1) (K := fun n => Spec.Ecdh.Instance.exchangeContract (words := Spec.EcKey.P384.compactScratchWords) Spec.EcKey.P384.inst AArch64.abi n)
    .abi .abi (Proof.EcKey.exchange_local Spec.EcKey.P384.inst _ AArch64.abi) (ecdh_verified hL hI hO hK)
    (VG.Proof.EcKey.AArch64.Scrub.exchangeOkW _ 16 (by decide) Spec.EcKey.P384.compactScratchWords) (by decide) (by lit_decide) (by decide) (Nat.le_refl _)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.Ecdh.AArch64.P384
