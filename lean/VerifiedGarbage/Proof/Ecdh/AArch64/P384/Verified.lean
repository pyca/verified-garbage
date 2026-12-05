module

public import VerifiedGarbage.Proof.Ecdh.AArch64.Area
public import VerifiedGarbage.Proof.P384.AArch64.Window
import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Verified
import VerifiedGarbage.Proof.Ecdh.AArch64.WithMul
import VerifiedGarbage.Proof.Ecdh.AArch64.P384.Lit
import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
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
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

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
    let scratch : Region := ⟨s.gpr .x3, 8192⟩
    s.rd = [d, peer] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ out.Disjoint d ∧
      out.Disjoint peer ∧ d.Disjoint scratch ∧ peer.Disjoint scratch ∧
      (s.gpr .x0).toNat + 48 ≤ 2 ^ 64 ∧ (s.gpr .x3).toNat + 8192 ≤ 2 ^ 64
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
  wr := [⟨0x1000, 48⟩, ⟨0x8000, 8192⟩]

theorem implies :
    ecdhAArch64.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst AArch64.abi) := by
  exact
    { pre := by
        sig_implies_pre [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64, ex]
      post := by
        intro s s' _ h
        sig_post [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64, ex]
        simp only [ecdhAArch64, ex, Spec.P384.curve] at h
        revert h
        generalize Spec.Ecdh.exchange _ _ _ = q
        rcases q with _ | z <;> exact id
      pub := by
        sig_implies_pub [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.scratchWords, AArch64.abi,
          AArch64.argRegs, ecdhAArch64, ex]
      sat := by
        sig_implies_sat [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.scratchWords, AArch64.abi,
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
open VG.Proof.Fe58.AArch64 (T M look Kp Kv)
open VG.Proof.P384.AArch64 (sl ev wv sl6 sl_w ev_w Crv Pt Fwd Bd tfwd_ok tback_ok mult_ok mul_evK evK tfW lpV stepR blw)
open VG.Spec.Weierstrass
open VG.Impl.Ecdh.AArch64 (PX PY)

/-- A slot's number. -/
theorem look_sl (base : Addr) (s : State) {n : Nat} (hn : n < 48) (h8 : n ≠ 8) : sl (look (base + 4096#64) s) n = wordsVal s.mem base (at_ n) 6 := by
  rw [sl6 _ h8]
  have h (i : Nat) (hi : i < 6) : (look (base + 4096#64) s).w (6 * n + i) = word s.mem base (at_ n + 8 * i) :=
    (look_w base s (by omega)).trans (by rw [at_]; congr 1; omega)
  have h0 : _ = word s.mem base (at_ n) := h 0 (by decide)
  rw [Nat.add_zero] at h0
  simp only [wv, wordsVal, Nat.add_assoc, Nat.reduceAdd, ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide), ← h 4 (by decide), ← h 5 (by decide), h0, Nat.mul_zero, Nat.add_zero]

/-- A number copied to slot `n`. -/
theorem cp_ok {c : Cfg} (h6 : c.n = 6) {base : Addr} {s : State} (hs : Scr s base size) {n i : Nat} (hn : n < 48) (h8 : n ≠ 8) (hi : i < 45) (ht : i ≠ TMP) :
    WP isa (.block (copy 6 (at_ n) (c.sl i))) s fun t => sl (look (base + 4096#64) t) n = sv c base s i ∧ Part (mulW c) base s t ∧
      ∀ j < 512, (j < 6 * n ∨ 6 * n + 6 ≤ j) → (look (base + 4096#64) t).w j = (look (base + 4096#64) s).w j := by
  have h := (sl9 (c := c) (by omega) hi ht).1
  rw [h6] at h
  refine WP.mono (Weierstrass.AArch64.copy_ok 6 hs (o := at_ n) (a := c.sl i) (by simp only [at_, size]; omega) (by simp only [size]; omega) (by simp only [at_]; omega) (sl_mod8 c i) (.inr (by simp only [at_]; omega))) fun t ⟨v, k, o⟩ =>
    ⟨?_, Part.of k.gpr (by decide) k.rd k.wr k.sp o.unch fun w hw => ⟨_, List.mem_cons_self .., ?_⟩, fun j hj h => look_keep o.unch hj fun w hw => ?_⟩
  · rw [look_sl _ _ hn h8, v, sv, h6]
  · rw [List.mem_singleton.mp hw]; simp only [at_]; omega
  · rw [List.mem_singleton.mp hw]; simp only [at_]; omega

/-- Slot `n`'s number copied out. -/
theorem out_ok {c : Cfg} (h6 : c.n = 6) {base : Addr} {s : State} (hs : Scr s base size) {n i : Nat} (hn : n < 48) (h8 : n ≠ 8) (hi : i ∈ [RX, RY, RZ]) :
    WP isa (.block (copy 6 (c.sl i) (at_ n))) s fun t => sv c base t i = sl (look (base + 4096#64) s) n ∧ Part (mulW c) base s t ∧ Unch base (slW c [i]) s.mem t.mem := by
  have hi' := (by decide : ∀ i ∈ [RX, RY, RZ], i < 45 ∧ i ≠ TMP) i hi
  have h := (sl9 (c := c) (by omega) hi'.1 hi'.2).1
  rw [h6] at h
  refine WP.mono (Weierstrass.AArch64.copy_ok 6 hs (o := c.sl i) (a := at_ n) (by simp only [size]; omega) (by simp only [at_, size]; omega) (sl_mod8 c i) (by simp only [at_]; omega) (.inl (by simp only [at_]; omega))) fun t ⟨v, k, o⟩ => ?_
  have u : Unch base (slW c [i]) s.mem t.mem := o.unch.mono fun w hw => by rw [List.mem_singleton.mp hw]; simp [h6]
  refine ⟨?_, Part.of k.gpr (by decide) k.rd k.wr k.sp u fun w hw => ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩, u⟩
  · rw [look_sl _ _ hn h8, ← v, sv, h6]
  · rw [List.mem_singleton.mp hw]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩))

/-! ### Values -/

/-- `R` as an element. -/
abbrev r6 (C : Curve) : Fe C := Fin.ofNat C.p (2 ^ (64 * 6))

theorem r6_inv {C : Curve} (hp : C.p % 2 = 1) : r6 C * rinv C.p (2 ^ (64 * 6)) = 1 := mul_rinv (unitMod_pow_two hp (64 * 6))

theorem fe_toM {C : Curve} (hp : C.p % 2 = 1) (v : Nat) : Fin.ofNat C.p v = toM C.p (2 ^ (64 * 6)) v * r6 C := by
  have := r6_inv hp
  rw [toM]
  generalize rinv C.p (2 ^ (64 * 6)) = r at *
  grind

theorem toM_fe {C : Curve} (hp : C.p % 2 = 1) {v : Nat} {x : Fe C} (h : Fin.ofNat C.p v = x * r6 C) : toM C.p (2 ^ (64 * 6)) v = x := by
  have := r6_inv hp
  rw [toM, h]
  generalize rinv C.p (2 ^ (64 * 6)) = r at *
  grind

theorem rep_scale {C : Curve} (hC : Law C) {X y Z s : Fe C} (hs : s ≠ 0) {Q : Point C} (h : Rep C X y Z Q) : Rep C (X * s) (y * s) (Z * s) Q := by
  cases Q with
  | infinity =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨by rw [h1]; grind, hC.mul_ne_zero h2 hs, by rw [h3]; grind⟩
  | affine a b =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨hC.mul_ne_zero h1 hs, by rw [h2]; grind, by rw [h3]; grind⟩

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

/-- What the table's slots hold, and the point's, in slots that are the same. -/
theorem fwd_w {C : Curve} {P : Point C} {f : Fe C} {m m' : M} (h : Fwd P f m) (k : ∀ n, 13 ≤ n → n < 48 → sl m' n = sl m n) : Fwd P f m' :=
  ⟨h.bd.w fun n hn _ => k n ((by decide : ∀ n ∈ VG.Proof.P384.AArch64.tV, 13 ≤ n) n hn) ((by decide : ∀ n ∈ VG.Proof.P384.AArch64.tV, n < 48) n hn), h.nz,
    h.ch.congr fun n h1 h2 => ev_w (k n (by omega) (by omega))⟩

theorem pt_w {C : Curve} {P : Point C} {m m' : M} (h : Pt P m) (k : ∀ n, 13 ≤ n → n < 16 → sl m' n = sl m n) : Pt P m' :=
  ⟨h.bd.w fun n hn _ => k n ((by decide : ∀ n ∈ [13, 14, 15], 13 ≤ n) n hn) ((by decide : ∀ n ∈ [13, 14, 15], n < 16) n hn), by
    rw [ev_w (k 13 (by decide) (by decide))]; exact h.nz, by
    rw [ev_w (k 13 (by decide) (by decide)), ev_w (k 14 (by decide) (by decide)), ev_w (k 15 (by decide) (by decide))]; exact h.e⟩

theorem Part.look {W : List (Nat × Nat)} {base : Addr} {s t : State} (u : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 4096) {n : Nat} (hn : n < 48) (h8 : n ≠ 8) :
    sl (look (base + 4096#64) t) n = sl (look (base + 4096#64) s) n :=
  sl_w h8 fun i h1 h2 => look_keep u (by omega) fun w hw => .inr (by have := hW w hw; omega)

/-- The table's sums, and the inverse of the last one's `Z`. -/
structure Tab {C : Curve} (P : Point C) (m : M) : Prop where
  pt : Pt P m
  f : ∃ f, Fwd P f m ∧ ev C.p m 12 * f = 1
  l : sl m 12 ≤ p

theorem table_ok {c : Cfg} (hc : CfgOk c) (h6 : c.n = 6) (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ 4096)
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base size) {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true)
    (lx : sv c base s PX < c.C.p) (ly : sv c base s PY < c.C.p)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) (tmv c.C c.n base s (c.sl ONEP)) P) :
    P ≠ .infinity ∧ WP isa (table c) s fun t => Part (mulW c) base s t ∧ Tab P (look (base + 4096#64) t) := by
  have h9 : c.n ≤ 9 := by omega
  have t6 (t : State) (i : Nat) : toM c.C.p (2 ^ (64 * 6)) (sv c base t i) = tmv c.C c.n base t (c.sl i) := by
    show _ = toM _ (2 ^ (64 * c.n)) (wordsVal _ _ _ c.n); rw [sv, h6]
  have fe (t : State) (i : Nat) : Fin.ofNat c.C.p (sv c base t i) = tmv c.C c.n base t (c.sl i) * r6 c.C := (fe_toM hc.p_odd _).trans (congrArg (· * r6 c.C) (t6 t i))
  have hone : tmv c.C c.n base s (c.sl ONEP) = 1 := by
    show toM _ _ (wordsVal s.mem base (c.sl ONEP) c.n) = 1
    rw [F.onep]; exact toM_one (unitMod_pow_two hc.p_odd _)
  have h1p : sv c base s ONEP < c.C.p := lt_of_eq_of_lt F.onep (Nat.mod_lt _ (by have := hc.p_ge; omega))
  rw [hone] at hrep
  have hP0 : P ≠ .infinity := fun e => H.law.one_ne_zero (hrep.z_eq_zero_iff.mpr e)
  have hR : r6 c.C ≠ 0 := fun e => H.law.one_ne_zero (by rw [← r6_inv hc.p_odd, e]; grind)
  refine ⟨hP0, ?_⟩
  rw [table]
  -- The point, then the table's sums.
  refine WP.seq (WP.block_append_iff.2 (WP.block_append_iff.2 (WP.mono (cp_ok h6 hs (n := 13) (i := ONEP) (by decide) (by decide) (by decide) (by decide)) fun s1 ⟨v1, k1, w1⟩ =>
    WP.mono (cp_ok h6 (k1.scr hs) (n := 14) (i := PX) (by decide) (by decide) (by decide) (by decide)) fun s2 ⟨v2, k2, w2⟩ => ?_)))
  refine WP.mono (cp_ok h6 ((k1.trans k2).scr hs) (n := 15) (i := PY) (by decide) (by decide) (by decide) (by decide)) fun s3 ⟨v3, k3, w3⟩ => ?_
  have q3 := (k1.trans k2).trans k3
  rw [(k1.trans k2).sv hc h9 hs (by decide) (by decide)] at v3
  rw [k1.sv hc h9 hs (by decide) (by decide)] at v2
  have v2 := (sl_w (n := 14) (by decide) fun i h1 h2 => w3 i (by omega) (by omega)).trans v2
  have v1 := (sl_w (n := 13) (by decide) fun i h1 h2 => (w3 i (by omega) (by omega)).trans (w2 i (by omega) (by omega))).trans v1
  -- `s3`'s slots.
  have b3 : Bd [13, 14, 15] (look (base + 4096#64) s3) := fun n hn _ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rw [← H.p]
    rcases hn with rfl | rfl | rfl
    · rw [v1]; exact Nat.le_of_lt h1p
    · rw [v2]; exact Nat.le_of_lt lx
    · rw [v3]; exact Nat.le_of_lt ly
  have e13 : ev c.C.p (look (base + 4096#64) s3) 13 = r6 c.C := (congrArg (Fin.ofNat c.C.p) v1).trans ((fe s ONEP).trans (by rw [hone]; grind))
  have P3 : Pt P (look (base + 4096#64) s3) := ⟨b3, by rw [e13]; exact hR, by
    cases P with
    | infinity => exact absurd rfl hP0
    | affine x y =>
      refine ⟨x, y, rfl, ?_, ?_⟩
      · rw [e13]; exact (congrArg (Fin.ofNat c.C.p) v2).trans ((fe s PX).trans (by rw [hrep.2.1]; grind))
      · rw [e13]; exact (congrArg (Fin.ofNat c.C.p) v3).trans ((fe s PY).trans (by rw [hrep.2.2]; grind))⟩
  refine WP.seq (WP.mono (near_st (W := mulW c) (V := [.v31]) (Q := fun m => Pt P m ∧ ∃ f, Fwd P f m ∧ sl m 12 < p ∧ ev c.C.p m 12 = f * r6 c.C * r6 c.C) (q3.scr hs) fun m hx hm _ => ?_)
    fun s4 ⟨⟨m, ⟨p4, f, f4, l4, e4⟩, g4⟩, k4⟩ => ?_)
  · have sm (n : Nat) (h : n < 48) (h8 : n ≠ 8) : sl m n = sl (look (base + 4096#64) s3) n := sl_w h8 fun i h1 h2 => hm i (by omega)
    have pm := pt_w P3 fun n h1 h2 => sm n (by omega) (by omega)
    refine T.mono (tfwd_ok H hP hP0 hx pm) fun m' ⟨f, a1, a2, a3, a4⟩ => ⟨⟨?_, f, a1, a2, ?_⟩, ?_, ?_⟩
    · exact pt_w pm fun n h1 h2 => sl_w (by omega) fun i h3 h4 => a4.w i (by simp only [tfW]; omega)
    · rw [a3, ev_w (sm 13 (by decide) (by decide)), e13]
    · rw [M.ln, M.ln, a4.v _ (by decide)]
    · exact (Kv.refl _ _ _ _).trans a4 (by decide) (fun _ h => h) fun j hj => by simp only [tfW] at hj; omega
  have m4 (n : Nat) (h : n < 48) (h8 : n ≠ 8) : sl (look (base + 4096#64) s4) n = sl m n := sl_w h8 fun i h1 h2 => g4 i (by omega)
  have q4 := q3.trans k4
  -- Its inversion.
  refine WP.seq (WP.mono (out_ok h6 (q4.scr hs) (n := 12) (i := RZ) (by decide) (by decide) (by simp)) fun s5 ⟨v5, k5, u5⟩ => ?_)
  have l5 : sv c base s5 RZ < c.C.p := by rw [v5, m4 12 (by decide) (by decide), H.p]; exact l4
  have t5 : tmv c.C c.n base s5 (c.sl RZ) = f * r6 c.C := by
    rw [← t6]
    exact toM_fe hc.p_odd ((congrArg (Fin.ofNat c.C.p) (v5.trans (m4 12 (by decide) (by decide)))).trans e4)
  have q5 := q4.trans k5
  have F5 := F.unch hc.n10 hs.nowrap (mulW_fixed hc h9) q5.mem
  refine WP.seq (WP.mono (pPow_ok hc.toBaseCfgOk (q5.scr hs) (modP_of hc.toBaseCfgOk F5.mp) l5) fun s6 ⟨K6, U6, l6, v6⟩ => ?_)
  have q6 := q5.trans (Part.of K6.gpr (by rw [h6]; decide) K6.rd K6.wr K6.sp U6 fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩)
  have hi : tmv c.C c.n base s6 (c.sl ACC) * (f * r6 c.C) = 1 := by
    rw [← t5]
    have h := Point.fermat_of_law H.law _ (show tmv c.C c.n base s5 (c.sl RZ) ≠ 0 from t5 ▸ H.law.mul_ne_zero f4.nz hR)
    rw [pow_eq_npow] at h
    exact ((congrArg (· * _) v6).trans (Lean.Grind.CommSemiring.mul_comm _ _)).trans h
  refine WP.mono (cp_ok h6 (q6.scr hs) (n := 12) (i := ACC) (by decide) (by decide) (by decide) (by decide)) fun s7 ⟨v7, k7, w7⟩ => ⟨q6.trans k7, ?_⟩
  have m7 (n : Nat) (h1 : 13 ≤ n) (h : n < 48) : sl (look (base + 4096#64) s7) n = sl m n :=
    ((sl_w (by omega) fun i h1 h2 => w7 i (by omega) (by omega)).trans ((Part.look U6 hw h (by omega)).trans (Part.look u5 (fun w hw => by
      rw [List.mem_singleton.mp hw]
      have := (sl9 h9 (i := RZ) (by decide) (by decide)).1
      dsimp only; omega) h (by omega)))).trans (m4 n h (by omega))
  refine ⟨pt_w p4 fun n h1 h2 => m7 n h1 (by omega), ⟨f, fwd_w f4 m7, ?_⟩, ?_⟩
  · have e : ev c.C.p (look (base + 4096#64) s7) 12 = _ := (congrArg (Fin.ofNat c.C.p) v7).trans (fe s6 ACC)
    rw [e]
    grind
  · rw [v7, ← H.p]; exact Nat.le_of_lt l6

theorem main_ok {c : Cfg} (hc : CfgOk c) (h6 : c.n = 6) (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ 4096)
    (H : Crv c.C) {base : Addr} {s : State} (hs : Scr s base size) {g : Reg → BitVec 64} (F : Fixed c base g s.mem) {P : Point c.C} (hP : onCurve c.C P = true)
    (lx : sv c base s PX < c.C.p) (ly : sv c base s PY < c.C.p)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) (tmv c.C c.n base s (c.sl ONEP)) P) :
    WP isa (multiply c) s fun t => Part (mulW c) base s t ∧ sv c base t RZ < c.C.p ∧ P ≠ .infinity ∧ ∃ X Y Z r, r ≠ 0 ∧ tmv c.C c.n base t (c.sl RX) = X * r ∧ tmv c.C c.n base t (c.sl RZ) = Z * Z * r ∧
      (1 ≤ sv c base s K → sv c base s K < c.C.n → InvJ c.C X Y Z (mul (c.C.n + evK c.C.n (sv c base s K)) P)) := by
  have h9 : c.n ≤ 9 := by omega
  obtain ⟨hP0, ht⟩ := table_ok hc h6 hw H hs F hP lx ly hrep
  rw [multiply]
  refine WP.seq (WP.mono ht fun s1 ⟨q1, t1⟩ => ?_)
  -- The scalar and the order.
  refine WP.seq (WP.block_append_iff.2 (WP.mono (cp_ok h6 (q1.scr hs) (n := 10) (i := K) (by decide) (by decide) (by decide) (by decide)) fun s2 ⟨v2, k2, w2⟩ => ?_))
  refine WP.mono (cp_ok h6 ((q1.trans k2).scr hs) (n := 11) (i := MN) (by decide) (by decide) (by decide) (by decide)) fun s3 ⟨v3, k3, w3⟩ => ?_
  have v2 := (sl_w (n := 10) (by decide) fun i h1 h2 => w3 i (by omega) (by omega)).trans v2
  rw [q1.sv hc h9 hs (by decide) (by decide)] at v2
  rw [(q1.trans k2).sv hc h9 hs (by decide) (by decide), show sv c base s MN = c.C.n from F.mn] at v3
  have q3 := (q1.trans k2).trans k3
  have m3 (n : Nat) (h1 : 12 ≤ n) (h : n < 48) : sl (look (base + 4096#64) s3) n = sl (look (base + 4096#64) s1) n :=
    sl_w (by omega) fun i h1 h2 => (w3 i (by omega) (by omega)).trans (w2 i (by omega) (by omega))
  obtain ⟨f, f1, e1⟩ := t1.f
  -- The multiplication.
  refine WP.seq (WP.mono (near_st (W := mulW c) (V := lpV) (Q := fun m => ∃ X Y Z, ev c.C.p m 0 = X ∧ ev c.C.p m 1 = Z * Z ∧ sl m 0 ≤ p ∧ sl m 1 < p ∧
      (1 ≤ sv c base s K → sv c base s K < c.C.n → InvJ c.C X Y Z (mul (c.C.n + evK c.C.n (sv c base s K)) P))) (q3.scr hs) fun m hx hm _ => ?_)
    fun s4 ⟨⟨m, ⟨X, Y, Z, x4, z4, _, l4, r4⟩, g4⟩, k4⟩ => ?_)
  · have sm (n : Nat) (h : n < 48) (h8 : n ≠ 8) : sl m n = sl (look (base + 4096#64) s3) n := sl_w h8 fun i h1 h2 => hm i (by omega)
    have s12 (n : Nat) (h1 : 12 ≤ n) (h : n < 48) := (sm n h (by omega)).trans (m3 n h1 h)
    refine T.seq (T.mono (tback_ok H hx (fwd_w f1 fun n h1 h2 => s12 n (by omega) h2) (by rw [s12 12 (by decide) (by decide)]; exact t1.l) (by rw [ev_w (s12 12 (by decide) (by decide))]; exact e1)) fun m1 ⟨t5, k5⟩ => ?_)
    have s5 (n : Nat) (h : 10 ≤ n) (h' : n < 16) (h12 : n ≠ 12) : sl m1 n = sl m n := sl_w (by omega) fun i h3 h4 => k5.w i (by simp only [tfW]; omega)
    refine T.mono (mult_ok H hP hP0 ((k5.g .x0 (by decide)).trans hx) t5 (pt_w (pt_w t1.pt fun n h1 h2 => s12 n (by omega) (by omega)) fun n h1 h2 => s5 n (by omega) h2 (by omega))
      ((s5 11 (by decide) (by decide) (by decide)).trans ((sm 11 (by decide) (by decide)).trans v3))) fun m2 h2 => ⟨?_, h2.ln1.trans (by rw [M.ln, M.ln, k5.v]), ?_⟩
    · have h := h2.r
      rw [(s5 10 (by decide) (by decide) (by decide)).trans ((sm 10 (by decide) (by decide)).trans v2)] at h
      exact h
    · exact ((Kv.refl _ _ _ _).trans (k5.kv []) (by decide) (fun _ h => absurd h List.not_mem_nil) fun j hj => by simp only [tfW] at hj; omega).trans h2.fr (by decide) (fun _ h => h) fun j hj => by simp only [blw] at hj; omega
  have m4 (n : Nat) (h : n < 48) (h8 : n ≠ 8) : sl (look (base + 4096#64) s4) n = sl m n := sl_w h8 fun i h1 h2 => g4 i (by omega)
  have q4 := q3.trans k4
  refine WP.block_append_iff.2 (WP.mono (out_ok h6 (q4.scr hs) (n := 0) (i := RX) (by decide) (by decide) (by simp)) fun s5 ⟨v5, k5, u5⟩ => ?_)
  refine WP.mono (out_ok h6 ((q4.trans k5).scr hs) (n := 1) (i := RZ) (by decide) (by decide) (by simp)) fun t ⟨vt, kt, ut⟩ => ?_
  have u5' (w : Nat × Nat) (hw : w ∈ slW c [RX]) : w.1 + w.2 ≤ 4096 := by
    rw [List.mem_singleton.mp hw]
    have := (sl9 h9 (i := RX) (by decide) (by decide)).1
    dsimp only; omega
  have vt := vt.trans ((Part.look u5 u5' (by decide) (by decide)).trans (m4 1 (by decide) (by decide)))
  have vx : sv c base t RX = sl m 0 := ((sv_unch ut hc.n10 hs.nowrap (by decide) (apart_slW (by decide))).trans v5).trans (m4 0 (by decide) (by decide))
  have t6 (i : Nat) {x : Fe c.C} {n : Nat} (h : sv c base t i = sl m n) (hx : ev c.C.p m n = x) : tmv c.C c.n base t (c.sl i) = x * rinv c.C.p (2 ^ (64 * 6)) := by
    show toM _ (2 ^ (64 * c.n)) (wordsVal _ _ _ c.n) = _
    rw [← hx, show wordsVal t.mem base (c.sl i) c.n = sl m n from h, h6, toM]
  exact ⟨(q4.trans k5).trans kt, by rw [vt, H.p]; exact l4, hP0, X, Y, Z, _, fun e => H.law.one_ne_zero (by rw [← r6_inv hc.p_odd, e]; grind), t6 RX vx x4, t6 RZ vt z4, r4⟩

theorem multiply_ok {c : Cfg} (hc : CfgOk c) (h6 : c.n = 6) (hw : ∀ w ∈ chainWc c, w.1 + w.2 ≤ 4096) (H : Crv c.C) (hK : KilledByN c.C) : MulOk c (multiply c) := by
  intro base s hs g F P hP lx ly hrep rest R h
  have h9 : c.n ≤ 9 := by omega
  refine WP.seq (WP.mono (main_ok hc h6 hw H hs F hP lx ly hrep) fun s1 ⟨k1, l1, hP0, X, Y, Z, u, hu, x1, z1, r1⟩ => ?_)
  have F1 := F.unch hc.n10 hs.nowrap (mulW_fixed hc h9) k1.mem
  refine WP.seq (WP.mono (pPow_ok hc.toBaseCfgOk (k1.scr hs) (modP_of hc.toBaseCfgOk F1.mp) l1) fun t ⟨K, U, l, v⟩ => h t ?_)
  have k := k1.trans (Part.of K.gpr (by rw [h6]; decide) K.rd K.wr K.sp U fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩)
  have e {i : Nat} (hi : i < 45) (h : i ∉ [ACC, TMP]) : sv c base t i = sv c base s1 i := sv_unch U hc.n10 hs.nowrap hi (apart_chainWc hc.toBaseCfgOk hi h)
  refine ⟨k.scr hs, F.unch hc.n10 hs.nowrap (mulW_fixed hc h9) k.mem, fun r hr => k.gpr r ((by decide : ∀ r ∈ [Reg.x26, .x27, .x28], r ∉ tcombClob 9) r hr), k.gpr _ (by decide), k.rd, k.wr, ?_,
    k.sv hc h9 hs (by decide) (by decide), ?_, l, ?_, ?_⟩
  · refine k.mem.word (fun w hw => ?_) (by have := (sl9 h9 (i := FLAG) (by decide) (by decide)).2; omega)
    have := mulW_apart hc h9 (i := FLAG) (by decide) (by decide) w hw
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

/-- The curve meets what the multiplication's proofs need. -/
theorem crv (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve) (h3 : Weierstrass.AM3 Spec.P384.curve) : Proof.P384.AArch64.Crv Spec.P384.curve :=
  ⟨hL, hO, h3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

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
  have hm : Ecdh.AArch64.MulOk p384 (P384Window.multiply p384) := Window.multiply_ok hc rfl (by decide +kernel) (crv hL hO hc.am3) hK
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
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst AArch64.abi) :=
  Verified.of_correct (ecdh_a64 hL hI hO hK) ecdh_ct implies

/-- ECDH over P-384 as it is emitted, its cleanup included
(`Impl.Ecdh.AArch64.Fn.exchangeP384`), meets its contract in constant time and
returns without secret residue. -/
theorem exchange_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed AArch64.target VG.Impl.Ecdh.AArch64.Fn.exchangeP384
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst AArch64.abi) 32 :=
  VG.AArch64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P384.exchangeApi)
    { code := exchangeP384, verified := ecdh_verified hL hI hO hK } _
    (VG.Proof.EcKey.AArch64.Scrub.exchangeOk _) (by dsimp only; lit_decide)

end VG.Proof.Ecdh.AArch64.P384
