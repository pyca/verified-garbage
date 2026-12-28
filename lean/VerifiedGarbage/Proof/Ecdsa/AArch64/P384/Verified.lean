module

public import VerifiedGarbage.Proof.Ecdh.AArch64.P384.Area
public import VerifiedGarbage.Proof.P384.AArch64.TreeMult
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.P384.HTree
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Weierstrass.JacIP
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Contract
public import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.MontModuli
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.CombCall
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Lit
meta import VerifiedGarbage.Proof.P384.Point
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneSymTaint
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.P384.Prime
meta import VerifiedGarbage.Proof.P384.Order
import VerifiedGarbage.Proof.Weierstrass.AArch64.MontModuli
import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Lit
import VerifiedGarbage.Proof.P384.Point
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombCall
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.P384.Order
import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Impl.Ecdsa.P384.AArch64

/-!
# ECDSA over P-384 on AArch64: `Verified`

P-384 is a curve the proof supports (`p384_ok`, given the inversions' soundness `InvSounds`, and `Law` for its group
law, which the registration file supplies: `Proof.P384.law` and `invSound_of_toM`), so `sign_ok` gives
the contract's postcondition; `x19`–`x25` are restored, and no instruction
writes the other callee-saved registers, `sp` or a SIMD register
(`abiPreserved_of`). Constant time by taint tracking: the only branches are on
loop counters, and every address is an argument plus a constant or a counter.
-/

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.Ecdsa.AArch64.P384

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

theorem p384_nBits : 64 * p384.n ≤ Spec.Ecdsa.nBits p384.C := by
  show 384 ≤ Spec.P384.curve.n.log2 + 1
  have : 383 ≤ Spec.P384.curve.n.log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  omega_using [this]

theorem p384_ok (hI : Weierstrass.AArch64.InvSounds) : CfgOk p384 where
  window_tmp := by decide +kernel
  window_room := by decide
  n0 := by decide
  n10 := by decide
  onG := Proof.P384.onCurve_G
  p_odd := by decide +kernel
  n_odd := by decide +kernel
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  p_ge := by decide +kernel
  n_ge := by decide +kernel
  p_lt_2n := by decide +kernel
  minv_p := by decide +kernel
  minv_n := by decide +kernel
  red_p := by decide +kernel
  red_n := by decide +kernel
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  sh := by have := p384_nBits; have : p384.n = 6 := rfl; have : p384.C.len = 48 := rfl; unfold Cfg.sh; omega_arith
  n4 := by decide
  sound_p := hI Proof.P384.p_prime
  inv_p := InvOk.ofMod (by decide +kernel) (by decide)
  inv_n := fun _ => ⟨hI Proof.P384.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  chain_n := fun h => absurd h (by decide)
  am3 := by unfold AM3; decide +kernel
  call_p := fun _ _ h => by
    have e : (Mont.callOf p384.MP').map Prod.snd = some p384.C.p := by decide +kernel
    obtain rfl : _ = _ := Option.some.inj (e.symm.trans (congrArg (Option.map Prod.snd) h))
    exact ⟨rfl, Mont.p384p_ok⟩
  call_n := fun _ _ h => by
    have e : (Mont.callOf p384.MN').map Prod.snd = some p384.C.n := by decide +kernel
    obtain rfl : _ = _ := Option.some.inj (e.symm.trans (congrArg (Option.map Prod.snd) h))
    exact ⟨rfl, Mont.p384n_ok⟩
  inv_at := .inr (by decide +kernel)
  inv_fn := fun _ => ⟨by decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide⟩
  padd := fun h => absurd rfl h
  check_fn := fun _ => ⟨by lit_decide, by lit_decide, by lit_decide⟩

theorem p384Points_ok (hI : Weierstrass.AArch64.InvSounds) : BaseCfgOk p384Points :=
  (p384_ok hI).toBaseCfgOk.withRoom (by decide +kernel)

theorem pre_of {s : State} (h : signAArch64.pre s) : Pre p384 s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, held, fit, hdw⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    ⟨by rw [h1]; simp, held, fit, hdw _ (.tail _ (.head _))⟩⟩

/-! ## `[k]G` -/

section Comb

open VG.Impl.Fe58.AArch64.Area (near)
open VG.Impl.Ecdh.AArch64.P384Window (at_)
open VG.Proof.Mont.AArch64.P384Field (p)
open VG.Proof.Fe58.AArch64 (M T Kv tR look env)
open VG.Proof.P384.AArch64 (sl wv sl_w Crv)
open VG.Proof.P384.AArch64.TreeMult (TT Hyp HT MuT vOk entW mult_ok)
open VG.Proof.Ecdh.AArch64.Area (Part near_stA)
open VG.Proof.Ecdh.AArch64.P384.Window (On cp_ok out_ok rep_scale r6 r6_inv)
open VG.Impl.Ecdsa.AArch64 (p384TreeWords treeByte treeHalf treeEntW p384Half)

/-- The comb's area: up to word 466, and two words for saved registers. -/
abbrev AG (base : Addr) : VG.Proof.P384.AArch64.TreeLook.Room := ⟨⟨base + BitVec.ofNat 64 areaG, 468, by decide, by decide⟩, show 466 ≤ 468 by decide⟩

theorem aG_on {c : Cfg} (h6 : c.n = 6) (hroom : c.room ≠ .points) (base : Addr) : On c base areaG (AG base) := ⟨rfl, by decide, size_ge6 h6 hroom, by decide⟩

theorem byteW (m : Mem) (a : Addr) {j : Nat} (hj : j < 8) :
    m (a + BitVec.ofNat 64 j) = (m.readW a 64).extractLsb' (8 * j) 8 := by
  rw [← Mem.extractLsb'_read m a (n := 8) hj]
  simp only [Mem.readW]
  rfl

theorem treeWords_length : p384TreeWords.length = 6144 := by simp [p384TreeWords]

/-- The table's byte `o`, in memory. -/
theorem treeByte_mem {s : State} {τ : Addr} (hT : TblMem s τ p384TreeWords) {o : Nat} (ho : o < 49152) :
    s.mem (τ + BitVec.ofNat 64 o) = treeByte o := by
  have hv := hT.val (o / 8) (by rw [treeWords_length]; omega)
  have e : τ + BitVec.ofNat 64 o = τ + BitVec.ofNat 64 (8 * (o / 8)) + BitVec.ofNat 64 (o % 8) := by
    rw [Offset.add_add, Nat.div_add_mod]
  rw [e, byteW s.mem _ (Nat.mod_lt _ (by decide)), hv, List.getD_eq_getElem?_getD, p384TreeWords, List.getElem?_map,
    List.getElem?_range (by omega), Option.map_some, Option.getD_some, ← byteW (fun a => treeByte a.toNat) _ (Nat.mod_lt _ (by decide))]
  show treeByte (BitVec.ofNat 64 (8 * (o / 8)) + BitVec.ofNat 64 (o % 8)).toNat = _
  congr 1
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.div_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- The tree comb's table, from the words in memory. -/
theorem tt_of {c : Cfg} (h6 : c.n = 6) (hroom : c.room ≠ .points) (hs : c.tsym = "VG_P384_TREE") (hw : c.words = some p384TreeWords) {base τ : Addr} {s : State}
    (hy : s.syms c.tsym = τ) (hT : TblMem s τ c.combWords)
    (ho : ∀ i < c.combWords.length, ∀ b < 8, size c ≤ ofs base (τ + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    TT (AG base) (env (AG base) s) ((env (AG base) s).sy "VG_P384_TREE") treeHalf := by
  rw [Cfg.combWords, hw, Option.getD_some] at hT ho
  rw [treeWords_length] at ho
  have hr := hT.rd
  rw [treeWords_length] at hr
  have hτ : (env (AG base) s).sy "VG_P384_TREE" = τ := by
    show s.syms "VG_P384_TREE" = _
    rw [← hs, hy]
  rw [hτ]
  have out {u : Nat} (hu : u < 49152) : 8 * 468 ≤ ofs (AG base).base (τ + BitVec.ofNat 64 u) := by
    have := ho (u / 8) (by omega) (u % 8) (by omega)
    rw [Offset.add_add, Nat.div_add_mod] at this
    generalize τ + BitVec.ofNat 64 u = x at *
    have hz := size_ge6 h6 hroom
    simp only [ofs, areaG] at this ⊢
    rw [VG.Proof.Ecdh.AArch64.Area.sub_sub]
    generalize x - base = y at *
    bv_omega
  refine VG.Proof.P384.AArch64.TreeMult.TT.of_bytes ⟨fun o ho => ?_, fun o ho => out ho⟩ fun cc hc k hk x hx => ?_
  · exact VG.CallLay.inRegions_sub hr (by omega) (by decide)
  · have ho : 128 * (96 * cc + k) + x < 49152 := by omega
    show (if _ then _ else _) = _
    refine (ite_eq_right (Nat.not_lt.2 (out ho))).trans ?_
    rw [treeByte_mem hT ho, treeByte, show (128 * (96 * cc + k) + x) / 12288 = cc by omega,
      show (128 * (96 * cc + k) + x) % 128 = x by omega, show (128 * (96 * cc + k) + x) / 128 % 96 = k by omega]
    rfl

theorem clob6 : ∀ r ∈ tcombClob 9, r ∈ tcombClob 6 := by decide +kernel

/-- The SIMD registers the tree comb writes. -/
abbrev tV : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24,
  .v25, .v26, .v28, .v29, .v30, .v31]

theorem vOk_tV (z : VReg) (hz : z ∉ tV) : vOk z = false := by
  cases z <;> simp_all [vOk, VG.Proof.P384.AArch64.TreeLook.wg]

theorem stepR_tR : ∀ r ∈ VG.Proof.P384.AArch64.stepR, r ∈ tR := by decide

/-- The comb computes `[k]G`. -/
theorem combTree_ok {c : Cfg} (hc : BaseCfgOk c) (h6 : c.n = 6) (hroom : c.room ≠ .points) (H : Crv c.C) (hs : c.tsym = "VG_P384_TREE")
    (hw : c.words = some p384TreeWords) {P : Point c.C} (hh : Hyp c.C P treeHalf) : CombCorrect c c.combPlain := by
  intro base k τ s hsc hm hf ⟨hk, _⟩
  have h7 := hc.n10
  have hA := aG_on (c := c) h6 hroom base
  let W : List (Nat × Nat) := (areaG, 8 * 468) :: slW c [RX, RY, RZ]
  have hW : (areaG, 8 * 468) ∈ W := List.mem_cons_self ..
  have hR : ∀ i ∈ [RX, RY, RZ], (c.sl i, 8 * c.n) ∈ W := fun i hi =>
    List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n)) hi)
  have cover : ∀ w ∈ W, ∃ w' ∈ combPW c, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · refine ⟨(bitsAt c.n 0, size c - bitsAt c.n 0), List.mem_append_right _ (List.mem_cons_self ..), ?_⟩
      have := size_ge6 h6 hroom
      rw [bitsAt_eq, h6]
      show 2224 ≤ 2240 ∧ 2240 + 3744 ≤ 2224 + (size c - 2224)
      omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      refine ⟨(c.sl i, 8 * c.n), List.mem_append_left _ (List.mem_append_left _ ?_), Nat.le_refl _, Nat.le_refl _⟩
      rw [tcombW_eq]
      refine List.mem_append_left _ (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n)) ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      grind
  unfold Cfg.combPlain
  -- The scalar and the order.
  refine WP.seq (WP.block_append_iff.2 (WP.mono_syms (cp_ok (W := [(areaG, 8 * 468)]) h6 hA hsc (n := 10) (i := K) (show 6 * 10 + 6 ≤ 468 by decide) (by decide) (by decide) (by decide) (List.mem_singleton_self _)) fun s1 ⟨v1, k1, w1⟩ y1 =>
    WP.mono_syms (cp_ok (W := [(areaG, 8 * 468)]) h6 hA (k1.scr hsc) (n := 11) (i := MN) (show 6 * 11 + 6 ≤ 468 by decide) (by decide) (by decide) (by decide) (List.mem_singleton_self _)) fun s2 ⟨_, k2, w2⟩ y2 => ?_))
  have v1 := ((sl_w (n := 10) (by decide) fun i h1 h2 => w2 _ (show _ < 468 by omega) (by omega)).trans v1).trans hk
  have q2 := k1.trans k2
  have t2 := tt_of h6 hroom hs hw (s := s2) (by rw [y2, y1]; exact hf.tsym) (TblMem.of_unch hf.tbl (by rw [q2.rd, q2.wr]) q2.mem (fun w hw => by rw [List.mem_singleton.mp hw]; exact size_ge6 h6 hroom) hf.out) hf.out
  have q2 := q2.mono fun w hw => List.mem_singleton.mp hw ▸ hW
  -- The multiplication.
  refine WP.seq (WP.mono (near_stA (W := W) (V := tV) (Q := fun m => (∀ n < 3, sl m n < p) ∧ (1 ≤ k → k < c.C.n → Rep c.C (Proof.P384.AArch64.ev c.C.p m 0) (Proof.P384.AArch64.ev c.C.p m 1) (Proof.P384.AArch64.ev c.C.p m 2) (mul k (G c.C))))
      (A := (AG base).toArea) rfl (q2.scr hsc) (w := 466) (show 466 + 1 < 468 by decide) (B := 466) (Nat.le_refl _) (fun m hx hm he => ?_) hW (by decide) (size_ge6 h6 hroom))
    fun s3 ⟨⟨m, ⟨l3, r3⟩, g3⟩, k3⟩ => ?_)
  · have e (n : Nat) (h : n < 48) (h8 : n ≠ 8) : sl m n = sl (look (AG base) s2) n := sl_w h8 fun i h1 h2 => hm i (by omega)
    refine T.mono (mult_ok H hh hx (by rw [he]; exact t2)) fun m' h => ⟨⟨h.lt, ?_⟩, h.ln1, ?_⟩
    · have := h.r
      rw [(e 10 (by decide) (by decide)).trans v1] at this
      exact this
    · exact ⟨fun r hr => h.fg r fun h' => hr (stepR_tR r h'), fun z hz => h.fv z (vOk_tV z hz), fun i hi => h.fw i (by omega)⟩
  have q3 := q2.trans k3
  have g3 (n : Nat) (hn : n < 3) : sl (look (AG base) s3) n = sl m n := sl_w (by omega) fun i h1 h2 => g3 _ (by omega)
  -- The coordinates.
  have up {s t : State} {i n : Nat} (hi : i ∈ [RX, RY, RZ]) (hn : n < 3) (u : Unch base (slW c [i]) s.mem t.mem) : sl (look (AG base) t) n = sl (look (AG base) s) n :=
    VG.Proof.Ecdh.AArch64.P384.Window.Part.look hA u 0 (fun w hw => by
      have h := (by decide : ∀ i ∈ [RX, RY, RZ], i < 45 ∧ i ≠ TMP) i hi
      rw [List.mem_singleton.mp hw]
      have := VG.Proof.Ecdh.AArch64.Area.sl_last (c := c) h.1 h.2
      rw [h6] at this
      show c.sl i + 8 * c.n ≤ 2240
      omega) (Nat.zero_le _) (show 6 * n + 6 ≤ 468 by omega) (by omega)
  refine WP.block_append_iff.2 (WP.mono (out_ok h6 hA (q3.scr hsc) (n := 0) (i := RX) (by decide) (by decide) (by simp) (hR _ (by simp))) fun s4 ⟨v4, k4, u4⟩ => ?_)
  refine WP.block_append_iff.2 (WP.mono (out_ok h6 hA ((q3.trans k4).scr hsc) (n := 1) (i := RY) (by decide) (by decide) (by simp) (hR _ (by simp))) fun s5 ⟨v5, k5, u5⟩ => ?_)
  refine WP.mono (out_ok h6 hA (((q3.trans k4).trans k5).scr hsc) (n := 2) (i := RZ) (by decide) (by decide) (by simp) (hR _ (by simp))) fun t ⟨v6, k6, u6⟩ => ?_
  have q := ((q3.trans k4).trans k5).trans k6
  have eX : sv c base t RX = sl m 0 :=
    ((sv_unch u6 h7 hsc.nowrap (by decide) (apart_slW (by decide))).trans (sv_unch u5 h7 hsc.nowrap (by decide) (apart_slW (by decide)))).trans (v4.trans (g3 0 (by decide)))
  have eY : sv c base t RY = sl m 1 := (sv_unch u6 h7 hsc.nowrap (by decide) (apart_slW (by decide))).trans (v5.trans ((up (by simp) (by decide) u4).trans (g3 1 (by decide))))
  have eZ : sv c base t RZ = sl m 2 := v6.trans ((up (by simp) (by decide) u5).trans ((up (by simp) (by decide) u4).trans (g3 2 (by decide))))
  refine ⟨⟨fun r hr => q.gpr r fun h => hr (by show r ∈ tcombClob c.n; rw [h6]; exact clob6 r h), q.rd, q.wr, q.sp⟩, q.mem.cover cover, hm.unch (q.mem.cover cover) (apart_combP h7 (i := MP) (by decide) (by decide)) hsc.nowrap, fun x hx => ?_, fun h1 h2 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [H.p]
    rcases hx with rfl | rfl | rfl
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq eX) (l3 0 (by decide))
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq eY) (l3 1 (by decide))
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq eZ) (l3 2 (by decide))
  · have t6 {i n : Nat} (h : sv c base t i = sl m n) : tmv c.C c.n base t (c.sl i) = Proof.P384.AArch64.ev c.C.p m n * rinv c.C.p (2 ^ (64 * 6)) := by
      show toM _ (2 ^ (64 * c.n)) (Ecdsa.AArch64.sv c base t i) = _
      rw [h, h6]; rfl
    show Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY)) (tmv c.C c.n base t (c.sl RZ)) _
    rw [t6 eX, t6 eY, t6 eZ]
    exact rep_scale H.law (fun e => H.law.one_ne_zero (by rw [← r6_inv hc.p_odd, e]; grind)) (r3 h1 h2)

/-- Twice a half. -/
theorem two_halfG {C : Curve} (hh : 2 * ((C.p + 1) / 2) = C.p + 1) (a : Nat) :
    (2 : Fe C) * Fin.ofNat C.p (a * ((C.p + 1) / 2) % C.p) = Fin.ofNat C.p a := by
  rw [show (2 : Fe C) = Fin.ofNat C.p 2 from rfl, ← VG.Proof.P384.AArch64.fm]
  refine Fin.ext ?_
  show 2 * (a * ((C.p + 1) / 2) % C.p) % C.p = a % C.p
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm 2 a, Nat.mul_assoc, hh, Nat.mul_add, Nat.mul_one,
    Nat.add_comm, Nat.add_mul_mod_self_right]

theorem two_half (a : Nat) : (2 : Fe Spec.P384.curve) * Fin.ofNat Spec.P384.curve.p (p384Half a) = Fin.ofNat Spec.P384.curve.p a :=
  two_halfG (by decide +kernel) a

/-- What the multiplication needs of P-384 and its table. -/
theorem hy_of (hL : Law Spec.P384.curve) : ∃ P, Hyp Spec.P384.curve P treeHalf := by
  have hT := Proof.P384.htreeOk hL
  refine ⟨ptN Spec.P384.curve Proof.P384.hcombP, ?_⟩
  have S := HSafe.of_prime hL hT.onP hT.dbl hT.ord (by unfold AM3; decide) Proof.P384.n_prime (by decide) (J := 1) (w := 1) (st := 1) (by decide)
  refine ⟨⟨hL, hT.onP, hT.dbl, S.nG, S.n0, S.cop, S.odd⟩, hT.ord, rfl, ⟨fun cc hc x hx => ?_, fun cc hc x hx => ?_⟩⟩
  · have hp : Spec.P384.curve.p = p := by decide +kernel
    exact ⟨hp ▸ Nat.mod_lt _ (by decide), hp ▸ Nat.mod_lt _ (by decide)⟩
  · rw [hT.entry cc hc x hx]
    show _ = Point.affine (2 * Fin.ofNat _ (p384Half (combAt Impl.P384.htree cc x).1))
      (2 * Fin.ofNat _ (p384Half (combAt Impl.P384.htree cc x).2))
    rw [two_half, two_half]
    rfl

theorem combP384_correct (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) (hI : Weierstrass.AArch64.InvSounds) :
    CombCorrect p384 combP384 := by
  have hc := p384_ok hI
  have H := VG.Proof.Ecdh.AArch64.P384.Window.crv hL hO hc.am3
  show CombCorrect p384 p384.combPlain
  exact combTree_ok hc.toBaseCfgOk rfl (fun h => nomatch h) H rfl rfl (hy_of hL).choose_spec

end Comb

/-- A call of `vg_p384_comb` does what the comb does (`combCorrect_call`). -/
theorem gMulP384_correct (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) (hI : Weierstrass.AArch64.InvSounds) :
    CombCorrect p384 gMulP384 :=
  combCorrect_call (comb := combP384) (combP384_correct hL hO hI) (by lit_decide)

theorem sign_a64 (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) (hI : Weierstrass.AArch64.InvSounds) (s : State)
    (hs : signAArch64.pre s) :
    ∃ t s', Exec isa signP384 s t s' ∧ abiPreserved s s' ∧ signAArch64.post s s' := by
  -- In steps: elaborated in one term, the unifier would compare P-384's
  -- terms before the literals' facts are known.
  have hv : signP384.allInstrs keepsV = true := by lit_decide
  have ht : abiK (.seq p384.middle (.seq p384.nPow p384.scalar)) = true := by lit_decide
  obtain ⟨t, s', he, hu, hsv, hpost⟩ := signWith_keep (p384_ok hI).toBaseCfgOk hL _ (gMulP384_correct hL hO hI) (pre_of hs) (keeps_of ht)
  exact ⟨t, s', he, abiPreserved_of_kept he hv hu hsv, hpost⟩

theorem sign_ct : ConstantTime isa signAArch64.pre signAArch64.pub signP384 :=
  VG.Taint.constantTime (A := taintLS [p384.tsym]) (LaneTaint.ofRegs [.x0, .x1, .x2, .x3, .x4])
    (fun _ _ _ _ ⟨h0, h1, h2, h3, h4, hsp, hsy⟩ => LaneSymTaint.agree_ofRegs ⟨⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4⟩, fun n hn => by
      simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩) (by taint_decide)

end VG.Proof.Ecdsa.AArch64.P384
