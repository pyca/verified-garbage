module

public import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Area
public import VerifiedGarbage.Proof.Fe58.AArch64.P521Comb
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.P521.HTree
import VerifiedGarbage.Proof.P521.TreeTerms
import VerifiedGarbage.Proof.Weierstrass.JacIP
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.HambCheck
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Proof.Ecdsa.AArch64.P521.Contract
import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.MontModuli
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.CombCall
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.P521.Lit
meta import VerifiedGarbage.Proof.P521.Point
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneSymTaint
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.P521.Prime
public import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
meta import VerifiedGarbage.Proof.P521.Order

/-!
# ECDSA over P-521 on AArch64: `Verified`

P-521 is a curve the proof supports (`p521_ok`, given the inversions' soundness `InvSounds`, and `Law` for its group
law, which the registration file supplies: `Proof.P521.law` and `invSound_of_toM`), so `sign_ok` gives
the contract's postcondition; `x19`–`x25` are restored, and no instruction
writes the other callee-saved registers, `sp` or a SIMD register
(`abiPreserved_of`). Constant time by taint tracking: the only branches are on
loop counters, and every address is an argument plus a constant or a counter.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.P521

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

theorem p521_nBits : Spec.Ecdsa.nBits p521.C = 521 := by
  show Spec.P521.curve.n.log2 + 1 = 521
  have h1 : 520 ≤ Spec.P521.curve.n.log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h2 : Spec.P521.curve.n.log2 < 521 :=
    (Nat.log2_lt (by decide +kernel)).mpr (by decide +kernel)
  omega_using [h1, h2]

/-- A hash of `66` bytes drops its last 7 bits. -/
theorem p521_sh : p521.sh = 7 := by
  unfold Cfg.sh
  rw [p521_nBits]
  rfl

theorem p521_ok (hI : Weierstrass.AArch64.InvSounds) : CfgOk p521 where
  window_tmp := by decide +kernel
  window_room := by decide
  n0 := by decide
  n10 := by decide
  onG := Proof.P521.onCurve_G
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
  sh := by rw [p521_sh]; decide
  n4 := by decide
  sound_p := hI (by exact Proof.P521.p_prime)
  inv_p := InvOk.ofMod (by decide +kernel) (by decide +kernel)
  inv_n := fun _ => ⟨hI Proof.P521.n_prime, InvOk.ofMod (by decide +kernel) (by decide +kernel)⟩
  chain_n := fun h => absurd h (by decide)
  am3 := by unfold AM3; decide +kernel
  call_p := fun _ _ h => by
    have e : (Mont.callOf p521.MP').map Prod.snd = some p521.C.p := by decide +kernel
    obtain rfl : _ = _ := Option.some.inj (e.symm.trans (congrArg (Option.map Prod.snd) h))
    exact ⟨rfl, Mont.p521p_ok⟩
  call_n := fun _ _ h => by
    have e : (Mont.callOf p521.MN').map Prod.snd = some p521.C.n := by decide +kernel
    obtain rfl : _ = _ := Option.some.inj (e.symm.trans (congrArg (Option.map Prod.snd) h))
    exact ⟨rfl, Mont.p521n_ok⟩
  inv_at := .inr (by decide +kernel)
  inv_fn := fun _ => ⟨by decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide⟩
  padd := fun h => absurd rfl h
  check_fn := fun _ => ⟨by lit_decide, by lit_decide, by lit_decide⟩

theorem p521Compact_nBits : Spec.Ecdsa.nBits p521Compact.C = 521 := by
  rw [show p521Compact.C = p521.C from rfl]; exact p521_nBits

theorem p521Compact_sh : p521Compact.sh = 7 := by
  unfold Cfg.sh
  rw [p521Compact_nBits]
  rfl

theorem p521Compact_ok (hI : Weierstrass.AArch64.InvSounds) : BaseCfgOk p521Compact :=
  (p521_ok hI).toBaseCfgOk.withRoom (by decide +kernel)

theorem p521Points_ok (hI : Weierstrass.AArch64.InvSounds) : PointCfgOk p521Points :=
  (p521_ok hI).toPointCfgOk.withRoom _

theorem pre_of {s : State} (h : signAArch64.pre s) : Pre p521Compact s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, held, fit, hdw⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    ⟨by rw [h1]; simp, held, fit, hdw _ (.tail _ (.head _))⟩⟩

/-! ## `[k]G` -/

section Comb

open VG.Impl.Fe58.AArch64.Area (at_ near)
open VG.Proof.Fe58.AArch64 (Wide Crv Two M T num num_congr sumN Kv tR look env Env)
open VG.Proof.Fe58.AArch64.Comb (Tbs Tg tau tw Mu mult_ok muV Hy)

open VG.Proof.Ecdh.AArch64.Area (Part near_stA look_keepA sl_last)
open VG.Proof.Ecdh.AArch64.P521.Window (InWork cp_okA two_okA r576 sl_w)

/-- Word `i < 18` of entry `e` of table `j` of the limbs: limb `i` of its `x`, then of its `y`. -/
theorem limbWords_getD {j e i : Nat} (hj : j < 4) (he : e < 64) (hi : i < 18) :
    Impl.Ecdsa.AArch64.p521LimbWords.getD (j * (64 * 18) + e * 18 + i) 0 =
      if i < 9 then BitVec.ofNat 64 ((p521Half (combAt Impl.P521.htree j e).1 >>> (58 * i)) % 2 ^ 58)
      else BitVec.ofNat 64 ((p521Half (combAt Impl.P521.htree j e).2 >>> (58 * (i - 9))) % 2 ^ 58) := by
  have hrow : ∀ t ∈ Impl.P521.htree, (t.flatMap fun (x, y) => limbs58 (p521Half x) ++ limbs58 (p521Half y)).length = 64 * 18 := fun t ht => by
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem ht
    have := p521_tbl_lenH j' (by rw [p521_tbl_len] at hj'; exact hj')
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at this
    rw [Proof.Weierstrass.length_flatMap_uniform _ 18 _ fun xy _ => by
      rw [List.length_append, limbs58_length, limbs58_length], this]
  unfold Impl.Ecdsa.AArch64.p521LimbWords
  rw [Nat.add_assoc, Proof.Weierstrass.getD_flatMap_uniform _ (64 * 18) 0 _ [] hrow j (by rw [p521_tbl_len]; exact hj) _ (by omega),
    Proof.Weierstrass.getD_flatMap_uniform _ 18 0 _ (0, 0) (fun xy _ => by rw [List.length_append, limbs58_length, limbs58_length]) e
      (by rw [p521_tbl_lenH j hj]; exact he) i hi]
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < 9
  · rw [List.getElem?_append_left (by rw [limbs58_length]; exact h)]
    simp [h, combAt, limbs58]
  · rw [List.getElem?_append_right (by rw [limbs58_length]; omega), limbs58_length]
    simp [h, combAt, limbs58, show i - 9 < 9 by omega]

/-- A number below `2^(58 k)` from its first `k` limbs. -/
theorem limbs_sum (x : Nat) : ∀ k, sumN (fun i => (x >>> (58 * i)) % 2 ^ 58 * (2 ^ 58) ^ i) k = x % 2 ^ (58 * k)
  | 0 => by simp [sumN, Nat.mod_one]
  | k + 1 => by
    rw [sumN, limbs_sum x k, Nat.shiftRight_eq_div_pow, show 58 * (k + 1) = 58 * k + 58 by omega, Nat.pow_add, Nat.mod_mul,
      ← Nat.pow_mul, Nat.mul_comm (x / 2 ^ (58 * k) % 2 ^ 58)]

theorem num_limbs {x : Nat} (hx : x < 2 ^ 522) : num (fun i => (x >>> (58 * i)) % 2 ^ 58) = x := by
  rw [num, limbs_sum x 9, show 58 * 9 = 522 from rfl]
  exact Nat.mod_eq_of_lt hx

theorem half_lt (v : Nat) : p521Half v < 2 ^ 522 := Nat.lt_trans (Nat.mod_lt _ (by decide +kernel)) (by decide +kernel)

/-- No half of a `y` in the table has the modulus's limb 0. -/
theorem half_ne {j e : Nat} (hj : j < 4) (he : e < 64) : p521Half (combAt Impl.P521.htree j e).2 % 2 ^ 58 < 2 ^ 58 - 1 := by
  have h := List.all_eq_true.mp (show Impl.P521.htree.all (·.all fun xy => decide (p521Half xy.2 % 2 ^ 58 < 2 ^ 58 - 1)) = true by decide +kernel)
  exact of_decide_eq_true (List.all_eq_true.mp (h _ (getD_mem' (d := []) (by rw [p521_tbl_len]; exact hj))) _
    (getD_mem' (d := (0, 0)) (by rw [p521_tbl_lenH j hj]; exact he)))

/-- The table's points, multiples of `P`, from the halves that it holds. -/
def HalfTbl (C : Curve) (P : Point C) : Prop := ∀ j < 4, ∀ e < 64, zmul (hVal 7 19 j e) P =
  .affine (2 * Fin.ofNat C.p (p521Half (combAt Impl.P521.htree j e).1)) (2 * Fin.ofNat C.p (p521Half (combAt Impl.P521.htree j e).2))

theorem tbs_of {c : Cfg} {o : Nat} {A : Wide} (hs : c.tsym = "VG_P521_COMB") (hw : c.words = some Impl.Ecdsa.AArch64.p521LimbWords) {P : Point c.C}
    (hP : HalfTbl c.C P) {base τ : Addr} {s : State}
    (hA : A.base = base + BitVec.ofNat 64 o) (hz : o + 8 * A.n ≤ size c) (hy : s.syms c.tsym = τ) (hT : TblMem s τ c.combWords) (ho : ∀ i < c.combWords.length, ∀ b < 8, size c ≤ ofs base (τ + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    Tbs A c.C P (env A s) := by
  have hn := size_le c
  rw [Cfg.combWords, hw, Option.getD_some] at hT ho
  have hl := p521LimbWords_length
  rw [hl] at ho
  have hr := hT.rd
  rw [hl] at hr
  have hb {j u : Nat} : tau (env A s) j + BitVec.ofNat 64 u = τ + BitVec.ofNat 64 (9216 * j + u) := by
    show s.syms "VG_P521_COMB" + BitVec.ofNat 64 (9216 * j) + BitVec.ofNat 64 u = _
    rw [← hs, hy, Offset.add_add]
  have out {j u : Nat} (hj : j < 4) (hu : u < 9216) : 8 * A.n ≤ ofs A.base (τ + BitVec.ofNat 64 (9216 * j + u)) := by
    have := ho ((9216 * j + u) / 8) (by omega) ((9216 * j + u) % 8) (by omega)
    rw [Offset.add_add, Nat.div_add_mod] at this
    generalize τ + BitVec.ofNat 64 (9216 * j + u) = x at *
    simp only [ofs] at this ⊢
    rw [hA, VG.Proof.Ecdh.AArch64.Area.sub_sub]
    generalize x - base = y at *
    generalize A.n = N at *
    generalize size c = Z at *
    bv_omega
  have wd {j e i : Nat} (hj : j < 4) (he : e < 64) (hi : i < 18) :
      (env A s).o.readW (tau (env A s) j + BitVec.ofNat 64 (144 * e + 8 * i)) 64 =
        Impl.Ecdsa.AArch64.p521LimbWords.getD (j * (64 * 18) + e * 18 + i) 0 := by
    rw [hb, ← hT.val _ (by rw [hl]; omega)]
    refine (Mem.readW_congr fun b hb => ?_).trans (congrArg (fun z => s.mem.readW (τ + BitVec.ofNat 64 z) 64) (by omega))
    show (if _ then _ else _) = _
    rw [Offset.add_add, Nat.add_assoc]
    exact ite_eq_right (Nat.not_lt.2 (out hj (by omega)))
  have limb {v k : Nat} : (BitVec.ofNat 64 ((v >>> (58 * k)) % 2 ^ 58)).toNat = (v >>> (58 * k)) % 2 ^ 58 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  refine { tn := fun j hj => ⟨fun o ho => ?_, fun o ho => ?_⟩, lt := fun j hj e he i hi => ?_, ne := fun j hj e he => ?_, pt := fun j hj e he => ?_ }
  · rw [hb]; exact VG.CallLay.inRegions_sub hr (by omega) (by decide)
  · rw [hb]; exact out hj ho
  · rw [wd hj he hi, limbWords_getD hj he hi]
    split <;> (rw [limb]; exact Nat.mod_lt _ (by decide))
  · rw [show 144 * e + 72 = 144 * e + 8 * 9 from rfl, wd hj he (by decide), limbWords_getD hj he (by decide), ite_eq_right (by decide), limb,
      show 58 * (9 - 9) = 0 from rfl, Nat.shiftRight_zero]
    exact half_ne hj he
  · rw [hP j hj e he]
    have ex : tw c.C (env A s) (tau (env A s) j) (144 * e) = Fin.ofNat c.C.p (p521Half (combAt Impl.P521.htree j e).1) := by
      refine congrArg (Fin.ofNat c.C.p) ((num_congr fun i hi => ?_).trans (num_limbs (half_lt _)))
      rw [wd hj he (by omega), limbWords_getD hj he (by omega), ite_eq_left hi, limb]
    have ey : tw c.C (env A s) (tau (env A s) j) (144 * e + 72) = Fin.ofNat c.C.p (p521Half (combAt Impl.P521.htree j e).2) := by
      refine congrArg (Fin.ofNat c.C.p) ((num_congr fun i hi => ?_).trans (num_limbs (half_lt _)))
      rw [show 144 * e + 72 + 8 * i = 144 * e + 8 * (9 + i) by omega, wd hj he (by omega), limbWords_getD hj he (by omega),
        ite_eq_right (by omega : ¬ 9 + i < 9), Nat.add_sub_cancel_left, limb]
    rw [ex, ey]

/-- The comb computes `[k]G`. -/
theorem comb58_ok {c : Cfg} (hc : BaseCfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) (H : Crv c.C) (hy : c.tsym = "VG_P521_COMB")
    (hw : c.words = some Impl.Ecdsa.AArch64.p521LimbWords) {P : Point c.C} (hP : HalfTbl c.C P) (hh : Hy c.C P) : CombCorrect c c.comb58 := by
  intro base k τ s hs hm hf ⟨hk, _⟩
  have h7 := hc.n10
  have hge := hc.room
  obtain ⟨A, hA, hAn⟩ : ∃ A : Wide, A.base = base + 3328#64 ∧ A.n = 328 := ⟨⟨⟨base + 3328#64, 328, by decide, by decide⟩, show 328 ≤ 328 by decide⟩, rfl, rfl⟩
  have ho : InWork (size c) 3328 A := ⟨by decide, by decide, by omega⟩
  have cover : ∀ w ∈ (3328, 8 * A.n) :: combPW c, ∃ w' ∈ combPW c, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · refine ⟨(bitsAt c.n 0, size c - bitsAt c.n 0), List.mem_append_right _ (List.mem_cons_self ..), ?_⟩
      rw [bitsAt_eq, h9, hAn]
      exact ⟨show 3304 ≤ 3328 by decide, by dsimp only; omega⟩
    · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
  have hW : (3328, 8 * A.n) ∈ (3328, 8 * A.n) :: combPW c := List.mem_cons_self ..
  have hR : ∀ i ∈ [RX, RY, RZ], (c.sl i, 8 * c.n) ∈ (3328, 8 * A.n) :: combPW c := fun i hi => by
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [tcombW_eq]
    refine List.mem_append_left _ (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n)) ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    grind
  unfold Cfg.comb58
  -- The scalar.
  refine WP.seq (WP.mono_syms (cp_okA h9 hs hA ho (n := 18) (i := K) (by omega) (by decide) (by decide) (List.mem_singleton_self _)) fun s2 ⟨v1, q2, _⟩ y2 => ?_)
  have v1 := v1.trans hk
  have t2 := tbs_of hy hw hP (s := s2) hA ho.hi (by rw [y2]; exact hf.tsym) (TblMem.of_unch hf.tbl (by rw [q2.rd, q2.wr]) q2.mem (fun w hw => by rw [List.mem_singleton.mp hw]; exact ho.hi) hf.out) hf.out
  have q2 : Part ((3328, 8 * A.n) :: combPW c) base s s2 := q2.mono fun w hw => List.mem_singleton.mp hw ▸ hW
  -- The multiplication.
  refine WP.seq (WP.mono (near_stA (W := (3328, 8 * A.n) :: combPW c) (V := muV) (Q := fun m => ∃ X Y Z, Two c.C m 22 X ∧ Two c.C m 24 Y ∧ Two c.C m 19 Z ∧ (1 ≤ k → k < c.C.n → Rep c.C X Y Z (mul k (G c.C)))) hA (q2.scr hs) (w := 320) (B := 320) (by omega) (by decide) (fun m hx hm he => ?_) hW (hz := ho.hi))
    fun s3 ⟨⟨m, ⟨X, Y, Z, x3, y3, z3, r3⟩, g3⟩, k3⟩ => ?_)
  · have h := mult_ok H hh hx (by rw [he]; exact t2)
    refine T.mono h fun m' h => ⟨?_, h.ln1, ?_⟩
    · have := h.r
      rw [(sl_w (n := 18) (o := 18) (m' := m) fun i hi => hm _ (by omega)).trans v1] at this
      exact this
    · exact (Kv.refl _ _ _ _).trans h.fr (by decide) (fun _ h => h) fun j hj => by omega
  have q3 := q2.trans k3
  have g3 (n : Nat) (hn : n < 28) : VG.Proof.Fe58.AArch64.Sm (look A s3) n m n := fun i hi => g3 _ (by omega)
  -- The coordinates.
  have up {s t : State} {i : Nat} (hi : i ∈ [RX, RY, RZ]) (u : Unch base (slW c [i]) s.mem t.mem) (n : Nat) (hn : n < 28) : VG.Proof.Fe58.AArch64.Sm (look A t) n (look A s) n := fun j hj =>
    look_keepA hA u (by omega) (fun w hw => by
      have h := (by decide : ∀ i ∈ [RX, RY, RZ], i < 45 ∧ i ≠ TMP) i hi
      have := sl_last (c := c) h.1 h.2
      rw [h9] at this
      rw [List.mem_singleton.mp hw]; exact .inr (by dsimp only; omega)) (by omega)
  refine WP.block_append_iff.2 (WP.mono (two_okA h9 H hp (q3.scr hs) hA ho (by omega) (i := RX) (by simp) (x3.sm (g3 _ (by decide)) (g3 _ (by decide))) (hR _ (by simp))) fun s4 ⟨⟨l4, v4⟩, k4, u4⟩ => ?_)
  refine WP.block_append_iff.2 (WP.mono (two_okA h9 H hp ((q3.trans k4).scr hs) hA ho (by omega) (i := RY) (by simp)
    ((y3.sm (g3 _ (by decide)) (g3 _ (by decide))).sm (up (by simp) u4 _ (by decide)) (up (by simp) u4 _ (by decide))) (hR _ (by simp))) fun s5 ⟨⟨l5, v5⟩, k5, u5⟩ => ?_)
  refine WP.mono (two_okA h9 H hp (((q3.trans k4).trans k5).scr hs) hA ho (by omega) (i := RZ) (by simp)
    (((z3.sm (g3 _ (by decide)) (g3 _ (by decide))).sm (up (by simp) u4 _ (by decide)) (up (by simp) u4 _ (by decide))).sm (up (by simp) u5 _ (by decide)) (up (by simp) u5 _ (by decide))) (hR _ (by simp)))
    fun t ⟨⟨l6, v6⟩, k6, u6⟩ => ?_
  have q := ((q3.trans k4).trans k5).trans k6
  have eX : wordsVal t.mem base (c.sl RX) c.n = wordsVal s4.mem base (c.sl RX) c.n :=
    (sv_unch u6 h7 hs.nowrap (by decide) (apart_slW (by decide))).trans (sv_unch u5 h7 hs.nowrap (by decide) (apart_slW (by decide)))
  have eY : wordsVal t.mem base (c.sl RY) c.n = wordsVal s5.mem base (c.sl RY) c.n := sv_unch u6 h7 hs.nowrap (by decide) (apart_slW (by decide))
  refine ⟨⟨fun r hr => q.gpr r (by rw [← h9]; exact hr), q.rd, q.wr, q.sp⟩, q.mem.cover cover, hm.unch (q.mem.cover cover) (apart_combP h7 (i := MP) (by decide) (by decide)) hs.nowrap, fun x hx => ?_, fun h1 h2 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq eX) l4
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq eY) l5
    · exact l6
  · have := r3 h1 h2
    rw [← v4, ← v5, ← v6] at this
    show Rep c.C (toM _ _ (wordsVal t.mem base (c.sl RX) c.n)) (toM _ _ (wordsVal t.mem base (c.sl RY) c.n)) _ _
    rw [eX, eY]
    exact this

/-- Twice a half. -/
theorem two_halfG {C : Curve} (hh : 2 * ((C.p + 1) / 2) = C.p + 1) (a : Nat) :
    (2 : Fe C) * Fin.ofNat C.p (a * ((C.p + 1) / 2) % C.p) = Fin.ofNat C.p a := by
  refine Fin.ext ?_
  show 2 % C.p * (a * ((C.p + 1) / 2) % C.p % C.p) % C.p = a % C.p
  rw [Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm 2 a, Nat.mul_assoc, hh, Nat.mul_add, Nat.mul_one,
    Nat.add_comm, Nat.add_mul_mod_self_right]

theorem two_half (a : Nat) : (2 : Fe Spec.P521.curve) * Fin.ofNat Spec.P521.curve.p (p521Half a) = Fin.ofNat Spec.P521.curve.p a := by
  have h := two_halfG (C := Spec.P521.curve) (by decide +kernel) a
  unfold p521Half
  exact h

set_option exponentiation.threshold 1024 in
/-- What the multiplication needs of P-521 and its table. -/
theorem hy_of (hL : Law Spec.P521.curve) : ∃ P, HalfTbl Spec.P521.curve P ∧ Hy Spec.P521.curve P := by
  have hT := Proof.P521.htreeOk hL
  refine ⟨ptN Spec.P521.curve Proof.P521.hcombP, fun j hj e he => ?_, ?_⟩
  · rw [hT.entry j hj e he, two_half, two_half]
    rfl
  · have S := HSafe.of_prime hL hT.onP hT.dbl hT.ord (by unfold AM3; decide +kernel) Proof.P521.n_prime (by decide +kernel) (J := 1) (w := 1) (st := 1) (by decide +kernel)
    have H : Terms.Half Spec.P521.curve (ptN Spec.P521.curve Proof.P521.hcombP) := ⟨hL, hT.onP, hT.dbl, S.nG, S.n0, S.cop, S.odd⟩
    exact { half := H, ord := hT.ord, two := by decide +kernel, col := fun k h1 h2 r hr => Proof.P521.TreeTerms.col_ok H h1 h2 hr,
            c0 := by decide +kernel, n := by decide +kernel }

theorem combP521_correct (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds) :
    CombCorrect p521Compact combP521 := by
  have hc := p521Compact_ok hI
  show CombCorrect p521Compact p521Compact.comb58
  exact comb58_ok hc rfl (by decide +kernel) (VG.Proof.Ecdh.AArch64.P521.crv hL hO (p521_ok hI).am3) rfl rfl
    (hy_of hL).choose_spec.1 (hy_of hL).choose_spec.2

end Comb

/-- A call of `vg_p521_comb` does what the comb does (`combCorrect_call`). -/
theorem gMulP521_correct (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds) :
    CombCorrect p521Compact gMulP521 :=
  combCorrect_call (comb := combP521) (combP521_correct hL hO hI) (by lit_decide)

theorem sign_a64 (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds) (s : State)
    (hs : signAArch64.pre s) :
    ∃ t s', Exec isa signP521 s t s' ∧ abiPreserved s s' ∧ signAArch64.post s s' := by
  -- In steps: elaborated in one term, the unifier would compare P-521's
  -- terms before the literals' facts are known.
  have hv : signP521.allInstrs keepsV = true := by lit_decide
  have ht : abiK (.seq p521Compact.middle (.seq p521Compact.nPow p521Compact.scalar)) = true := by lit_decide
  obtain ⟨t, s', he, hu, hsv, hpost⟩ := signWith_keep (p521Compact_ok hI) hL _ (gMulP521_correct hL hO hI) (pre_of hs) (keeps_of ht)
  exact ⟨t, s', he, abiPreserved_of_kept he hv hu hsv, hpost⟩

theorem sign_ct : ConstantTime isa signAArch64.pre signAArch64.pub signP521 :=
  VG.Taint.constantTime (A := taintLS [p521Compact.tsym]) (LaneTaint.ofRegs [.x0, .x1, .x2, .x3, .x4])
    (fun _ _ _ _ ⟨h0, h1, h2, h3, h4, hsp, hsy⟩ => LaneSymTaint.agree_ofRegs ⟨⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4⟩, fun n hn => by
      simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩) (by taint_decide)

end VG.Proof.Ecdsa.AArch64.P521
