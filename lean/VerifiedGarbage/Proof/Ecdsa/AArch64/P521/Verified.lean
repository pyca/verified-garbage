module

public import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Area
public import VerifiedGarbage.Proof.Fe58.AArch64.P521Comb
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.P521.Comb75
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
  sound_p := hI (by
    show IsPrime Spec.P521.curve.p
    rw [show Spec.P521.curve.p =
      6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151
      by decide +kernel]
    exact Proof.P521.prime_6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)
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

theorem pre_of {s : State} (h : signAArch64.pre s) : Pre p521 s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, held, fit, hdw⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    ⟨by rw [h1]; simp, held, fit, hdw _ (by simp)⟩⟩

/-! ## `[k]G` -/

section Comb

open VG.Impl.Fe58.AArch64.Area (at_ near)
open VG.Proof.Fe58.AArch64 (Crv Two M T wnum wnum_congr sumN Kv tR R55 look env Env)
open VG.Proof.Fe58.AArch64.Comb (Tbs Tn tau tw Mu mult_ok bdV)
open VG.Proof.Ecdh.AArch64.Area (Part near_st sl9 look_keep)
open VG.Proof.Ecdh.AArch64.P521.Window (cp_ok two_ok r576 sl_w)

/-- The table's entries. -/
def xy (c : Cfg) (j e : Nat) : Fe c.C × Fe c.C := (Fin.ofNat c.C.p (combAt c.tbl j e).1, Fin.ofNat c.C.p (combAt c.tbl j e).2)

theorem words_num (m : Mem) (T : Addr) (a : Nat) : (wnum fun i => (m.readW (T + BitVec.ofNat 64 (a + 8 * i)) 64).toNat) = wordsVal m T a 9 := by
  simp only [wnum, sumN, wordsVal, Mont.word, off, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  omega

theorem tbs_of {c : Cfg} (h9 : c.n = 9) (H : Crv c.C) (hs : c.tsym = "VG_P521_COMB") (hJ : c.tbl.length = 75) (hH : ∀ j < 75, (c.tbl.getD j []).length = 64) {base τ : Addr} {s : State}
    (hy : s.syms c.tsym = τ) (hT : TblMem s τ c.combWords) (ho : ∀ i < c.combWords.length, ∀ b < 8, size ≤ ofs base (τ + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    Tbs (base + 4096#64) c.C (xy c) (env (base + 4096#64) s) := by
  have hl : c.combWords.length = 86400 := by rw [Cfg.combWords, tcombWords_length hJ hH, h9]
  rw [hl] at ho
  have hr := hT.rd
  rw [hl] at hr
  have hb {j u : Nat} : tau (env (base + 4096#64) s) j + BitVec.ofNat 64 u = τ + BitVec.ofNat 64 (9216 * j + u) := by
    show s.syms "VG_P521_COMB" + BitVec.ofNat 64 (9216 * j) + BitVec.ofNat 64 u = _
    rw [← hs, hy, Offset.add_add]
  have out {j u : Nat} (hj : j < 75) (hu : u < 9216) : 4096 ≤ ofs (base + 4096#64) (τ + BitVec.ofNat 64 (9216 * j + u)) := by
    have := ho ((9216 * j + u) / 8) (by omega) ((9216 * j + u) % 8) (by omega)
    rw [Offset.add_add, Nat.div_add_mod] at this
    generalize τ + BitVec.ofNat 64 (9216 * j + u) = x at *
    simp only [ofs, size] at this ⊢
    rw [VG.Proof.Ecdh.AArch64.Area.sub_sub]
    generalize x - base = y at *
    bv_omega
  have rd {j u : Nat} (hj : j < 75) (hu : u + 72 ≤ 9216) : (wnum fun i => ((env (base + 4096#64) s).o.readW (tau (env (base + 4096#64) s) j + BitVec.ofNat 64 (u + 8 * i)) 64).toNat) = wordsVal s.mem τ (9216 * j + u) 9 := by
    rw [← words_num]
    refine wnum_congr fun i hi => congrArg BitVec.toNat ?_
    rw [hb, ← Nat.add_assoc]
    refine Mem.readW_congr fun b hb => ?_
    show (if _ then _ else _) = _
    rw [Offset.add_add, Nat.add_assoc, Nat.add_assoc]
    exact ite_eq_right (Nat.not_lt.2 (out hj (by omega)))
  have ent {j e : Nat} (hj : j < 75) (he : e < 64) : wordsVal s.mem τ (9216 * j + 144 * e) 9 = (combAt c.tbl j e).1 * c.R % c.C.p ∧ wordsVal s.mem τ (9216 * j + (144 * e + 72)) 9 = (combAt c.tbl j e).2 * c.R % c.C.p := by
    have hp := H.p
    have hx (x : Nat) : x * c.R % c.C.p < 2 ^ (64 * c.n) := Nat.lt_trans (Nat.mod_lt _ (by omega)) (by rw [h9]; omega)
    have := tbl_entry hT hJ hH hj he (hx _) (hx _)
    rw [h9] at this
    have t (a b : Nat) : wordsVal s.mem (τ + BitVec.ofNat 64 a) b 9 = wordsVal s.mem τ (a + b) 9 := by
      rw [← words_num, ← words_num]
      exact wnum_congr fun i hi => by rw [Offset.add_add, Nat.add_assoc]
    rw [t, t] at this
    exact ⟨(congrArg (wordsVal s.mem τ · 9) (by omega)).trans this.1, (congrArg (wordsVal s.mem τ · 9) (by omega)).trans this.2⟩
  have val (a : Nat) : Fin.ofNat c.C.p (a * c.R % c.C.p) = Fin.ofNat c.C.p a * R55 c.C := by
    rw [← r576 H, Cfg.R, h9, VG.Proof.Weierstrass.ofNat_mod, VG.Proof.Fe58.AArch64.fm]
  refine ⟨fun j hj => ⟨fun o ho => ?_, fun o ho => ?_⟩, fun j hj e he => ?_, fun j hj e he => ?_⟩
  · rw [hb]; exact VG.CallLay.inRegions_sub hr (by omega) (by decide)
  · rw [hb]; exact out hj ho
  · exact (congrArg (Fin.ofNat c.C.p) ((rd hj (by omega)).trans (ent hj he).1)).trans (val _)
  · exact (congrArg (Fin.ofNat c.C.p) ((rd hj (by omega)).trans (ent hj he).2)).trans (val _)

/-- The comb computes `[k]G`. -/
theorem comb58_ok {c : Cfg} (hc : BaseCfgOk c) (h9 : c.n = 9) (hp : Impl.Mont.AArch64.P521.prime = c.C.p) (H : Crv c.C) (hy : c.tsym = "VG_P521_COMB") (hJ : c.tbl.length = 75)
    (hH : ∀ j < 75, (c.tbl.getD j []).length = 64) {kmax : Nat} (hh : ∀ k, k % 2 = 1 → k < c.C.n → OddComb.Hyp c.C 75 kmax (xy c) k) : CombCorrect c c.comb58 := by
  intro base k τ s hs hm hf ⟨hk, hn⟩
  have h7 := hc.n10
  have hW : (4096, 4096) ∈ combPW c := List.mem_append_right _ (by simp)
  have hR : ∀ i ∈ [RX, RY, RZ], (c.sl i, 8 * c.n) ∈ combPW c := fun i hi => by
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [tcombW_eq]
    refine List.mem_append_left _ (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n)) ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    grind
  unfold Cfg.comb58
  -- The scalar and the order.
  refine WP.seq (WP.block_append_iff.2 (WP.mono_syms (cp_ok h9 hs (n := 18) (i := K) (by decide) (by decide) (by decide) (List.mem_singleton_self _)) fun s1 ⟨v1, k1, w1⟩ y1 =>
    WP.mono_syms (cp_ok h9 (k1.scr hs) (n := 19) (i := MN) (by decide) (by decide) (by decide) (List.mem_singleton_self _)) fun s2 ⟨v2, k2, w2⟩ y2 => ?_))
  have v1 := ((sl_w (n := 18) (o := 18) fun i hi => w2 _ (by omega) (by omega)).trans v1).trans hk
  have v2 := (v2.trans (sv_unch k1.mem h7 hs.nowrap (by decide) fun w hw => List.mem_singleton.mp hw ▸ .inl (sl_le_half c h7 (i := MN) (by decide) (by decide)))).trans hn
  have q2 := k1.trans k2
  have t2 := tbs_of h9 H hy hJ hH (s := s2) (by rw [y2, y1]; exact hf.tsym) (TblMem.of_unch hf.tbl (by rw [q2.rd, q2.wr]) q2.mem (by decide) hf.out) hf.out
  have q2 := q2.mono fun w hw => List.mem_singleton.mp hw ▸ hW
  -- The multiplication.
  refine WP.seq (WP.mono (near_st (W := combPW c) (V := bdV) (Q := fun m => ∃ X Y Z, Two c.C m 22 X ∧ Two c.C m 24 Y ∧ Two c.C m 26 Z ∧ (1 ≤ k → k < c.C.n → Rep c.C X Y Z (mul k (G c.C)))) (q2.scr hs) (fun m hx hm he => ?_) hW)
    fun s3 ⟨⟨m, ⟨X, Y, Z, x3, y3, z3, r3⟩, g3⟩, k3⟩ => ?_)
  · have h := mult_ok H hh hx (((congrArg _ rfl).trans (sl_w (n := 19) (o := 19) (m' := m) fun i hi => hm _ (by omega))).trans v2) (by rw [he]; exact t2)
    refine T.mono h fun m' h => ⟨?_, h.ln1, ?_⟩
    · have := h.r
      rw [(sl_w (n := 18) (o := 18) (m' := m) fun i hi => hm _ (by omega)).trans v1] at this
      exact this
    · exact (Kv.refl _ _ _ _).trans h.fr (by decide) (fun _ h => h) fun j hj => by omega
  have q3 := q2.trans k3
  have g3 (n : Nat) (hn : n < 50) : VG.Proof.Fe58.AArch64.Sm (look (base + 4096#64) s3) n m n := fun i hi => g3 _ (by omega)
  -- The coordinates.
  have up {s t : State} {i : Nat} (hi : i ∈ [RX, RY, RZ]) (u : Unch base (slW c [i]) s.mem t.mem) (n : Nat) (hn : n < 56) : VG.Proof.Fe58.AArch64.Sm (look (base + 4096#64) t) n (look (base + 4096#64) s) n := fun j hj =>
    look_keep u (by omega) fun w hw => by
      have h := (by decide : ∀ i ∈ [RX, RY, RZ], i < 45 ∧ i ≠ TMP) i hi
      have := (sl9 (Nat.le_of_eq h9) h.1 h.2).2
      rw [List.mem_singleton.mp hw]; exact .inr (by dsimp only; omega)
  refine WP.block_append_iff.2 (WP.mono (two_ok h9 H hp (q3.scr hs) (by decide) (i := RX) (by simp) (x3.sm (g3 _ (by decide)) (g3 _ (by decide))) (hR _ (by simp))) fun s4 ⟨⟨l4, v4⟩, k4, u4⟩ => ?_)
  refine WP.block_append_iff.2 (WP.mono (two_ok h9 H hp ((q3.trans k4).scr hs) (by decide) (i := RY) (by simp)
    ((y3.sm (g3 _ (by decide)) (g3 _ (by decide))).sm (up (by simp) u4 _ (by decide)) (up (by simp) u4 _ (by decide))) (hR _ (by simp))) fun s5 ⟨⟨l5, v5⟩, k5, u5⟩ => ?_)
  refine WP.mono (two_ok h9 H hp (((q3.trans k4).trans k5).scr hs) (by decide) (i := RZ) (by simp)
    (((z3.sm (g3 _ (by decide)) (g3 _ (by decide))).sm (up (by simp) u4 _ (by decide)) (up (by simp) u4 _ (by decide))).sm (up (by simp) u5 _ (by decide)) (up (by simp) u5 _ (by decide))) (hR _ (by simp)))
    fun t ⟨⟨l6, v6⟩, k6, u6⟩ => ?_
  have q := ((q3.trans k4).trans k5).trans k6
  have eX : wordsVal t.mem base (c.sl RX) c.n = wordsVal s4.mem base (c.sl RX) c.n :=
    (sv_unch u6 h7 hs.nowrap (by decide) (apart_slW (by decide))).trans (sv_unch u5 h7 hs.nowrap (by decide) (apart_slW (by decide)))
  have eY : wordsVal t.mem base (c.sl RY) c.n = wordsVal s5.mem base (c.sl RY) c.n := sv_unch u6 h7 hs.nowrap (by decide) (apart_slW (by decide))
  refine ⟨⟨fun r hr => q.gpr r (by rw [← h9]; exact hr), q.rd, q.wr, q.sp⟩, q.mem, hm.unch q.mem (apart_combP h7 (i := MP) (by decide) (by decide)) hs.nowrap, fun x hx => ?_, fun h1 h2 => ?_⟩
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

/-- What the multiplication needs of P-521 and its table. -/
theorem hyp_of (hL : Law Spec.P521.curve) (hT : CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start)
    (ha : AM3 Spec.P521.curve) {k m : Nat} (hm : m = 521) (h : k % 2 = 1) (hk : k < 2 ^ m) : OddComb.Hyp Spec.P521.curve 75 (2 ^ m) (xy p521) k where
  law := hL
  am3 := ha
  gen := Proof.P521.onCurve_G
  booth := Proof.P521.booth (J := 75) hL rfl hm
  ord := ⟨520, by decide, by decide +kernel⟩
  odd := h
  lt := hk
  rep j hj e he := by
    have := hT.entry j hj e he
    unfold xy
    rw [combPtW, show combAt p521.tbl j e = combAt Impl.P521.p521Comb75 j e from rfl, this]
    exact rep_affine' hL _ _

theorem combP521_correct (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hT : CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start) : CombCorrect p521 combP521 := by
  have hc := p521_ok hI
  obtain ⟨m, hm⟩ : ∃ m, m = 521 := ⟨_, rfl⟩
  show CombCorrect p521 p521.comb58
  exact comb58_ok hc.toBaseCfgOk rfl (by decide +kernel) (VG.Proof.Ecdh.AArch64.P521.crv hL hO hc.am3) rfl
    Proof.P521.p521Comb75_length Proof.P521.p521Comb75_rows
    (fun k h hk => hyp_of hL hT hc.am3 hm h (Nat.lt_trans hk (by rw [hm]; decide +kernel)))

end Comb

/-- A call of `vg_p521_comb` does what the comb does (`combCorrect_call`). -/
theorem gMulP521_correct (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hT : CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start) : CombCorrect p521 gMulP521 :=
  combCorrect_call (comb := combP521) (combP521_correct hL hO hI hT) (by lit_decide)

/-- A run that keeps the callee-saved registers preserves what the ABI asks. -/
theorem abiPreserved_of_kept {c : Prog isa} {s s' : State} {t : List Leak} (he : Exec isa c s t s') (hv : c.allInstrs keepsV = true)
    (hu : ∀ r ∈ untouched, s'.gpr r = s.gpr r) (hsv : ∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s.gpr r) : abiPreserved s s' := by
  refine ⟨fun r hr => ?_, Exec.sp he, Exec.preservedV he hv⟩
  by_cases h : r ∈ untouched
  · exact hu r h
  · exact hsv r (by revert h; revert r; decide)

/-- Code that keeps `x26`–`x28`, as a check of its instructions shows. -/
theorem keeps_of {c : Prog isa} (h : abiK c = true) {s s' : State} {t : List Leak} (he : Exec isa c s t s') : ∀ r ∈ untouched, s'.gpr r = s.gpr r :=
  untouched_keepN he (abiK_callsKeep h) (abiK_untouched h)

theorem sign_a64 (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hT : CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start) (s : State)
    (hs : signAArch64.pre s) :
    ∃ t s', Exec isa signP521 s t s' ∧ abiPreserved s s' ∧ signAArch64.post s s' := by
  -- In steps: elaborated in one term, the unifier would compare P-521's
  -- terms before the literals' facts are known.
  have hv : signP521.allInstrs keepsV = true := by lit_decide
  have ht : abiK (.seq p521.middle (.seq p521.nPow p521.scalar)) = true := by lit_decide
  obtain ⟨t, s', he, hu, hsv, hpost⟩ := signWith_keep (p521_ok hI).toBaseCfgOk hL _ (gMulP521_correct hL hO hI hT) (pre_of hs) (keeps_of ht)
  exact ⟨t, s', he, abiPreserved_of_kept he hv hu hsv, hpost⟩

theorem sign_ct : ConstantTime isa signAArch64.pre signAArch64.pub signP521 :=
  VG.Taint.constantTime (A := taintLS [p521.tsym]) (LaneTaint.ofRegs [.x0, .x1, .x2, .x3, .x4])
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
