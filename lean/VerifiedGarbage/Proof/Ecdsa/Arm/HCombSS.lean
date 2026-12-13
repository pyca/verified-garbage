module

public import VerifiedGarbage.Proof.Ecdsa.Arm.HCombS
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombSS
public import VerifiedGarbage.Impl.Ecdsa.Arm.HCombSS
import VerifiedGarbage.Proof.X25519.Arm.Instr
import VerifiedGarbage.Proof.Weierstrass.Arm.Const
import VerifiedGarbage.Proof.Weierstrass.Arm.Copy
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Ecdsa.Arm.Flags
import VerifiedGarbage.Proof.Ecdsa.Arm.Window
import VerifiedGarbage.Proof.Ecdsa.Arm.Fixed
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
public import VerifiedGarbage.Proof.Weierstrass.HambDec

/-!
# `[k]G` by the signed comb with a narrower top comb, from a slot, on 32-bit ARM

`Cfg.hGenSS` (`Impl/Ecdsa/Arm/HCombSS.lean`): `hGenS_ok`'s argument on the comb
of `Proof/Weierstrass/Arm/TCombSS.lean` (`combSS_ok`), then the results it
cannot give: `hfixS_ok` for a curve with scalars whose last addition would
double, or `hfixZ_ok`, `O`'s `Y` alone, for one without (`fix_ok`).
-/

-- separate module: the generator of the curves whose Arm comb has a narrower top comb, which each such
-- curve's `CombGenerator` proves its own from.

@[expose] public section

namespace VG.Proof.Ecdsa.Arm

open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Proof.Mont VG.Proof.Mont.Arm
open VG.Impl.Mont.Arm (wb setConst)
open VG.Impl.Weierstrass.Arm (sel selPt bits TCombCfg)
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH VG.Proof.Weierstrass.Arm.TCombS
open VG.Proof.Weierstrass.Arm.TCombSS
open VG.Proof.X25519.Arm (Rest Upd Mupd wp_ldr wp_str wp_mov wp_dp wp_movw op2_reg op2_imm op2_lsr)

section
variable {c : Cfg}
open Spec.Weierstrass

/-- `hfixZ`: `Y = R mod p` where `Z = 0`, and `R` stands for `[k]G` where it
held `jtoh` of a Jacobian triple of it (`Q`). -/
theorem hfixZ_ok (hc : CfgOk c) (hC : Law c.C) {s : State} {base : Addr} (hs : Scr s base size) {k : Nat}
    (hlt : ∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s.mem base x c.n < c.C.p) {Q : Prop}
    (hR : Q → VG.Proof.Weierstrass.Arm.TCombS.JOut c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))
      (tmv c.C c.n base s (c.sl RZ)) (mul k (G c.C))) :
    WP isa (.block c.hfixZ) s fun t =>
      Rest [.r4, .r5, .r10] s t ∧ Unch base (slW c [TZ, RY]) s.mem t.mem ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal t.mem base x c.n < c.C.p) ∧
      (Q → Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY)) (tmv c.C c.n base t (c.sl RZ))
        (mul k (G c.C))) := by
  have hn := hs.nowrap
  obtain hpl := hc.p_lt
  obtain hp0 : 0 < c.C.p := by have := hc.p_ge; omega_using [this]
  obtain hm : ∀ x, c.mont x < 2 ^ (64 * c.n) := fun x => Nat.lt_trans (Nat.mod_lt _ hp0) hpl
  obtain hmp : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ hp0
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  unfold Cfg.hfixZ
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (setSlot_ok hc hs (i := TZ) (by decide) (hm 1)) fun s₁ ⟨v₁, k₁, U₁⟩ => ?_
  have hs₁ := hs.of_rest k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (nonzero_ok c hs₁ hc.n0 (a := c.sl RZ) (sl_fit hc (by decide))) fun s₂ ⟨m₂, k₂, mem₂⟩ => ?_
  have hs₂ := hs₁.of_rest k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (notMask_ok (by decide) m₂) fun s₃ ⟨m₃, k₃, mem₃⟩ => ?_
  have hs₃ := hs₂.of_rest k₃ (by decide)
  refine WP.mono (selSlot_ok hc hs₃ _ m₃ (o := RY) (a := TZ) (by decide) (by decide) (by decide))
    fun t ⟨wt, kt, Ut⟩ => ?_
  obtain mem₃' : s₃.mem = s₁.mem := by rw [mem₃, mem₂]
  obtain e3 : ∀ i, sv c base s₃ i = sv c base s₁ i := fun i => by
    show wordsVal _ _ _ _ = wordsVal _ _ _ _; rw [mem₃']
  obtain rZ : sv c base s₁ RZ = sv c base s RZ := sv_slW hc hn U₁ (by decide) (by decide)
  obtain rY : sv c base s₁ RY = sv c base s RY := sv_slW hc hn U₁ (by decide) (by decide)
  obtain rX : sv c base s₁ RX = sv c base s RX := sv_slW hc hn U₁ (by decide) (by decide)
  obtain tX : sv c base t RX = sv c base s₃ RX := sv_slW hc hn Ut (by decide) (by decide)
  obtain tZ : sv c base t RZ = sv c base s₃ RZ := sv_slW hc hn Ut (by decide) (by decide)
  obtain fX : sv c base t RX = sv c base s RX := by rw [tX, e3, rX]
  obtain fZ : sv c base t RZ = sv c base s RZ := by rw [tZ, e3, rZ]
  obtain fY : sv c base t RY = if sv c base s RZ = 0 then c.mont 1 else sv c base s RY := by
    rw [wt, e3, e3, v₁, rY]
    show (if (!decide (wordsVal s₁.mem base (c.sl RZ) c.n ≠ 0)) = true then _ else _) = _
    rw [show wordsVal s₁.mem base (c.sl RZ) c.n = sv c base s RZ from rZ]
    by_cases e0 : sv c base s RZ = 0 <;> simp [e0]
  refine ⟨((k₁.mono (by simp)).trans ((k₂.mono (by simp)).trans ((k₃.mono (by simp)).trans (kt.mono (by simp))))),
    Unch.cover (U₁.trans (by rw [← mem₃']; exact Ut)) fun w hw => ⟨w, by
      simp only [slW, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hw ⊢
      rcases hw with h | h <;> simp only [h, true_or, or_true], Nat.le_refl _, Nat.le_refl _⟩, ?_, fun hq => ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · show sv c base t RX < _; rw [fX]; exact hlt _ (List.mem_cons_self ..)
    · show sv c base t RY < _
      rw [fY]; split
      · exact hmp _
      · exact hlt _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · show sv c base t RZ < _; rw [fZ]
      exact hlt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  · obtain hJO := hR hq
    show Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RX)) (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RY))
      (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RZ)) _
    have zlt : sv c base s RZ < c.C.p := hlt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    rw [fX, fZ]
    refine VG.Proof.Weierstrass.Arm.TCombS.rep_of_jout hC hJO (fun h0 => ?_) (fun h0 => ?_)
    · have : sv c base s RZ = 0 := (toM_eq_zero_iff hpR zlt).mp h0
      rw [fY, ite_eq_left this, toM_cmont hc]
      exact hC.one_ne_zero
    · have : sv c base s RZ ≠ 0 := fun e => h0 ((toM_eq_zero_iff hpR zlt).mpr e)
      rw [fY, ite_eq_right this]

/-- The scalars a fix sets: none, or `k₁`, `n + k₁` and `n - k₁`. -/
def FixHit (c : Cfg) (fix : Option (Nat × Nat × Nat)) (k : Nat) : Prop :=
  match fix with
  | none => False
  | some f => k = f.1 ∨ k = c.C.n + f.1 ∨ k = c.C.n - f.1

/-- What a fix needs: `[k₁]G = (x, y)`. -/
def FixOk (c : Cfg) (fix : Option (Nat × Nat × Nat)) : Prop :=
  match fix with
  | none => True
  | some f => c.C.n + f.1 < 2 ^ (64 * c.n) ∧ mul f.1 (G c.C) = ptN c.C (f.2.1, f.2.2) ∧
      mul (c.C.n - f.1) (G c.C) = ptN c.C (f.2.1, c.C.p - f.2.2) ∧ mul (c.C.n + f.1) (G c.C) = mul f.1 (G c.C)

/-- The fixes after the comb: `R` stands for `[k]G` where the comb left `jtoh`
of a triple of it (`Q`), or the fix sets `k`. -/
theorem fix_ok (hc : CfgOk c) (hC : Law c.C) {s : State} {base : Addr} (hs : Scr s base size)
    {src k : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    {fix : Option (Nat × Nat × Nat)} (hfix : FixOk c fix)
    (hlt : ∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s.mem base x c.n < c.C.p) {Q : Prop}
    (hR : Q → VG.Proof.Weierstrass.Arm.TCombS.JOut c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))
      (tmv c.C c.n base s (c.sl RZ)) (mul k (G c.C))) :
    WP isa (.block (match (generalizing := false) fix with | none => c.hfixZ | some f => c.hfixS src f.1 f.2.1 f.2.2)) s fun t =>
      Rest [.r4, .r5, .r6, .r7, .r8, .r10] s t ∧ Unch base (hfixW c) s.mem t.mem ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal t.mem base x c.n < c.C.p) ∧
      ((Q ∨ FixHit c fix k) → Rep c.C (tmv c.C c.n base t (c.sl RX))
        (tmv c.C c.n base t (c.sl RY)) (tmv c.C c.n base t (c.sl RZ)) (mul k (G c.C))) := by
  cases fix with
  | none =>
    refine WP.mono (hfixZ_ok hc hC hs hlt hR) fun t ⟨kt, ut, lt, rt⟩ => ⟨kt.mono (by simp), ut.cover fun w hw => ⟨w, by
      simp only [slW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h <;> simp only [h, true_or, or_true], Nat.le_refl _, Nat.le_refl _⟩, lt,
      fun hq => rt (hq.resolve_right id)⟩
  | some f =>
    obtain ⟨h1, h2, h3, h4⟩ := hfix
    exact hfixS_ok hc hC hs hsrc1 hsrc2 hk h1 hlt h2 h3 h4 hR

/-- `2 (k + c₀) + 1 - 2^N = 2 k - n` for `k < n ≤ 2^N`, `n` odd. -/
theorem c0_arith {k n N : Nat} (hk : k < n) (hN : n ≤ 2 ^ N) (hodd : n % 2 = 1) (hN1 : 1 ≤ N) :
    2 * (((k + (2 ^ N - 1 - n) / 2) % 2 ^ N : Nat) : Int) + 1 - 2 ^ N = 2 * (k : Int) - n := by
  rw [show (2 : Int) ^ N = ((2 ^ N : Nat) : Int) from (Int.natCast_pow 2 _).symm]
  have hev : 2 ^ N = 2 ^ (N - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega_using [hN1]
  generalize 2 ^ (N - 1) = X at hev
  generalize 2 ^ N = M at hN hev ⊢
  have hM : k + (M - 1 - n) / 2 < M := by omega_using [hk, hN, hodd, hev]
  rw [Nat.mod_eq_of_lt hM]
  have e0 : 2 * (k + (M - 1 - n) / 2) + 1 + n = 2 * k + M := by omega_using [hk, hN, hodd, hev]
  omega_using [e0]

/-- `HSafe2A` of a curve of prime order whose `G` is `2 P`. -/
theorem hsafe2A_of_prime {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n P = .infinity) (hp : IsPrime C.n)
    (hodd : C.n % 2 = 1) : HSafe2A C :=
  ⟨nG_of hC hP h2 hn, Nat.lt_of_lt_of_le (by decide) hp.1, fun m h0 h1 => by
    rcases hp.2 _ (Nat.gcd_dvd_right m C.n) with h | h
    · exact h
    · have : C.n ∣ m := h ▸ Nat.gcd_dvd_left m C.n
      exact absurd (Nat.le_of_dvd h0 this) (Nat.not_le.mpr h1), hodd⟩

/-- `[k]G` by `Cfg.hGenSS`, for `k < 2 n`: the bits of `B = k mod n + c₀` at
`DX`, the comb with a narrower top comb (`combSS_ok`), which leaves `jtoh` of
a Jacobian triple of `[2 B + 1 - 2^N]P = [k]G` in `R` but for the scalars
`fix` lists, then those, and `Y` where `Z = 0` (`fix_ok`). -/
theorem hGenSS_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {K : TCombCfg} {P : Point c.C} {w' : Nat}
    {tbl : List (List (Nat × Nat))} (hT : STop K c.C P tbl (c.sl DX) w') (hC : Law c.C)
    (hS : HSafe2A c.C) (hfm : Impl.Weierstrass.CombForm.ofA c.C.p c.C.a = .m3 → AM3 c.C) (hL : K.L = c.ladderCfg)
    (hz : K.zero = c.sl ZERO)
    (hcover : ∀ w ∈ hPrepWf c ++ writes K, ∃ v ∈ genW c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hcoverF : ∀ w ∈ hfixW c, ∃ v ∈ genW c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : 2 * (K.w * K.J + w') ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ 2 * (K.w * K.J + w'))
    (hlenN : 8 * c.C.len ≤ 2 * (K.w * K.J + w')) (hN : 2 ^ (2 * (K.w * K.J + w')) < 2 * c.C.n)
    {fix : Option (Nat × Nat × Nat)} (hfix : FixOk c fix)
    (hlen2 : 2 ^ (8 * c.C.len) ≤ 2 * c.C.n)
    (hsafe : ∀ k < 2 ^ (8 * c.C.len), ¬ FixHit c fix k →
      ¬ (c.C.n : Int) ∣ (((k % c.C.n : Nat) : Int) - gDig (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) 0 K.w 0))
    {s : State} {base T : Addr} (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed c base g s.mem) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 4096⟩)
    {src k : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45)
    (hsrcA : ∀ w ∈ genW c, c.sl src + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl src)
    (hk : sv c base s src = k) (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenSS K w' src fix) s (GeneratorPostW c base k (genW c) s) := by
  have h7 := hc.n10
  have hnw := hs.nowrap
  have hk2 : k < 2 * c.C.n := Nat.lt_of_lt_of_le hkl hlen2
  have hpw : 2 ^ (2 * (K.w * K.J + w')) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (2 * (K.w * K.J + w')) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
  have hn0 : 0 < c.C.n := hS.n0
  have hkn : k % c.C.n < c.C.n := Nat.mod_lt _ hn0
  have hB : (if true = true then k % c.C.n else k) + c.hC0 (2 * (K.w * K.J + w')) < 2 ^ (2 * (K.w * K.J + w')) := by
    have hpow : 2 ^ (2 * (K.w * K.J + w')) = 2 * 2 ^ (2 * (K.w * K.J + w') - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    simp only [↓reduceIte]
    unfold Cfg.hC0
    omega_using [hkn, hNC, hpow]
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain e12 : c.sl 12 = 64 + 8 * c.n * 12 := sl_eq c 12
  obtain hsz : size = 4096 := rfl
  unfold Cfg.hGenSS
  refine WP.seq (WP.mono_syms (hPrep_ok hc hn2 hs hf hsrc1 hsrc2 hk (fun _ => hk2)
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hsu := hs.of_rest ku (by decide)
  have hfu := hf.of_rest ku
  obtain hWF : FixedOk c (hPrepW c) := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact .inr (by dsimp only; omega_using [eDX, eTX, eACC, e12])
  have Fu := F.unch h7 hnw hWF ou
  obtain frame : Frame [⟨base, 4096⟩] s.mem u.mem := outside_frame
    (ou.outside (o := 0) (n := 4096) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact ⟨Nat.zero_le _, by dsimp only; omega_using [eDX, eTX, eACC, h7]⟩)
    (Nat.le_refl _)
  have htu := ht.of_frame (by rw [ku.rd, ku.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd)
  simp only [↓reduceIte] at bu hB
  refine WP.seq (WP.mono (combSS_ok K hT hC hS hfm hN (B := k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) hsu hfu htu
    (by rw [syu]; exact sym) hd (by rw [hz, hL]; exact Fu.zero)
    (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn)) (by rw [hL]; exact Fu.ap) (by rw [hL]; exact Fu.b3p)
    (bm := c.mont c.C.b) (by rw [hL]; rfl))
    fun t ⟨rk, ut, lt, rep⟩ => ?_)
  have UW := ((unch_hPrepWf hn2 ou).trans ut).cover hcover
  have hst := hsu.of_rest rk (by decide)
  obtain hkt : sv c base t src = k := (sv_unch UW h7 hnw hsrc2 hsrcA).trans hk
  rw [hL] at lt rep
  -- `R = [k]G` where the comb's last addition is safe.
  obtain hR : SGoodS c.C (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) K.w K.J w' →
      VG.Proof.Weierstrass.Arm.TCombS.JOut c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY))
        (tmv c.C c.n base t (c.sl RZ)) (mul k (G c.C)) := fun hg => by
    have R' := (rep hg).2
    rw [gTotal _ (.inl rfl), sTs_sum, show K.w * K.J + w' + (K.w * K.J + w') = 2 * (K.w * K.J + w') by
      omega_using []] at R'
    unfold Cfg.hC0 at R'
    rw [hamb_final_mod hC hT.rows.onP hT.rows.dbl hT.rows.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd (Nat.mod_mod _ _)] at R'
    rw [hL] at R'
    exact R'
  refine WP.mono (fix_ok hc hC hst hsrc1 hsrc2 hkt hfix lt hR) fun t' ⟨kf, uf, lf, rf⟩ => ?_
  have UW' := (UW.trans uf).cover fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
    · exact hcoverF w hw
  have Ft := F.unch h7 hnw ((fixedOk_slWkP h7 (by decide)).append (fixedOk_slW (by decide))) UW'
  refine ⟨((ku.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans rk).trans
    (kf.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])), UW', modP_of hc Ft.mp, lf, rf ?_⟩
  by_cases hx : FixHit c fix k
  · exact .inr hx
  · refine .inl ?_
    obtain hd' := hsafe k hkl hx
    have hHe : 2 * gPart (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 1 0 +
        gPart (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 0 0 = 2 * ((k % c.C.n : Nat) : Int) - c.C.n := by
      rw [gTotal _ (.inl rfl), sTs_sum, show K.w * K.J + w' + (K.w * K.J + w') = 2 * (K.w * K.J + w') by
        omega_using []]
      exact c0_arith hkn hNC hc.n_odd hN1
    rw [SGoodS, hHe]
    refine fun hdv => hd' (dvd_of_dvd_two_odd hc.n_odd ?_)
    have : 2 * (((k % c.C.n : Nat) : Int) - gDig (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) 0 K.w 0) =
        (2 * ((k % c.C.n : Nat) : Int) - c.C.n - 2 * gDig (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) 0 K.w 0) +
          c.C.n := by
      omega_using []
    rw [this]
    exact Int.dvd_add hdv (Int.dvd_refl _)


end


section
open VG.Proof.Weierstrass

private theorem hDig52_bound (B : Nat) : -341 ≤ hDig B 5 2 0 0 ∧ hDig B 5 2 0 0 ≤ 341 := by
  have e0 := hEps_pm B ((0 * 5 + 0) * 2 + 0)
  have e1 := hEps_pm B ((0 * 5 + 1) * 2 + 0)
  have e2 := hEps_pm B ((0 * 5 + 2) * 2 + 0)
  have e3 := hEps_pm B ((0 * 5 + 3) * 2 + 0)
  have e4 := hEps_pm B ((0 * 5 + 4) * 2 + 0)
  simp only [hDig, isum]
  omega

/-- The comb of five teeth and two rounds gives `[k]G` for every `k < 2^L ≤ 2 n`
where its first digit `d` is never `k` (`lo`) nor `k - n` (`hi`): `n ∤ k mod n - d`. -/
theorem safe52 {n c0 L : Nat} (hn : 342 ≤ n) (hL : 2 ^ L ≤ 2 * n)
    (lo : ∀ k < 342, hDig (k + c0) 5 2 0 0 ≠ (k : Int))
    (hi : ∀ j < 342, hDig (n - 1 - j + c0) 5 2 0 0 ≠ ((n - 1 - j : Nat) : Int) - n) :
    ∀ k < 2 ^ L, ¬ (n : Int) ∣ (((k % n : Nat) : Int) - hDig (k % n + c0) 5 2 0 0) := by
  intro k _
  have hkn : k % n < n := Nat.mod_lt _ (by omega)
  generalize k % n = r at hkn ⊢
  intro ⟨m, hmm⟩
  obtain ⟨b1, b2⟩ := hDig52_bound (r + c0)
  generalize hdd : hDig (r + c0) 5 2 0 0 = d at b1 b2 hmm
  have hm01 : m = 0 ∨ m = 1 := by
    rcases Int.lt_or_le m 1 with h | h
    · have : 0 ≤ m := by
        by_contra hneg
        have := Int.mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (show (0 : Int) ≤ n by omega)
        omega
      omega
    · rcases Int.lt_or_le m 2 with h' | h'
      · omega
      · have := Int.mul_le_mul_of_nonneg_left h' (show (0 : Int) ≤ n by omega)
        omega
  rcases hm01 with rfl | rfl
  · exact lo r (by omega) (by rw [hdd]; omega)
  · refine hi (n - 1 - r) (by omega) ?_
    rw [show n - 1 - (n - 1 - r) = r by omega, hdd]; omega

end

section
open VG.Proof.Weierstrass

private theorem hDig72_bound (B : Nat) : -5461 ≤ hDig B 7 2 0 0 ∧ hDig B 7 2 0 0 ≤ 5461 := by
  have e0 := hEps_pm B ((0 * 7 + 0) * 2 + 0)
  have e1 := hEps_pm B ((0 * 7 + 1) * 2 + 0)
  have e2 := hEps_pm B ((0 * 7 + 2) * 2 + 0)
  have e3 := hEps_pm B ((0 * 7 + 3) * 2 + 0)
  have e4 := hEps_pm B ((0 * 7 + 4) * 2 + 0)
  have e5 := hEps_pm B ((0 * 7 + 5) * 2 + 0)
  have e6 := hEps_pm B ((0 * 7 + 6) * 2 + 0)
  simp only [hDig, isum]
  omega

/-- The comb of seven teeth and two rounds gives `[k]G`, for `k < 2^L ≤ 2 n`,
but for `k mod n` one of `k₁` and `n - k₁`, where its first digit `d`
is `k` only for `k₁` (`lo`), and `k - n` only for `n - k₁` (`hi`): `n ∤ k mod n - d`. -/
theorem safe72 {n c0 k1 L : Nat} (hn : 5462 ≤ n) (hL : 2 ^ L ≤ 2 * n) (hk1 : 1 ≤ k1) (hk1' : k1 < 5462)
    (h2 : 2 ^ L ≤ 2 * n - k1)
    (lo : ∀ k < 5462, k ≠ k1 → hDig (k + c0) 7 2 0 0 ≠ (k : Int))
    (hi : ∀ j < 5462, j ≠ k1 - 1 → hDig (n - 1 - j + c0) 7 2 0 0 ≠ ((n - 1 - j : Nat) : Int) - n) :
    ∀ k < 2 ^ L, k ≠ k1 → k ≠ n + k1 → k ≠ n - k1 →
      ¬ (n : Int) ∣ (((k % n : Nat) : Int) - hDig (k % n + c0) 7 2 0 0) := by
  intro k hk a1 a4 a2
  have hk2 : k < 2 * n := Nat.lt_of_lt_of_le hk hL
  have hm : k % n = k ∨ (n ≤ k ∧ k % n = k - n) := by
    by_cases h : k < n
    · exact .inl (Nat.mod_eq_of_lt h)
    · exact .inr ⟨Nat.le_of_not_lt h,
        by rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt (show k - n < n by omega)]⟩
  have hkn : k % n < n := Nat.mod_lt _ (by omega)
  generalize k % n = r at hm hkn ⊢
  intro ⟨m, hmm⟩
  obtain ⟨b1, b2⟩ := hDig72_bound (r + c0)
  generalize hdd : hDig (r + c0) 7 2 0 0 = d at b1 b2 hmm
  have hm01 : m = 0 ∨ m = 1 := by
    rcases Int.lt_or_le m 1 with h | h
    · have : 0 ≤ m := by
        by_contra hneg
        have := Int.mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (show (0 : Int) ≤ n by omega)
        omega
      omega
    · rcases Int.lt_or_le m 2 with h' | h'
      · omega
      · have := Int.mul_le_mul_of_nonneg_left h' (show (0 : Int) ≤ n by omega)
        omega
  rcases hm01 with rfl | rfl
  · have e : (r : Int) = d := by omega
    refine lo r (by omega) (fun e' => ?_) (by rw [hdd]; exact e.symm)
    rcases hm with e1 | e1 <;> omega
  · have e : (r : Int) = n + d := by omega
    refine hi (n - 1 - r) (by omega) (fun e' => ?_) ?_
    · rcases hm with e1 | e1 <;> omega
    · rw [show n - 1 - (n - 1 - r) = r by omega, hdd]; omega
end


section
open VG.Proof.Weierstrass

/-- The comb's first digit `d` (of `k + c₀`) is never `k` mod `n`, for any
`k < n`, when no pattern of the bottom comb's round-0 bits is that of the one
`k` it could be (`evCheck`, which the kernel evaluates per curve). -/
theorem safe_of_evCheck {n c0 w : Nat} (hchk : evCheck n c0 w (fun e => evDig w 0 e) 1 = true) :
    ∀ k < n, ¬ (n : Int) ∣ ((k : Nat) : Int) - hDig (k + c0) w 2 0 0 := by
  intro k hk hd
  refine of_evCheck (a := 1) hchk ⟨0, by omega_using []⟩ hk ?_
  rw [← hDig_evBits (c := 0) (L := w) _ (by omega_using []), Int.one_mul]
  exact hd

end

section
variable {c : Cfg}
open Spec.Weierstrass

/-- `[k]G` by `Cfg.hGenSD`, for `k < 2 n`: the bits of `B = k mod n + c₀` at
`DX`, the comb of `st` rounds with one accumulator, its combs from the top down
(`combSD_ok`), which leaves `jtoh` of a Jacobian triple of
`[2 B + 1 - 2^N]P = [k]G` in `R` for the scalars whose additions are exact
(`SafeDown`), every one the fix does not set, then the fix and `Y` where
`Z = 0` (`fix_ok`). -/
theorem hGenSD_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {K : TCombCfg} {st : Nat} {P : Point c.C}
    {tbl : List (List (Nat × Nat))} (h : HConfig K c.C P tbl st (c.sl DX)) (hC : Law c.C)
    (hS : HSafe2 c.C K.J K.w) (hL : K.L = c.ladderCfg) (hz : K.zero = c.sl ZERO)
    (hcover : ∀ w ∈ hPrepWf c ++ writes K, ∃ v ∈ genW c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hcoverF : ∀ w ∈ hfixW c, ∃ v ∈ genW c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J)
    (hNC : c.C.n ≤ 2 ^ (K.w * st * K.J)) (hlen2 : 2 ^ (8 * c.C.len) ≤ 2 * c.C.n)
    {fix : Option (Nat × Nat × Nat)} (hfix : FixOk c fix)
    (hsafe : ∀ k < 2 ^ (8 * c.C.len), ¬ FixHit c fix k →
      SafeDown c.C (k % c.C.n + c.hC0 (K.w * st * K.J)) K.w K.J st)
    {s : State} {base T : Addr} (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed c base g s.mem) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 4096⟩)
    {src k : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45)
    (hsrcA : ∀ w ∈ genW c, c.sl src + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl src)
    (hk : sv c base s src = k) (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenSD K st src fix) s (GeneratorPostW c base k (genW c) s) := by
  have h7 := hc.n10
  have hnw := hs.nowrap
  have hk2 : k < 2 * c.C.n := Nat.lt_of_lt_of_le hkl hlen2
  have hpw : 2 ^ (K.w * st * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hn0 : 0 < c.C.n := hS.n0
  have hkn : k % c.C.n < c.C.n := Nat.mod_lt _ hn0
  have hB : (if true = true then k % c.C.n else k) + c.hC0 (K.w * st * K.J) < 2 ^ (K.w * st * K.J) := by
    have hpow : 2 ^ (K.w * st * K.J) = 2 * 2 ^ (K.w * st * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    simp only [↓reduceIte]
    unfold Cfg.hC0
    omega_using [hkn, hNC, hpow]
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain e12 : c.sl 12 = 64 + 8 * c.n * 12 := sl_eq c 12
  obtain hsz : size = 4096 := rfl
  unfold Cfg.hGenSD
  refine WP.seq (WP.mono_syms (hPrep_ok hc hn2 hs hf hsrc1 hsrc2 hk (fun _ => hk2)
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hsu := hs.of_rest ku (by decide)
  have hfu := hf.of_rest ku
  obtain hWF : FixedOk c (hPrepW c) := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact .inr (by dsimp only; omega_using [eDX, eTX, eACC, e12])
  have Fu := F.unch h7 hnw hWF ou
  obtain frame : Frame [⟨base, 4096⟩] s.mem u.mem := outside_frame
    (ou.outside (o := 0) (n := 4096) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact ⟨Nat.zero_le _, by dsimp only; omega_using [eDX, eTX, eACC, h7]⟩)
    (Nat.le_refl _)
  have htu := ht.of_frame (by rw [ku.rd, ku.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd)
  simp only [↓reduceIte] at bu hB
  refine WP.seq (WP.mono (combSD_ok K h hC hS (B := k % c.C.n + c.hC0 (K.w * st * K.J)) (Q := ¬ FixHit c fix k) (hsafe k hkl) hsu hfu htu
    (by rw [syu]; exact sym) hd (by rw [hz, hL]; exact Fu.zero)
    (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn)) (by rw [hL]; exact Fu.ap) (by rw [hL]; exact Fu.b3p)
    (bm := c.mont c.C.b) (by rw [hL]; rfl))
    fun t ⟨rk, ut, lt, rep⟩ => ?_)
  have UW := ((unch_hPrepWf hn2 ou).trans ut).cover hcover
  have hst := hsu.of_rest rk (by decide)
  obtain hkt : sv c base t src = k := (sv_unch UW h7 hnw hsrc2 hsrcA).trans hk
  rw [hL] at lt rep
  -- `R = [k]G`.
  obtain hR : ¬ FixHit c fix k →
      VG.Proof.Weierstrass.Arm.TCombS.JOut c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY))
        (tmv c.C c.n base t (c.sl RZ)) (mul k (G c.C)) := fun hq => by
    have R' := (rep hq).2
    rw [hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at R'
    unfold Cfg.hC0 at R'
    rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd (Nat.mod_mod _ _)] at R'
    rw [hL] at R'
    exact R'
  refine WP.mono (fix_ok hc hC hst hsrc1 hsrc2 hkt hfix lt hR) fun t' ⟨kf, uf, lf, rf⟩ => ?_
  have UW' := (UW.trans uf).cover fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
    · exact hcoverF w hw
  have Ft := F.unch h7 hnw ((fixedOk_slWkP h7 (by decide)).append (fixedOk_slW (by decide))) UW'
  exact ⟨((ku.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans rk).trans
    (kf.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])), UW', modP_of hc Ft.mp, lf, rf (Classical.em _).symm⟩

end

end VG.Proof.Ecdsa.Arm
