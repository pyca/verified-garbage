module

public import VerifiedGarbage.Proof.Ecdsa.Arm.HCombSS
public import VerifiedGarbage.Proof.Ecdsa.Arm.HCombW
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombSSI
public import VerifiedGarbage.Impl.Ecdsa.Arm.HCombSSW
import VerifiedGarbage.Proof.X25519.Arm.Instr
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Ecdsa.Arm.Fixed
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
public import VerifiedGarbage.Proof.Weierstrass.HambDec

/-!
# `[k]G` by the signed comb with a narrower top comb, the formulas inlined, on 32-bit ARM

`Cfg.hGenSSW` (`Impl/Ecdsa/Arm/HCombSSW.lean`): `hGenSS_ok`'s argument
(`HCombSS.lean`) on the comb of `Proof/Weierstrass/Arm/TCombSSI.lean`
(`combSSI_ok`), with the bits of `B = k mod n + c₀` in the windows' table
(`hPrepWR_ok`), as `hGenW_ok` has them (`HCombW.lean`).
-/

-- separate module: the generator of the curves of more than 6 words whose Arm comb has a narrower top
-- comb, which each such curve's `CombGenerator` proves its own from.

@[expose] public section

namespace VG.Proof.Ecdsa.Arm

open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Proof.Mont VG.Proof.Mont.Arm
open VG.Impl.Mont.Arm (wb setConst)
open VG.Impl.Weierstrass.Arm (sel bits TCombCfg)
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombS VG.Proof.Weierstrass.Arm.TCombSS
open VG.Proof.Weierstrass.Arm.TCombAI VG.Proof.Weierstrass.Arm.TCombSSI
open VG.Proof.X25519.Arm (Rest)

variable {c : Cfg}

/-- What `Cfg.hPrepWR` writes: `DX`, `TX` and `ACC`, and the bits of `B` in
the windows' table. -/
abbrev hPrepWRW (c : Cfg) : List (Nat × Nat) :=
  [(c.sl DX, 8 * (c.n + 1)), (c.sl TX, 8 * c.n), (c.sl ACC, 8 * (c.n + 1)), (c.hbW, 64 * (c.n + 1))]

/-- `hPrepWRW` by slots, but of `PT` only its first word, which `B` reaches. -/
abbrev hPrepWRg (c : Cfg) : List (Nat × Nat) :=
  [(c.sl DX, 8 * c.n), (c.sl DX + 8 * c.n, 8 * c.n), (c.sl TX, 8 * c.n), (c.sl ACC, 8 * c.n),
    (c.sl ACC + 8 * c.n, 8), (c.hbW, 64 * (c.n + 1))]

theorem unch_hPrepWRg (hn1 : 1 ≤ c.n) {base : Addr} {m m' : Mem} (h : Unch base (hPrepWRW c) m m') :
    Unch base (hPrepWRg c) m m' := fun x hx => h x fun w hw => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · obtain a := hx _ List.mem_cons_self
    obtain b := hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
    dsimp only at a b ⊢; omega_using [a, b, hn1]
  · exact hx _ (by simp)
  · obtain a := hx _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    obtain b := hx _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
    dsimp only at a b ⊢; omega_using [a, b]
  · exact hx _ (by simp)

/-- `Cfg.hPrepWR`: the bits of `B = k mod n + c₀` in the windows' table. -/
theorem hPrepWR_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {s : State} {base : Addr} (hs : Scr s base size)
    (hf : Far s base 8192) {N src k : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45)
    (hk : sv c base s src = k) (hk2 : k < 2 * c.C.n) (hc0 : c.hC0 N < 2 ^ (64 * (c.n + 1)))
    (hB : k % c.C.n + c.hC0 N < 2 ^ (64 * (c.n + 1))) :
    WP isa (c.hPrepWR N src) s fun t =>
      (∀ q < 64 * (c.n + 1), t.mem (off base (c.hbW + q)) = if (k % c.C.n + c.hC0 N).testBit q then 1 else 0) ∧
      Rest [.r4, .r5, .r6, .r7, .r10, .r11] s t ∧ Unch base (hPrepWRW c) s.mem t.mem := by
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain eW : c.hbW = 4096 + 64 * c.n * 3 := bitsAt_eq c 3
  obtain hsz : size = 4096 := rfl
  obtain sum : WP isa (.block (c.hRed src ++ c.hSum N TX)) s fun u =>
      wordsVal u.mem base (c.sl ACC) (c.n + 1) = k % c.C.n + c.hC0 N ∧
      Rest [.r4, .r5, .r6, .r10] s u ∧
      Unch base [(c.sl DX, 8 * (c.n + 1)), (c.sl TX, 8 * c.n), (c.sl ACC, 8 * (c.n + 1))] s.mem u.mem := by
    rw [WP.block_append_iff]
    refine WP.mono (hRed_ok hc hs hsrc1 hsrc2 hk hk2) fun u ⟨vu, ku, ou⟩ => ?_
    refine WP.mono (hSum_ok hc (hs.of_rest ku (by decide)) (a := TX) (by omega_using [eTX, hsz, h7])
      (by omega_using [eDX, eTX, hn2]) (.inl (by omega_using [eTX, eACC, hn2])) vu hc0 hB) fun t ⟨v, kt, ot⟩ =>
      ⟨v, ku.trans (kt.mono (by simp)), (ou.trans ot).cover fun w hw => ?_⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, by dsimp only; omega_using []⟩
    · exact ⟨(c.sl TX, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl ACC, 8 * (c.n + 1)), by simp, Nat.le_refl _, Nat.le_refl _⟩
  obtain en : ∀ n < 10, encodable (BitVec.ofNat 32 (8 * (n + 1))) = true := by decide
  unfold Cfg.hPrepWR
  refine WP.seq (WP.mono sum fun u ⟨vu, ku, ou⟩ => ?_)
  refine WP.mono (bits_ok (hs.of_rest ku (by decide)) (hf.of_rest ku) (n := c.n + 1) (src := c.sl ACC)
    (dst := c.hbW) (by omega_using []) (by omega_using [eACC, hsz, h7]) (by omega_using [eW, h7])
    (by omega_using [eW, h7]) (by omega_using [eW]) (.inl (by omega_using [eW, eACC, h7])) (en _ h7))
    fun t ⟨bt, kt, ot⟩ => ⟨fun q hq => ?_, ?_, ?_⟩
  · rw [bt q hq, vu]
  · exact (ku.mono (by simp)).trans (kt.mono (by simp))
  · refine (ou.trans ot.unch).cover fun w hw => ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl <;> simp

section
open Spec.Weierstrass

/-- `[k]G` by `Cfg.hGenSSW`, for `k < 2 n`: the bits of `B = k mod n + c₀`
in the windows' table, the comb with a narrower top comb, inlined
(`combSSI_ok`), which leaves `jtoh` of a Jacobian triple of
`[2 B + 1 - 2^N]P = [k]G` in `R` but for the scalars `fix` lists, then those,
and `Y` where `Z = 0` (`fix_ok`), with the writes within `W`. -/
theorem hGenSSW_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {K : TCombCfg} {P : Point c.C} {w' : Nat}
    {tbl : List (List (Nat × Nat))} (hT : STopI K c.C P tbl c.hbW w' (c.sl ACC) c.accW) (hC : Law c.C)
    (hS : HSafe2A c.C) (hfm : Impl.Weierstrass.CombForm.ofA c.C.p c.C.a = .m3 → AM3 c.C) (hL : K.L = c.ladderCfg)
    (hz : K.zero = c.sl ZERO) {W : List (Nat × Nat)} (hWF : FixedOk c W)
    (hcover : ∀ w ∈ hPrepWRg c ++ ((c.sl ACC, 8 * K.L.M.n) :: lwA K c.accW), ∃ v ∈ W,
      v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hcoverF : ∀ w ∈ hfixW c, ∃ v ∈ W, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : 2 * (K.w * K.J + w') ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ 2 * (K.w * K.J + w'))
    (hlenN : 8 * c.C.len ≤ 2 * (K.w * K.J + w')) (hN : 2 ^ (2 * (K.w * K.J + w')) < 2 * c.C.n)
    {fix : Option (Nat × Nat × Nat)} (hfix : FixOk c fix)
    (hlen2 : 2 ^ (8 * c.C.len) ≤ 2 * c.C.n)
    (hsafe : ∀ k < 2 ^ (8 * c.C.len), ¬ FixHit c fix k →
      ¬ (c.C.n : Int) ∣ (((k % c.C.n : Nat) : Int) - gDig (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) 0 K.w 0))
    {s : State} {base T : Addr} (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed c base g s.mem) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    {src k : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45)
    (hsrcA : ∀ w ∈ W, c.sl src + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl src)
    (hk : sv c base s src = k) (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenSSW K w' src fix) s (GeneratorPostW c base k W s) := by
  have h7 := hc.n10
  have hnw := hs.nowrap
  have hk2 : k < 2 * c.C.n := Nat.lt_of_lt_of_le hkl hlen2
  have hpw : 2 ^ (2 * (K.w * K.J + w')) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (2 * (K.w * K.J + w')) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
  have hn0 : 0 < c.C.n := hS.n0
  have hkn : k % c.C.n < c.C.n := Nat.mod_lt _ hn0
  have hB : k % c.C.n + c.hC0 (2 * (K.w * K.J + w')) < 2 ^ (2 * (K.w * K.J + w')) := by
    have hpow : 2 ^ (2 * (K.w * K.J + w')) = 2 * 2 ^ (2 * (K.w * K.J + w') - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    unfold Cfg.hC0
    omega_using [hkn, hNC, hpow]
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain e12 : c.sl 12 = 64 + 8 * c.n * 12 := sl_eq c 12
  obtain eW : c.hbW = 4096 + 64 * c.n * 3 := bitsAt_eq c 3
  obtain hsz : size = 4096 := rfl
  unfold Cfg.hGenSSW
  refine WP.seq (WP.mono_syms (hPrepWR_ok hc hn2 hs hf hsrc1 hsrc2 hk hk2
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hsu := hs.of_rest ku (by decide)
  have hfu := hf.of_rest ku
  obtain hWF' : FixedOk c (hPrepWRW c) := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact .inr (by dsimp only; omega_using [eDX, eTX, eACC, e12, eW, h7])
  have Fu := F.unch h7 hnw hWF' ou
  obtain frame : Frame [⟨base, 8192⟩] s.mem u.mem := outside_frame
    (ou.outside (o := 0) (n := 8192) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;>
        exact ⟨Nat.zero_le _, by dsimp only; omega_using [eDX, eTX, eACC, eW, h7]⟩)
    (Nat.le_refl _)
  have htu := ht.of_frame (by rw [ku.rd, ku.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd)
  have hd4 : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 4096⟩ :=
    hd.sub_right (Region.sub_prefix (by decide))
  refine WP.seq (WP.mono (combSSI_ok K hT hC hS hfm hN (B := k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) hsu hfu
    (by rw [hL]; exact modP_of hc Fu.mp) htu (by rw [syu]; exact sym) hd4 (by rw [hz, hL]; exact Fu.zero)
    (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn)) (by rw [hL]; exact Fu.ap) (by rw [hL]; exact Fu.b3p)
    (bm := c.mont c.C.b) (by rw [hL]; rfl))
    fun t ⟨rk, ut, lt, rep⟩ => ?_)
  have UW := ((unch_hPrepWRg (by omega_using [hn2]) ou).trans ut).cover hcover
  have hst := hsu.of_rest rk (by decide)
  obtain hkt : sv c base t src = k := (sv_unch UW h7 hnw hsrc2 hsrcA).trans hk
  rw [hL] at lt rep
  -- `R = [k]G` where the comb's last addition is safe.
  obtain hR : SGoodS c.C (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) K.w K.J w' →
      ∃ X Y Z : Fe c.C, InvJ c.C X Y Z (mul k (G c.C)) ∧ tmv c.C c.n base t (c.sl RX) = X * Z ∧
        tmv c.C c.n base t (c.sl RY) = Y ∧ tmv c.C c.n base t (c.sl RZ) = Z * Z * Z := fun hg => by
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
  have Ft := F.unch h7 hnw hWF UW'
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

end VG.Proof.Ecdsa.Arm
