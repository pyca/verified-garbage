module

public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombSSI
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombC
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.Arm.Loop
import VerifiedGarbage.Proof.Weierstrass.Arm.Copy
import VerifiedGarbage.Proof.Weierstrass.Arm.Saves
import VerifiedGarbage.Proof.Framework.Arm.Syms
public import VerifiedGarbage.Proof.Weierstrass.HambDown

/-!
# The one-accumulator comb whose combs are all as wide, the formulas inlined, on 32-bit ARM

`combUI` (`Impl/Weierstrass/Arm/TCombSSI.lean`): `TCombS.lean`'s `combS_ok`
with `TCombSSI.lean`'s inlined accumulator (`accLoadI_ok`, `accAddI_ok`,
`accDblI_ok`, `accTohI_ok`), each entry from the row in `r6` (`hentryFR_ok`),
so that the rows need not let the counter's round bits wrap out of their
offset. Which additions are exact is the caller's (`SafeU`), as a check of
the curve can give it for every scalar below `n` where `2^N < 2 n` fails.
-/

-- separate module: the uniform inlined comb, which only P-521's generator (`Proof/Ecdsa/Arm/HCombSSW.lean`)
-- uses.

@[expose] public section

namespace VG.Proof.Weierstrass.Arm.TCombUI

open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass.Arm.Point VG.Impl.Mont.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.X25519.Arm
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Impl.Weierstrass.Arm.Mont (own)
open VG.Proof.Weierstrass.Arm.Point VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH
open VG.Proof.Weierstrass.Arm.TCombHI VG.Proof.Weierstrass.Arm.TCombA VG.Proof.Weierstrass.Arm.TCombAI
open VG.Proof.Weierstrass.Arm.TCombS VG.Proof.Weierstrass.Arm.TCombSS VG.Proof.Weierstrass.Arm.TCombSSI
open Spec.Weierstrass

/-- The uniform comb's configuration: `HConfigI` of `st` rounds, the
accumulator `A` apart from the ladder's slots, and the slots of its XYZZ
operations distinct. -/
structure UCfgI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (st hb bAt : Nat)
    (A : Pt) : Prop where
  cfg : HConfigI K C P tbl st hb bAt
  acc : AccOk K bAt A
  zok : ZOkI K A

/-- Which additions of the comb of `st` rounds of `J` combs of `w` teeth on
`B` are exact: every one but the first entry's load. -/
def SafeU (C : Curve) (B w J st : Nat) : Prop :=
  ∀ i < st, ∀ j, 1 ≤ j → j ≤ J → (j < J ∨ i + 1 < st) →
    ¬ (C.n : Int) ∣ (2 * hHi B w st J (i + 1) + hPartT B w st J i j) ∧
    ¬ (C.n : Int) ∣ (2 * hHi B w st J (i + 1) + hPartT B w st J i j - hDig B w st (j - 1) i)

/-- `SafeU` for every `k < n`, from `oneOk` of the combs from the top down and
`last0Ok` (`Proof/Weierstrass/HambDown.lean`). -/
theorem safeU_of_oneOk {C : Curve} {w J st c0 : Nat} (hn : 0 < C.n) (hodd : C.n % 2 = 1)
    (hJ : 1 ≤ J) (hw : 1 ≤ w) (hst : 1 ≤ st)
    (hok : oneOk C.n J w st c0 ((List.range J).reverse) = true) (h0 : last0Ok C.n w st = true)
    (hN : C.n ≤ 2 ^ (J * w * st)) (hc0 : c0 = (2 ^ (J * w * st) - 1 - C.n) / 2)
    {k : Nat} (hk : k < C.n) : SafeU C (k + c0) w J st :=
  safeDown_of_oneOk hn hodd hJ hw hst hok h0 hN hc0 hk

/-! ## A step -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

/-- The accumulator's invariant: the inputs, `A`'s words reduced and, where
`g`, `A` at `[z]P`. -/
structure UInvI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B st hb bAt : Nat) (A : Pt) (s₀ : State) (g : Prop) (z : Int) (j : Nat) (s : State) : Prop where
  ab : ABaseI K C tbl base T B hb st bAt A s₀ j s
  lp : PLt K C base s.mem A
  lz : ZLtI K C base s.mem
  acc : g → AccAtI K C base s A (zmul z P)

/-- `A`'s words, kept by what writes only the ladder's. -/
theorem pvA_keepU (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) {base : Addr} {s t : State}
    (hs : Scr s base 4096) (o : Unch base (ladWx K.L (own K.L.M.n)) s.mem t.mem) :
    PV K t.mem base A = PV K s.mem base A :=
  PV.of_words fun x hx => by
    obtain hle := hA.le x hx
    have own := h.layout.wk.le
    have nw := hs.nowrap
    exact o.wordsVal (hA.wx x hx) (by omega_using [hle, own, nw])

/-- The next comb `c` of round `i`, from `r11 = c + 1 + 2²² i`: its signed
entry loaded into `A` if it is the first (then `z = 0`), else added to `A` in
place, exact where `g` makes it so, and `Z` for `c = 0`. -/
theorem stepUI_ok (h : UCfgI K C P tbl st hb bAt A) (hC : Law C) {g : Prop}
    {s₀ s : State} {base T : Addr} {B i c : Nat} {z : Int}
    (I : ABaseI K C tbl base T B hb st bAt A s₀ (TCombCfg.hctr (c + 1) i) s)
    (first : TCombCfg.hctr c i = TCombCfg.hctr (K.J - 1) (st - 1) → z = 0)
    (rest : TCombCfg.hctr c i ≠ TCombCfg.hctr (K.J - 1) (st - 1) →
      UInvI K C P tbl base T B st hb bAt A s₀ g z (TCombCfg.hctr (c + 1) i) s)
    (safe : TCombCfg.hctr c i ≠ TCombCfg.hctr (K.J - 1) (st - 1) → g →
      zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (hDig B K.w st c i) P)
    (hi : i < st) (hc : c < K.J)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) :
    WP isa (K.stepUI hb st A) s fun t =>
      UInvI K C P tbl base T B st hb bAt A s₀ g (z + hDig B K.w st c i) (TCombCfg.hctr c i) t ∧
        t.z = decide (c = 0) := by
  apply WP.of_syms
  unfold TCombCfg.stepUI
  obtain hh := h.cfg
  obtain hA := h.acc
  have hJ8 := hh.J8
  obtain hP := hh.hamb.onP
  obtain hw1 : 1 ≤ K.w := by have := hh.w2; omega_using [this]
  obtain hc8 : c < 256 := by omega_using [hc, hJ8]
  obtain e1 : TCombCfg.hctr (c + 1) i - 1 = TCombCfg.hctr c i := by unfold TCombCfg.hctr; omega_using []
  obtain dec : WP isa (.block [decCounter, .dp .and .r6 .r11 (.imm 255)]) s fun u =>
      u.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) ∧ u.gpr .r6 = BitVec.ofNat 32 c ∧
        RegOnly [.r11, .r6] s u :=
    wp_decCounter (by unfold TCombCfg.hctr; omega_using []) I.r11 fun u up =>
      wp_dp (op2_imm (by decide)) fun u₁ uu₁ => WP.block_nil
        ⟨by rw [uu₁.other .r11 (by decide), up.gpr, e1],
          by rw [uu₁.gpr, dpVal, up.gpr, e1, hctr_and hc8],
          ⟨(up.rest (by simp)).trans (uu₁.rest (by simp)), by rw [uu₁.mem, up.mem]⟩⟩
  refine WP.seq (WP.mono_syms dec fun u ⟨gu, g6, ku⟩ syu => ?_)
  obtain Iu : ABaseI K C tbl base T B hb st bAt A s₀ (TCombCfg.hctr c i) u :=
    I.next hh hA hd (ku.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
      (by rw [ku.mem]; exact Unch.refl _ _ _) gu syu
  refine WP.seq (WP.mono_syms (TCombC.hentryFR_ok K hh hC Iu.inp hi hc gu hd Iu.inp.table hh.hamb.len
    hh.hamb.lenH hc hd (by rw [g6, TCombC.row_mul]) (D := hDig B K.w st c i) (hDig_pt hh.hamb hw1 hc B i))
    fun v ⟨kv, ov, rv, lv, pv, zv⟩ syv => ?_)
  obtain gv : v.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kv.gpr .r11 (by decide), gu]
  obtain iv := keepA hh hA Iu.inp hd kv (by decide) (unch_lwA_of ov) syv
  obtain epv : PV K v.mem base A = PV K u.mem base A := pvA_keepU hh hA Iu.inp.scr ov
  obtain ezv : wordsVal v.mem base K.L.R.z K.L.M.n = wordsVal u.mem base K.L.R.z K.L.M.n :=
    rv _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  obtain htop : TCombCfg.hctr (K.J - 1) (st - 1) < 2 ^ 32 := by
    have := hh.st10; unfold TCombCfg.hctr; omega_using [hJ8, this]
  obtain hv32 : TCombCfg.hctr c i < 2 ^ 32 := by have := hh.st10; unfold TCombCfg.hctr; omega_using [hc8, hi, this]
  refine WP.seq (WP.mono_syms (hfirst_ok K hh.encRound hh.encLast hv32 htop gv) fun w ⟨zw, kw⟩ syw => ?_)
  obtain mw : w.mem = v.mem := kw.mem
  obtain iw := keepA hh hA iv hd kw.keep (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kw.keep.gpr .r11 (by decide), gv]
  obtain ewv : ∀ p, PV K w.mem base p = PV K v.mem base p := fun p => by rw [mw]
  obtain qw : QAt K C base w (zmul (hDig B K.w st c i) P) :=
    QAt.congr (s := v) (ewv _) ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain branch : WP isa (.ite .eq (.block (K.accLoadI A)) (K.accAddI A)) w fun a =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob w a ∧ Unch base (lwA K A) w.mem a.mem ∧
      PLt K C base a.mem A ∧ ZLtI K C base a.mem ∧
      (g → AccAtI K C base a A (zmul (z + hDig B K.w st c i) P)) := by
    by_cases hf : TCombCfg.hctr c i = TCombCfg.hctr (K.J - 1) (st - 1)
    · apply WP.ite true (by change some w.z = some true; rw [zw, decide_eq_true hf])
      · intro _
        refine WP.mono (accLoadI_ok hh hA iw.scr qw) fun a ⟨ka, ua, _, la, za, ja⟩ =>
          ⟨ka.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob]), ua, la, za, fun _ => ?_⟩
        rw [first hf, Int.zero_add]
        exact ja
      · intro e; cases e
    · apply WP.ite false (by change some w.z = some false; rw [zw, decide_eq_false hf])
      · intro e; cases e
      · intro _
        obtain Is := rest hf
        obtain epw : PV K w.mem base A = PV K s.mem base A :=
          (ewv _).trans (epv.trans (by rw [ku.mem]))
        obtain ezw : wordsVal w.mem base K.L.R.z K.L.M.n = wordsVal s.mem base K.L.R.z K.L.M.n := by
          rw [mw, ezv, ku.mem]
        refine WP.mono (accAddI_ok hh hA h.zok hC iw (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
          (Is.lp.congr epw) (Is.lz.congr ezw) (fun hg => (Is.acc hg).congr epw ezw) qw (safe hf))
          fun a ⟨ka, ua, _, la, za, ja⟩ => ⟨ka, ua, la, za, fun hg => ?_⟩
        rw [← hC.add_zmul hP]; exact ja hg
  refine WP.seq (WP.mono_syms branch fun a ⟨ka, ua, la, za, ja⟩ sya => ?_)
  obtain ga : a.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [ka.gpr .r11 (by decide), gw]
  refine WP.mono_syms (hlast_ok hc8 ga) fun t ⟨zt, kt⟩ syt _ => ⟨⟨?_, ?_, ?_, ?_⟩, zt⟩
  · refine Iu.next hh hA hd ?_ ?_ (by rw [kt.keep.gpr .r11 (by decide), ga]) (by rw [syt, sya, syw, syv])
    · exact (kv.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
        ((kw.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
        ((ka.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
        (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))))
    · rw [kt.mem]
      exact unch_lwA (unch_lwA_of ov) (by rw [← mw]; exact ua)
  · exact la.congr (p' := A) (by rw [kt.mem])
  · exact za.congr (by rw [kt.mem])
  · intro hg; exact (ja hg).congr (by rw [kt.mem]) (by rw [kt.mem])

end

/-! ## The rounds -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

/-- The invariant of the loop over round `i`'s combs at `jc`, after `[z₀]P`:
before the first entry (comb `J` of round `st - 1`, with `z₀ = 0`), or `A`
holding the combs from `jc` up added. -/
def ULoop (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B st hb bAt : Nat) (A : Pt) (s₀ : State) (g : Prop) (i : Nat) (z₀ : Int) (jc : Nat) (s : State) : Prop :=
  (i = st - 1 ∧ jc = K.J ∧ z₀ = 0 ∧ ABaseI K C tbl base T B hb st bAt A s₀ (TCombCfg.hctr jc i) s) ∨
  ((i = st - 1 → jc < K.J) ∧
    UInvI K C P tbl base T B st hb bAt A s₀ g (z₀ + hPartT B K.w st K.J i jc) (TCombCfg.hctr jc i) s)

/-- A round's combs from the top down, each addition exact where `g` makes
it so (`safe`). -/
theorem roundLoopU_ok (h : UCfgI K C P tbl st hb bAt A) (hC : Law C) {g : Prop} {s₀ : State}
    {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) {z₀ : Int}
    (safe : ∀ j, 1 ≤ j → j ≤ K.J → (i = st - 1 → j < K.J) → g →
      zmul (z₀ + hPartT B K.w st K.J i j) P ≠ .infinity ∧
      zmul (z₀ + hPartT B K.w st K.J i j) P ≠ zmul (hDig B K.w st (j - 1) i) P)
    {s : State} (I : ULoop K C P tbl base T B st hb bAt A s₀ g i z₀ K.J s) :
    WP isa (.loop (K.stepUI hb st A) .ne) s fun t =>
      UInvI K C P tbl base T B st hb bAt A s₀ g (z₀ + hRound B K.w st K.J i) (TCombCfg.hctr 0 i) t := by
  have hJ2 := h.cfg.J2
  have hJ8 := h.cfg.J8
  refine countLoop_ok (Inv := ULoop K C P tbl base T B st hb bAt A s₀ g i z₀) (fun j t h1 h2 L => ?_) (fun t L => ?_)
    (by omega_using [hJ2]) I
  · obtain e : TCombCfg.hctr (j - 1 + 1) i = TCombCfg.hctr j i := by rw [Nat.sub_add_cancel h1]
    obtain eP : z₀ + hPartT B K.w st K.J i j + hDig B K.w st (j - 1) i =
        z₀ + hPartT B K.w st K.J i (j - 1) := by
      rw [hPartT_step h1 h2]; omega_using []
    obtain hne : i = st - 1 → j - 1 < K.J := fun _ => by omega_using [h1, h2]
    obtain notFirst : TCombCfg.hctr (j - 1) i ≠ TCombCfg.hctr (K.J - 1) (st - 1) → (i = st - 1 → j < K.J) :=
      fun hf hi' => by
        by_contra hj
        exact hf (by rw [hi', show j - 1 = K.J - 1 by omega_using [hj, h2]])
    rcases L with ⟨ei, ej, ez, Pt⟩ | ⟨hlt, It⟩
    · refine WP.mono (stepUI_ok h hC (g := g) (B := B) (s₀ := s₀) (i := i)
        (z := z₀ + hPartT B K.w st K.J i j) (c := j - 1) (by rw [e]; exact Pt)
        (fun _ => by rw [ej, hPartT_top, ez, Int.add_zero])
        (fun hf => absurd (by rw [ei, ej]) hf)
        (fun hf => absurd (by rw [ei, ej]) hf) hi (by omega_using [h1, h2]) hd)
        fun t' ⟨I', z'⟩ => ⟨.inr ⟨hne, by rw [eP] at I'; exact I'⟩, z'⟩
    · refine WP.mono (stepUI_ok h hC (g := g) (B := B) (s₀ := s₀) (i := i)
        (z := z₀ + hPartT B K.w st K.J i j) (c := j - 1) (by rw [e]; exact It.ab)
        (fun hf => absurd hf ?_) (fun _ => by rw [e]; exact It)
        (fun hf => safe j h1 h2 (notFirst hf)) hi (by omega_using [h1, h2]) hd)
        fun t' ⟨I', z'⟩ => ⟨.inr ⟨hne, by rw [eP] at I'; exact I'⟩, z'⟩
      unfold TCombCfg.hctr
      intro eq
      obtain hi' : i = st - 1 := by omega_using [eq, h1, h2, hJ8, hi]
      obtain hj' := hlt hi'
      omega_using [eq, hi', hj', h1, h2, hJ8, hi]
  · rcases L with ⟨-, ej, -, -⟩ | ⟨-, It⟩
    · exact absurd ej (by omega_using [hJ2])
    · rw [hPartT_zero] at It; exact It

/-- The rounds' invariant before round `k - 1`, after `[2 hHi k]P` (`ULoop`
at comb `J`), and after round `0`, `A` at `[hHi 0]P` and `r11 = 0`. -/
def URounds (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B st hb bAt : Nat) (A : Pt) (s₀ : State) (g : Prop) (k : Nat) (s : State) : Prop :=
  if k = 0 then UInvI K C P tbl base T B st hb bAt A s₀ g (hHi B K.w st K.J 0) 0 s
  else ULoop K C P tbl base T B st hb bAt A s₀ g (k - 1) (2 * hHi B K.w st K.J k) K.J s

/-- Round `k - 1`, and the doubling and counter for the next. -/
theorem roundU_ok (h : UCfgI K C P tbl st hb bAt A) (hC : Law C) {f : CombForm} (hf : f = .m3 → AM3 C)
    {g : Prop} {s₀ : State} {base T : Addr} {B k : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (h1 : 1 ≤ k) (h2 : k ≤ st)
    (safe : ∀ j, 1 ≤ j → j ≤ K.J → (k - 1 = st - 1 → j < K.J) → g →
      zmul (2 * hHi B K.w st K.J k + hPartT B K.w st K.J (k - 1) j) P ≠ .infinity ∧
      zmul (2 * hHi B K.w st K.J k + hPartT B K.w st K.J (k - 1) j) P ≠ zmul (hDig B K.w st (j - 1) (k - 1)) P)
    {s : State} (I : URounds K C P tbl base T B st hb bAt A s₀ g k s) :
    WP isa (K.roundUI hb st f A) s fun t =>
      URounds K C P tbl base T B st hb bAt A s₀ g (k - 1) t ∧ t.z = decide (k - 1 = 0) := by
  apply WP.of_syms
  unfold TCombCfg.roundUI
  obtain hh := h.cfg
  obtain hA := h.acc
  have hJ8 := hh.J8
  have hJ2 := hh.J2
  have hst := hh.st10
  obtain hP := hh.hamb.onP
  rw [URounds, ite_eq_right (by omega_using [h1])] at I
  refine WP.seq (WP.mono_syms (roundLoopU_ok h hC hd (i := k - 1) (by omega_using [h1, h2]) safe I)
    fun s₁ I₁ sy₁ => ?_)
  obtain eH : 2 * hHi B K.w st K.J k + hRound B K.w st K.J (k - 1) = hHi B K.w st K.J (k - 1) := by
    have e := hHi_step (B := B) (t := K.w) (s := st) (nc := K.J) (r := k - 1) (by omega_using [h1, h2])
    rw [Nat.sub_add_cancel h1] at e
    omega_using [e]
  rw [eH] at I₁
  have tc : WP isa (.block [testCounter]) s₁ fun s₂ =>
      Fupd s₁ s₂ ∧ s₂.z = decide (TCombCfg.hctr 0 (k - 1) = 0) :=
    wp_testCounter (by unfold TCombCfg.hctr; omega_using [h2, hst]) I₁.ab.r11 fun s₂ f₂ z₂ => WP.block_nil ⟨f₂, z₂⟩
  refine WP.seq (WP.mono_syms tc fun s₂ ⟨f₂, z₂⟩ sy₂ => ?_)
  obtain I₂ : UInvI K C P tbl base T B st hb bAt A s₀ g (hHi B K.w st K.J (k - 1)) (TCombCfg.hctr 0 (k - 1)) s₂ :=
    ⟨I₁.ab.next hh hA hd (f₂.rest _) (by rw [f₂.mem]; exact Unch.refl _ _ _) (by rw [f₂.gpr]; exact I₁.ab.r11) sy₂,
      I₁.lp.congr (p' := A) (by rw [f₂.mem]), I₁.lz.congr (by rw [f₂.mem]),
      fun hg => (I₁.acc hg).congr (by rw [f₂.mem]) (by rw [f₂.mem])⟩
  by_cases hk : k - 1 = 0
  · apply WP.ite true (by
      change some s₂.z = some true
      rw [z₂, decide_eq_true (by unfold TCombCfg.hctr; omega_using [hk])])
    · intro _
      refine WP.block_nil fun _ => ⟨?_, by rw [z₂, decide_eq_true hk, decide_eq_true (by
        unfold TCombCfg.hctr; omega_using [hk])]⟩
      rw [URounds, ite_eq_left hk]
      rw [hk, show TCombCfg.hctr 0 0 = 0 from rfl] at I₂
      exact I₂
    · intro e; cases e
  · apply WP.ite false (by
      change some s₂.z = some false
      rw [z₂, decide_eq_false (by unfold TCombCfg.hctr; omega_using [hk])])
    · intro e; cases e
    · intro _
      refine WP.seq (WP.mono_syms (accDblI_ok hh hA h.zok hC hf I₂.ab.inp (hC.onCurve_zmul hP _) I₂.lp I₂.lz
        I₂.acc) fun s₃ ⟨k₃, u₃, _, l₃, z₃, j₃⟩ sy₃ => ?_)
      obtain ab₃ := I₂.ab.next hh hA hd (k₃.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob,
        VG.Proof.Mont.Arm.clob])) u₃ (by rw [k₃.gpr .r11 (by decide)]; exact I₂.ab.r11) sy₃
      refine WP.mono_syms (nextRound_ok K (i := k - 1) (by omega_using [hk]) (by omega_using [h2, hst]) hJ8
        (by omega_using [hJ2]) hh.encJ ab₃.r11) fun t ⟨gt, zt, kt⟩ syt _ => ⟨?_, ?_⟩
      · rw [URounds, ite_eq_right hk]
        refine .inr ⟨fun e => absurd e (by omega_using [h2, hk]), ?_⟩
        rw [hPartT_top, Int.add_zero]
        refine ⟨ab₃.next hh hA hd (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
          (by rw [kt.mem]; exact Unch.refl _ _ _) gt syt, l₃.congr (p' := A) (by rw [kt.mem]),
          z₃.congr (by rw [kt.mem]), fun hg => ?_⟩
        rw [Int.two_mul, ← hC.add_zmul hP]
        exact (j₃ hg).congr (by rw [kt.mem]) (by rw [kt.mem])
      · rw [zt, decide_eq_false hk]

end

/-! ## The comb -/

/-- The signed comb of two rounds of `J` combs of `w` teeth with one
accumulator, inlined: `R`'s words reduced, and `R` `jtoh` (or `ztoh`) of
`[hHi 0]P`, from the `2 w J` bits of `B` at `hb`, for a `B` whose additions
are exact (`SafeU`), with only the registers of `powClob`, `bAt`, the
ladder's writes and `A` changed. -/
theorem combUI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    {A : Pt} (hT : UCfgI K C P tbl st hb bAt A) (hC : Law C) (hS : HSafe2A C)
    (hfm : CombForm.ofA C.p C.a = .m3 → AM3 C)
    {s : State} {base T : Addr} {B : Nat} (hsafe : SafeU C B K.w K.J st)
    (hs : Scr s base 4096) (hf : Far s base 8192) (hM : ModOkW K.L.M 4096 C.p s.mem base)
    (ht : TableMem s T (tableWords K C tbl)) (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combUI hb st (CombForm.ofA C.p C.a) bAt bm A) s fun t =>
      Rest powClob s t ∧ Unch base ((bAt, 8 * K.L.M.n) :: lwA K A) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      OAt K C base t K.L.R (zmul (hHi B K.w st K.J 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combUI
  obtain h := hT.cfg
  obtain hA := hT.acc
  have hown := h.layout.wk.le
  have nowrap := hs.nowrap
  have hlo := h.bitsLow
  obtain hbL := h.bLe
  obtain ⟨lo, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, z, a, -⟩ := lo
  have hJ2 := h.J2
  obtain hP := h.hamb.onP
  obtain h2 := h.hamb.dbl
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  -- For `a = -3`, `b` to `bAt`; `r11 = J + 2²² (st - 1)`.
  obtain setup : WP isa (.block (K.formSetupI (CombForm.ofA C.p C.a) bAt bm ++
      [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * (st - 1)))), .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J))])) s fun u' =>
      Rest [.r4, .r11] s u' ∧ Outside base bAt (8 * K.L.M.n) s.mem u'.mem ∧
      (CombForm.ofA C.p C.a = .m3 → wordsVal u'.mem base bAt K.L.M.n = bm) ∧
      (CombForm.ofA C.p C.a ≠ .m3 → u'.mem = s.mem) ∧
      u'.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr K.J (st - 1)) :=
    VG.Proof.X25519.Arm.WP.append (formSetupI_ok K hs _ (by omega_using [hbL, hown]) bmlt)
      fun u ⟨ku, ob, bv, bm'⟩ =>
    wp_mov (op2_imm h.encRound) fun u₁ uu₁ => wp_dp (op2_imm h.encJ) fun u' uu => WP.block_nil
      ⟨(ku.mono (by simp)).trans ((uu₁.rest (by simp)).trans (uu.rest (by simp))),
        by rw [uu.mem, uu₁.mem]; exact ob,
        fun e => by rw [uu.mem, uu₁.mem]; exact bv e,
        fun e => by rw [uu.mem, uu₁.mem]; exact bm' e,
        by rw [uu.gpr, dpVal, uu₁.gpr, ← BitVec.ofNat_add, TCombCfg.hctr, Nat.add_comm]⟩
  refine WP.seq (WP.mono_syms setup fun u' ⟨ku', ob, bv, bm', gu'⟩ syu' => ?_)
  obtain ou' : Unch base [(bAt, 8 * K.L.M.n)] s.mem u'.mem := ob.unch
  obtain apB : ∀ x, (bAt + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ bAt) →
      ∀ w ∈ [(bAt, 8 * K.L.M.n)], x + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := by
    intro x hx w hw'
    rw [List.mem_singleton] at hw'
    subst hw'
    exact hx.symm
  obtain frame : Frame [⟨base, 4096⟩] s.mem u'.mem := outside_frame
    (ou'.outside (o := 0) (n := 4096) (fun w hw' => by
      rw [List.mem_singleton] at hw'; subst hw'; dsimp only; omega_using [hbL, hown])) (Nat.le_refl _)
  obtain mod' : ModOkW K.L.M 4096 C.p u'.mem base :=
    ⟨hM.n0, hM.mo, hM.tmp, hM.sep, by
      rw [ou'.wordsVal (apB _ h.bMo) (by have := hM.mo; omega_using [this, nowrap])]; exact hM.val,
      hM.inv, hM.red⟩
  obtain zero' : wordsVal u'.mem base K.zero K.L.M.n = 0 := by
    rw [ou'.wordsVal (apB _ h.bZero) (by omega_using [z, hown]), zero]
  obtain ua : wordsVal u'.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p := by
    rw [ou'.wordsVal (apB _ (h.bSlots _ (ladR_slots K.L _ (by simp [ladR, ladRo])))) (by omega_using [a, hown]),
      coeffA]
  obtain ub : wordsVal u'.mem base (K.formSI (CombForm.ofA C.p C.a) bAt).b3 K.L.M.n =
      (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p := by
    by_cases hf3 : CombForm.ofA C.p C.a = .m3
    · rw [hf3]
      show wordsVal u'.mem base bAt K.L.M.n = C.b * 2 ^ (64 * K.L.M.n) % C.p
      rw [bv hf3, hbm]
    · obtain ⟨e1, e2⟩ := formSI_b3_ne K hf3 bAt C.b
      rw [e1, e2, bm' hf3, coeffB]
  obtain iu : HCurveInputsI K C tbl base T B hb st bAt u' := by
    refine ⟨hs.of_rest ku' (by decide), hf.of_rest ku', mod',
      ht.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
      by rw [syu']; exact sym, zero', fun q hq => ?_, ua, ub⟩
    obtain hbt := h.bitsEnd
    rw [ou'.byte (fun w hw' => by
        rw [List.mem_singleton] at hw'; subst hw'; dsimp only
        exact .inr (by omega_using [hbL, hown, hlo])) (by omega_using [hbt, hq]), bits q hq]
  -- The additions' safety, from `SafeU`.
  obtain safe : ∀ k, 1 ≤ k → k ≤ st → ∀ j, 1 ≤ j → j ≤ K.J → (k - 1 = st - 1 → j < K.J) → True →
      zmul (2 * hHi B K.w st K.J k + hPartT B K.w st K.J (k - 1) j) P ≠ .infinity ∧
      zmul (2 * hHi B K.w st K.J k + hPartT B K.w st K.J (k - 1) j) P ≠ zmul (hDig B K.w st (j - 1) (k - 1)) P := by
    intro k k1 k2 j j1 j2 jt _
    obtain ⟨r, rd⟩ := hsafe (k - 1) (by omega_using [k1, k2]) j j1 j2
      (by by_cases hk : k - 1 = st - 1
          · exact .inl (jt hk)
          · exact .inr (by omega_using [hk, k1, k2]))
    rw [show k - 1 + 1 = k by omega_using [k1]] at r rd
    exact ⟨zmul_ne_inf_ofA hC hP h2 hS r, zmul_ne_ofA hC hP h2 hS rd⟩
  have hst1 := h.st1
  obtain I₀ : URounds K C P tbl base T B st hb bAt A u' True st u' := by
    rw [URounds, ite_eq_right (by omega_using [hst1])]
    exact .inl ⟨rfl, rfl, by rw [hHi_top, Int.mul_zero], ⟨iu, gu', Rest.refl _ _, Unch.refl _ _ _⟩⟩
  refine WP.seq (WP.mono_syms (countLoop_ok (Inv := URounds K C P tbl base T B st hb bAt A u' True)
    (fun k t h1 h2 I => roundU_ok hT hC hfm hd h1 h2 (safe k h1 h2) I) (fun t I => I) hst1 I₀)
    fun v I sv => ?_)
  rw [URounds, ite_eq_left rfl] at I
  refine WP.seq (WP.mono_syms (accTohI_ok h hA hT.zok hC I.ab.inp I.lp I.lz I.acc) fun w ⟨kw, uw, lw, jw⟩ sw => ?_)
  obtain iw := keepA h hA I.ab.inp hd kw (by decide) uw sw
  obtain ⟨rxy, rxz, ryz⟩ := h.layout.lad.rne
  refine WP.mono (copyI_ok h hA iw.scr (o := K.L.R) (a := A) slA_R slA_A ⟨rxy, rxz, ryz⟩
    (fun x hx y hy e => A_ne_lad h hA hy (R_lad hx) e.symm)) fun t ⟨kt, ot, ct, _⟩ _ =>
    ⟨(ku'.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans (I.ab.keep.trans
      ((kw.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
      (kt.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])))),
      (ou'.trans (unch_lwA I.ab.unch (unch_lwA uw ((Outs.unch ot).mono fun w hw =>
        List.mem_append_left _ (List.mem_append_left _ (mem_ladW_R w hw)))))).cover fun w hw' =>
        ⟨w, by simpa only [List.singleton_append] using hw', Nat.le_refl _, Nat.le_refl _⟩,
      lw.congr (p' := A) ct, OAt.congr (p' := A) ct (jw trivial)⟩

end VG.Proof.Weierstrass.Arm.TCombUI
