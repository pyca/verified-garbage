module
public import VerifiedGarbage.Proof.Ecdsa.X86.Fixed
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
public import VerifiedGarbage.Proof.Weierstrass.JacIP
public import VerifiedGarbage.Proof.Weierstrass.HambCheckS
public import VerifiedGarbage.Proof.Weierstrass.HambShortS
public import VerifiedGarbage.Proof.Weierstrass.X86.TComb

public import VerifiedGarbage.Proof.Weierstrass.Law3
public import VerifiedGarbage.Proof.Framework.X86.NoXmm
public import VerifiedGarbage.Impl.Weierstrass.XyzzIP
import VerifiedGarbage.Proof.Ecdsa.X86.Stages
import VerifiedGarbage.Proof.Ecdsa.X86.Lays

/-! # Layout and table facts for the x86 fixed-base comb -/

@[expose] public section

namespace VG.Proof.Ecdsa.X86
open VG VG.X86 VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86
open VG.Proof.Mont.X86 VG.Proof.Mont VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

/-- What the code needs of a comb's shape: its windows cover the scalar's
`64 n` bits, the last one in part. The comb with Booth's digits clears the
bits past them, in the word past the table of bits; the comb by complete
additions reads only the scalar's bits, so its top window must be partial. -/
structure CombOk (c : Cfg) (d : CombData) : Prop where
  w : 1 ≤ d.w ∧ d.w < 9
  cover : 64 * c.n ≤ d.w * c.combJ d.w ∧ d.w * c.combJ d.w ≤ 64 * c.n + 8
  jac : d.jac = true → d.w * c.combJ d.w ≤ 64 * c.n + 4
  top : d.ham = false → d.jac = false → d.w * (c.combJ d.w - 1) ≤ 64 * c.n ∧ 64 * c.n < d.w * c.combJ d.w
  /-- Where Hamburg's comb covers short scalars (`Cfg.combShort`: the curve's
  scalars are shorter than their `64 n` bits): its bits are at most `k`'s, and
  `n < 2^(8 len)`. -/
  short : d.ham = true → 8 * c.C.len < 64 * c.n →
    8 * c.C.len + 2 * d.w ≤ 64 * c.n + 1 ∧ c.C.n < 2 ^ (8 * c.C.len)
  /-- Where it takes `k mod n` first (`Cfg.combRed`: its bits are no more than
  the scalars'): the words it expands fit before the fourth table of bits ends,
  and `2^(8 len) ≤ 2 n` (a scalar of `len` bytes is below `2 n`). -/
  red : d.ham = true → 8 * c.C.len < 64 * c.n → c.hamN d.w ≤ 8 * c.C.len →
    c.n ≤ 8 ∧ 2 ^ (8 * c.C.len) ≤ 2 * c.C.n

/-- What Hamburg's comb needs of its tables: in two rounds (`combH`, `combB`),
that they are `P = [1/2]G`'s (`HambOk`), and for `a = -3`, whose comb adds
by the incomplete additions, at least two combs a round, below `n` but the top
one (`HSafe`); in four rounds (`hc4`, `combC`, for `a = -3`), `HambOk` of the
combs' rows, half as many, and `HambS` of the top comb's scaled rows after
them, with `HSafe`. -/
def HFacts (c : Cfg) (d : CombData) : Prop :=
  if c.hc4 = true then
    ∃ P tbl S, d.tbl = tbl ++ S ∧ HambOk c.C P (c.hamNc d.w / 2) d.w 4 tbl ∧
      HambS c.C P (c.hamNc d.w / 2) d.w 4 S ∧ c.combForm = .m3 ∧ HSafe c.C (c.hamNc d.w / 2) d.w 4 ∧
      2 ≤ c.hamNc d.w / 2 ∧ c.hamNc d.w % 2 = 0
  else (∃ P, HambOk c.C P (c.hamNc d.w) d.w 2 d.tbl) ∧
    (c.combForm = .m3 → HSafe c.C (c.hamNc d.w) d.w 2 ∧ 2 ≤ c.hamNc d.w)

/-- `HFacts` in two rounds. -/
theorem HFacts.of2 {c : Cfg} {d : CombData} (h4 : c.hc4 = false)
    (hP : ∃ P, HambOk c.C P (c.hamNc d.w) d.w 2 d.tbl)
    (hS : c.combForm = .m3 → HSafe c.C (c.hamNc d.w) d.w 2 ∧ 2 ≤ c.hamNc d.w) : HFacts c d := by
  unfold HFacts; rw [h4]; exact ⟨hP, hS⟩

/-- What `Cfg.sFix` needs of `(e, x, y)` (`Cfg.fix`): `0 < e < n - e`, and
`(x, y)` and `(x, p - y)`, reduced, are `[e]G` and `[n - e]G`. -/
structure FixOk (c : Cfg) (e x y : Nat) : Prop where
  e0 : 0 < e
  en : 2 * e < c.C.n
  xlt : x < c.C.p
  ylt : 0 < y ∧ y < c.C.p
  mul : Spec.Weierstrass.mul e (Spec.Weierstrass.G c.C) = ptN c.C (x, y)
  mulN : Spec.Weierstrass.mul (c.C.n - e) (Spec.Weierstrass.G c.C) = ptN c.C (x, c.C.p - y)

/-- What the comb of `TCombCfg.combS` (`Cfg.short = some (J, w')`) needs of
its table and the curve: `J` combs of the table's `w` teeth and a top comb of
`w'` whose `N = 2 (w J + w')` bits are at most `k`'s words' and room for `n`;
the words `Cfg.prepRed` expands fit before the fourth table of bits ends, and
`k`, below `2^(8 len)` for short scalars (`Cfg.combShort`) and else
`2^(64 n)`, is below `2 n`; the table's rows (`sSpec`) are `P`'s, the group's
facts (`SSafe`), and the last addition exact for every `k < n` but the two
scalars of `Cfg.fix`, whose `FixOk` holds. -/
structure SFacts (c : Cfg) (d : CombData) (J w' : Nat) : Prop where
  ww : 6 ≤ d.w ∧ d.w ≤ 8
  wq : 2 ≤ w' ∧ w' ≤ 8
  jb : 1 ≤ J ∧ J < 256
  bits : 2 * (d.w * J + w') ≤ 64 * c.n
  n4 : 2 * (d.w * J + w') % 4 = 0
  k4 : 2 * d.w * J % 4 = 0
  ev : c.rowR = true ∨ c.n % 2 = 0
  nN : c.C.n ≤ 2 ^ (2 * (d.w * J + w'))
  red : c.n ≤ 8 ∧ (if c.combShort then 2 ^ (8 * c.C.len) else 2 ^ (64 * c.n)) ≤ 2 * c.C.n
  rows : ∃ P, GRows c.C P (sSpec d.w J w') d.tbl
  safe : SSafe c.C (2 * (d.w * J + w'))
  last : ∀ k < c.C.n, (∀ e x y, c.fix = some (e, x, y) → k ≠ e ∧ k ≠ c.C.n - e) → ¬ (c.C.n : Int) ∣
    (2 * gPart (k + (2 ^ (2 * (d.w * J + w')) - 1 - c.C.n) / 2) (sTs d.w J w') 1 0 +
      gPart (k + (2 ^ (2 * (d.w * J + w')) - 1 - c.C.n) / 2) (sTs d.w J w') 0 1 -
      gDig (k + (2 ^ (2 * (d.w * J + w')) - 1 - c.C.n) / 2) 0 d.w 0)
  fix : ∀ e x y, c.fix = some (e, x, y) → FixOk c e x y
  /-- For the comb's additions woven with the selection (`Cfg.woven`): at most six
  accumulators, a full comb before the last, and calls that keep the XMM registers. -/
  woven : c.woven = true → c.n ≤ 6 ∧ 2 ≤ J ∧ ∀ op ∈ maddZIP (c.scombCfg d J w').S (c.scombCfg d J w').A
    (c.scombCfg d J w').E (c.scombCfg d J w').D.x, VG.X86.NoXmm.scalarP (opCode (c.scombCfg d J w').F op) = true
  /-- For the comb of `J + 1` combs of `w` teeth (`Cfg.folded`): its top comb as wide as the others, and
  `J + 1` combs that the counter's low byte holds. -/
  folded : c.folded = true → w' = d.w ∧ J + 1 < 256

/-- What the comb needs of its tables: they are `G`'s, and for the comb with
Booth's digits and Jacobian additions, `G` has the prime order `n` (no digit's
term meets the sum below it) and `a = -3`. Hamburg's signed comb (`d.ham`) has
at least seven teeth (its code finds a table's row by a shift) and the tables
`HFacts` asks for, or, for the comb of `TCombCfg.combS` (`Cfg.short`),
`SFacts`. -/
def CombTbls (c : Cfg) : Prop :=
  ∀ d, c.comb = some d → (d.ham = false → CombOkW c.C d.w (c.combJ d.w) d.tbl d.start ∧
    (d.jac = true → BoothOk c.C d.w (c.combJ d.w) (2 ^ (64 * c.n)) ∧ AM3 c.C)) ∧
    (d.ham = true → (c.short = none → 7 ≤ d.w ∧ HFacts c d) ∧
      ∀ J w', c.short = some (J, w') → SFacts c d J w')

variable {c : Cfg}

/-- The facts of `CombOk.short`, from the curve's comb. -/
theorem CombOk.shortOf {d : CombData} (hd : CombOk c d) (hcd : c.comb = some d) (h : c.combShort = true) :
    8 * c.C.len + 2 * d.w ≤ 64 * c.n + 1 ∧ c.C.n < 2 ^ (8 * c.C.len) := by
  unfold Cfg.combShort at h
  rw [hcd, Bool.and_eq_true, decide_eq_true_iff] at h
  exact hd.short h.1 h.2

/-- The facts of `CombOk.red`, from the curve's comb. -/
theorem CombOk.redOf {d : CombData} (hd : CombOk c d) (hcd : c.comb = some d) (h : c.combRed = true) :
    c.n ≤ 8 ∧ 2 ^ (8 * c.C.len) ≤ 2 * c.C.n := by
  have h' := h
  unfold Cfg.combRed at h'
  rw [hcd, Bool.and_eq_true, decide_eq_true_iff] at h'
  have hs := h'.1
  unfold Cfg.combShort at hs
  rw [hcd, Bool.and_eq_true, decide_eq_true_iff] at hs
  exact hd.red hs.1 hs.2 h'.2

/-- A comb changes nothing of the bits the signature drops from its digest. -/
theorem Cfg.sh_withComb (c : Cfg) (d : CombData) : Cfg.sh { c with comb := some d } = c.sh := rfl

theorem Cfg.sh_withComb4 (c : Cfg) (d : CombData) : Cfg.sh { c with comb := some d, hc4 := true } = c.sh := rfl

/-- A curve the proof supports, with a comb: its tables change nothing of what the proof needs
of the curve. -/
theorem CfgOk.withComb (h : CfgOk c) (d : CombData) : CfgOk { c with comb := some d } := by
  rcases h with ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩
  exact ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩

/-- ... and with the comb of `TCombCfg.combS` or not (`short`). -/
theorem CfgOk.withShort (h : CfgOk c) (o : Option (Nat × Nat)) : CfgOk { c with short := o } := by
  rcases h with ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩
  exact ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩

/-- ... and with the scalars its comb cannot give or not (`fix`). -/
theorem CfgOk.withFix (h : CfgOk c) (o : Option (Nat × Nat × Nat)) : CfgOk { c with fix := o } := by
  rcases h with ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩
  exact ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩

/-- ... and with its additions woven with the selection or not (`woven`). -/
theorem CfgOk.withWoven (h : CfgOk c) (b : Bool) : CfgOk { c with woven := b } := by
  rcases h with ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩
  exact ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩

/-- ... and with its rounds one loop or not (`looped`). -/
theorem CfgOk.withLooped (h : CfgOk c) (b : Bool) : CfgOk { c with looped := b } := by
  rcases h with ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩
  exact ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩

/-- ... and with every comb of the table's teeth or not (`folded`). -/
theorem CfgOk.withFolded (h : CfgOk c) (b : Bool) : CfgOk { c with folded := b } := by
  rcases h with ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩
  exact ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩

/-- ... and with its rows selected from the counter's low byte or not (`rowR`). -/
theorem CfgOk.withRowR (h : CfgOk c) (b : Bool) : CfgOk { c with rowR := b } := by
  rcases h with ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩
  exact ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩

/-- ... and with its scans of the table as calls or not (`selFn`). -/
theorem CfgOk.withSelFn (h : CfgOk c) (b : Bool) : CfgOk { c with selFn := b } := by
  rcases h with ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩
  exact ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩

/-- ... and with its comb in four rounds or not (`hc4`). -/
theorem CfgOk.withHc4 (h : CfgOk c) (b : Bool) : CfgOk { c with hc4 := b } := by
  rcases h with ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩
  exact ⟨a, b, c', d', e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩

theorem combW_eq (c : Cfg) (d : CombData) : combW (c.combCfg d).toComb = slW c [RX, RY, RZ, TX, TY, TZ, PT,
    T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] := rfl

theorem combSlots_eq (c : Cfg) (d : CombData) : combSlots (c.combCfg d).toComb = [AP, EM, ZERO, RX, RY,
    RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ].map c.sl := rfl

/-- The comb with Booth's digits clears at most the word past the table of `k`'s bits. -/
theorem zw_le {d : CombData} (hd : CombOk c d) (hj : d.jac = true) : 4 * (c.combCfg d).zw ≤ 4 := by
  have := hd.cover
  have := hd.jac hj
  show 4 * ((d.w * c.combJ d.w - 64 * c.n + 3) / 4) ≤ 4
  omega_using [this]

/-- The words past the scalar's bits that a comb's windows cover. -/
theorem zw_le8 {d : CombData} (hd : CombOk c d) : 4 * (c.combCfg d).zw ≤ 8 := by
  have := hd.cover
  show 4 * ((d.w * c.combJ d.w - 64 * c.n + 3) / 4) ≤ 8
  omega_using [this]

theorem combJ_bounds {d : CombData} (hc : CfgOk c) (hd : CombOk c d) :
    1 ≤ c.combJ d.w ∧ c.combJ d.w ≤ 64 * c.n + 8 := by
  have h0 := hc.n0
  have hc' := hd.cover
  have hw := hd.w
  have : c.combJ d.w ≤ d.w * c.combJ d.w := Nat.le_mul_of_pos_left _ (by omega_using [hw])
  refine ⟨Nat.pos_of_ne_zero fun h => ?_, by omega_using [hc', this]⟩
  rw [h, Nat.mul_zero] at hc'; omega_using [h0, hc']

theorem combLay {d : CombData} (hc : CfgOk c) (hd : CombOk c d) : CombLay (c.combCfg d).toComb size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hJ : (c.combCfg d).toComb.J = c.combJ d.w := by rw [TCombCfg.toComb_J]; rfl
  have hJb := combJ_bounds hc hd
  refine ⟨?_, rcbApart_of hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (lr := [AP, EM, RX, RY, RZ, TX, TY, TZ]) rfl rfl (by decide) (by decide), ?_,
    map_sl_nodup hn (l := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (by decide), ⟨by rw [hJ]; omega_using [hJb], by rw [hJ]; omega_using [h7, hJb]⟩, ?_, ?_, ?_⟩
  · exact lay_map hc rfl rfl rfl (l := [AP, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ]) (by decide)
  · exact map_sl_disj hn (l₁ := [AP, EM, ZERO])
      (l₂ := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (by decide)
  · rw [hJ]; show c.wk + 4 * c.combJ d.w ≤ 8192; rw [wk_eq]; omega_using [h7, hJb]
  · show c.wk + 3 < 4096; rw [wk_eq]; omega_using [hn]
  · intro w hw
    rw [combW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
      decide
    exact Or.inr (sl_below_wk c (hl i hi))

/-- The comb's slots are below the functions' own working space. -/
theorem combWsl (hc : CfgOk c) (d : CombData) :
    ∀ x, x ∈ combSlots (c.combCfg d).toComb → x + 8 * (c.combCfg d).M.n ≤ (c.combCfg d).wk := by
  have h7 := hc.n10
  rw [combSlots_eq]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have : ∀ i ∈ [AP, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ], i < 45 := by decide
  exact sl_below_wk c (this i hi)

theorem tcombLay {d : CombData} (hc : CfgOk c) (hd : CombOk c d) : TCombLay (c.combCfg d) size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hz := zw_le8 hd
  have hbits : (c.combCfg d).bits = bitsAt c.n 0 := rfl
  have hk : (c.combCfg d).kbytes = 64 * c.n := rfl
  have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by decide
  refine ⟨combLay hc hd, rfl, combWsl hc d, sl_below_wk c (i := MP) (by decide),
    sl_below_wk c (i := TMP) (by decide), .inr (wk_below_bits c 0), (by change 64 ≤ 8192; decide),
    ?_, ?_, ?_, hd.w, hd.cover.1, ?_, ?_, ?_, ?_,
    ⟨hn, show c.n ≤ 12 by omega_using [h7]⟩, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact .inl (by change 64 ≤ c.sl MP; rw [sl_eq]; omega_using [])
    · exact .inl (by change 64 ≤ c.sl TMP; rw [sl_eq]; omega_using [])
    · rw [combSlots_eq] at hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact .inl (by change 64 ≤ c.sl i; rw [sl_eq]; omega_using [])
  · change 64 ≤ c.wk; rw [wk_eq]; omega_using [h7]
  · exact .inl (by change 64 ≤ bitsAt c.n 0; rw [bitsAt_eq]; omega_using [])
  · rw [hbits, hk, bitsAt_eq]; change _ ≤ 8192; omega_using [h7, hz]
  · rw [hbits, hk, bitsAt_eq]; omega_using []
  · intro w hw
    rw [combW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact .inr (by rw [hbits]; exact sl_below_bits c (hl i hi) 0 0)
  · intro x hx
    rw [hbits, hk]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr (sl_below_bits c (i := MP) (by decide) 0 _)
    · rw [combSlots_eq] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have : ∀ i ∈ [AP, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ], i < 45 := by decide
      exact .inr (sl_below_bits c (this i hi) 0 _)
  · show 64 + 8 * c.n * 21 = 64 + 8 * c.n * 20 + 8 * c.n
    rw [Nat.mul_succ]; omega_using []
  · show 16 * c.n * 2 ^ (d.w - 1) < 2 ^ 31
    have : 2 ^ (d.w - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by have := hd.w; omega_using [this])
    have : 16 * c.n * 2 ^ (d.w - 1) ≤ 16 * 9 * 2 ^ 7 := Nat.mul_le_mul (by omega_using [h7]) this
    omega_using [this]

theorem mont_lt (hc : CfgOk c) (x : Nat) : c.mont x < c.C.p :=
  Nat.mod_lt _ (by have := hc.p_ge; omega_using [this])

/-- The comb's constants, from its tables' facts. -/
theorem tcombVals {d : CombData} (hc : CfgOk c) (hC : Law c.C)
    (hd : CombOkW c.C d.w (c.combJ d.w) d.tbl d.start) : TCombVals (c.combCfg d) c.C d.tbl where
  len := hd.len
  lenH := hd.lenH
  unit := unitMod_pow_two hc.p_odd _
  one_lt := mont_lt hc 1
  one := by
    show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
    rw [toM_cmont hc]; rfl
  entry j hj m hm := by
    rw [combPtW, show (c.combCfg d).w = d.w from rfl, hd.entry j hj m hm]
    exact rep_affine' hC _ _
  start_lt := ⟨mont_lt hc _, mont_lt hc _⟩
  start := by
    show Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (c.mont d.start.1))
      (toM c.C.p (2 ^ (64 * c.n)) (c.mont d.start.2)) 1 _
    rw [toM_cmont hc, toM_cmont hc, show (c.combCfg d).H = 2 ^ (d.w - 1) from rfl,
      show (c.combCfg d).w = d.w from rfl, show (c.combCfg d).J = c.combJ d.w from rfl, hd.start]
    exact rep_affine' hC _ _
  fn := hc.fp


end VG.Proof.Ecdsa.X86
