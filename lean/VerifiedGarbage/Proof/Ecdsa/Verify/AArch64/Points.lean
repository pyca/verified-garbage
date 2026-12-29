module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Window

public import VerifiedGarbage.Impl.Ecdsa.AArch64
public import VerifiedGarbage.Proof.Weierstrass.AArch64.AddCall
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLays
public import VerifiedGarbage.Proof.Ecdh.AArch64.Window
public import VerifiedGarbage.Proof.Weierstrass.CombW
import VerifiedGarbage.Proof.Ecdsa.AArch64.Padd
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
import VerifiedGarbage.Proof.Ecdh.AArch64.Peer
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Ecdsa.AArch64.SlotOps
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
import VerifiedGarbage.Proof.Framework.Block
import Batteries.Logic
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Front
import VerifiedGarbage.Proof.Ecdsa.AArch64.Scalar
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Ecdsa.AArch64.Middle
import VerifiedGarbage.Proof.Ecdsa.AArch64.Flags
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import VerifiedGarbage.Proof.Framework.AArch64.Inline

/-! ### `Ecdsa.Verify.AArch64.Scalars`, which this module and modules that import it used -/

section

/-!
# ECDSA verification on AArch64: `u` and `v`

`mid_ok`: from what `front_ok` leaves, `scalars` ands the masks of `r` and
`s` in `[1, n-1]` into the flag and computes `s R mod n`, the signature's
power modulo `n` gives `w = s^(n-2)` (in Montgomery form), and `uv` computes
`r R mod n` (`RM'`) and `u = e w` and `v = r w` modulo `n`, out of
Montgomery's form (`U`, `V`), with the multiplications of `Proof/Mont`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64
open VG.Impl.Ecdh.AArch64 (PX PY)
open VG.Impl.Ecdsa.Verify.AArch64 (SM' EM' RM' UM VM U V)

variable {c : Cfg}

/-- The slots `mid_ok` writes. -/
abbrev midW : List Nat := [SM', TMP, ACC, PT, EM', RM', UM, VM, U, V]

/-- After `u` and `v`. -/
structure Mid (c : Cfg) (s₀ : State) (base : Addr) (g : Reg → BitVec 64) (s : State) : Prop where
  scr : Scr s base (size c)
  wr : s.wr = s₀.wr
  rd : s.rd = s₀.rd
  fixed : Fixed c base g s.mem
  rx : sv c base s RX = 0
  ry : sv c base s RY = c.mont 1
  rz : sv c base s RZ = 0
  flag : word s.mem base (c.sl FLAG) =
    mask (KeyOk c s₀ ∧ (0 < sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧ (0 < sigS c s₀ ∧ sigS c s₀ < c.C.n))
  px_lt : sv c base s PX < c.C.p
  py_lt : sv c base s PY < c.C.p
  px : toM c.C.p (2 ^ (64 * c.n)) (sv c base s PX) =
    if KeyOk c s₀ then Fin.ofNat c.C.p (keyX c s₀) else Fin.ofNat c.C.p c.C.gx
  py : toM c.C.p (2 ^ (64 * c.n)) (sv c base s PY) =
    if KeyOk c s₀ then Fin.ofNat c.C.p (keyY c s₀) else Fin.ofNat c.C.p c.C.gy
  rm_lt : sv c base s RM' < c.C.n
  rm : toM c.C.n (2 ^ (64 * c.n)) (sv c base s RM') = Fin.ofNat c.C.n (sigR c s₀)
  u_lt : sv c base s U < c.C.n
  u : Fin.ofNat c.C.n (sv c base s U) =
    Fin.ofNat c.C.n (dig c s₀ >>> c.sh) * Fin.ofNat c.C.n (sigS c s₀) ^ (c.C.n - 2)
  v_lt : sv c base s V < c.C.n
  v : Fin.ofNat c.C.n (sv c base s V) =
    Fin.ofNat c.C.n (sigR c s₀) * Fin.ofNat c.C.n (sigS c s₀) ^ (c.C.n - 2)
  unch : Unch base [(0, size c)] s₀.mem s.mem
  syms : s.syms = s₀.syms
  k : sv c base s K = sigR c s₀

theorem scalars_eq (c : Cfg) : Impl.Ecdsa.Verify.AArch64.Cfg.scalars c =
    .seq (.block (c.checkRange (c.sl K) ++ c.checkRange (c.sl PT)))
      (c.mulNP (c.sl SM') (c.sl PT) (c.sl R2N)) := rfl

theorem uv_eq (c : Cfg) : Impl.Ecdsa.Verify.AArch64.Cfg.uv c =
    .seq (c.mulNP (c.sl EM') (c.sl D) (c.sl R2N))
    (.seq (c.mulNP (c.sl RM') (c.sl K) (c.sl R2N))
    (.seq (c.mulNP (c.sl UM) (c.sl EM') (c.sl ACC))
    (.seq (c.mulNP (c.sl VM) (c.sl RM') (c.sl ACC))
    (.seq (c.mulNP (c.sl U) (c.sl UM) (c.sl ONE))
      (c.mulNP (c.sl V) (c.sl VM) (c.sl ONE)))))) := rfl

/-- One multiplication modulo `n`, on numbered slots: it keeps the modulus and
every other slot but the temporary area's. -/
theorem mulN_ok (hc : BaseCfgOk c) {base : Addr} {s : State} (hs : Scr s base (size c))
    (hMN : ModOkA c.MN' (size c) c.C.n s.mem base) {o a b : Nat} (ho : o < 45) (ha : a < 45) (hb : b < 45)
    (hB : sv c base s b < c.C.n) (hoN : o ≠ MN)
    (hoT : o ≠ TMP := by decide) (haT : a ≠ TMP := by decide) (hbT : b ≠ TMP := by decide) :
    WP isa (c.mulNP (c.sl o) (c.sl a) (c.sl b)) s fun s' =>
      Scr s' base (size c) ∧ ModOkA c.MN' (size c) c.C.n s'.mem base ∧
      (∀ r, r ∉ clob c.n → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      Unch base (slW c [o, TMP]) s.mem s'.mem ∧
      (∀ {i}, i < 45 → i ≠ o → i ≠ TMP → sv c base s' i = sv c base s i) ∧
      sv c base s' o < c.C.n ∧
      sv c base s' o * 2 ^ (64 * c.n) % c.C.n = sv c base s a * sv c base s b % c.C.n := by
  have h7 := hc.n10
  have hn := hs.nowrap
  exact WP.mono (slMulN_ok hc hs hMN ho ha hb hoT haT hbT hB) fun s' ⟨k, lt, e⟩ =>
    ⟨k.scr hs, hMN.keepA64 (j := MN) (by decide) rfl rfl rfl rfl h7 hn k (Ne.symm hoN) (by decide),
      k.gpr, k.rd, k.wr, unch_slots (MN'_n c) rfl k.unch (l := [o, TMP]) (by simp) (by simp),
      fun hi h₁ h₂ => sv_keep (MN'_n c) rfl h7 hn k hi h₁ h₂, lt, e⟩

/-- The checks of `r` and `s`, `w = s^(n-2)`, `u` and `v`. -/
theorem mid_ok (hc : BaseCfgOk c) {s₀ : State} {base : Addr} {g : Reg → BitVec 64} {s : State}
    (hF : Front c s₀ base g s) {rest : Prog isa} {Q : State → Prop}
    (h : ∀ s', Mid c s₀ base g s' → WP isa rest s' Q) :
    WP isa (.seq (Impl.Ecdsa.Verify.AArch64.Cfg.scalars c) (.seq c.nPow
      (.seq (Impl.Ecdsa.Verify.AArch64.Cfg.uv c) rest))) s Q := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hF.scr.nowrap
  obtain hnR := unitMod_pow_two hc.n_odd (64 * c.n)
  have hn3 := hc.n_ge
  have F := hF.fixed
  obtain hf : c.sl FLAG + 8 ≤ size c := by have := sl_le c h7 (i := FLAG) (by decide); omega_using [h0, this]
  obtain hr2lt : ∀ {m : Mem}, wordsVal m base (c.sl R2N) c.n = 2 ^ (64 * c.n) * 2 ^ (64 * c.n) % c.C.n →
      wordsVal m base (c.sl R2N) c.n < c.C.n := fun h => by rw [h]; exact Nat.mod_lt _ (by omega_using [hn3])
  rw [scalars_eq]
  -- The checks.
  refine WP.seq (WP.seq ?_)
  rw [WP.block_append_iff]
  refine WP.mono_syms (checkRange_ok c hF.scr h0 (sl_le c h7 (i := K) (by decide)) (sl_le c h7 (i := MN) (by decide))
    hf (sl_mod8 c K) (sl_mod8 c MN) (sl_mod8 c FLAG)) fun s₁ ⟨f₁, k₁, O₁⟩ sy₁ => ?_
  obtain hs₁ := hF.scr.of_keepRegs k₁ (by decide)
  obtain v₁ : ∀ {i}, i < 45 → i ≠ FLAG → sv c base s₁ i = sv c base s i := fun hi hf =>
    sv_flag O₁ h0 h7 hn hi hf
  refine WP.mono_syms (checkRange_ok c hs₁ h0 (sl_le c h7 (i := PT) (by decide)) (sl_le c h7 (i := MN) (by decide))
    hf (sl_mod8 c PT) (sl_mod8 c MN) (sl_mod8 c FLAG)) fun s₂ ⟨f₂, k₂, O₂⟩ sy₂ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain v₂ : ∀ {i}, i < 45 → i ≠ FLAG → sv c base s₂ i = sv c base s i := fun hi hf =>
    (sv_flag O₂ h0 h7 hn hi hf).trans (v₁ hi hf)
  obtain U₂ : Unch base [(c.sl FLAG, 8)] s.mem s₂.mem := by
    have := O₁.unch.trans O₂.unch
    exact this.mono fun w hw => by simpa using hw
  obtain F₂ := F.unch h7 hn fixedOk_flag U₂
  obtain flag₂ : word s₂.mem base (c.sl FLAG) =
      mask (KeyOk c s₀ ∧ (0 < sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧ (0 < sigS c s₀ ∧ sigS c s₀ < c.C.n)) := by
    have hk : wordsVal s.mem base (c.sl K) c.n = sigR c s₀ := hF.k
    have hmn : wordsVal s.mem base (c.sl MN) c.n = c.C.n := F.mn
    obtain hpt₁ : wordsVal s₁.mem base (c.sl PT) c.n = sigS c s₀ := (v₁ (by decide) (by decide)).trans hF.pt
    obtain hmn₁ : wordsVal s₁.mem base (c.sl MN) c.n = c.C.n := (v₁ (by decide) (by decide)).trans F.mn
    rw [f₂, f₁, hF.flag, mask_and, mask_and, hmn₁, hmn, hk, hpt₁]
    simp only [and_assoc]
  -- `s R mod n`.
  refine WP.mono_syms (mulN_ok hc hs₂ (modN_of hc F₂.mn) (o := SM') (a := PT) (b := R2N) (by decide) (by decide)
    (by decide) (hr2lt F₂.r2n) (by decide)) fun s₃ ⟨hs₃, M₃, g₃, rd₃, wr₃, U₃, v₃, lt₃, e₃⟩ sy₃ => ?_
  obtain F₃ := F₂.unch h7 hn (fixedOk_slW (by decide)) U₃
  obtain sm₃ : toM c.C.n (2 ^ (64 * c.n)) (sv c base s₃ SM') = Fin.ofNat c.C.n (sigS c s₀) := by
    rw [toM_r2 hnR (by rw [e₃, show sv c base s₂ R2N = _ from F₂.r2n]), v₂ (by decide) (by decide), hF.pt]
  -- `w = s^(n-2)`.
  refine WP.seq (WP.mono_syms (nPow_ok hc hs₃ M₃ lt₃)
    fun s₄ ⟨K₄, U₄, lt₄, v₄⟩ sy₄ => ?_)
  obtain hs₄ := hs₃.of_keepRegs K₄ (x0_not_powClob h7)
  obtain F₄ := F₃.unch h7 hn (fixedOk_chainWc hc) U₄
  obtain e₄ : ∀ {i}, i < 45 → i ∉ [ACC, TMP] → sv c base s₄ i = sv c base s₃ i := fun hi hl =>
    sv_unch U₄ h7 hn hi (apart_chainWc hc hi hl)
  obtain w₄ : toM c.C.n (2 ^ (64 * c.n)) (sv c base s₄ ACC) = Fin.ofNat c.C.n (sigS c s₀) ^ (c.C.n - 2) := by
    rw [← sm₃]; exact v₄
  -- `u` and `v`.
  rw [uv_eq]
  refine WP.seq ?_
  refine WP.seq (WP.mono_syms (mulN_ok hc hs₄ (modN_of hc F₄.mn) (o := EM') (a := D) (b := R2N) (by decide)
    (by decide) (by decide) (hr2lt F₄.r2n) (by decide)) fun s₅ ⟨hs₅, M₅, g₅, rd₅, wr₅, U₅, v₅, lt₅, e₅⟩ sy₅ => ?_)
  obtain F₅ := F₄.unch h7 hn (fixedOk_slW (by decide)) U₅
  refine WP.seq (WP.mono_syms (mulN_ok hc hs₅ M₅ (o := RM') (a := K) (b := R2N) (by decide)
    (by decide) (by decide) (hr2lt F₅.r2n) (by decide)) fun s₆ ⟨hs₆, M₆, g₆, rd₆, wr₆, U₆, v₆, lt₆, e₆⟩ sy₆ => ?_)
  obtain F₆ := F₅.unch h7 hn (fixedOk_slW (by decide)) U₆
  obtain acc₆ : sv c base s₆ ACC = sv c base s₄ ACC := by
    rw [v₆ (by decide) (by decide) (by decide), v₅ (by decide) (by decide) (by decide)]
  refine WP.seq (WP.mono_syms (mulN_ok hc hs₆ M₆ (o := UM) (a := EM') (b := ACC) (by decide)
    (by decide) (by decide) (acc₆ ▸ lt₄) (by decide)) fun s₇ ⟨hs₇, M₇, g₇, rd₇, wr₇, U₇, v₇, lt₇, e₇⟩ sy₇ => ?_)
  obtain F₇ := F₆.unch h7 hn (fixedOk_slW (by decide)) U₇
  obtain acc₇ : sv c base s₇ ACC = sv c base s₄ ACC := by
    rw [v₇ (by decide) (by decide) (by decide), acc₆]
  refine WP.seq (WP.mono_syms (mulN_ok hc hs₇ M₇ (o := VM) (a := RM') (b := ACC) (by decide)
    (by decide) (by decide) (acc₇ ▸ lt₄) (by decide))
    fun s₈ ⟨hs₈, M₈, g₈, rd₈, wr₈, U₈, v₈, lt₈, e₈⟩ sy₈ => ?_)
  obtain F₈ := F₇.unch h7 hn (fixedOk_slW (by decide)) U₈
  refine WP.seq (WP.mono_syms (mulN_ok hc hs₈ M₈ (o := U) (a := UM) (b := ONE) (by decide)
    (by decide) (by decide) (by rw [show sv c base s₈ ONE = 1 from F₈.one]; omega_using [hn3]) (by decide))
    fun s₉ ⟨hs₉, M₉, g₉, rd₉, wr₉, U₉, v₉, lt₉, e₉⟩ sy₉ => ?_)
  obtain F₉ := F₈.unch h7 hn (fixedOk_slW (by decide)) U₉
  refine WP.mono_syms (mulN_ok hc hs₉ M₉ (o := V) (a := VM) (b := ONE) (by decide)
    (by decide) (by decide) (by rw [show sv c base s₉ ONE = 1 from F₉.one]; omega_using [hn3, lt₃, e₃, lt₄, lt₅, e₅, lt₆, e₆, lt₇, e₇, lt₈, e₈, lt₉, e₉]) (by decide))
    fun s₁₀ ⟨hs₁₀, M₁₀, g₁₀, rd₁₀, wr₁₀, U₁₀, v₁₀, lt₁₀, e₁₀⟩ sy₁₀ => h s₁₀ ?_
  obtain F₁₀ := F₉.unch h7 hn (fixedOk_slW (by decide)) U₁₀
  -- What changed: the flag and `midW`.
  obtain UW : Unch base ([(c.sl FLAG, 8)] ++ chainWc c ++ slW c midW) s.mem s₁₀.mem := by
    refine (U₂.trans (U₃.trans (U₄.trans (U₅.trans (U₆.trans (U₇.trans (U₈.trans (U₉.trans
      U₁₀)))))))).mono fun w hw => ?_
    simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw ⊢
    grind
  obtain hmw : ∀ i, i ∉ midW → i ∉ [ACC, TMP] := fun i hl h => hl (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide)
  obtain a : ∀ {i}, i < 45 → i ∉ midW → i ≠ FLAG → sv c base s₁₀ i = sv c base s i := fun hi hl hf =>
    sv_unch UW h7 hn hi (apart_append (apart_append (apart_flag h0 hf) (apart_chainWc hc hi (hmw _ hl)))
      (apart_slW hl))
  -- The values.
  obtain d₄ : sv c base s₄ D = dig c s₀ >>> c.sh := by
    rw [e₄ (by decide) (by decide), v₃ (by decide) (by decide) (by decide), v₂ (by decide) (by decide), hF.d]
  obtain k₄ : sv c base s₄ K = sigR c s₀ := by
    rw [e₄ (by decide) (by decide), v₃ (by decide) (by decide) (by decide), v₂ (by decide) (by decide), hF.k]
  obtain em₆ : toM c.C.n (2 ^ (64 * c.n)) (sv c base s₆ EM') = Fin.ofNat c.C.n (dig c s₀ >>> c.sh) := by
    rw [v₆ (i := EM') (by decide) (by decide) (by decide),
      toM_r2 hnR (by rw [e₅, show sv c base s₄ R2N = _ from F₄.r2n]), d₄]
  obtain rm₆ : toM c.C.n (2 ^ (64 * c.n)) (sv c base s₆ RM') = Fin.ofNat c.C.n (sigR c s₀) := by
    rw [toM_r2 hnR (by rw [e₆, show sv c base s₅ R2N = _ from F₅.r2n]),
      v₅ (i := K) (by decide) (by decide) (by decide), k₄]
  obtain um₈ : toM c.C.n (2 ^ (64 * c.n)) (sv c base s₈ UM) =
      Fin.ofNat c.C.n (dig c s₀ >>> c.sh) * Fin.ofNat c.C.n (sigS c s₀) ^ (c.C.n - 2) := by
    rw [v₈ (i := UM) (by decide) (by decide) (by decide), toM_mul hnR e₇, em₆, acc₆, w₄]
  obtain vm₈ : toM c.C.n (2 ^ (64 * c.n)) (sv c base s₈ VM) =
      Fin.ofNat c.C.n (sigR c s₀) * Fin.ofNat c.C.n (sigS c s₀) ^ (c.C.n - 2) := by
    rw [toM_mul hnR e₈, v₇ (i := RM') (by decide) (by decide) (by decide), rm₆, acc₇, w₄]
  obtain U' : Unch base (chainWc c ++ slW c midW) s₂.mem s₁₀.mem := by
    refine (U₃.trans (U₄.trans (U₅.trans (U₆.trans (U₇.trans (U₈.trans (U₉.trans
      U₁₀))))))).mono fun w hw => ?_
    simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw ⊢
    rcases hw with hw | hw | hw | hw | hw | hw | hw | hw
    all_goals first
      | (rcases hw with hw | hw <;> subst hw <;> simp)
      | (rcases hw with hw | hw | hw | hw <;> subst hw <;> simp)
  refine ⟨hs₁₀, by rw [wr₁₀, wr₉, wr₈, wr₇, wr₆, wr₅, K₄.wr, wr₃, k₂.wr, k₁.wr, hF.wr],
    by rw [rd₁₀, rd₉, rd₈, rd₇, rd₆, rd₅, K₄.rd, rd₃, k₂.rd, k₁.rd, hF.rd], F₁₀,
    by rw [a (i := RX) (by decide) (by decide) (by decide), hF.rx],
    by rw [a (i := RY) (by decide) (by decide) (by decide), hF.ry],
    by rw [a (i := RZ) (by decide) (by decide) (by decide), hF.rz], ?_,
    by rw [a (i := PX) (by decide) (by decide) (by decide)]; exact hF.px_lt,
    by rw [a (i := PY) (by decide) (by decide) (by decide)]; exact hF.py_lt,
    by rw [a (i := PX) (by decide) (by decide) (by decide)]; exact hF.px,
    by rw [a (i := PY) (by decide) (by decide) (by decide)]; exact hF.py,
    by rw [v₁₀ (by decide) (by decide) (by decide), v₉ (by decide) (by decide) (by decide),
      v₈ (by decide) (by decide) (by decide), v₇ (by decide) (by decide) (by decide)]; exact lt₆,
    by rw [v₁₀ (by decide) (by decide) (by decide), v₉ (by decide) (by decide) (by decide),
      v₈ (by decide) (by decide) (by decide), v₇ (by decide) (by decide) (by decide), rm₆],
    by rw [v₁₀ (by decide) (by decide) (by decide)]; exact lt₉,
    by rw [v₁₀ (i := U) (by decide) (by decide) (by decide),
      toM_one_mul hnR (by rw [e₉, show sv c base s₈ ONE = 1 from F₈.one]), um₈],
    lt₁₀,
    by rw [toM_one_mul hnR (by rw [e₁₀, show sv c base s₉ ONE = 1 from F₉.one]),
      v₉ (i := VM) (by decide) (by decide) (by decide), vm₈], ?_,
    by rw [sy₁₀, sy₉, sy₈, sy₇, sy₆, sy₅, sy₄, sy₃, sy₂, sy₁, hF.syms],
    by rw [a (i := K) (by decide) (by decide) (by decide), hF.k]⟩
  · rw [flag_unch_cw hc U' h7 h0 hn (by decide)]
    exact flag₂
  · refine unch_whole (hF.unch.trans UW) fun w hw => ?_
    simp only [List.mem_append] at hw
    rcases hw with hw | (hw | hw) | hw
    · rw [List.mem_singleton.mp hw]; exact Nat.le_of_eq (Nat.zero_add _)
    · exact flag_le h0 h7 w hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact sl_le c h7 (i := ACC) (by decide)
      · exact invTbl_le hc
      · exact invSave_le hc
      · exact invTmp_le hc
    · exact slW_le h7 (by decide) w hw

end VG.Proof.Ecdsa.Verify.AArch64

end

end

/-!
# ECDSA verification on AArch64: `[u]G + [v]Q`

`points_ok`: from what `mid_ok` leaves, the table of `u`'s bits, the
signature's comb (`[u]G`), `save` (`[u]G` to `U`, and `R = O`), ECDH's
window method (`[v]Q`, from the key's point) and `sum` (the complete
addition of `U` and `R`, into `R`): `R` holds `rcbAdd` of representatives of
`[u]G` and `[v]Q`, as `Q₁ 0` and `Q₂ 0` accept them.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdh.AArch64
open VG.Impl.Ecdh.AArch64 (PX PY)
open VG.Impl.Ecdsa.Verify.AArch64 (SM' EM' RM' UM VM U V UX UY UZ)

variable {c : Cfg}

theorem tbl_le (h7 : c.n < 10) : bitsAt c.n 0 + 64 * c.n ≤ size c := by
  have := bitsAt0_le c h7; have := size_cases c; omega_arith

theorem sl_lt4096 (h0 : 0 < c.n) (h7 : c.n < 10) {i : Nat} (hi : i < 45) : c.sl i < 4096 := by
  by_cases hT : i = TMP
  · subst hT; rw [Cfg.sl]; split
    · simp only [Mont.moAt]; omega_arith
    · simp only [slot, TMP]; omega_arith
  have := sl_below_bits c hi 0 0 hT; have := bitsAt0_le c h7; omega_arith

/-- `[o] = [a]`, on numbered slots. -/
theorem copySl_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base (size c)) {o a : Nat}
    (ho : o < 45) (ha : a < 45) (hoa : o ≠ a) :
    WP isa (.block (copy c.n (c.sl o) (c.sl a))) s fun s' =>
      sv c base s' o = sv c base s a ∧ KeepRegs [.x1] s s' ∧
      Outside base (c.sl o) (8 * c.n) s.mem s'.mem := by
  have := sl_apart c hoa
  exact copy_ok c.n hs (sl_le c hc.n10 ho) (sl_le c hc.n10 ha) (sl_mod8 c o) (sl_mod8 c a) (by omega_arith)

/-- `[o] = x`, on numbered slots. -/
theorem setSl_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base (size c)) {o x : Nat}
    (ho : o < 45) (hx : x < 2 ^ (64 * c.n)) :
    WP isa (.block (setConst c.n (c.sl o) x)) s fun s' =>
      sv c base s' o = x ∧ KeepRegs [.x1] s s' ∧ Outside base (c.sl o) (8 * c.n) s.mem s'.mem :=
  setConst_ok hs (sl_le c hc.n10 ho) (sl_mod8 c o) hx

/-- The slots `save` writes. -/
abbrev saveW : List Nat := [UX, UY, UZ, RX, RY, RZ]

theorem save_eq (c : Cfg) : Impl.Ecdsa.Verify.AArch64.Cfg.save c =
    copy c.n (c.sl UX) (c.sl RX) ++ (copy c.n (c.sl UY) (c.sl RY) ++ (copy c.n (c.sl UZ) (c.sl RZ) ++
    (setConst c.n (c.sl RX) 0 ++ (setConst c.n (c.sl RY) (c.mont 1) ++ setConst c.n (c.sl RZ) 0)))) := by
  simp only [Impl.Ecdsa.Verify.AArch64.Cfg.save, List.append_assoc]

/-- `U = R`, and `R = O`. -/
theorem save_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base (size c)) :
    WP isa (.block (Impl.Ecdsa.Verify.AArch64.Cfg.save c)) s fun s' =>
      Scr s' base (size c) ∧ KeepRegs [.x1] s s' ∧ Unch base (slW c saveW) s.mem s'.mem ∧
      sv c base s' UX = sv c base s RX ∧ sv c base s' UY = sv c base s RY ∧
      sv c base s' UZ = sv c base s RZ ∧ sv c base s' RX = 0 ∧ sv c base s' RY = c.mont 1 ∧
      sv c base s' RZ = 0 := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hp := hc.p_lt
  have hp3 := hc.p_ge
  obtain hm1 : c.mont 1 < 2 ^ (64 * c.n) := by
    have : c.mont 1 < c.C.p := Nat.mod_lt _ (by omega_arith)
    omega_arith
  rw [save_eq]
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs (o := UX) (a := RX) (by decide) (by decide) (by decide))
    fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₁ (o := UY) (a := RY) (by decide) (by decide) (by decide))
    fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₂ (o := UZ) (a := RZ) (by decide) (by decide) (by decide))
    fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setSl_ok hc hs₃ (o := RX) (x := 0) (by decide) (Nat.two_pow_pos _))
    fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setSl_ok hc hs₄ (o := RY) (by decide) hm1) fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  refine WP.mono (setSl_ok hc hs₅ (o := RZ) (x := 0) (by decide) (Nat.two_pow_pos _))
    fun s₆ ⟨e₆, k₆, O₆⟩ => ?_
  obtain o : ∀ {s s' : State} {j i : Nat}, Outside base (c.sl j) (8 * c.n) s.mem s'.mem → i < 45 → i ≠ j →
      j ≠ 54 ∧ j ≠ 61 ∧ j ≠ 82 → sv c base s' i = sv c base s i := fun O hi hij hj => sv_out O h7 hn hi hij hj
  refine ⟨hs₅.of_keepRegs k₆ (by decide),
    (k₁.trans (k₂.trans (k₃.trans (k₄.trans (k₅.trans k₆))))).mono (by intro r hr; simpa using hr), ?_,
    ?_, ?_, ?_, ?_, ?_, e₆⟩
  · have := O₁.unch.trans (O₂.unch.trans (O₃.unch.trans (O₄.unch.trans (O₅.unch.trans O₆.unch))))
    exact this.mono fun w hw => by simpa [saveW] using hw
  · rw [o O₆ (by decide) (by decide) (by decide), o O₅ (by decide) (by decide) (by decide), o O₄ (by decide) (by decide) (by decide),
      o O₃ (by decide) (by decide) (by decide), o O₂ (by decide) (by decide) (by decide), e₁]
  · rw [o O₆ (by decide) (by decide) (by decide), o O₅ (by decide) (by decide) (by decide), o O₄ (by decide) (by decide) (by decide),
      o O₃ (by decide) (by decide) (by decide), e₂, o O₁ (by decide) (by decide) (by decide)]
  · rw [o O₆ (by decide) (by decide) (by decide), o O₅ (by decide) (by decide) (by decide), o O₄ (by decide) (by decide) (by decide), e₃,
      o O₂ (by decide) (by decide) (by decide), o O₁ (by decide) (by decide) (by decide)]
  · rw [o O₆ (by decide) (by decide) (by decide), o O₅ (by decide) (by decide) (by decide), e₄]
  · rw [o O₆ (by decide) (by decide) (by decide), e₅]

/-- The slots `sum` writes. -/
abbrev sumW : List Nat := [T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, RX, RY, RZ, EM, TX, TY, TZ]

/-- The slots of the addition. -/
abbrev sumSl : List Nat := [AP, BM, T0, T1, T2, T3, T4, T5, DX, DY, DZ, UX, UY, UZ, RX, RY, RZ, TX, TY, TZ]

/-- The slots it reads. -/
abbrev sumR : List Nat := [AP, BM, UX, UY, UZ, RX, RY, RZ]

theorem map_sl_sub {l l' : List Nat} (h : ∀ i ∈ l, i ∈ l') : ∀ x ∈ l.map c.sl, x ∈ l'.map c.sl :=
  fun x hx => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact List.mem_map_of_mem (h i hi)

theorem slW_sub {l l' : List Nat} (h : ∀ i ∈ l, i ∈ l') : ∀ w ∈ slW c l, w ∈ slW c l' :=
  fun w hw => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw; exact List.mem_map_of_mem (h i hi)

/-- `R = D`. -/
theorem fromD_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Scr s base (size c))
    (hM : ModOkA c.MP' (size c) c.C.p s.mem base) :
    WP isa (.block (Impl.Ecdsa.Verify.AArch64.Cfg.fromD c)) s fun s' =>
      Scr s' base (size c) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Unch base (slW c [RX, RY, RZ]) s.mem s'.mem ∧
      ModOkA c.MP' (size c) c.C.p s'.mem base ∧ sv c base s' RX = sv c base s DX ∧
      sv c base s' RY = sv c base s DY ∧ sv c base s' RZ = sv c base s DZ := by
  have h7 := hc.n10
  have hn := hs.nowrap
  rw [Impl.Ecdsa.Verify.AArch64.Cfg.fromD, List.append_assoc, WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs (o := RX) (a := DX) (by decide) (by decide) (by decide))
    fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copySl_ok hc hs₂ (o := RY) (a := DY) (by decide) (by decide) (by decide))
    fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  refine WP.mono (copySl_ok hc hs₃ (o := RZ) (a := DZ) (by decide) (by decide) (by decide))
    fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain o : ∀ {s s' : State} {j i : Nat}, Outside base (c.sl j) (8 * c.n) s.mem s'.mem → i < 45 → i ≠ j →
      j ≠ 54 ∧ j ≠ 61 ∧ j ≠ 82 → sv c base s' i = sv c base s i := fun O hi hij hj => sv_out O h7 hn hi hij hj
  obtain U₄ : Unch base (slW c [RX, RY, RZ]) s.mem s₄.mem :=
    (O₂.unch.trans (O₃.unch.trans O₄.unch)).mono fun w hw => by
      simp only [List.mem_append, List.mem_singleton] at hw
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rcases hw with rfl | rfl | rfl <;> simp
  refine ⟨hs₃.of_keepRegs k₄ (by decide), by rw [k₄.rd, k₃.rd, k₂.rd],
    by rw [k₄.wr, k₃.wr, k₂.wr], U₄, hM.unch U₄ (apart_slW (c := c) (i := MP) (by decide)) hn, ?_, ?_, ?_⟩
  · rw [o O₄ (by decide) (by decide) (by decide), o O₃ (by decide) (by decide) (by decide), e₂]
  · rw [o O₄ (by decide) (by decide) (by decide), e₃, o O₂ (by decide) (by decide) (by decide)]
  · rw [e₄, o O₃ (by decide) (by decide) (by decide), o O₂ (by decide) (by decide) (by decide)]

/-- `R = U + R`, by the complete addition. -/
theorem sum_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Scr s base (size c))
    (hM : ModOkA c.MP' (size c) c.C.p s.mem base) (hlt : ∀ i ∈ sumR, sv c base s i < c.C.p) :
    WP isa (Impl.Ecdsa.Verify.AArch64.Cfg.sum c) s fun s' =>
      Scr s' base (size c) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Unch base (slW c sumW) s.mem s'.mem ∧
      ModOkA c.MP' (size c) c.C.p s'.mem base ∧ (sv c base s' RZ < c.C.p ∧ sv c base s' RX < c.C.p) ∧
      (tmv c.C c.n base s' (c.sl RX), tmv c.C c.n base s' (c.sl RY), tmv c.C c.n base s' (c.sl RZ)) =
        rcbAdd3 (tmv c.C c.n base s (c.sl BM))
          (tmv c.C c.n base s (c.sl UX)) (tmv c.C c.n base s (c.sl UY)) (tmv c.C c.n base s (c.sl UZ))
          (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY)) (tmv c.C c.n base s (c.sl RZ)) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  obtain hL : Lay c.MP' (size c) (· ∈ sumSl.map c.sl) := lay_map hc rfl rfl rfl (by decide)
  obtain hAl : Aligned c.MP' (· ∈ sumSl.map c.sl) := ⟨fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact sl_mod8 c i, MP'_A c,
    fun f m' h => (hc.call_p f m' h).2⟩
  obtain o : ∀ {s s' : State} {j i : Nat}, Outside base (c.sl j) (8 * c.n) s.mem s'.mem → i < 45 → i ≠ j →
      j ≠ 54 ∧ j ≠ 61 ∧ j ≠ 82 → sv c base s' i = sv c base s i := fun O hi hij hj => sv_out O h7 hn hi hij hj
  -- The end: `R = D`, for `D` the sum.
  have tail : ∀ {s₁ : State} {W : List Nat}, Scr s₁ base (size c) → s₁.rd = s.rd → s₁.wr = s.wr →
      Unch base (slW c W) s.mem s₁.mem → (∀ i ∈ W, i ∈ sumW) → ModOkA c.MP' (size c) c.C.p s₁.mem base →
      sv c base s₁ DZ < c.C.p → sv c base s₁ DX < c.C.p →
      (tmv c.C c.n base s₁ (c.sl DX), tmv c.C c.n base s₁ (c.sl DY), tmv c.C c.n base s₁ (c.sl DZ)) =
        rcbAdd3 (tmv c.C c.n base s (c.sl BM))
          (tmv c.C c.n base s (c.sl UX)) (tmv c.C c.n base s (c.sl UY)) (tmv c.C c.n base s (c.sl UZ))
          (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY)) (tmv c.C c.n base s (c.sl RZ)) →
      WP isa (.block (Impl.Ecdsa.Verify.AArch64.Cfg.fromD c)) s₁ fun s' =>
        Scr s' base (size c) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Unch base (slW c sumW) s.mem s'.mem ∧
        ModOkA c.MP' (size c) c.C.p s'.mem base ∧ (sv c base s' RZ < c.C.p ∧ sv c base s' RX < c.C.p) ∧
        (tmv c.C c.n base s' (c.sl RX), tmv c.C c.n base s' (c.sl RY), tmv c.C c.n base s' (c.sl RZ)) =
          rcbAdd3 (tmv c.C c.n base s (c.sl BM))
            (tmv c.C c.n base s (c.sl UX)) (tmv c.C c.n base s (c.sl UY)) (tmv c.C c.n base s (c.sl UZ))
            (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY)) (tmv c.C c.n base s (c.sl RZ)) :=
    fun hs₁ rd₁ wr₁ U₁ hW M₁ z₁ x₁ t₁ =>
      WP.mono (fromD_ok hc hs₁ M₁) fun s₂ ⟨hs₂, rd₂, wr₂, U₂, M₂, x₂, y₂, z₂⟩ =>
        ⟨hs₂, rd₂.trans rd₁, wr₂.trans wr₁,
          (U₁.trans U₂).mono fun w hw => (List.mem_append.mp hw).elim (slW_sub hW w)
            (slW_sub (by decide) w),
          M₂, ⟨z₂ ▸ z₁, x₂ ▸ x₁⟩, by
            show (toM _ _ (sv c base s₂ RX), toM _ _ (sv c base s₂ RY), toM _ _ (sv c base s₂ RZ)) = _
            rw [x₂, y₂, z₂]; exact t₁⟩
  cases hp : c.padd with
  | none =>
    simp only [Impl.Ecdsa.Verify.AArch64.Cfg.sum, hp]
    obtain hA : RcbApart c.rcbSlots (c.pt UX UY UZ) (c.pt RX RY RZ) (c.pt DX DY DZ) :=
      rcbApart_of h0 (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (lr := sumR) rfl rfl (by decide)
        (by decide)
    obtain hI : Inv c.MP' base (size c) c.C.p (· ∈ sumSl.map c.sl) (sumR.map c.sl)
        (fun x => toM c.C.p (2 ^ (64 * c.n)) (wordsVal s.mem base x c.n)) s := by
      refine ⟨hs, hM, map_sl_sub (by decide), fun x hx => ?_, fun _ _ => rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hlt i hi
    obtain hLow : Low c.MP' (rcbW c.rcbSlots (c.pt DX DY DZ) ++ rcbR c.rcbSlots (c.pt UX UY UZ) (c.pt RX RY RZ)) :=
      Low.of_call fun _ _ _ x hx => by
        rw [show rcbW c.rcbSlots (c.pt DX DY DZ) ++ rcbR c.rcbSlots (c.pt UX UY UZ) (c.pt RX RY RZ) =
          ([T0, T1, T2, T3, T4, T5, DX, DY, DZ] ++ sumR).map c.sl from rfl] at hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        obtain key : ∀ i ∈ [T0, T1, T2, T3, T4, T5, DX, DY, DZ] ++ sumR, i < 45 ∧ i ≠ TMP := by decide
        exact sl_own c hc.n10 (key i hi).1 (key i hi).2
    refine WP.seq (WP.mono (rcb3_ok hL hAl hpR hA (map_sl_sub (l := [T0, T1, T2, T3, T4, T5, DX, DY, DZ] ++ sumR)
      (by decide)) hLow hI (fun x hx => hx)) fun s₁ ⟨k₁, I₁, t₁⟩ => ?_)
    obtain hD : ∀ i ∈ [DX, DY, DZ], c.sl i ∈ [(c.pt DX DY DZ).x, (c.pt DX DY DZ).y, (c.pt DX DY DZ).z] ++
        sumR.map c.sl := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> simp [Cfg.pt]
    have U₁ : Unch base (slW c [T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP]) s.mem s₁.mem := k₁.unch
    refine tail (k₁.scr hs) k₁.rd k₁.wr U₁ (by decide) I₁.mod (I₁.lt _ (hD DZ (by simp)))
      (I₁.lt _ (hD DX (by simp))) ?_
    exact (congr (congrArg Prod.mk (I₁.val _ (hD DX (by simp))))
      (congr (congrArg Prod.mk (I₁.val _ (hD DY (by simp)))) (I₁.val _ (hD DZ (by simp))))).trans t₁
  | some f =>
    obtain ⟨name, bAt, mulf⟩ := f
    obtain rfl : bAt = c.sl EM := padd_bAt hp
    simp only [Impl.Ecdsa.Verify.AArch64.Cfg.sum, hp]
    refine WP.seq ?_
    rw [WP.block_append_iff]
    -- `b` to `EM`.
    refine WP.mono (copySl_ok hc hs (o := EM) (a := BM) (by decide) (by decide) (by decide))
      fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
    obtain hs₁ := hs.of_keepRegs k₁ (by decide)
    -- `T = R`.
    obtain dT : ∀ x ∈ ([TX, TY, TZ] : List Nat).map c.sl, x ∉ ([RX, RY, RZ] : List Nat).map c.sl :=
      map_sl_disj h0 (by decide)
    refine WP.mono (copyPt_ok hs₁ (o := c.pt TX TY TZ) (a := c.pt RX RY RZ) (n := c.n)
      (fun x hx => hL.le x (map_sl_sub (l := [TX, TY, TZ, RX, RY, RZ]) (by decide) x hx))
      (fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp (show x ∈ ([TX, TY, TZ, RX, RY, RZ] : List Nat).map c.sl from hx)
        exact sl_mod8 c i)
      (fun x hx y hy hxy => hL.apart x y (map_sl_sub (l := [TX, TY, TZ]) (by decide) x hx)
        (map_sl_sub (l := [TX, TY, TZ, RX, RY, RZ]) (by decide) y hy) hxy)
      (fun x hx => dT x hx)
      ⟨fun e => absurd (sl_inj c h0 (i := TX) (j := TY) e) (by decide),
        fun e => absurd (sl_inj c h0 (i := TX) (j := TZ) e) (by decide),
        fun e => absurd (sl_inj c h0 (i := TY) (j := TZ) e) (by decide)⟩)
      fun s₂ ⟨cx₂, cy₂, cz₂, k₂, U₂⟩ => ?_
    obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
    have U₂' : Unch base (slW c [TX, TY, TZ]) s₁.mem s₂.mem := U₂
    obtain v₂ : ∀ {i}, i < 45 → i ∉ [TX, TY, TZ] → i ≠ EM → i ≠ 54 ∧ i ≠ 61 ∧ i ≠ 82 → sv c base s₂ i = sv c base s i :=
      fun hi hl he ha => (sv_unch U₂' h7 hn hi (apart_slW hl ha)).trans (o O₁ hi he (by decide))
    obtain em₂ : sv c base s₂ EM = sv c base s BM :=
      (sv_unch U₂' h7 hn (i := EM) (by decide) (apart_slW (by decide))).trans e₁
    obtain tx₂ : sv c base s₂ TX = sv c base s RX := cx₂.trans (o O₁ (i := RX) (by decide) (by decide) (by decide))
    obtain ty₂ : sv c base s₂ TY = sv c base s RY := cy₂.trans (o O₁ (i := RY) (by decide) (by decide) (by decide))
    obtain tz₂ : sv c base s₂ TZ = sv c base s RZ := cz₂.trans (o O₁ (i := RZ) (by decide) (by decide) (by decide))
    obtain M₂ : ModOkA c.MP' (size c) c.C.p s₂.mem base :=
      (hM.unch O₁.unch (apart_slW (c := c) (l := [EM]) (i := MP) (by decide)) hn).unch U₂'
        (apart_slW (c := c) (l := [TX, TY, TZ]) (i := MP) (by decide)) hn
    -- `R = U`, and `D = R + T`.
    obtain ⟨E, hE⟩ : ∃ E : Nat → Fin c.C.p, E = fun x => toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₂.mem base x c.n) :=
      ⟨_, rfl⟩
    obtain hI : Inv c.MP' base (size c) c.C.p (· ∈ sumSl.map c.sl) (([AP, BM, UX, UY, UZ, TX, TY, TZ] : List Nat).map c.sl)
        E s₂ := by
      refine ⟨hs₂, M₂, map_sl_sub (by decide), fun x hx => ?_, fun x _ => by subst hE; rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      show sv c base s₂ i < c.C.p
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [v₂ (by decide) (by decide) (by decide) (by decide)]; exact hlt _ (by decide)
      · rw [v₂ (by decide) (by decide) (by decide) (by decide)]; exact hlt _ (by decide)
      · rw [v₂ (by decide) (by decide) (by decide) (by decide)]; exact hlt _ (by decide)
      · rw [v₂ (by decide) (by decide) (by decide) (by decide)]; exact hlt _ (by decide)
      · rw [v₂ (by decide) (by decide) (by decide) (by decide)]; exact hlt _ (by decide)
      · rw [tx₂]; exact hlt _ (by decide)
      · rw [ty₂]; exact hlt _ (by decide)
      · rw [tz₂]; exact hlt _ (by decide)
    obtain hA : RcbApart c.rcbSlots (c.pt RX RY RZ) (c.pt TX TY TZ) (c.pt DX DY DZ) :=
      rcbApart_of h0 (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (lr := [AP, BM, RX, RY, RZ, TX, TY, TZ]) rfl rfl
        (by decide) (by decide)
    obtain hLow : Low c.MP' (rcbW c.rcbSlots (c.pt DX DY DZ) ++ rcbR c.rcbSlots (c.pt RX RY RZ) (c.pt TX TY TZ)) :=
      Low.of_call fun _ _ _ x hx => by
        rw [show rcbW c.rcbSlots (c.pt DX DY DZ) ++ rcbR c.rcbSlots (c.pt RX RY RZ) (c.pt TX TY TZ) =
          ([T0, T1, T2, T3, T4, T5, DX, DY, DZ, AP, BM, RX, RY, RZ, TX, TY, TZ] : List Nat).map c.sl from rfl] at hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        obtain key : ∀ i ∈ ([T0, T1, T2, T3, T4, T5, DX, DY, DZ, AP, BM, RX, RY, RZ, TX, TY, TZ] : List Nat),
          i < 45 ∧ i ≠ TMP := by decide
        exact sl_own c hc.n10 (key i hi).1 (key i hi).2
    obtain hpa : AddOk c.MP' (size c) (· ∈ sumSl.map c.sl) c.rcbSlots (c.pt RX RY RZ) (c.pt TX TY TZ)
        (c.pt DX DY DZ) (some ⟨name, c.sl EM, mulf⟩) := by
      have := addOk_of hc.toBaseCfgOk (Sl := (· ∈ sumSl.map c.sl))
        (lay_map_em hc.toBaseCfgOk rfl rfl rfl (l := sumSl) (by decide))
      rw [hp] at this; exact this
    obtain hrd : (c.pt RX RY RZ).x ≠ (c.pt RX RY RZ).y ∧ (c.pt RX RY RZ).x ≠ (c.pt RX RY RZ).z ∧
        (c.pt RX RY RZ).y ≠ (c.pt RX RY RZ).z :=
      ⟨fun e => absurd (sl_inj c h0 (i := RX) (j := RY) e) (by decide),
        fun e => absurd (sl_inj c h0 (i := RX) (j := RZ) e) (by decide),
        fun e => absurd (sl_inj c h0 (i := RY) (j := RZ) e) (by decide)⟩
    obtain hr : AddReady base c.MP' s₂.mem c.rcbSlots (some ⟨name, c.sl EM, mulf⟩) := by
      show sv c base s₂ EM = sv c base s₂ BM
      rw [em₂, v₂ (by decide) (by decide) (by decide) (by decide)]
    obtain hfar : AddFar c.MP' c.rcbSlots (slW c [RX, RY, RZ]) (some ⟨name, c.sl EM, mulf⟩) := fun w hw =>
      ⟨(apart_slW (c := c) (l := [RX, RY, RZ]) (i := EM) (by decide)) w hw,
        (apart_slW (c := c) (l := [RX, RY, RZ]) (i := BM) (by decide)) w hw⟩
    refine WP.seq (WP.mono (copyAdd_ok hL hAl hpR hA
      (map_sl_sub (l := [T0, T1, T2, T3, T4, T5, DX, DY, DZ, AP, BM, RX, RY, RZ, TX, TY, TZ]) (by decide))
      hLow hpa hI (map_sl_sub (l := [RX, RY, RZ]) (by decide)) (map_sl_sub (l := [UX, UY, UZ]) (by decide))
      (map_sl_disj h0 (l₁ := [RX, RY, RZ]) (by decide)) hrd
      (map_sl_sub (l := [AP, BM, RX, RY, RZ, TX, TY, TZ]) (l' := [RX, RY, RZ, AP, BM, UX, UY, UZ, TX, TY, TZ])
        (by decide)) hr hfar) fun s₃ ⟨k₃, I₃, t₃⟩ => ?_)
    obtain U₃ : Unch base (slW c [EM, TX, TY, TZ, RX, RY, RZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP])
        s.mem s₃.mem := O₁.unch.trans (U₂'.trans k₃.unch)
    obtain hD : ∀ i ∈ ([DX, DY, DZ] : List Nat), c.sl i ∈ [(c.pt DX DY DZ).x, (c.pt DX DY DZ).y, (c.pt DX DY DZ).z] ++
        ([(c.pt RX RY RZ).x, (c.pt RX RY RZ).y, (c.pt RX RY RZ).z] ++
          ([AP, BM, UX, UY, UZ, TX, TY, TZ] : List Nat).map c.sl) := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> simp [Cfg.pt]
    obtain er := rext_r E (c.pt UX UY UZ) hrd
    obtain ro : ∀ {i j}, c.sl i ∉ ([RX, RY, RZ] : List Nat).map c.sl → sv c base s₂ i = sv c base s j →
        rext E (c.pt RX RY RZ) (c.pt UX UY UZ) (c.sl i) = tmv c.C c.n base s (c.sl j) := fun h e => by
      rw [rext_of h, hE]
      show toM _ _ (sv c base s₂ _) = toM _ _ (sv c base s _)
      rw [e]
    obtain ru : ∀ {i}, i ∈ ([UX, UY, UZ] : List Nat) → E (c.sl i) = tmv c.C c.n base s (c.sl i) := fun hi => by
      rw [hE]
      show toM _ _ (sv c base s₂ _) = toM _ _ (sv c base s _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rw [v₂ (by decide) (by decide) (by decide) (by decide)]
    obtain nR : ∀ i ∈ ([BM, TX, TY, TZ] : List Nat), c.sl i ∉ ([RX, RY, RZ] : List Nat).map c.sl :=
      fun i hi => (map_sl_disj h0 (l₁ := [BM, TX, TY, TZ]) (l₂ := [RX, RY, RZ]) (by decide)) _ (List.mem_map_of_mem hi)
    refine tail (k₃.scr hs₂) (by rw [k₃.rd, k₂.rd, k₁.rd]) (by rw [k₃.wr, k₂.wr, k₁.wr]) U₃ (by decide) I₃.mod
      (I₃.lt _ (hD DZ (by simp))) (I₃.lt _ (hD DX (by simp))) ?_
    refine (congr (congrArg Prod.mk (I₃.val _ (hD DX (by simp))))
      (congr (congrArg Prod.mk (I₃.val _ (hD DY (by simp)))) (I₃.val _ (hD DZ (by simp))))).trans (t₃.trans ?_)
    show rcbAdd3 (rext E (c.pt RX RY RZ) (c.pt UX UY UZ) (c.sl BM))
      (rext E (c.pt RX RY RZ) (c.pt UX UY UZ) (c.pt RX RY RZ).x)
      (rext E (c.pt RX RY RZ) (c.pt UX UY UZ) (c.pt RX RY RZ).y)
      (rext E (c.pt RX RY RZ) (c.pt UX UY UZ) (c.pt RX RY RZ).z)
      (rext E (c.pt RX RY RZ) (c.pt UX UY UZ) (c.sl TX)) (rext E (c.pt RX RY RZ) (c.pt UX UY UZ) (c.sl TY))
      (rext E (c.pt RX RY RZ) (c.pt UX UY UZ) (c.sl TZ)) = _
    rw [er.1, er.2.1, er.2.2, ro (nR BM (by decide)) (v₂ (by decide) (by decide) (by decide) (by decide)),
      ro (nR TX (by decide)) tx₂, ro (nR TY (by decide)) ty₂, ro (nR TZ (by decide)) tz₂,
      show E (c.pt UX UY UZ).x = _ from ru (i := UX) (by decide),
      show E (c.pt UX UY UZ).y = _ from ru (i := UY) (by decide),
      show E (c.pt UX UY UZ).z = _ from ru (i := UZ) (by decide)]

/-- After `[u]G + [v]Q`, for what `Q₁` and `Q₂` accept of representatives of
`[u]G` and `[v]Q`: `R` holds their complete addition. -/
structure Pts (c : Cfg) (s₀ : State) (base : Addr) (g : Reg → BitVec 64)
    (Q₁ Q₂ : Nat → Fe c.C → Fe c.C → Fe c.C → Prop) (s : State) : Prop where
  scr : Scr s base (size c)
  wr : s.wr = s₀.wr
  rd : s.rd = s₀.rd
  fixed : Fixed c base g s.mem
  flag : word s.mem base (c.sl FLAG) =
    mask (KeyOk c s₀ ∧ (0 < sigR c s₀ ∧ sigR c s₀ < c.C.n) ∧ (0 < sigS c s₀ ∧ sigS c s₀ < c.C.n))
  rm_lt : sv c base s RM' < c.C.n
  rm : toM c.C.n (2 ^ (64 * c.n)) (sv c base s RM') = Fin.ofNat c.C.n (sigR c s₀)
  rz_lt : sv c base s RZ < c.C.p
  pt : ∃ X1 Y1 Z1 X2 Y2 Z2 : Fe c.C, Q₁ 0 X1 Y1 Z1 ∧ Q₂ 0 X2 Y2 Z2 ∧
    (tmv c.C c.n base s (c.sl RX), tmv c.C c.n base s (c.sl RY), tmv c.C c.n base s (c.sl RZ)) =
      rcbAdd (Fin.ofNat c.C.p c.C.a) (Fin.ofNat c.C.p (3 * c.C.b)) X1 Y1 Z1 X2 Y2 Z2
  unch : Unch base [(0, size c)] s₀.mem s.mem
  k : sv c base s K = sigR c s₀
  rx_lt : sv c base s RX < c.C.p

/-- The shared additions' copy of `b`, outside the live point and scalar slots. -/
theorem preparePadd_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base (size c)) :
    WP isa c.preparePadd s fun t => KeepRegs [.x1] s t ∧
      Unch base (slW c [EM]) s.mem t.mem ∧ AddReady base c.MP' t.mem c.rcbSlots c.padd := by
  unfold Cfg.preparePadd
  cases hp : c.padd with
  | none => exact WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Unch.refl _ _ _, trivial⟩
  | some f =>
    obtain ⟨name, bAt, mulf⟩ := f
    obtain rfl : bAt = c.sl EM := padd_bAt hp
    refine WP.mono (copySl_ok hc hs (o := EM) (a := BM) (by decide) (by decide) (by decide))
      fun t ⟨v, k, O⟩ => ?_
    have U : Unch base (slW c [EM]) s.mem t.mem := O.unch
    refine ⟨k, U, ?_⟩
    show sv c base t EM = sv c base t BM
    rw [v]
    exact (sv_unch U hc.n10 hs.nowrap (i := BM) (by decide) (apart_slW (by decide))).symm

/-- What the verification's `[u]G` reads and never writes: the curve's `a`
and `b` and zero (`TCombFixed`'s, but for a scalar's bits, which it writes
itself), and the comb's tables, at `T`. -/
structure HFixed (c : Cfg) (base : Addr) (s : State) (T : Addr) : Prop where
  a : tmv c.C c.combCfg.M.n base s c.combCfg.S.a = Fin.ofNat c.C.p c.C.a
  b : tmv c.C c.combCfg.M.n base s c.combCfg.S.b3 = Fin.ofNat c.C.p c.C.b
  ro_lt : ∀ x ∈ combRo c.combCfg.toComb, wordsVal s.mem base x c.combCfg.M.n < c.C.p
  zero : wordsVal s.mem base c.combCfg.zero c.combCfg.M.n = 0
  tsym : s.syms c.combCfg.tsym = T
  tbl : TblMem s T c.combWords
  out : ∀ i < c.combWords.length, ∀ b < 8,
    (size c) ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)

theorem _root_.VG.Proof.Weierstrass.AArch64.TCombFixed.hfixed {base : Addr} {s : State} {k : Nat} {T : Addr}
    (h : TCombFixed c.combCfg c.C base (size c) s k T c.combWords) : HFixed c base s T :=
  ⟨h.a, h.b, h.ro_lt, h.zero, h.tsym, h.tbl, h.out⟩

/-- What the verification's `[u]G` writes: the comb's slots, with `EXPP`
for `-y`, and the first table of bits with the word after it. -/
abbrev GW (c : Cfg) : List (Nat × Nat) :=
  slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
    [(bitsAt c.n 0, 64 * c.n + 64)]

/-- The verification's `[u]G`, `gmul`: from a state where its constants and
tables are (`HFixed`) and `b` is where the complete additions read it
(`AddReady`), `R = [u]G` for `u` in `U` below `n`, with only `GW` and the
registers of `tcombClob` written, `b` still there. -/
def GMulOk (c : Cfg) (gmul : Prog isa) : Prop :=
  ∀ {base T : Addr} {s : State}, Scr s base (size c) → ModOkA c.combCfg.M (size c) c.C.p s.mem base →
    HFixed c base s T → AddReady base c.combCfg.M s.mem c.combCfg.S c.padd →
    WP isa gmul s fun s' => KeepRegs (tcombClob c.combCfg.M.n) s s' ∧ Unch base (GW c) s.mem s'.mem ∧
      ModOkA c.combCfg.M (size c) c.C.p s'.mem base ∧
      (∀ x ∈ [c.combCfg.A.x, c.combCfg.A.y, c.combCfg.A.z], wordsVal s'.mem base x c.combCfg.M.n < c.C.p) ∧
      (sv c base s U < c.C.n → Rep c.C (tmv c.C c.combCfg.M.n base s' c.combCfg.A.x)
        (tmv c.C c.combCfg.M.n base s' c.combCfg.A.y) (tmv c.C c.combCfg.M.n base s' c.combCfg.A.z)
        (mul (sv c base s U) (G c.C))) ∧
      AddReady base c.combCfg.M s'.mem c.combCfg.S c.padd

theorem fixedOk_GW : FixedOk c (GW c) :=
  FixedOk.append (fixedOk_slW (by decide)) fun w hw => by
    rw [List.mem_singleton.mp hw]
    exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_below_bits c (i := 12) (by decide) 0 0))

/-- What `[u]G` needs, after `b` is where the complete additions' function
reads it. -/
theorem preparePadd_ready (hc : CfgOk c) {s : State} {base : Addr} {g : Reg → BitVec 64} {T : Addr}
    (hs : Scr s base (size c)) (F : Fixed c base g s.mem) (hTM : TblMem s T c.combWords)
    (hout : ∀ i < c.combWords.length, ∀ b < 8,
      (size c) ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hsy : s.syms c.tsym = T) :
    WP isa c.preparePadd s fun t => Scr t base (size c) ∧ KeepRegs [.x1] s t ∧ Unch base (slW c [EM]) s.mem t.mem ∧
      ModOkA c.combCfg.M (size c) c.C.p t.mem base ∧ HFixed c base t T ∧
      AddReady base c.combCfg.M t.mem c.combCfg.S c.padd := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hp3 := hc.p_ge
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  refine WP.mono_syms (preparePadd_ok hc.toBaseCfgOk hs) fun s₁ ⟨k₁, U₁, hr⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain F₁ := F.unch h7 hn (fixedOk_slW (by decide)) U₁
  obtain hW₁ : ∀ w ∈ slW c [EM], w.1 + w.2 ≤ size c := fun w hw => by
    rw [List.mem_singleton.mp hw]; exact sl_le c h7 (i := EM) (by decide)
  refine ⟨hs₁, k₁, U₁, modP_of hc.toPointCfgOk F₁.mp, ⟨?_, ?_, fun x hx => ?_, F₁.zero, by rw [sy₁]; exact hsy,
    TblMem.of_unch hTM (by rw [k₁.rd, k₁.wr]) U₁ hW₁ hout, hout⟩, hr⟩
  · show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₁.mem base (c.sl AP) c.n) = _
    rw [F₁.ap]; exact toM_cmont hc.toPointCfgOk _
  · show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₁.mem base (c.sl BM) c.n) = _
    rw [F₁.bm]; exact toM_cmont hc.toPointCfgOk _
  · simp only [combRo, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · show wordsVal s₁.mem base (c.sl AP) c.n < _; rw [F₁.ap]; exact hmont _
    · show wordsVal s₁.mem base (c.sl BM) c.n < _; rw [F₁.bm]; exact hmont _
    · show wordsVal s₁.mem base (c.sl ZERO) c.n < _; rw [F₁.zero]; omega_arith

theorem saveFar (c : Cfg) : AddFar c.combCfg.M c.combCfg.S (slW c saveW) c.padd := by
  cases hp : c.padd with
  | none => trivial
  | some f =>
    obtain ⟨name, bAt, mulf⟩ := f
    obtain rfl : bAt = c.sl EM := padd_bAt hp
    have h1 := apart_slW (c := c) (i := EM) (l := saveW) (by decide)
    have h2 := apart_slW (c := c) (i := BM) (l := saveW) (by decide)
    exact fun w hw => ⟨h1 w hw, h2 w hw⟩

/-- The slots the comb, the window method but its table, and `save` write. -/
abbrev ptsW : List Nat :=
  [RX, RY, RZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TX, TY, TZ, TMP, UX, UY, UZ, PT, EM, EXPP]

/-- `[u]G + [v]Q`, into `R`. -/
theorem pointsWithWindow_eq (c : Cfg) (gmul window : Prog isa) :
    Impl.Ecdsa.Verify.AArch64.Cfg.pointsWithWindow c gmul window =
    .seq c.preparePadd (.seq gmul
      (.seq (.block (Impl.Ecdsa.Verify.AArch64.Cfg.save c)) (.seq (c.winPrep (c.sl V))
      (.seq window (Impl.Ecdsa.Verify.AArch64.Cfg.sum c))))) := rfl

/-- `[u]G + [v]Q`, into `R`, `[u]G` by `gmul` (`GMulOk`). -/
theorem pointsWithWindow_ok (gmul window : Prog isa) (hg : GMulOk c gmul) (hwindow : WindowOk (winQ c) c.padd window)
    (hc : CfgOk c) {s₀ : State} {base : Addr} {g : Reg → BitVec 64} {s : State}
    (hM : Mid c s₀ base g s) {Q₁ Q₂ : Nat → Fe c.C → Fe c.C → Fe c.C → Prop}
    (hC : Law c.C)
    (hTP : TblPre c s₀ (s₀.syms c.tsym) base)
    (hQ₁ : ∀ X Y Z, Rep c.C X Y Z (mul (sv c base s U) (G c.C)) → Q₁ 0 X Y Z)
    {P : Point c.C} (hP : onCurve c.C P = true)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY))
      (tmv c.C c.n base s (c.sl ONEP)) P)
    (hQ₂ : ∀ X Y Z, Rep c.C X Y Z (mul (sv c base s V) P) → Q₂ 0 X Y Z)
    {rest : Prog isa} {Q : State → Prop}
    (h : ∀ s', Pts c s₀ base g Q₁ Q₂ s' → WP isa rest s' Q) :
    WP isa (.seq (Impl.Ecdsa.Verify.AArch64.Cfg.pointsWithWindow c gmul window) rest) s Q := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hM.scr.nowrap
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have hp3 := hc.p_ge
  have F := hM.fixed
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  rw [pointsWithWindow_eq]
  refine WP.seq ?_
  -- `b` where the additions read it.
  obtain ⟨hTM, hout⟩ := tbl_of hTP hM.rd hM.unch
  refine WP.seq (WP.mono_syms (preparePadd_ready hc hM.scr F hTM hout (by rw [hM.syms]))
    fun s₁ ⟨hs₁, k₁, U₁, M₁, F₁h, hr₁⟩ sy₁ => ?_)
  obtain F₁ := F.unch h7 hn (fixedOk_slW (by decide)) U₁
  obtain v₁ : ∀ {i}, i < 45 → i ≠ EM → sv c base s₁ i = sv c base s i := fun hi hne =>
    sv_unch U₁ h7 hn hi (apart_slW (l := [EM]) (by simpa using hne))
  -- `[u]G`.
  refine WP.seq (WP.mono (hg hs₁ M₁ F₁h hr₁) fun s₂ h₂ => ?_)
  obtain ⟨K₂, U₂, M₂, L₂, R₂, ready₂⟩ := h₂
  rw [v₁ (i := U) (by decide) (by decide)] at R₂
  obtain q₂ := hQ₁ _ _ _ (R₂ hM.u_lt)
  obtain F₂ := F₁.unch h7 hn fixedOk_GW U₂
  obtain hs₂ := hs₁.of_keepRegs K₂ (x0_not_tcombClob hc.n10)
  -- `U = [u]G`, `R = O`.
  refine WP.seq (WP.mono (save_ok hc hs₂) fun s₃ ⟨hs₃, k₃, U₃, ux₃, uy₃, uz₃, _, _, _⟩ => ?_)
  obtain ready₃ : AddReady base (winQ c).M s₃.mem (winQ c).S c.padd :=
    ready₂.unch (combAddOk hc.toBaseCfgOk) (by simp [combSlots, TCombCfg.toComb]) (Nat.le_trans (size_enc c) (by decide)) U₃ (saveFar c)
  obtain F₃ := F₂.unch h7 hn (fixedOk_slW (by decide)) U₃
  obtain sub₂ : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP],
      i ∈ ptsW := by decide
  obtain sub₃ : ∀ i ∈ saveW, i ∈ ptsW := by decide
  obtain W₃ : ∀ {i}, i < 45 → i ∉ ptsW → sv c base s₃ i = sv c base s i := fun hi hl =>
    ((sv_unch U₃ h7 hn hi (apart_slW (fun h => hl (sub₃ _ h)))).trans
      (sv_unch U₂ h7 hn hi (apart_append (apart_slW (fun h => hl (sub₂ _ h))) (fun w hw => by
        rw [List.mem_singleton.mp hw]; exact .inl (sl_below_bits c hi 0 0 (fun e => hl (by rw [e]; decide))))))).trans
      (v₁ hi (fun e => hl (by rw [e]; decide)))
  -- `[v]Q`.
  obtain tv₃ : ∀ {i}, i < 45 → i ∉ ptsW → tmv c.C c.n base s₃ (c.sl i) = tmv c.C c.n base s (c.sl i) :=
    fun hi hl => by
      show toM _ _ (sv c base s₃ _) = toM _ _ (sv c base s _)
      rw [W₃ hi hl]
  obtain far₃ : AddFar (winQ c).M (winQ c).S (winX c ++ winW (winQ c)) c.padd := by
    cases hp : c.padd with
    | none => trivial
    | some f =>
      obtain ⟨name, bAt, mulf⟩ := f
      obtain rfl : bAt = c.sl EM := padd_bAt hp
      intro w hw
      rw [winW_eq] at hw
      exact ⟨apart_append (apart_winX (c := c) (i := EM) (by decide)) (apart_slW (by decide)) w hw,
        apart_append (apart_winX (c := c) (i := BM) (by decide)) (apart_slW (by decide)) w hw⟩
  refine winMulWith_ok window hwindow hc hC hs₃ F₃ hP (by rw [W₃ (by decide) (by decide)]; exact hM.px_lt)
    (by rw [W₃ (by decide) (by decide)]; exact hM.py_lt)
    (by rw [tv₃ (by decide) (by decide), tv₃ (by decide) (by decide), tv₃ (by decide) (by decide)]
        exact hrep) (ks := V) (by decide) (hpa := winAddOk hc) (hr := ready₃)
    (hfar := far₃) fun s₅ W => ?_
  have hs₅ := W.scr
  obtain F₅ := F₃.unch h7 hn (fixedOk_winX.append (fixedOk_slW (by decide))) W.unch
  obtain nw : ∀ i < 45, i ∉ ptsW → i ∉ otherI ++ tblI ++ [TMP] := by decide
  obtain v₅ : ∀ {i}, i < 45 → i ∉ ptsW → sv c base s₅ i = sv c base s₃ i := fun hi hl =>
    sv_unch W.unch h7 hn hi (apart_append (apart_winX hi) (apart_slW (nw _ hi hl)))
  obtain q₅ := hQ₂ _ _ _ (by rw [← W₃ (i := V) (by decide) (by decide)]; exact W.q)
  -- The sum.
  obtain u₅ : ∀ {i}, i ∈ [UX, UY, UZ] → sv c base s₅ i = sv c base s₃ i := fun {i} hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      exact sv_unch W.unch h7 hn (by decide) (apart_append (apart_winX (by decide)) (apart_slW (by decide)))
  refine WP.mono (sum_ok hc hs₅ W.mod (fun i hi => ?_)) fun s₆ ⟨hs₆, rd₆, wr₆, U₆, M₆, rz₆, t₆⟩ => h s₆ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lt_of_eq_of_lt F₅.ap (hmont _)
    · exact lt_of_eq_of_lt F₅.bm (hmont _)
    · rw [u₅ (by decide), ux₃]; exact L₂ _ (List.mem_cons_self ..)
    · rw [u₅ (by decide), uy₃]; exact L₂ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · rw [u₅ (by decide), uz₃]; exact L₂ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    · exact W.lt _ (List.mem_cons_self ..)
    · exact W.lt _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact W.lt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  obtain F₆ := F₅.unch h7 hn (fixedOk_slW (by decide)) U₆
  obtain sub₆ : ∀ i ∈ sumW, i ∈ ptsW := by decide
  obtain v₆ : ∀ {i}, i < 45 → i ∉ ptsW → sv c base s₆ i = sv c base s i := fun hi hl =>
    (sv_unch U₆ h7 hn hi (apart_slW (fun h => hl (sub₆ _ h)))).trans ((v₅ hi hl).trans (W₃ hi hl))
  obtain sub₅ : ∀ i ∈ otherI ++ tblI ++ [TMP], i ∈ ptsW ++ tblI := by decide
  obtain UW : Unch base ([(bitsAt c.n 0, 64 * c.n + 64)] ++
      winX c ++ slW c (ptsW ++ tblI)) s.mem s₆.mem := by
    refine (U₁.trans (U₂.trans (U₃.trans (W.unch.trans U₆)))).mono fun w hw => ?_
    simp only [List.mem_append] at hw ⊢
    rcases hw with hw | (hw | hw) | hw | (hw | hw) | hw
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      exact Or.inr (List.mem_map_of_mem (List.mem_append_left _ (by rw [List.mem_singleton.mp hi]; decide)))
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      exact Or.inr (List.mem_map_of_mem (List.mem_append_left _ (sub₂ i hi)))
    · exact Or.inl (Or.inl hw)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      exact Or.inr (List.mem_map_of_mem (List.mem_append_left _ (sub₃ i hi)))
    · exact Or.inl (Or.inr hw)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw; exact Or.inr (List.mem_map_of_mem (sub₅ i hi))
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      exact Or.inr (List.mem_map_of_mem (List.mem_append_left _ (sub₆ i hi)))
  obtain tu : ∀ {i j}, i ∈ [UX, UY, UZ] → j ∈ [RX, RY, RZ] → sv c base s₃ i = sv c base s₂ j →
      tmv c.C c.n base s₅ (c.sl i) = tmv c.C c.n base s₂ (c.sl j) := fun hi _ e => by
    show toM _ _ (sv c base s₅ _) = toM _ _ (sv c base s₂ _)
    rw [u₅ hi, e]
  obtain tR₅ : ∀ {i}, i ∈ [AP, BM] → tmv c.C c.n base s₅ (c.sl i) = tmv c.C c.n base s (c.sl i) :=
    fun {i} hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      show toM _ _ (sv c base s₅ _) = toM _ _ (sv c base s _)
      rcases hi with rfl | rfl <;> rw [v₅ (by decide) (by decide), W₃ (by decide) (by decide)]
  obtain hb : tmv c.C c.n base s (c.sl BM) = Fin.ofNat c.C.p c.C.b := by
    show toM _ _ (wordsVal s.mem base (c.sl BM) c.n) = _
    rw [F.bm]; exact toM_cmont hc _
  refine ⟨hs₆, by rw [wr₆, W.wr, k₃.wr, K₂.wr, k₁.wr, hM.wr],
    by rw [rd₆, W.rd, k₃.rd, K₂.rd, k₁.rd, hM.rd], F₆, ?_,
    by rw [v₆ (by decide) (by decide)]; exact hM.rm_lt,
    by rw [v₆ (by decide) (by decide)]; exact hM.rm, rz₆.1,
    ⟨_, _, _, _, _, _, q₂, q₅, by
      rw [t₆, tR₅ (by decide), hb, tu (by decide) (by decide) ux₃,
        tu (by decide) (by decide) uy₃, tu (by decide) (by decide) uz₃, rcbAdd3_eq, ← hc.am3,
        ← ofNat_three_mul]
      rfl⟩, ?_, by rw [v₆ (by decide) (by decide)]; exact hM.k, rz₆.2⟩
  · rw [UW.word (fun w hw => ?_) (by have := sl_le c h7 (i := FLAG) (by decide); omega_arith)]
    · exact hM.flag
    · simp only [List.mem_append] at hw
      rcases hw with (hw | hw) | hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        have := sl_below_bits c (i := FLAG) (by decide) 0 0
        rw [hw]; exact Or.inl (by dsimp only; omega_arith)
      · exact (apart_winX (c := c) (i := FLAG) (by decide)) w hw |>.elim
          (fun h => Or.inl (by omega_arith)) (fun h => Or.inr h)
      · exact (apart_slW (c := c) (i := FLAG) (by decide)) w hw |>.elim
          (fun h => Or.inl (by omega_arith)) (fun h => Or.inr h)
  · refine unch_whole (hM.unch.trans UW) fun w hw => ?_
    simp only [List.mem_append] at hw
    rcases hw with hw | (hw | hw) | hw
    · rw [List.mem_singleton.mp hw]; exact Nat.le_of_eq (Nat.zero_add _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rw [hw]; have := bitsAt0_le c h7; have := size_cases c; omega_arith
    · simp only [winX, List.mem_cons, List.not_mem_nil, or_false] at hw
      have := sl_le' c h7 hc.window_room (i := WT) (by decide)
      obtain e1 : c.sl WK + 16 * c.n ≤ c.sl WT := by simp (disch := decide) only [sl_eq]; unfold WK WT; omega_arith
      obtain e2 : c.sl WB + 64 * (c.n + 1) ≤ c.sl WT := by
        simp (disch := decide) only [sl_eq]; unfold WB WT
        have : 8 * c.n * 87 = 8 * c.n * 55 + 256 * c.n := by omega_arith
        omega_arith
      rcases hw with rfl | rfl
      · show c.sl WK + 16 * c.n ≤ (size c); omega_arith
      · show c.sl WB + 64 * (c.n + 1) ≤ (size c); omega_arith
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      exact sl_le' c h7 hc.window_room ((show ∀ i ∈ ptsW ++ tblI, i < 112 by decide) i hi)

end VG.Proof.Ecdsa.Verify.AArch64
