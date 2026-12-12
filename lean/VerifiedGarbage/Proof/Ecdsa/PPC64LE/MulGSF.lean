module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulGSF
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.MulGS
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.HCombZ
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.Omega

/-!
# `vg_<curve>_mul_g` by the comb of one accumulator, for a curve whose last addition can fail

`Cfg.hGenSFGFrom` (`Impl/Ecdsa/PPC64LE/MulGSF.lean`) meets `GeneratorPost`
(`hGenSFGFrom_ok`) on a curve whose comb's last addition fails only for
`k mod n` one of `e` and `n - e` (`lastSafeX_of_evCheck`, from `evCheckX`,
which the kernel evaluates per curve): the comb runs on `k'`, `k mod n` but
`1` for those two (`hSubst_ok`), so that `combS_ok` holds for every `k`, and
`hfixZ_ok` then sets `R = [k mod n]G` for them.
-/

-- separate module: only P-224's generator uses it, and it brings `HCombZ`'s fix-ups, which the
-- other curves on this comb do not need.

@[expose] public section

namespace VG.Proof.Ecdsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE
open VG.Impl.Mont.PPC64LE VG.Impl.Ecdsa.PPC64LE
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE

/-! ## The last addition, but for `k = e` and `k = n - e` -/

open VG.Proof.Weierstrass.PPC64LE.TCombS

/-- For each pattern `b` of `L` bits, the `k` in `[0, n)` with `a k ≡ f b`
modulo `n` (`ai` the inverse of `a`) has other low bits in `k + c₀`, or is `e`
or `n - e`. -/
def evCheckX (n c0 L : Nat) (f : Nat → Int) (ai : Int) (e : Nat) : Bool :=
  (List.range (2 ^ L)).all fun b =>
    evBits L (((f b * ai) % (n : Int)).toNat + c0) != b || ((f b * ai) % (n : Int)).toNat == e ||
      ((f b * ai) % (n : Int)).toNat == n - e

/-- Only `k = e` and `k = n - e` below `n` have `n ∣ a k - f b` for `b` the
low bits of `k + c₀`. -/
theorem of_evCheckX {n c0 L e : Nat} {f : Nat → Int} {a ai : Int} (hchk : evCheckX n c0 L f ai e = true)
    (hinv : (n : Int) ∣ a * ai - 1) {k : Nat} (hk : k < n) (hd : (n : Int) ∣ a * k - f (evBits L (k + c0))) :
    k = e ∨ k = n - e := by
  generalize he : evBits L (k + c0) = b at hd
  have hlt : b < 2 ^ L := he ▸ evBits_lt L (k + c0)
  have h1 : (n : Int) ∣ (k : Int) - f b * ai := by
    have e1 : (k : Int) - f b * ai = ai * (a * k - f b) - (a * ai - 1) * k := by grind
    rw [e1]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hd) (Int.dvd_mul_of_dvd_left hinv)
  have h2 : ((k : Int) % n) = (f b * ai) % n := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h1)
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg k) (by omega_using [hk])] at h2
  unfold evCheckX at hchk
  rw [List.all_eq_true] at hchk
  have := hchk b (List.mem_range.mpr hlt)
  rw [← h2, Int.toNat_natCast, he] at this
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
  exact this

/-- `lastSafe_of_evCheck`, for the scalars but `e` and `n - e`. -/
theorem lastSafeX_of_evCheck {n w J w' e : Nat} (hw : 1 ≤ w) (hJ : 1 ≤ J) (hodd : n % 2 = 1)
    (hnN : n ≤ 2 ^ (2 * (w * J + w')))
    (hchk : evCheckX n ((2 ^ (2 * (w * J + w')) - 1 - n) / 2) w (fun b => 2 * evDig w 0 b) ((n + 1) / 2 : Nat) e = true)
    {k : Nat} (hk : k < n) (he : k ≠ e) (hne : k ≠ n - e) :
    ¬ (n : Int) ∣ (2 * gPart (k + (2 ^ (2 * (w * J + w')) - 1 - n) / 2) (sTs w J w') 1 0 +
      gPart (k + (2 ^ (2 * (w * J + w')) - 1 - n) / 2) (sTs w J w') 0 1 -
      gDig (k + (2 ^ (2 * (w * J + w')) - 1 - n) / 2) 0 w 0) := by
  intro hd
  generalize hX : 2 ^ (2 * (w * J + w')) = X at hnN hchk hd
  generalize hB : k + (X - 1 - n) / 2 = B at hd
  have hBX : B < X := by omega_using [hB, hk, hnN]
  have el := gamb_last (B := B) (ts0 := sTs w J w') (ts1 := sTs w J w') (by rw [sTs_length]; omega_using [])
  rw [sTs_lo (by omega_using [hJ])] at el
  have hXi : (2 : Int) ^ (2 * (w * J + w')) = (X : Int) := by rw [← hX]; push_cast; rfl
  rw [el, gTotal B (.inl rfl), sTs_sum,
    show w * J + w' + (w * J + w') = 2 * (w * J + w') by omega_using [], hX, Nat.mod_eq_of_lt hBX, hXi] at hd
  have hwJ : 1 * 1 ≤ w * J := Nat.mul_le_mul hw hJ
  have hX2 : X % 2 = 0 := by
    rw [← hX, show 2 * (w * J + w') = (2 * (w * J + w') - 1) + 1 by omega_using [hwJ], Nat.pow_succ,
      Nat.mul_mod_left]
  have e0 : 2 * B + 1 + n = 2 * k + X := by omega_using [hB, hk, hnN, hodd, hX2]
  have e1 := congrArg (fun x : Nat => (x : Int)) e0
  push_cast at e1
  have hinv : (n : Int) ∣ 2 * (((n + 1) / 2 : Nat) : Int) - 1 :=
    ⟨1, by have : 2 * ((n + 1) / 2) = n + 1 := by omega_using [hodd]
           have e2 := congrArg (fun x : Nat => (x : Int)) this
           push_cast at e2; omega_using [e2]⟩
  refine (of_evCheckX (a := 2) hchk hinv hk ?_).elim he hne
  rw [hB, ← hDig_evBits (c := 0) (L := w) B (by omega_using []), hDig_g, Nat.zero_mul]
  have e3 : (2 : Int) * k - 2 * gDig B 0 w 0 =
      (2 * (B : Int) + 1 - X - 2 * gDig B 0 w 0) + n := by omega_using [e1]
  rw [e3]
  exact Int.dvd_add hd (Int.dvd_refl _)

/-! ## The comb's scalar -/

variable {c : Cfg}

/-- `Cfg.subst1`: `PT = 1` where it is `v`, from `TX = 1`; having written `DX`,
`ACC` and `PT`. -/
theorem subst1_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {v k : Nat} (hv0 : 0 < v) (hv : v < 2 ^ (64 * c.n)) (hk : sv c base s PT = k) (h1 : sv c base s TX = 1) :
    WP isa (.block (c.subst1 v)) s fun t =>
      sv c base t PT = (if k = v then 1 else k) ∧ sv c base t TX = 1 ∧ Kp [.r4, .r5, .r10, .r11, .r12] s t ∧
      Unch base (slW c [DX, ACC, PT]) s.mem t.mem := by
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain rd : ∀ {A B : State} {l : List Nat}, Unch base (slW c l) A.mem B.mem → ∀ {i : Nat}, i < 45 → i ∉ l →
      sv c base B i = sv c base A i := fun {_ _ _} U {_} hi hl => sv_unch U h7 hn hi (apart_slW hl)
  unfold Cfg.subst1
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (neMask_ok hc hs h3 (src := PT) (by decide) (by decide) hv0 hv) fun s₁ ⟨m₁, k₁, U₁⟩ => ?_
  change Unch base (slW c [DX, ACC]) s.mem s₁.mem at U₁
  rw [hk] at m₁
  rw [WP.block_append_iff]
  refine WP.mono movR10_ok fun s₂ ⟨g₂, k₂, mem₂⟩ => ?_
  obtain k₁₂ : Kp [.r4, .r5, .r10, .r11, .r12] s s₂ := (k₁.mono (by decide)).trans (k₂.mono (by decide))
  obtain r10 : s₂.gpr .r10 = if decide (k ≠ v) then BitVec.allOnes 64 else 0 := by
    rw [g₂, m₁]; simp only [mask64, decide_eq_true_eq]
  refine WP.mono (selSlZ_ok hc (k₁₂.ws hs) (k₁₂.at h3) _ r10 (o := PT) (a := TX) (by decide) (by decide)
    (by decide)) fun t ⟨wt, kt, Ut⟩ => ?_
  obtain e2 : ∀ i, sv c base s₂ i = sv c base s₁ i := fun i => by
    show wordsVal _ _ _ _ = wordsVal _ _ _ _; rw [mem₂]
  obtain V₂ : Unch base (slW c [DX, ACC]) s.mem s₂.mem := by rw [mem₂]; exact U₁
  obtain p₂ : sv c base s₂ PT = k := by rw [e2, rd U₁ (by decide) (by decide)]; exact hk
  obtain x₂ : sv c base s₂ TX = 1 := by rw [e2, rd U₁ (by decide) (by decide)]; exact h1
  refine ⟨?_, ?_, k₁₂.trans (kt.mono (by decide)), V₂.trans Ut⟩
  · rw [wt, p₂, x₂]
    by_cases e : k = v
    · simp [e]
    · simp [e]
  · rw [rd Ut (by decide) (by decide)]; exact x₂

/-- `Cfg.hSubst`: `k mod n` (in `PT`) to `stashAt`, then `PT = 1` where it is
`e` or `n - e`. -/
theorem hSubst_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {e k : Nat} (he0 : 0 < e) (he : e < c.C.n) (hn64 : c.C.n < 2 ^ (64 * c.n)) (hk : sv c base s PT = k) :
    WP isa (.block (c.hSubst e)) s fun t =>
      sv c base t PT = (if k = e ∨ k = c.C.n - e then 1 else k) ∧
      wordsVal t.mem base c.stashAt c.n = k ∧ Kp [.r4, .r5, .r10, .r11, .r12] s t ∧
      Unch base ((c.stashAt, 8 * c.n) :: slW c [TX, DX, ACC, PT]) s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain hg := gAt_eq c
  obtain ePT : c.sl PT = 64 + 8 * c.n * 30 := sl_eq c PT
  obtain hS : c.stashAt = c.gAt + 16 := rfl
  obtain rd : ∀ {A B : State} {l : List Nat}, Unch base (slW c l) A.mem B.mem → ∀ {i : Nat}, i < 45 → i ∉ l →
      sv c base B i = sv c base A i := fun {_ _ _} U {_} hi hl => sv_unch U h7 hn hi (apart_slW hl)
  unfold Cfg.hSubst
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok c.n (o := c.stashAt) (a := c.sl PT) hs h3 (by omega_arith) (sl_al c _)
    (by omega_arith) (by omega_arith) (.inr (by omega_arith))) fun s₁ ⟨v₁, k₁, o₁⟩ => ?_
  obtain O₁ : Unch base [(c.stashAt, 8 * c.n)] s.mem s₁.mem := o₁.unch
  obtain sv₁ : ∀ i, i < 45 → sv c base s₁ i = sv c base s i := fun i hi => by
    show wordsVal _ _ _ _ = wordsVal _ _ _ _
    have := sl_le c h7 hi
    exact O₁.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; exact .inl (by omega_arith)) (by omega_arith)
  rw [WP.block_append_iff]
  refine WP.mono (setSlZ_ok hc (k₁.ws hs) (k₁.at h3) (o := TX) (by decide) (x := 1)
    (Nat.one_lt_two_pow (by omega_using [h0]))) fun s₂ ⟨v₂, k₂, U₂⟩ => ?_
  obtain p₂ : sv c base s₂ PT = k := by rw [rd U₂ (by decide) (by decide), sv₁ _ (by decide)]; exact hk
  rw [WP.block_append_iff]
  have hev : e < 2 ^ (64 * c.n) := Nat.lt_trans he hn64
  have hev' : c.C.n - e < 2 ^ (64 * c.n) := by omega_using [hn64, he]
  obtain k₁₂ : Kp [.r4, .r5, .r10, .r11, .r12] s s₂ := (k₁.mono (by decide)).trans (k₂.mono (by decide))
  refine WP.mono (subst1_ok hc (k₁₂.ws hs) (k₁₂.at h3) he0 hev p₂ v₂)
    fun s₃ ⟨p₃, x₃, k₃, U₃⟩ => ?_
  refine WP.mono (subst1_ok hc ((k₁₂.trans k₃).ws hs) ((k₁₂.trans k₃).at h3)
    (v := c.C.n - e) (by omega_using [he]) hev' p₃ x₃) fun t ⟨pt, xt, kt, Ut⟩ => ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pt]
    by_cases h1 : k = e
    · rw [ite_eq_left h1, ite_eq_left (Or.inl h1), ite_self]
    · by_cases h2 : k = c.C.n - e
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2)]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h.elim h1 h2)]
  · have W : Unch base (slW c [TX] ++ slW c [DX, ACC, PT] ++ slW c [DX, ACC, PT]) s₁.mem t.mem :=
      (U₂.trans U₃).trans Ut
    rw [W.wordsVal (fun w hw => by
      simp only [slW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
      obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
      obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_arith) (by omega_arith), v₁]
    exact hk
  · exact (k₁₂.trans k₃).trans kt
  · refine (O₁.trans ((U₂.trans U₃).trans Ut)).cover fun w hw => ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩
    simp only [slW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]

/-- `Cfg.hRedT` then `Cfg.hSubst`: `k mod n` at `stashAt`, and in `PT` but
`1` where it is `e` or `n - e`, from `k < 2n` in `DX`. -/
theorem hPre_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {e k : Nat} (he0 : 0 < e) (he : e < c.C.n) (hn64 : c.C.n < 2 ^ (64 * c.n))
    (hk : wordsVal s.mem base (c.sl DX) c.n = k) (hmn : sv c base s MN = c.C.n) (hk2 : k < 2 * c.C.n) :
    WP isa (.block (c.hRedT ++ c.hSubst e)) s fun t =>
      sv c base t PT = (if k % c.C.n = e ∨ k % c.C.n = c.C.n - e then 1 else k % c.C.n) ∧
      wordsVal t.mem base c.stashAt c.n = k % c.C.n ∧ Kp [.r4, .r5, .r7, .r10, .r11, .r12] s t ∧
      Unch base (hRedTW c ++ (c.stashAt, 8 * c.n) :: slW c [TX, DX, ACC, PT]) s.mem t.mem := by
  rw [WP.block_append_iff]
  refine WP.mono (hRedT_ok hc hs h3 hk hmn hk2) fun u ⟨pu, ku, ou⟩ => ?_
  refine WP.mono (hSubst_ok hc (ku.ws hs) (ku.at h3) he0 he hn64 pu) fun t ⟨pt, st, kt, ot⟩ =>
    ⟨pt, st, (ku.mono (by decide)).trans (kt.mono (by decide)), ou.trans ot⟩

open VG.Proof.Weierstrass.PPC64LE.TComb in
/-- What `Cfg.hGenSFG` writes in the call: `hRedT`, `hSubst`, `hPrepW`, the
comb, `k mod n` back to `PT`, and the fix-ups. -/
abbrev sfgW (c : Cfg) (K : TCombCfg) : List (Nat × Nat) :=
  hRedTW c ++ (c.stashAt, 8 * c.n) :: slW c [TX, DX, ACC, PT] ++ hPrepW c ++ writes K ++
    (c.sl PT, 8 * c.n) :: slW c [DX, ACC, TX, TY, TZ, RX, RY, RZ]

open VG.Proof.Weierstrass.PPC64LE.TComb in
/-- What `Cfg.hGenSFG` writes in the call, slot by slot (`hPrepWf`), with
`stashAt`, the comb's writes, and `R`. -/
theorem unch_sfgWf (hn4 : 4 ≤ c.n) {K : TCombCfg} {base : Addr} {m m' : Mem} {V : List (Nat × Nat)}
    (h : Unch base (V ++ sfgW c K) m m') :
    Unch base (V ++ (hPrepWf c ++ (c.stashAt, 8 * c.n) :: (writes K ++ slW c [RX, RY, RZ]))) m m' := by
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
  obtain eTY : c.sl TY = 64 + 8 * c.n * 21 := sl_eq c TY
  obtain eTZ : c.sl TZ = 64 + 8 * c.n * 22 := sl_eq c TZ
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain ePT : c.sl PT = 64 + 8 * c.n * 30 := sl_eq c PT
  have h1 : Unch base (V ++ (c.sl DX, 8 * c.n * 10) :: (c.sl ACC, 8 * c.n * 2) :: (c.sl TMP, 8 * c.n) ::
      (c.stashAt, 8 * c.n) :: (writes K ++ slW c [RX, RY, RZ])) m m' := by
    refine h.cover fun w hw => ?_
    rw [List.mem_append] at hw
    rcases hw with hV | hw
    · exact ⟨w, List.mem_append_left _ hV, Nat.le_refl _, Nat.le_refl _⟩
    rw [sfgW, List.mem_append, List.mem_append, List.mem_append, List.mem_append] at hw
    have hD : ∀ v ∈ [(c.sl DX, 8 * c.n * 10), (c.sl ACC, 8 * c.n * 2), (c.sl TMP, 8 * c.n), (c.stashAt, 8 * c.n)],
        v ∈ V ++ (c.sl DX, 8 * c.n * 10) :: (c.sl ACC, 8 * c.n * 2) :: (c.sl TMP, 8 * c.n) ::
          (c.stashAt, 8 * c.n) :: (writes K ++ slW c [RX, RY, RZ]) := fun v hv => by
      refine List.mem_append_right _ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp
    have hR : ∀ v ∈ slW c [RX, RY, RZ],
        v ∈ V ++ (c.sl DX, 8 * c.n * 10) :: (c.sl ACC, 8 * c.n * 2) :: (c.sl TMP, 8 * c.n) ::
          (c.stashAt, 8 * c.n) :: (writes K ++ slW c [RX, RY, RZ]) := fun v hv => by
      refine List.mem_append_right _ ?_
      simp only [List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr (.inr hv))))
    rcases hw with (((hw | hw) | hw) | hw) | hw
    · simp only [hRedTW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨(c.sl DX, 8 * c.n * 10), hD (c.sl DX, 8 * c.n * 10) (by simp), Nat.le_refl _, by dsimp only; omega_using [hn4]⟩
      · exact ⟨(c.sl TMP, 8 * c.n), hD (c.sl TMP, 8 * c.n) (by simp), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), hD (c.sl ACC, 8 * c.n * 2) (by simp), by dsimp only; omega_arith, by dsimp only; omega_arith⟩
    · simp only [slW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(c.stashAt, 8 * c.n), hD (c.stashAt, 8 * c.n) (by simp), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨(c.sl DX, 8 * c.n * 10), hD (c.sl DX, 8 * c.n * 10) (by simp), by dsimp only; omega_arith, by dsimp only; omega_arith⟩
      · exact ⟨(c.sl DX, 8 * c.n * 10), hD (c.sl DX, 8 * c.n * 10) (by simp), Nat.le_refl _, by dsimp only; omega_arith⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), hD (c.sl ACC, 8 * c.n * 2) (by simp), Nat.le_refl _, by dsimp only; omega_arith⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), hD (c.sl ACC, 8 * c.n * 2) (by simp), by dsimp only; omega_arith, by dsimp only; omega_arith⟩
    · simp only [hPrepW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨(c.sl DX, 8 * c.n * 10), hD (c.sl DX, 8 * c.n * 10) (by simp), Nat.le_refl _, by dsimp only; omega_using [hn4]⟩
      · exact ⟨(c.sl TMP, 8 * c.n), hD (c.sl TMP, 8 * c.n) (by simp), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), hD (c.sl ACC, 8 * c.n * 2) (by simp), Nat.le_refl _, by dsimp only; omega_arith⟩
    · exact ⟨w, List.mem_append_right _ (by simp only [List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr (.inl hw))))),
        Nat.le_refl _, Nat.le_refl _⟩
    · simp only [slW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(c.sl ACC, 8 * c.n * 2), hD (c.sl ACC, 8 * c.n * 2) (by simp), by dsimp only; omega_arith, by dsimp only; omega_arith⟩
      · exact ⟨(c.sl DX, 8 * c.n * 10), hD (c.sl DX, 8 * c.n * 10) (by simp), Nat.le_refl _, by dsimp only; omega_arith⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), hD (c.sl ACC, 8 * c.n * 2) (by simp), Nat.le_refl _, by dsimp only; omega_arith⟩
      · exact ⟨(c.sl DX, 8 * c.n * 10), hD (c.sl DX, 8 * c.n * 10) (by simp), by dsimp only; omega_arith, by dsimp only; omega_arith⟩
      · exact ⟨(c.sl DX, 8 * c.n * 10), hD (c.sl DX, 8 * c.n * 10) (by simp), by dsimp only; omega_arith, by dsimp only; omega_arith⟩
      · exact ⟨(c.sl DX, 8 * c.n * 10), hD (c.sl DX, 8 * c.n * 10) (by simp), by dsimp only; omega_arith, by dsimp only; omega_arith⟩
      · exact ⟨_, hR _ (by simp [slW]), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, hR _ (by simp [slW]), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, hR _ (by simp [slW]), Nat.le_refl _, Nat.le_refl _⟩
  have h2 := unch_runs h1
  have h3 := unch_runs (V := V ++ (List.range 10).map (fun i => (c.sl DX + 8 * c.n * i, 8 * c.n)))
    (by simpa only [List.append_assoc] using h2)
  simpa only [hPrepWf, List.append_assoc, List.cons_append, List.nil_append] using h3

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH
  VG.Proof.Weierstrass.PPC64LE.TCombS VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenSFGFrom`, for `k < 2n` at `src`, on a curve whose
comb's last addition is exact for every scalar below `n` but `f.1` and
`n - f.1` (`hnx`), with `[f.1]G = (f.2.1, f.2.2)`: `k` to `DX`, then in the
call `k mod n`, the comb on `k'` (`hPre_ok`, `hPrepW_ok`, `combS_ok`), and
`R = [k mod n]G` for the two (`fixesZ_ok`). -/
theorem hGenSFGFrom_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {w' : Nat} (h : STop K c.C P tbl (c.sl DX) w') (hC : Law c.C)
    (hS : SSafe c.C (2 * (K.w * K.J + w'))) {f : Nat × Nat × Nat} (hf0 : 1 < f.1) (hfn : f.1 + 1 < c.C.n)
    (hn64 : c.C.n < 2 ^ (64 * c.n)) (hG : mul f.1 (G c.C) = ptN c.C (f.2.1, f.2.2))
    (hGn : mul (c.C.n - f.1) (G c.C) = ptN c.C (f.2.1, c.C.p - f.2.2))
    (hnx : ∀ k' < c.C.n, k' ≠ f.1 → k' ≠ c.C.n - f.1 → ¬ (c.C.n : Int) ∣
      (2 * gPart (k' + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 1 0 +
        gPart (k' + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 0 1 -
        gDig (k' + c.hC0 (2 * (K.w * K.J + w'))) 0 K.w 0))
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ c.gAt ∧
      ∀ w ∈ hRedTW c ++ (c.stashAt, 8 * c.n) :: slW c [TX, DX, ACC, PT] ++ hPrepW c,
        x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hstash : ∀ w ∈ hPrepW c ++ writes K, c.stashAt + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.stashAt)
    (hcover : ∀ w ∈ [(c.sl DX, 8 * c.n)] ++ (c.gAt, 16) ::
      (hPrepWf c ++ (c.stashAt, 8 * c.n) :: (writes K ++ slW c [RX, RY, RZ])),
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ sfgW c K, c.gAt + 16 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hWb : ∀ w ∈ sfgW c K, w.1 + w.2 ≤ 8192)
    (hNn : 2 * (K.w * K.J + w') ≤ 64 * (c.n + 1)) (hlenN : 8 * c.C.len ≤ 2 * (K.w * K.J + w'))
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : k < 2 * c.C.n) :
    WP isa (c.hGenSFGFrom K w' f src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hsz : size = 8192 := rfl
  have hnw := hw.nowrap
  have hN1 : 1 ≤ 2 * (K.w * K.J + w') := by have := h.w1; omega_using [this]
  have hpw : 2 ^ (2 * (K.w * K.J + w')) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (2 * (K.w * K.J + w')) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
  -- `B` fits for every scalar below `n`.
  obtain hBn : ∀ k' < c.C.n, k' + c.hC0 (2 * (K.w * K.J + w')) < 2 ^ (2 * (K.w * K.J + w')) := by
    intro k' hk'
    have hpow : 2 ^ (2 * (K.w * K.J + w')) = 2 * 2 ^ (2 * (K.w * K.J + w') - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    unfold Cfg.hC0
    omega_using [hk', hNC, hpow]
  have hkn : k % c.C.n < c.C.n := Nat.mod_lt _ hS.n0
  -- The comb's scalar.
  generalize hk' : (if k % c.C.n = f.1 ∨ k % c.C.n = c.C.n - f.1 then 1 else k % c.C.n) = k'
  obtain hk'n : k' < c.C.n := by rw [← hk']; split <;> omega_using [hkn, hfn]
  obtain hk'e : k' ≠ f.1 ∧ k' ≠ c.C.n - f.1 := by
    rw [← hk']; split
    · omega_using [hf0, hfn]
    · rename_i hx; exact ⟨fun e => hx (.inl e), fun e => hx (.inr e)⟩
  -- `[k mod n]G = [k]G`, from the sum the comb would give for `k mod n`.
  obtain hmk : mul (k % c.C.n) (G c.C) = mul k (G c.C) :=
    (hamb_final_mod hC h.rows.onP h.rows.dbl h.rows.ord (k' := k % c.C.n) (k := k % c.C.n)
      (by unfold Cfg.hC0 at hBn; exact hBn _ hkn) hNC hN1 hc.n_odd rfl).symm.trans
    (hamb_final_mod hC h.rows.onP h.rows.dbl h.rows.ord (k' := k % c.C.n) (k := k)
      (by unfold Cfg.hC0 at hBn; exact hBn _ hkn) hNC hN1 hc.n_odd (Nat.mod_mod _ _))
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eMN : c.sl MN = 64 + 8 * c.n * 1 := sl_eq c MN
  obtain ePT : c.sl PT = 64 + 8 * c.n * 30 := sl_eq c PT
  obtain eS : c.sl src = 64 + 8 * c.n * src := sl_eq c src
  obtain hg := gAt_eq c
  obtain hSt : c.stashAt = c.gAt + 16 := rfl
  obtain hsrc' : 8 * c.n * 30 ≤ 8 * c.n * src :=
    Nat.mul_le_mul_left _ (by have hA : ACC = 29 := rfl; omega_using [hsrc1, hA])
  obtain hsrc'' : 8 * c.n * src ≤ 8 * c.n * 44 := Nat.mul_le_mul_left _ (by omega_using [hsrc2])
  unfold Cfg.hGenSFGFrom Cfg.hGenSFG
  refine WP.seq (WP.mono_syms (copy_ok c.n (o := c.sl DX) (a := c.sl src) hw.ws hw.at3 (sl_al c _) (sl_al c _)
    (by omega_arith) (by omega_arith) (.inl (by omega_arith))) fun s₁ ⟨v₁, k₁, o₁⟩ sy₁ => ?_)
  have hw₁ : WsReg s₁ base := hw.of_kp k₁
  have rk₁ : Rk powClob s s₁ := (⟨k₁.gpr, k₁.rd, k₁.wr, k₁.sp⟩ : Rk _ s s₁).mono
  obtain O₁ : Unch base [(c.sl DX, 8 * c.n)] s.mem s₁.mem := o₁.unch
  obtain hL : ∀ r, r ∉ powClob → r ∉ linkRegs := fun r hr h => hr (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide)
  refine WP.mono (gCall_of hL (by decide) hw₁ hWg
    (P := fun t => (∀ i ∈ [RX, RY, RZ], sv c base t i < c.C.p) ∧
      Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY)) (tmv c.C c.n base t (c.sl RZ))
        (mul (k % c.C.n) (G c.C)))
    (fun t t' e h => by simpa only [tmv, sv, e] using h) fun t hwt O syt trd twr => ?_)
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rk₁.trans rk, (O₁.trans (unch_sfgWf hn4 (V := [(c.gAt, 16)]) ut)).cover hcover, ?_, by rw [← hmk]; exact rep⟩
  rotate_left
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact lt RX (by simp)
    · exact lt RY (by simp)
    · exact lt RZ (by simp)
  -- In the call.
  obtain vt : wordsVal t.mem base (c.sl DX) c.n = k := by
    rw [O.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl (by omega_arith)) (by omega_arith), v₁]
    exact hk
  obtain mt : sv c base t MN = c.C.n := by
    show wordsVal t.mem base (c.sl MN) c.n = c.C.n
    rw [O.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl (by omega_arith)) (by omega_arith),
      O₁.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl (by omega_arith)) (by omega_arith)]
    exact hmn
  refine WP.seq (WP.mono_syms (hPre_ok hc hwt.ws hwt.at3 (by omega_using [hf0]) (by omega_using [hfn]) hn64 vt mt hk2)
    fun u ⟨pu, su, ku, ou⟩ syu => ?_)
  rw [hk'] at pu
  have hwu : WsReg u base := hwt.of_kp ku
  obtain mu : sv c base u MN = c.C.n := by
    obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
    obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
    obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
    show wordsVal u.mem base (c.sl MN) c.n = c.C.n
    rw [sv_unch ou h7 hnw (by decide) (fun w hw => by
      simp only [hRedTW, slW, List.mem_append, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil,
        or_false] at hw
      rcases hw with (rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_arith)]
    exact mt
  refine WP.seq (WP.mono_syms (hPrep_ok hc (by omega_using [hn4]) hwu.ws hwu.at3 (src := PT)
    (N := 2 * (K.w * K.J + w')) (red := false) (by decide) (by decide) pu
    mu (fun h => absurd h (by decide))
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le (hBn _ hk'n) hpw))
    (Nat.lt_of_lt_of_le (hBn _ hk'n) hpw)) fun v ⟨bv, kv, ov⟩ syv => ?_)
  simp only [Bool.false_eq_true, ↓reduceIte] at bv
  have hwv : WsReg v base := hwu.of_kp kv
  -- What the copy, the saves, the preparation leave: `zero`, `a`, `3b`, and the table.
  obtain keep : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3],
      wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := fun x hx => by
    obtain ⟨hx1, hx2⟩ := hapart x hx
    rw [hKn, (ou.trans ov).wordsVal (fun w hw' => hx2 w (by
        simp only [List.mem_append] at hw' ⊢; rcases hw' with h | h
        · exact .inl h
        · exact .inr h)) (by omega_arith),
      O.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl hx1) (by omega_arith),
      O₁.wordsVal (fun w hw' => by
        rw [List.mem_singleton.mp hw']
        obtain h2 := hx2 (c.sl DX, 8 * (c.n + 1)) (by simp [hRedTW])
        dsimp only at h2 ⊢; omega_arith) (by omega_arith)]
  obtain hWbD : ∀ w ∈ [(c.sl DX, 8 * c.n)], w.1 + w.2 ≤ 8192 := fun w hw' => by
    rw [List.mem_singleton.mp hw']; dsimp only; omega_arith
  obtain hWbG : ∀ w ∈ [(c.gAt, 16)], w.1 + w.2 ≤ 8192 := fun w hw' => by
    rw [List.mem_singleton.mp hw']; dsimp only; omega_arith
  obtain hWbU : ∀ w ∈ hRedTW c ++ (c.stashAt, 8 * c.n) :: slW c [TX, DX, ACC, PT], w.1 + w.2 ≤ 8192 :=
    fun w hw' => hWb w (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw')))
  obtain hWbV : ∀ w ∈ hPrepW c, w.1 + w.2 ≤ 8192 :=
    fun w hw' => hWb w (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hw')))
  obtain htv : TableMem v T (tableWords K c.C tbl) :=
    (((ht.unch (by rw [k₁.rd, k₁.wr]) O₁ hWbD hd).unch (by rw [trd, twr]) O hWbG hd).unch
      (by rw [ku.rd, ku.wr]) ou hWbU hd).unch (by rw [kv.rd, kv.wr]) ov hWbV hd
  refine WP.seq (WP.mono_syms (combS_ok h hC hS hwv htv (by rw [syv, syu, syt, sy₁]; exact sym) hd
    (by rw [keep _ (by simp), zero]) (fun q hq => bv q (Nat.lt_of_lt_of_le hq hNn))
    (by rw [keep _ (by simp), coeffA]) (by rw [keep _ (by simp), coeffB]) (bm := c.mont c.C.b) (by rw [hKn]; rfl)
    (hnx _ hk'n hk'e.1 hk'e.2)) fun x ⟨rkx, ux, ltx, repx⟩ syx => ?_)
  rw [hKn, hRx, hRy, hRz, gTotal _ (.inl rfl), sTs_sum,
    show K.w * K.J + w' + (K.w * K.J + w') = 2 * (K.w * K.J + w') by omega_using []] at repx
  unfold Cfg.hC0 at repx
  rw [hamb_final_mod hC h.rows.onP h.rows.dbl h.rows.ord (by unfold Cfg.hC0 at hBn; exact hBn _ hk'n) hNC hN1
    hc.n_odd (k := k') rfl] at repx
  rw [hKn, hRx, hRy, hRz] at ltx
  have hwx : WsReg x base := ⟨by rw [rkx.gpr .r3 (by decide)]; exact hwv.r3, by rw [rkx.wr]; exact hwv.wr, hnw⟩
  -- `k mod n` back in `PT`.
  obtain sx : wordsVal x.mem base c.stashAt c.n = k % c.C.n := by
    rw [(ov.trans ux).wordsVal (fun w hw' => hstash w hw') (by omega_arith)]
    exact su
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok c.n (o := c.sl PT) (a := c.stashAt) hwx.ws hwx.at3 (sl_al c _) (by omega_arith)
    (by omega_arith) (by omega_arith) (.inl (by omega_arith))) fun y ⟨vy, ky, oy⟩ => ?_
  obtain Oy : Unch base (slW c [PT]) x.mem y.mem := oy.unch
  obtain py : sv c base y PT = k % c.C.n := by show wordsVal _ _ _ _ = _; rw [vy, sx]
  obtain ry : ∀ i ∈ [RX, RY, RZ], sv c base y i = sv c base x i := fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    exact sv_unch Oy h7 hnw (by decide) (apart_slW (by decide))
  obtain hl : ∀ f' ∈ [f, (c.C.n - f.1, f.2.1, c.C.p - f.2.2)], 0 < f'.1 ∧ f'.1 < 2 ^ (64 * c.n) ∧
      mul f'.1 (G c.C) = ptN c.C (f'.2.1, f'.2.2) := by
    intro f' hf'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
    rcases hf' with rfl | rfl
    · exact ⟨by omega_using [hf0], by omega_using [hfn, hn64], hG⟩
    · exact ⟨by omega_using [hfn], by omega_using [hfn, hn64], hGn⟩
  obtain lty : ∀ i ∈ [RX, RY, RZ], sv c base y i < c.C.p := by
    intro i hi
    rw [ry i hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact ltx _ (by simp)
    · exact ltx _ (by simp)
    · exact ltx _ (by simp)
  have eF : c.hfixZ PT f ++ c.hfixZ PT (c.C.n - f.1, f.2.1, c.C.p - f.2.2) =
      [f, (c.C.n - f.1, f.2.1, c.C.p - f.2.2)].flatMap (c.hfixZ PT) := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [eF]
  refine WP.mono (fixesZ_ok hc hC (by decide) (by decide) _ hl (ky.ws hwx.ws) (ky.at hwx.at3) py
    (Q := k' = k % c.C.n)
    lty
    (fun hq => by
      show Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (sv c base y RX)) (toM c.C.p (2 ^ (64 * c.n)) (sv c base y RY))
        (toM c.C.p (2 ^ (64 * c.n)) (sv c base y RZ)) _
      rw [ry RX (by simp), ry RY (by simp), ry RZ (by simp), ← hq]
      exact repx)) fun z ⟨kz, Uz, ltz, Rz⟩ => ⟨?_, ?_, ltz, Rz ?_⟩
  · obtain kuv := (ku.mono (by decide)).trans kv
    obtain kyz := (ky.mono (by decide)).trans kz
    have rkv : Rk powClob t v := (⟨kuv.gpr, kuv.rd, kuv.wr, kuv.sp⟩ : Rk _ t v).mono
    exact (rkv.trans rkx).trans ((⟨kyz.gpr, kyz.rd, kyz.wr, kyz.sp⟩ : Rk _ x z).mono)
  · exact ((ou.trans ov).trans ux).trans (Oy.trans Uz)
  · by_cases hx : k % c.C.n = f.1 ∨ k % c.C.n = c.C.n - f.1
    · rcases hx with hx | hx
      · exact .inr ⟨f, by simp, hx⟩
      · exact .inr ⟨(c.C.n - f.1, f.2.1, c.C.p - f.2.2), by simp, hx⟩
    · exact .inl (by rw [← hk', ite_eq_right hx])

end VG.Proof.Ecdsa.PPC64LE
