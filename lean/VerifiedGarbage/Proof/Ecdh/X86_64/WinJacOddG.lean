module

public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJac
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacOddP
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacOddState
public import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacOdd
public import VerifiedGarbage.Proof.Mont.X86_64.Csub
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombDigit
public import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Mont.X86_64.WideOps
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Ecdh.X86_64.Window
import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
import VerifiedGarbage.Proof.Mont.X86_64.Ops
import VerifiedGarbage.Proof.Ecdsa.X86_64.Stages
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacState
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
public import VerifiedGarbage.Proof.Ecdh.X86_64.Main
import VerifiedGarbage.Proof.Framework.X86_64.Syms
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd

-- separate module: its proofs build in parallel with the comb window's (`P384EcdhWin`), which `Comb` also imports

/-!
# The odd window method's glue, for any constant and any fact of the start

`mulQJE_with` (`WinJacOdd.lean`) with the scalar prep's constant `32^J - 1 + e` for any even `e` (not only a multiple of
`n`), and a window method that may assume `G` of the state it starts from, for a `G` that the code before it keeps
(the statics' addresses, the readable regions and the memory beyond the working space): the window method then
computes `[kO]P` for the odd scalar `kO` (`d` or `n - d`), whose table of bits holds `kO + e`.
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.X86_64
open VG.Impl.Ecdh.X86_64 (PX PY BP)

variable {c : Cfg}

/-- What the odd window method's glue leaves before the power (`mulQJEG_proj`): the registers but `powClob`, the
constants, the memory but `W`, and `[k]P` at `R` in projective coordinates, each below `p`. -/
structure MulPostP (c : Cfg) (W : List (Nat × Nat)) (base : Addr) (g : Reg → BitVec 64) (P : Point c.C) (k : Nat)
    (s s' : State) : Prop where
  keep : KeepRegs (powClob c.n) s s'
  scr : Scr s' base wide
  fixed : Fixed c base g s'.mem
  unch : Unch base W s.mem s'.mem
  q : 1 ≤ k → k < c.C.n → Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
    (tmv c.C c.n base s' (c.sl RZ)) (mul k P)
  rx_lt : sv c base s' RX < c.C.p
  ry_lt : sv c base s' RY < c.C.p
  rz_lt : sv c base s' RZ < c.C.p

/-- The odd window method's glue for the constant `32^J - 1 + e` and a window method that assumes `G`, without the
power: it leaves `[k]P` in projective coordinates for `1 ≤ k < n` (`MulPostP`), if the window method computes `[kO]P`
for the odd scalar `kO` whose table of bits holds `kO + e`. Of the table of `k`'s bits it reads only the first. -/
theorem mulQJEG_proj (hc : CfgOk c) (h46 : c.n = 4 ∨ c.n = 6) (hC : Law c.C) (hKn : KilledByN c.C)
    (hn2 : c.C.n % 2 = 1) {e : Nat}
    (hJ5 : 2 ^ (64 * c.n) + e ≤ 2 * 32 ^ (Impl.Ecdh.X86_64.Cfg.jwinJ c - 1))
    {G : Addr → State → Prop}
    (hG : ∀ {base : Addr} {s s' : State}, G base s → s'.syms = s.syms → s'.rd = s.rd → Beyond base wide s.mem s'.mem →
      G base s')
    {wnd : Prog isa} {V : List (Nat × Nat)} (hV : FixedOk c V)
    (hVt : ∀ w ∈ V, bitsAt c.n 0 + 1 ≤ w.1 ∨ w.1 + w.2 ≤ bitsAt c.n 0)
    (hwnd : ∀ {P : Point c.C}, onCurve c.C P = true → ∀ {k : Nat}, k ≤ 2 * 32 ^ ((jwQO c).J - 1) →
      ∀ {base : Addr} {s : State}, Scr s base wide → ModOkW (jwQO c).M wide c.C.p s.mem base → G base s →
      ∀ {g : Reg → BitVec 64}, Fixed c base g s.mem → JacWinFixedO (jwQO c) c.C base s P k →
      WP isa wnd.inline s fun s' => KeepRegs (powClob (jwQO c).M.n) s s' ∧
        Unch base (jwW (jwQO c) ++ V) s.mem s'.mem ∧ ModOkW (jwQO c).M wide c.C.p s'.mem base ∧
        (∀ x ∈ [(jwQO c).R.x, (jwQO c).R.y, (jwQO c).R.z], wordsVal s'.mem base x (jwQO c).M.n < c.C.p) ∧
        (∀ kO, k = kO + e → kO % 2 = 1 → kO < c.C.n → Rep c.C (tmv c.C (jwQO c).M.n base s' (jwQO c).R.x)
          (tmv c.C (jwQO c).M.n base s' (jwQO c).R.y) (tmv c.C (jwQO c).M.n base s' (jwQO c).R.z) (mul kO P)))
    {base : Addr} {s : State} (hs : Scr s base wide) (hG₀ : G base s) {g : Reg → BitVec 64} (F : Fixed c base g s.mem)
    {P : Point c.C} (hP : onCurve c.C P = true) (hpx : sv c base s PX < c.C.p) (hpy : sv c base s PY < c.C.p)
    (hrep : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) (tmv c.C c.n base s (c.sl ONEP)) P)
    {k : Nat} (hk : sv c base s K = k) (hk8 : k < 2 ^ (8 * c.C.len))
    (ht₀ : s.mem (off base (bitsAt c.n 0)) = if k.testBit 0 then 1 else 0) :
    WP isa (Code.inline (.seq (.block (Impl.Ecdh.X86_64.Cfg.maskK c)) (.seq (Impl.Ecdh.X86_64.Cfg.jwinPrepO c e)
      (.seq wnd (.block (Impl.Ecdh.X86_64.Cfg.fixSign c)))))) s (MulPostP c (mulQJW c ++ V) base g P k s) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hsz : wide = 8192 := rfl
  have hp3 := hc.p_ge
  obtain hJle := jwinJ_le hc
  refine WP.seq (WP.mono_syms (maskK_ok hc hs (hk ▸ hk8)) fun s₁ ⟨hs₁, k₁, e₁, U₁⟩ sy₁ => ?_)
  obtain F₁ := F.unch h7 hn (fixedOk_slW (l := [K]) (by decide)) U₁
  obtain v₁ : ∀ {i}, i < 45 → i ≠ K → sv c base s₁ i = sv c base s i := fun hi hne =>
    sv_unch U₁ h7 hn hi (apart_slW (by simpa using hne))
  have hJ : (jwQO c).J = Impl.Ecdh.X86_64.Cfg.jwinJ c := rfl
  have hK : c.winK = c.sl WK := rfl
  have hB : c.winBits = c.sl WB := rfl
  obtain hWK : c.sl WK + 16 * c.n ≤ wide := by
    simp (disch := sl_ne) only [sl_eq]; rcases h46 with h4 | h4 <;> rw [h4] <;> unfold WK <;> omega_arith
  obtain hKW := sl_lt c (show K < WK by decide)
  obtain h32 : (32 : Nat) ^ Impl.Ecdh.X86_64.Cfg.jwinJ c ≤ 2 ^ (64 * c.n + 63) := by
    rw [show (32 : Nat) = 2 ^ 5 by rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega_arith)
  obtain h16 : 16 * e + 16 * 2 ^ (64 * c.n) ≤ 32 ^ Impl.Ecdh.X86_64.Cfg.jwinJ c := by
    have h2 : 2 ≤ Impl.Ecdh.X86_64.Cfg.jwinJ c := (jwLayQO hc h46).J.1
    rw [show Impl.Ecdh.X86_64.Cfg.jwinJ c = Impl.Ecdh.X86_64.Cfg.jwinJ c - 1 + 1 by omega_arith, Nat.pow_succ]
    omega_arith
  obtain e82 : c.sl WK + 16 * c.n = c.sl WB := by simp (disch := sl_ne) only [sl_eq]; unfold WK WB; omega_arith
  obtain hBs : c.sl WB + 80 * c.n ≤ wide := by
    simp (disch := sl_ne) only [sl_eq]; rcases h46 with h4 | h4 <;> rw [h4] <;> unfold WB <;> omega_arith
  have hnN : c.C.n < 2 ^ (64 * c.n) := hc.n_lt
  rw [Impl.Ecdh.X86_64.Cfg.jwinPrepO]
  refine WP.seq (WP.seq ?_)
  simp only [Code.inline]
  rw [WP.block_append_iff, hK]
  refine WP.mono_syms (oddScalar_ok hs₁ (n := c.n) (nv := c.C.n) (k := c.sl K) (t := c.sl WK) h0
    (sl_leW c h7 (by decide)) (by omega_arith) (Or.inl (by omega_arith)) hnN)
    fun s₁' ⟨⟨tv, htv, htv', ek⟩, ko, Uo⟩ sy₁' => ?_
  obtain hs₁' := hs₁.of_keepRegs ko (by decide)
  obtain hkO : wordsVal s₁'.mem base (c.sl K) c.n < 2 ^ (64 * c.n) := wordsVal_lt _ _ _ _
  refine WP.mono_syms (addConst_ok hs₁' (n := c.n) (src := c.sl K) (dst := c.sl WK)
    (c := 32 ^ Impl.Ecdh.X86_64.Cfg.jwinJ c - 1 + e) h0 (sl_leW c h7 (by decide)) (by omega_arith)
    (Or.inl (by omega_arith)) (by
      rw [show 64 * (c.n + 1) = 64 * c.n + 63 + 1 by omega_arith, Nat.pow_succ]
      have := Nat.two_pow_pos (64 * c.n + 63); omega_arith)
    (by rw [show 64 * (c.n + 1) = 64 * c.n + 63 + 1 by omega_arith, Nat.pow_succ]
        have : 2 ^ (64 * c.n) ≤ 2 ^ (64 * c.n + 63) := Nat.pow_le_pow_right (by decide) (by omega_arith)
        omega_arith))
    fun s₂ ⟨e₂, k₂, O₂⟩ sy₂ => ?_
  obtain hs₂ := hs₁'.of_keepRegs k₂ (by decide)
  rw [hB]
  refine WP.mono_syms (bits_ok hs₂ (n := c.n + 1) (src := c.sl WK) (dst := c.sl WB) (by omega_arith) (by omega_arith)
    (by omega_arith) (by omega_arith) (Or.inl (by omega_arith))) fun s₃ ⟨b₃, k₃, O₃⟩ sy₃ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [e₂] at b₃
  obtain Uo' : Unch base (winX c ++ slW c [K]) s₁.mem s₁'.mem := Uo.cover fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨(c.sl K, 8 * c.n), List.mem_append_right _ (by simp [slW]), Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl WK, 16 * c.n), List.mem_append_left _ (by simp [winX, hK]), Nat.le_refl _, by omega_arith⟩
  obtain U₃ : Unch base (winX c ++ slW c [K]) s₁.mem s₃.mem :=
    (Uo'.trans (((O₂.mono (o' := c.sl WK) (n' := 16 * c.n) (Nat.le_refl _) (by omega_arith)).unch.trans
      ((O₃.mono (o' := c.sl WB) (n' := 80 * c.n) (Nat.le_refl _) (by omega_arith)).unch)).mono
      (W' := winX c) (by intro w hw; simpa [winX, hK, hB] using hw))).mono fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · exact hw
        · exact List.mem_append_left _ hw
  obtain F₃ := F₁.unch h7 hn (fixedOk_winX.append (fixedOk_slW (l := [K]) (by decide))) U₃
  obtain e₃ : ∀ {i}, i < 45 → i ≠ K → sv c base s₃ i = sv c base s i := fun hi hne =>
    (sv_unch U₃ h7 hn hi (apart_append (apart_winX hi) (apart_slW (by simpa using hne)))).trans (v₁ hi hne)
  obtain hM₃ := modP_of (size := size) hc F₃.mp
  obtain tv : ∀ {i}, i < 45 → i ≠ K → tmv c.C c.n base s₃ (c.sl i) = tmv c.C c.n base s (c.sl i) :=
    fun hi hne => by show toM _ _ (sv c base s₃ _) = toM _ _ (sv c base s _); rw [e₃ hi hne]
  generalize hkv : wordsVal s₁'.mem base (c.sl K) c.n = kO at hkO b₃ ek
  obtain hF : JacWinFixedO (jwQO c) c.C base s₃ P (kO + e) := by
    refine ⟨⟨F₃.zero, fun x hx => ?_, ?_, ?_⟩, fun t ht => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact lt_of_eq_of_lt (e₃ (i := PX) (by decide) (by decide)) hpx
      · exact lt_of_eq_of_lt (e₃ (i := PY) (by decide) (by decide)) hpy
      · exact lt_of_eq_of_lt F₃.onep (Nat.mod_lt _ (by omega_arith))
    · show Rep _ (tmv c.C c.n base s₃ (c.sl PX)) (tmv c.C c.n base s₃ (c.sl PY))
        (tmv c.C c.n base s₃ (c.sl ONEP)) P
      rw [tv (by decide) (by decide), tv (by decide) (by decide), tv (by decide) (by decide)]; exact hrep
    · show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₃.mem base (c.sl ONEP) c.n) = 1
      rw [F₃.onep, show 2 ^ (64 * c.n) % c.C.p = c.mont 1 by simp [Cfg.mont, Cfg.R], toM_cmont hc]; rfl
    · rw [hJ] at ht
      show s₃.mem (off base (c.sl WB + 1 + t)) = _
      rw [Nat.add_assoc, Nat.add_comm 1 t, b₃ (t + 1) (by omega_arith), OddWin.oq, Nat.testBit_div_two, hJ,
        Nat.add_comm (32 ^ _ - 1) e, ← Nat.add_assoc]
  obtain hG₃ : G base s₃ := by
    refine hG hG₀ (by rw [sy₃, sy₂, sy₁', sy₁]) (by rw [k₃.rd, k₂.rd, ko.rd, k₁.rd]) ?_
    refine (Unch.beyond U₁ fun w hw => ?_).trans (Unch.beyond U₃ fun w hw => ?_)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      rw [List.mem_singleton.mp hi]; exact sl_leW c h7 (by decide)
    · rcases List.mem_append.mp hw with hw | hw
      · simp only [winX, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · rw [hK]; exact hWK
        · rw [hB]; exact hBs
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
        rw [List.mem_singleton.mp hi]; exact sl_leW c h7 (by decide)
  obtain hkJ : kO + e ≤ 2 * 32 ^ ((jwQO c).J - 1) := by
    rw [hJ]; omega_arith
  refine WP.seq (WP.mono (hwnd hP hkJ hs₃ (modPW_of hc hM₃.val) hG₃ F₃ hF) fun s₄ ⟨K₄, U₄, M₄, L₄, R₄⟩ => ?_)
  rw [show jwW (jwQO c) = jwW (jwQ c) from rfl, jwW_eq] at U₄
  obtain hs₄ := hs₃.of_keepRegs K₄ (rdi_not_powClob _)
  obtain F₄ := F₃.unch h7 hn ((fixedOk_slW (by decide)).append hV) U₄
  obtain L := jwLayQO hc h46
  have hRY : (jwQO c).R.y = c.sl RY := rfl
  have hPT : (jwQO c).neg = c.sl PT := rfl
  have hZE : (jwQO c).zero = c.sl ZERO := rfl
  have hMn : (jwQO c).M.n = c.n := rfl
  obtain mRY : c.sl RY ∈ jwSlots (jwQO c) := by rw [← hRY]; jw_mem
  obtain mPT : c.sl PT ∈ jwSlots (jwQO c) := by rw [← hPT]; jw_mem
  obtain mZE : c.sl ZERO ∈ jwSlots (jwQO c) := by rw [← hZE]; jw_mem
  -- `-y` into `PT`.
  simp only [Impl.Ecdh.X86_64.Cfg.fixSign, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (sub_ok hs₄ M₄ (o := c.sl PT) (a := c.sl ZERO) (b := c.sl RY) (L.le mPT) (L.le mZE)
    (L.le mRY) (L.lay.tmp _ mPT) (L.lay.tmp _ mZE) (L.lay.tmp _ mRY) (L.lay.mo _ mPT)
    (by rw [hMn, F₄.zero]; omega_arith) (L₄ _ (by rw [← hRY]; simp))) fun s₅ ⟨k₅, e₅⟩ => ?_
  obtain hs₅ := k₅.scr hs₄
  rw [hMn, F₄.zero] at e₅
  obtain nRP : c.sl RY ≠ c.sl PT := by
    rw [← hRY, ← hPT]; exact L.oth_ne (i := 1) (j := 6) (by decide) (by decide) (by decide)
  obtain apRP := L.ap mRY mPT nRP
  obtain y₅ : wordsVal s₅.mem base (c.sl RY) c.n = wordsVal s₄.mem base (c.sl RY) c.n :=
    k₅.unch.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact apRP
      · exact L.lay.tmp _ mRY) (by have := L.le mRY; omega_arith)
  obtain hb₀ : ∀ {m m' : Mem} {W : List (Nat × Nat)}, Unch base W m m' →
      (∀ w ∈ W, bitsAt c.n 0 + 0 + 1 ≤ w.1 ∨ w.1 + w.2 ≤ bitsAt c.n 0 + 0) →
      m' (off base (bitsAt c.n 0 + 0)) = m (off base (bitsAt c.n 0 + 0)) := fun hu hw =>
    tbl_unch hu h7 hn (j := 0) (t := 0) (by decide) (by omega_arith) hw
  obtain hT0 : s₅.mem (off base (bitsAt c.n 0 + 0)) = if k.testBit 0 then 1 else 0 := by
    rw [hb₀ k₅.unch (by
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact (tbl_apart_slW' (c := c) (l := [PT]) (by decide) (j := 0) (t := 0) (by decide) (by omega_arith)) _
            (List.mem_map.mpr ⟨PT, List.mem_singleton_self _, rfl⟩)
        · exact (tbl_apart_slW' (c := c) (l := [TMP]) (by decide) (j := 0) (t := 0) (by decide) (by omega_arith)) _
            (List.mem_map.mpr ⟨TMP, List.mem_singleton_self _, rfl⟩)),
      hb₀ U₄ (fun w hw => (List.mem_append.mp hw).elim
        ((tbl_apart_slW' (c := c) (by decide) (j := 0) (t := 0) (by decide) (by omega_arith)) w)
        (hVt w)),
      hb₀ U₃ (fun w hw => (List.mem_append.mp hw).elim
        ((tbl_apart_winX (c := c) (j := 0) (t := 0) (by decide) (by omega_arith)) w)
        ((tbl_apart_slW' (c := c) (by decide) (j := 0) (t := 0) (by decide) (by omega_arith)) w)),
      hb₀ U₁ (tbl_apart_slW' (c := c) (by decide) (j := 0) (t := 0) (by decide) (by omega_arith))]
    simpa only [Nat.add_zero] using ht₀
  rw [Nat.add_zero] at hT0
  rw [WP.block_append_iff]
  refine WP.mono (byteMask_ok hs₅ (x := bitsAt c.n 0) (by have := bitsAt_leW c h7 (j := 0) (by decide); omega_arith)
    hT0) fun s₆ ⟨x₆, k₆⟩ => ?_
  obtain hs₆ := hs₅.of_keeps k₆ (by decide)
  have m₆ : s₆.mem = s₅.mem := k₆.2.1
  obtain aRP : c.sl RY ≤ c.sl PT ∨ c.sl PT + 8 * c.n ≤ c.sl RY := by
    rcases apRP with h | h
    · exact Or.inl (by omega_arith)
    · exact Or.inr h
  refine WP.mono (sel_ok (!k.testBit 0) c.n hs₆ x₆ (o := c.sl RY) (a := c.sl RY) (b := c.sl PT)
    (L.le mRY) (L.le mRY) (L.le mPT) (Or.inl (Nat.le_refl _)) aRP) fun s₇ ⟨e₇, k₇, O₇⟩ => ?_
  obtain hs₇ := hs₆.of_keepRegs k₇ (by decide)
  obtain U47 : Unch base (slW c [PT, TMP, RY]) s₄.mem s₇.mem := by
    refine ((k₅.unch.trans (show Unch base [] s₅.mem s₆.mem by rw [m₆]; exact Unch.refl _ _ _)).trans
      O₇.unch).mono fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl
    · exact List.mem_map.mpr ⟨PT, by decide, rfl⟩
    · exact List.mem_map.mpr ⟨TMP, by decide, rfl⟩
    · exact List.mem_map.mpr ⟨RY, by decide, rfl⟩
  obtain F₇ := F₄.unch h7 hn (fixedOk_slW (l := [PT, TMP, RY]) (by decide)) U47
  obtain hM₇ := modP_of (size := size) hc F₇.mp
  obtain r47 : ∀ {i}, i < 45 → i ∉ [PT, TMP, RY] → sv c base s₇ i = sv c base s₄ i := fun hi h₁ =>
    sv_unch U47 h7 hn hi (apart_slW (by simpa using h₁))
  obtain rz₇ : wordsVal s₇.mem base (c.sl RZ) c.n < c.C.p := by
    show sv c base s₇ RZ < _
    rw [r47 (i := RZ) (by decide) (by decide)]
    exact L₄ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  obtain c₂ : ∀ r ∈ [Reg.rax, .r8], r ∈ powClob c.n := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp [powClob, clob]
    · exact mem_powClob_of_clob (r8_mem_clob _)
  obtain c₃ : ∀ r ∈ [Reg.rax, .rdx, .rbx], r ∈ powClob c.n := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]
  obtain c₁ : ∀ r ∈ [Reg.r8], r ∈ powClob c.n := fun r hr => by
    rw [List.mem_singleton.mp hr]; exact mem_powClob_of_clob (r8_mem_clob _)
  obtain c₄ : ∀ r ∈ [Reg.rax, .rcx, .rdx, .r8], r ∈ powClob c.n := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp [powClob, clob]
    · simp [powClob, clob]
    · simp [powClob, clob]
    · exact mem_powClob_of_clob (r8_mem_clob _)
  obtain K67 : KeepRegs (powClob c.n) s₅ s₇ :=
    ((Keeps.regs k₆).mono (show ∀ r ∈ [Reg.rcx], r ∈ powClob c.n by
      intro r hr; rw [List.mem_singleton.mp hr]; simp [powClob, clob])).trans
    (k₇.mono (show ∀ r ∈ [Reg.rax, .rdx], r ∈ powClob c.n by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [powClob, clob]))
  obtain KK : KeepRegs (powClob c.n) s s₇ :=
    ((((((k₁.mono c₁).trans (ko.mono c₄)).trans (k₂.mono c₂)).trans (k₃.mono c₃)).trans K₄).trans
      ((⟨k₅.gpr, k₅.rd, k₅.wr⟩ : KeepRegs (clob c.n) s₄ s₅).mono clob_powClob)).trans K67
  obtain ey : sv c base s₇ RY =
      if k % 2 = 1 then sv c base s₄ RY else (0 + c.C.p - sv c base s₄ RY) % c.C.p := by
    show wordsVal s₇.mem base (c.sl RY) c.n = _
    rw [e₇, m₆, e₅, y₅, Nat.testBit_zero]
    by_cases hk2 : k % 2 = 1
    · simp only [hk2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [hk2, decide_false, Bool.not_false, ↓reduceIte]
  obtain hyl : sv c base s₄ RY < c.C.p := L₄ _ (by rw [← hRY]; simp)
  refine ⟨KK, hs₇, F₇, ((U₁.trans U₃).trans (U₄.trans U47)).mono ?_, fun h1 hlt => ?_, ?_, ?_, rz₇⟩
  · intro w hw
    refine (?_ : w ∈ mulQJW c ∨ w ∈ V).elim (fun h => by simpa only [List.append_assoc] using List.mem_append_left V h)
      (fun h => by simpa only [List.append_assoc] using List.mem_append_right (mulQJW c) h)
    rcases List.mem_append.mp hw with hw | hw
    · refine Or.inl ?_
      rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_left _ (List.mem_append_right _ (slW_mono (by decide) hw))
      · rcases List.mem_append.mp hw with hw | hw
        · exact List.mem_append_left _ (List.mem_append_left _ hw)
        · exact List.mem_append_left _ (List.mem_append_right _ (slW_mono (by decide) hw))
    · rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · exact Or.inl (List.mem_append_left _ (List.mem_append_right _
            (slW_mono (l' := mulJI) (fun _ hi => List.mem_append_left _ hi) hw)))
        · exact Or.inr hw
      · refine Or.inl ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · exact List.mem_append_right _ (List.mem_append_left _ (by simp [slW]))
        · exact List.mem_append_left _ (List.mem_append_right _ (by simp [slW, mulJI, otherJ, gridJ]))
        · exact List.mem_append_left _ (List.mem_append_right _ (by simp [slW, mulJI, otherJ]))
  · -- `R` represents `[k]P`.
    obtain hk' : k < 2 ^ c.nbits := Nat.lt_of_lt_of_le hlt hc.n_bits
    obtain hkv : wordsVal s₁.mem base (c.sl K) c.n = k := by
      show sv c base s₁ K = k; rw [e₁, hk, Nat.mod_eq_of_lt hk']
    rw [hkv] at htv' ek
    obtain hoK : kO = OddWin.oddK c.C.n k := by
      rw [ek, OddWin.oddK]
      split
      · rfl
      · rcases htv' with h' | h'
        · omega_arith
        · omega_arith
    obtain hodd := OddWin.oddK_odd hn2 (Nat.le_of_lt hlt)
    obtain hlt' := OddWin.oddK_lt h1 hlt
    rw [← hoK] at hodd hlt'
    obtain hq := R₄ kO rfl hodd hlt'.2
    rw [hoK, OddWin.mul_oddK hC hP (hKn P hP) h1 (Nat.le_of_lt hlt)] at hq
    show Rep _ (toM _ _ (sv c base s₇ RX)) (toM _ _ (sv c base s₇ RY)) (toM _ _ (sv c base s₇ RZ)) _
    rw [r47 (i := RX) (by decide) (by decide), r47 (i := RZ) (by decide) (by decide)]
    rw [ey]
    by_cases hk2 : k % 2 = 1
    · simp only [hk2, ↓reduceIte] at hq ⊢
      exact hq
    · simp only [hk2, ↓reduceIte] at hq ⊢
      rw [toM_sub (by omega_arith), toM_zero]
      have := hq.negY
      rw [negPt_negPt] at this
      rw [show (0 : Fe c.C) - toM c.C.p (2 ^ (64 * c.n)) (sv c base s₄ RY) =
        -toM c.C.p (2 ^ (64 * c.n)) (sv c base s₄ RY) by grind]
      exact this
  · show sv c base s₇ RX < _
    rw [r47 (i := RX) (by decide) (by decide)]
    exact L₄ _ List.mem_cons_self
  · rw [ey]
    split
    · exact hyl
    · exact Nat.mod_lt _ (by omega_arith)

/-- `mulQJE_with` for the constant `32^J - 1 + e` and a window method that assumes `G`: it computes `[d]P` for `d < n`
(`MulOkG`), if the window method computes `[kO]P` for the odd scalar `kO` whose table of bits holds `kO + e`
(`mulQJEG_proj`, then the power). -/
theorem mulQJEG_with (hc : CfgOk c) (h46 : c.n = 4 ∨ c.n = 6) (hC : Law c.C) (hKn : KilledByN c.C)
    (hn2 : c.C.n % 2 = 1) {e : Nat}
    (hJ5 : 2 ^ (64 * c.n) + e ≤ 2 * 32 ^ (Impl.Ecdh.X86_64.Cfg.jwinJ c - 1))
    {G : Addr → State → Prop}
    (hG : ∀ {base : Addr} {s s' : State}, G base s → s'.syms = s.syms → s'.rd = s.rd → Beyond base wide s.mem s'.mem →
      G base s')
    {wnd : Prog isa} {V : List (Nat × Nat)} (hV : FixedOk c V)
    (hVt : ∀ w ∈ V, bitsAt c.n 0 + 1 ≤ w.1 ∨ w.1 + w.2 ≤ bitsAt c.n 0)
    (hwnd : ∀ {P : Point c.C}, onCurve c.C P = true → ∀ {k : Nat}, k ≤ 2 * 32 ^ ((jwQO c).J - 1) →
      ∀ {base : Addr} {s : State}, Scr s base wide → ModOkW (jwQO c).M wide c.C.p s.mem base → G base s →
      ∀ {g : Reg → BitVec 64}, Fixed c base g s.mem → JacWinFixedO (jwQO c) c.C base s P k →
      WP isa wnd.inline s fun s' => KeepRegs (powClob (jwQO c).M.n) s s' ∧
        Unch base (jwW (jwQO c) ++ V) s.mem s'.mem ∧ ModOkW (jwQO c).M wide c.C.p s'.mem base ∧
        (∀ x ∈ [(jwQO c).R.x, (jwQO c).R.y, (jwQO c).R.z], wordsVal s'.mem base x (jwQO c).M.n < c.C.p) ∧
        (∀ kO, k = kO + e → kO % 2 = 1 → kO < c.C.n → Rep c.C (tmv c.C (jwQO c).M.n base s' (jwQO c).R.x)
          (tmv c.C (jwQO c).M.n base s' (jwQO c).R.y) (tmv c.C (jwQO c).M.n base s' (jwQO c).R.z) (mul kO P))) :
    MulOkG c (.seq (.block (Impl.Ecdh.X86_64.Cfg.maskK c)) (.seq (Impl.Ecdh.X86_64.Cfg.jwinPrepO c e)
      (.seq wnd (.block (Impl.Ecdh.X86_64.Cfg.fixSign c))))) (mulQJW c ++ V) [] G := by
  intro base s hs _ hG₀ g F _ P hP hpx hpy hrep _ _ _ k hk hk8 ht₀ rest R h
  have h7 := hc.n10
  have hn := hs.nowrap
  refine WP.seq (WP.mono (mulQJEG_proj hc h46 hC hKn hn2 hJ5 hG hV hVt hwnd hs hG₀ F hP hpx hpy hrep hk hk8
    (by simpa only [Nat.add_zero] using ht₀ 0 (by have := hc.n0; omega_arith))) fun s₇ H => ?_)
  refine WP.seq (WP.mono (pPow_ok hc H.scr (modP_of hc H.fixed.mp) H.rz_lt) fun s₈ ⟨K₈, U₈, lt₈, v₈⟩ => h s₈ ?_)
  obtain r₈ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP, DX, DY] → sv c base s₈ i = sv c base s₇ i := fun hi h₁ =>
    sv_unch U₈ h7 hn hi (apart_pwW hi h₁)
  refine ⟨H.scr.of_keepRegs K₈ (rdi_not_invClob _), by rw [K₈.rd, H.keep.rd], by rw [K₈.wr, H.keep.wr],
    (H.unch.trans U₈).mono fun w hw => (List.mem_append.mp hw).elim id
      fun hw => List.mem_append_left _ (List.mem_append_right _ hw), fun h1 hlt => ?_, lt₈, ?_, ?_⟩
  · show Rep _ (toM _ _ (sv c base s₈ RX)) (toM _ _ (sv c base s₈ RY)) (toM _ _ (sv c base s₈ RZ)) _
    rw [r₈ (i := RX) (by decide) (by decide), r₈ (i := RY) (by decide) (by decide),
      r₈ (i := RZ) (by decide) (by decide)]
    exact H.q h1 hlt
  · show _ = toM _ _ (sv c base s₈ RZ) ^ _
    rw [r₈ (i := RZ) (by decide) (by decide)]
    exact v₈
  · rw [r₈ (i := RZ) (by decide) (by decide)]; exact H.rz_lt

end VG.Proof.Ecdh.X86_64
