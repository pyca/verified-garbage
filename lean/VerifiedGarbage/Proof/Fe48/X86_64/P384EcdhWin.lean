module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384EcdhWin
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainLoop
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainEnd
public import VerifiedGarbage.Proof.Fe48.X86_64.P384OddLink
public import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhConst
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombLay
public import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhMath
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy

/-!
# P-384 on x86-64 with AVX512_IFMA: the run-time comb's window, run

`combWin` (`Impl/Fe48/X86_64/P384EcdhWin.lean`) from the window's table of bits and the point: the digits' masks
(`P384Sel.digits_ok`), the constants and the point as elements (`setup_ok`), the slope plane (`plane_ok`), the odd
tables (`odd_ok`), the chain (`chain_run`), the chain's end (`exit_wp`) and the result packed into Montgomery words.
The products' constants are the static `VG_P384_ECDH_IFMA` at `r10` (`ConstsAt`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384EcdhWin

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Impl.Fe48.X86_64.P384EcdhWin
open VG.Proof.Mont.X86_64 (Scr KeepRegs)
open VG.Proof.Weierstrass.X86_64 (TblMem)

/-! ## The constants' static -/

/-- The static of the products' constants: in memory, readable, and apart from the working space. -/
structure ConstsAt (base T : Addr) (s : State) : Prop where
  sym : s.syms constsName = T
  mem : TblMem s T constsWords
  nowrap : T.toNat + 8 * constsWords.length ≤ 2 ^ 64
  far : Region.Disjoint ⟨T, 8 * constsWords.length⟩ ⟨base, 8192⟩

/-- The whole working space, written. -/
def parF : Par := { parC with zs := [(0, 8192)] }

theorem constsWords_length : constsWords.length = kwLitP.length := by
  rw [constsWords, List.length_map]; exact congrArg List.length kwLitP_eq.symm

theorem parF_cst : parF.cst = kwLitP := rfl

theorem constsWords_small : constsWords.length < 2 ^ 32 := by rw [constsWords_length]; decide +kernel

theorem constsWords_getD (i : Nat) : constsWords.getD i 0 = BitVec.ofNat 64 (kwLitP.getD i 0) := by
  rw [constsWords, kwLitP_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases (VG.Impl.Fe48.X86_64.P384Plane.kwordsP)[i]? <;> rfl

/-- Ranges in two disjoint regions are separate. -/
theorem sep_far {T base : Addr} {L : Nat} (hT : T.toNat + L ≤ 2 ^ 64) (hb : base.toNat + 8192 ≤ 2 ^ 64)
    (hd : Region.Disjoint ⟨T, L⟩ ⟨base, 8192⟩) {d e k : Nat} (hdl : d + 32 ≤ L) (hek : e + k ≤ 8192) :
    Mem.Sep (T + BitVec.ofNat 64 d) 32 (base + BitVec.ofNat 64 e) k := by
  intro x h₁ h₂
  rw [Offset.lt_iff x T (by omega)] at h₁
  rw [Offset.lt_iff x base (by omega)] at h₂
  exact hd x (show (x - T).toNat + 1 ≤ L by omega) (show (x - base).toNat + 1 ≤ 8192 by omega)

/-- The context of every vector phase, from the working space and the static at `r10`. -/
theorem ctxF {base T : Addr} {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = T) (hC : ConstsAt base T s) :
    Ctx parF s where
  win d hd := by
    have hd : d + 32 ≤ 8192 := hd
    rw [hs.rdi]; exact ⟨_, hs.wr, Offset.contains_base _ hd (by omega)⟩
  small := by decide
  rd b d _ _ h := absurd h (by show ¬ d + 32 ≤ 0; omega)
  sep b d _ _ h := absurd h (by show ¬ d + 32 ≤ 0; omega)
  crd d hd := by
    rw [parF_cst, ← constsWords_length] at hd
    show InRegions _ (s.gpr .r10 + _) 32
    rw [h10]
    exact CallLay.inRegions_sub hC.mem.rd hd (by have := constsWords_small; omega)
  csep d hd z hz := by
    rw [parF_cst, ← constsWords_length] at hd
    simp only [parF, List.mem_singleton] at hz
    subst hz
    show Mem.Sep (s.gpr .r10 + _) 32 (s.gpr .rdi + _) 8192
    rw [h10, hs.rdi]
    exact sep_far hC.nowrap hs.nowrap hC.far hd (by decide)
  cst i hi := by
    rw [parF_cst] at hi ⊢
    show s.mem.readW (s.gpr .r10 + _) 64 = _
    rw [h10, hC.mem.val i (by rw [constsWords_length]; exact hi), constsWords_getD]
  cb := by decide

/-! ## The set-up: constants, masks and the point -/

open VG.Impl.Fe48.X86_64.P384Ecdh (cLo cHi entryP loW hiW)
open VG.Proof.Fe48.X86_64.P384Ecdh (hdS_words lo_bias lo_ri lo_one hi_bias hi_one entryP_ok eWP)
open VG.Proof.Fe48.X86_64.P384Plane (entK entV)
open VG.Proof.Fe48.X86_64.P384Odd (cK cV)
open VG.Proof.Fe48.X86_64.P384ChainLoop (hdS_unch)
open VG.Proof.Weierstrass.X86_64 (constSteps_ok setConst_eq)
open VG.Proof.Mont (wordsVal)

theorem kOk_nil (s : State) : KOk [] s := fun _ _ h => by simp only [kmOf, reduceCtorEq] at h

theorem kOk_fix {s : State} (h : KOk [(.k5, 8), (.k4, 4), (.k3, 2), (.k2, 1)] s) : KOk kFix s := fun k m e =>
  h k m (by cases k <;> simp only [kmOf, kFix, reduceCtorEq, ↓reduceIte] at e ⊢ <;> exact e)

/-- The fixed masks. -/
theorem kInit_ok (s : State) :
    WP isa (.block VG.Impl.Fe48.X86_64.LanesK.kInit) s fun u => Lt s u ∧ (∀ r, r ≠ .rax → u.gpr r = s.gpr r) ∧ KOk kFix u := by
  unfold VG.Impl.Fe48.X86_64.LanesK.kInit
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine setK_step (by decide) (by decide) (kOk_nil s) fun u₁ l₁ g₁ _ k₁ => ?_
  rw [WP.block_append_iff]
  refine setK_step (by decide) (by decide) k₁ fun u₂ l₂ g₂ _ k₂ => ?_
  rw [WP.block_append_iff]
  refine setK_step (by decide) (by decide) k₂ fun u₃ l₃ g₃ _ k₃ => ?_
  refine setK_step (by decide) (by decide) k₃ fun u₄ l₄ g₄ _ k₄ => ?_
  exact ⟨((l₁.trans l₂).trans l₃).trans l₄, fun r hr => ((g₄ r hr).trans (g₃ r hr)).trans ((g₂ r hr).trans (g₁ r hr)),
    kOk_fix k₄⟩

/-- `cLo`: the bias in every lane of place 52, `2^-384` and 1 in lanes 2 and 3 of place 68. -/
theorem cLo_ok {base : Addr} {s : State} (hs : Scr s base 8192) :
    WP isa (.block cLo) s fun t => ((∀ k < 4, HdS U 0 8 t ⟨52, k, 8, -7⟩ (0 : Fin Spec.P384.p)) ∧
      HdS U 0 8 t ⟨68, 2, 1, 0⟩ (Fin.ofNat Spec.P384.p VG.Impl.Fe48.X86_64.P384.rInv) ∧
      HdS U 0 8 t ⟨68, 3, 1, 0⟩ (1 : Fin Spec.P384.p)) ∧
      KeepRegs [.rax] s t ∧ VG.Proof.Weierstrass.Unch base [(640, 768)] s.mem t.mem := by
  rw [cLo, setConst_eq]
  refine WP.mono (constSteps_ok hs 96 (by decide)) fun t ⟨⟨hw, _⟩, k, O⟩ => ?_
  have hdi : t.gpr .rdi = base := (hs.of_keepRegs k (by decide)).rdi
  exact ⟨⟨fun l hl => hdS_words hdi hw (q := 52) (i0 := 0) (by decide) (by decide) hl (by decide) (lo_bias l hl).1
      (lo_bias l hl).2,
    hdS_words hdi hw (q := 68) (i0 := 64) (by decide) (by decide) (by decide) (by decide) lo_ri.1 lo_ri.2,
    hdS_words hdi hw (q := 68) (i0 := 64) (by decide) (by decide) (by decide) (by decide) lo_one.1 lo_one.2⟩,
    k, O.unch⟩

/-- `cHi`: the second bias in every lane of place 142, 1 in every lane of place 150. -/
theorem cHi_ok {base : Addr} {s : State} (hs : Scr s base 8192) :
    WP isa (.block cHi) s fun t => ((∀ k < 4, HdS U 0 8 t ⟨142, k, 2, -1⟩ (0 : Fin Spec.P384.p)) ∧
      (∀ k < 4, HdS U 0 8 t ⟨150, k, 1, 0⟩ (1 : Fin Spec.P384.p))) ∧
      KeepRegs [.rax] s t ∧ VG.Proof.Weierstrass.Unch base [(3520, 512)] s.mem t.mem := by
  rw [cHi, setConst_eq]
  refine WP.mono (constSteps_ok hs 64 (by decide)) fun t ⟨⟨hw, _⟩, k, O⟩ => ?_
  have hdi : t.gpr .rdi = base := (hs.of_keepRegs k (by decide)).rdi
  exact ⟨⟨fun l hl => hdS_words hdi hw (q := 142) (i0 := 0) (by decide) (by decide) hl (by decide) (hi_bias l hl).1
      (hi_bias l hl).2,
    fun l hl => hdS_words hdi hw (q := 150) (i0 := 32) (by decide) (by decide) hl (by decide) (hi_one l hl).1
      (hi_one l hl).2⟩, k, O.unch⟩

/-- The constants survive writes to the working space. -/
theorem ConstsAt.unch {base T : Addr} {s t : State} (h : ConstsAt base T s) (hy : t.syms = s.syms)
    (hrd : t.rd ++ t.wr = s.rd ++ s.wr) {W : List (Nat × Nat)} (hU : VG.Proof.Weierstrass.Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) : ConstsAt base T t := by
  refine ⟨by rw [hy]; exact h.sym, h.mem.of_unch hrd hU hW fun i hi b hb => ?_, h.nowrap, h.far⟩
  have hn := h.nowrap
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hc := Offset.contains_base T (d := 8 * i + b) (n := 1) (k := 8 * constsWords.length) (by omega) (by omega)
  have := h.far _ hc
  simp only [Region.Contains, Nat.not_le] at this
  simp only [Mont.ofs]
  omega

/-- `rsi` from `xmm10`, the static's address in `r10`. -/
theorem pre_ok (s : State) : WP isa (.block [.movqR .rsi .xmm10, .leaSym .r10 constsName]) s fun t =>
    (t.gpr .rsi = (s.xmm .xmm10).extractLsb' 0 64 ∧ t.gpr .r10 = s.syms constsName ∧ t.mem = s.mem) ∧
      KeepRegs [.rsi, .r10] s t := by
  refine wpk _ ?_ rfl
  xrun []
  all_goals rfl

theorem keepRegs_lt {s u : State} (l : Lt s u) (g : ∀ r, r ≠ .rax → u.gpr r = s.gpr r) : KeepRegs [.rax] s u := by
  obtain ⟨_, _, _, _, _, _, rfl, _⟩ := l
  exact ⟨fun r hr => g r fun e => hr (e ▸ List.mem_singleton_self _), rfl, rfl⟩

theorem hdS_carry {m : Nat} [NeZero m] {base : Addr} {zs : List (Nat × Nat)} {s t : State} {a : EntS} {x : Fin m}
    (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) (hm : VG.Proof.Weierstrass.Unch base zs s.mem t.mem)
    (ha : Slot 0 8 zs a.ent) (H : HdS U 0 8 s a x) : HdS U 0 8 t a x :=
  hdS_unch (ht.trans hs.symm) (by rw [hs]; exact hm) ha H

/-- An element's lane after writes beside it. -/
theorem hdS_lane {m : Nat} [NeZero m] {s t : State} {base : Addr} {W : List (Nat × Nat)} (hs : s.gpr .rdi = base)
    (ht : t.gpr .rdi = base) (hU : VG.Proof.Weierstrass.Unch base W s.mem t.mem) {a : EntS}
    (ha : 32 ≤ a.b ∧ 32 * (a.b - 32) + 8 * a.k + 264 ≤ 2 ^ 64)
    (hW : ∀ w ∈ W, ∀ j < 8, 32 * (a.b + j - 32) + 8 * a.k + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 32 * (a.b + j - 32) + 8 * a.k)
    {x : Fin m} (h : HdS U 0 8 s a x) : HdS U 0 8 t a x := by
  have e : ∀ j < 8, pl 0 t (a.b + j) a.k = pl 0 s (a.b + j) a.k := fun j hj => by
    rw [pl_slot hs (by omega), pl_slot ht (by omega), hU.word (fun w hw => hW w hw j hj) (by omega)]
  refine ⟨fun j hj => by rw [e j hj]; exact h.bd j hj, ?_⟩
  rw [← h.val]
  exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

/-- What the set-up writes. -/
def setW : List (Nat × Nat) := [(640, 768), (3520, 512)] ++ eWP

/-- The set-up: the static's address, the constants of the working space, the point, the fixed masks. -/
theorem setup_ok {base T : Addr} {s : State} (hs : Scr s base 8192) (hC : ConstsAt base T s) {a b : Nat}
    (ha : a + 48 ≤ 8192) (ha' : 1408 ≤ a) (ha'' : a + 48 ≤ 3520 ∨ 4032 ≤ a)
    (hb : b + 48 ≤ 8192) (hb' : 1408 ≤ b) (hb'' : b + 48 ≤ 3520 ∨ 4032 ≤ b) :
    WP isa (.block ([.movqR .rsi .xmm10, .leaSym .r10 constsName] ++ cLo ++ cHi ++ entryP a b ++
      VG.Impl.Fe48.X86_64.LanesK.kInit)) s fun t =>
      Ctx parF t ∧ KOk kFix t ∧ t.gpr .r10 = T ∧ t.gpr .rsi = (s.xmm .xmm10).extractLsb' 0 64 ∧
      HoldsS U 0 8 t P384Plane.entK (P384Plane.entV (Fin.ofNat Spec.P384.p (wordsVal s.mem base a 6))
        (Fin.ofNat Spec.P384.p (wordsVal s.mem base b 6)) (Fin.ofNat Spec.P384.p VG.Impl.Fe48.X86_64.P384.rInv)) ∧
      HoldsS U 0 8 t cK cV ∧ KeepRegs [.rax, .rcx, .rdx, .r8, .r9, .rsi, .r10] s t ∧ t.syms = s.syms ∧
      VG.Proof.Weierstrass.Unch base setW s.mem t.mem := by
  have hn := hs.nowrap
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (pre_ok s) fun s₁ ⟨⟨r1, t1, m1⟩, k1⟩ y1 => ?_
  have h1 := hs.of_keepRegs k1 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (cLo_ok h1) fun s₂ ⟨⟨L1, L2, L3⟩, k2, O2⟩ y2 => ?_
  have h2 := h1.of_keepRegs k2 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (cHi_ok h2) fun s₃ ⟨⟨H1, H2⟩, k3, O3⟩ y3 => ?_
  have h3 := h2.of_keepRegs k3 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (entryP_ok h3 (by decide) ha (Or.inr ha') hb (Or.inr hb')) fun s₄ ⟨⟨E1, E2, O4⟩, k4⟩ y4 => ?_
  have h4 := h3.of_keepRegs k4 (by decide)
  refine WP.mono_syms (kInit_ok s₄) fun t ⟨l5, g5, kk⟩ y5 => ?_
  have k5 := keepRegs_lt l5 g5
  have ht := h4.of_keepRegs k5 (by decide)
  have mt : t.mem = s₄.mem := by obtain ⟨_, _, _, _, _, _, rfl, _⟩ := l5; rfl
  have dt : t.gpr .rdi = s₄.gpr .rdi := by obtain ⟨_, _, _, _, _, _, rfl, e⟩ := l5; exact e
  -- registers
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r9, .rsi, .r10] s t :=
    ((((k1.mono (by decide)).trans (k2.mono (by decide))).trans (k3.mono (by decide))).trans (k4.mono (by decide))).trans
      (k5.mono (by decide))
  have yt : t.syms = s.syms := by rw [y5, y4, y3, y2, y1]
  have r10 : t.gpr .r10 = T := by
    rw [g5 _ (by decide), k4.gpr _ (by decide), k3.gpr _ (by decide), k2.gpr _ (by decide), t1, hC.sym]
  have U4 : VG.Proof.Weierstrass.Unch base setW s.mem s₄.mem := by
    rw [← m1]; exact (O2.trans O3).trans O4
  have Ut : VG.Proof.Weierstrass.Unch base setW s.mem t.mem := by rw [mt]; exact U4
  have Ct : ConstsAt base T t := hC.unch yt (by rw [K.rd, K.wr]) Ut (by decide)
  -- the values, carried to the end
  have c23 {e : EntS} {x : Fin Spec.P384.p} (ha : Slot 0 8 [(3520, 512)] e.ent) (hb : Slot 0 8 eWP e.ent)
      (H : HdS U 0 8 s₂ e x) : HdS U 0 8 t e x :=
    P384Group.hdS_slot mt dt (by have := ha.1; exact this) (hdS_carry h3.rdi h4.rdi O4 hb (hdS_carry h2.rdi h3.rdi O3 ha H))
  have c3 {e : EntS} {x : Fin Spec.P384.p} (hb : Slot 0 8 eWP e.ent) (H : HdS U 0 8 s₃ e x) : HdS U 0 8 t e x :=
    P384Group.hdS_slot mt dt (by have := hb.1; exact this) (hdS_carry h3.rdi h4.rdi O4 hb H)
  have wa : wordsVal s₃.mem base a 6 = wordsVal s.mem base a 6 := by
    rw [O3.wordsVal (by intro w hw; simp only [List.mem_singleton] at hw; subst hw; omega) (by omega),
      O2.wordsVal (by intro w hw; simp only [List.mem_singleton] at hw; subst hw; omega) (by omega), m1]
  have wb : wordsVal s₃.mem base b 6 = wordsVal s.mem base b 6 := by
    rw [O3.wordsVal (by intro w hw; simp only [List.mem_singleton] at hw; subst hw; omega) (by omega),
      O2.wordsVal (by intro w hw; simp only [List.mem_singleton] at hw; subst hw; omega) (by omega), m1]
  rw [wa] at E1; rw [wb] at E2
  refine ⟨ctxF ht r10 Ct, kk, r10, by rw [g5 _ (by decide), k4.gpr _ (by decide), k3.gpr _ (by decide),
    k2.gpr _ (by decide), r1], ?_, ?_, K, yt, Ut⟩
  · intro i hi
    match i, hi with
    | 0, _ => exact P384Group.hdS_slot mt dt (by decide) E1
    | 1, _ => exact P384Group.hdS_slot mt dt (by decide) E2
    | 2, _ => exact P384Group.hdS_slot mt dt (by decide) (hdS_lane h3.rdi h4.rdi O4 (by decide) (by decide)
        (hdS_carry h2.rdi h3.rdi O3 (by decide) L2))
    | 3, _ => exact P384Group.hdS_slot mt dt (by decide) (hdS_lane h3.rdi h4.rdi O4 (by decide) (by decide)
        (hdS_carry h2.rdi h3.rdi O3 (by decide) L3))
    | 4, _ => exact c23 (by decide) (by decide) (L1 0 (by decide))
    | 5, _ => exact c23 (by decide) (by decide) (L1 1 (by decide))
    | 6, _ => exact c23 (by decide) (by decide) (L1 2 (by decide))
    | 7, _ => exact c23 (by decide) (by decide) (L1 3 (by decide))
    | n + 8, h => exact absurd h (by show ¬ n + 8 < 8; omega)
  · intro i hi
    match i, hi with
    | 0, _ => exact c3 (by decide) (H2 0 (by decide))
    | 1, _ => exact c3 (by decide) (H2 1 (by decide))
    | 2, _ => exact c3 (by decide) (H2 2 (by decide))
    | 3, _ => exact c3 (by decide) (H2 3 (by decide))
    | 4, _ => exact c3 (by decide) (H1 0 (by decide))
    | 5, _ => exact c3 (by decide) (H1 1 (by decide))
    | 6, _ => exact c3 (by decide) (H1 2 (by decide))
    | 7, _ => exact c3 (by decide) (H1 3 (by decide))
    | n + 8, h => exact absurd h (by show ¬ n + 8 < 8; omega)

/-! ## From the odd tables to the chain -/

theorem holdsS_map {m : Nat} [NeZero m] {s : State} {K K' : List EntS} {x x' : Nat → Fin m} (H : HoldsS U 0 8 s K x)
    (f : Nat → Nat) (hf : ∀ i < K'.length, f i < K.length ∧ K'.getD i .zero = K.getD (f i) .zero)
    (hv : ∀ i < K'.length, x' i = x (f i)) : HoldsS U 0 8 s K' x' := fun i hi => by
  obtain ⟨h1, h2⟩ := hf i hi
  rw [h2, hv i hi]
  exact H _ h1

section
open VG.Proof.Fe48.X86_64.P384Odd (oEnv oS10 oK10 oVal oZ odd_u OddIn)
open VG.Proof.Fe48.X86_64.P384ChainLoop (kT kSt tV stV)
variable {m : Nat} [NeZero m]

theorem odd_bias (I : Nat → OddIn m) {i : Nat} (hi : i < 4 ∨ (72 ≤ i ∧ i < 76)) :
    evF (oEnv I) (oS10.getD i []) = 0 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [oS10, List.getD_cons_succ, List.getD_cons_zero, evF, oEnv, Nat.reduceDiv, oVal] <;> grind

theorem gVal_grp (I : Nat → OddIn m) (B v : Nat) {a : Nat} (p : Nat) (h3 : 3 ≤ a) (h18 : a ≤ 18) :
    P384Group.gVal (grpIn I B v) a p = evF (oEnv I) (oS10.getD (4 * a - 8 + p) []) := by
  rcases (by omega : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨
    a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem kSt_oK10 : ∀ i < kSt.length, (if i < 4 then 72 + i else i) < oK10.length ∧
    kSt.getD i .zero = oK10.getD (if i < 4 then 72 + i else i) .zero := by decide +kernel

theorem kT_oK10 : ∀ i < kT.length, [68, 70, 71, 0, 1, 2, 3].getD i 0 < oK10.length ∧
    kT.getD i .zero = oK10.getD ([68, 70, 71, 0, 1, 2, 3].getD i 0) .zero := by decide +kernel

/-- The chain's group inputs from the odd tables. -/
theorem kSt_of {s : State} {I : Nat → OddIn m} (H : HoldsS U 0 8 s oK10 fun i => evF (oEnv I) (oS10.getD i []))
    (B v : Nat) : HoldsS U 0 8 s kSt (stV (grpIn I B v)) :=
  holdsS_map H _ kSt_oK10 fun i hi => by
    have hi : i < 68 := by rw [P384ChainLoop.kSt_len] at hi; exact hi
    by_cases h4 : i < 4
    · simp only [stV, h4, ↓reduceIte]
      exact (odd_bias I (Or.inr ⟨by omega, by omega⟩)).symm
    · simp only [stV, h4, ↓reduceIte]
      rw [gVal_grp I B v _ (by omega) (by omega), show 4 * ((i + 8) / 4) - 8 + i % 4 = i by omega]

end

section
open VG.Proof.Fe48.X86_64.P384Odd (oEnv oS10 oK10 oZ odd_u OddIn)
open VG.Proof.Fe48.X86_64.P384ChainLoop (kT tV GSel0)
open VG.Proof.Fe48.X86_64.P384Sel (MaskOk Bg eOf)

theorem kT_of {C : Spec.Weierstrass.Curve} {s : State} {I : Nat → OddIn C.p}
    (H : HoldsS U 0 8 s oK10 fun i => evF (oEnv I) (oS10.getD i [])) :
    HoldsS U 0 8 s kT (tV (oZ I) (oZ I) (oZ I)) :=
  holdsS_map H _ kT_oK10 fun i hi => by
    have hi : i < 7 := by rw [P384ChainLoop.kT_len] at hi; exact hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (odd_u I (p := 0) (by decide)).symm
    · exact (odd_u I (p := 2) (by decide)).symm
    · exact (odd_u I (p := 3) (by decide)).symm
    · exact (odd_bias I (i := 0) (Or.inl (by decide))).symm
    · exact (odd_bias I (i := 1) (Or.inl (by decide))).symm
    · exact (odd_bias I (i := 2) (Or.inl (by decide))).symm
    · exact (odd_bias I (i := 3) (Or.inl (by decide))).symm

theorem maskOk_carry {s t : State} {mk : Nat} {f : Nat → Nat} (h : MaskOk s mk f) (hd : t.gpr .rdi = s.gpr .rdi)
    (hm : ∀ i < 7, t.mem (s.gpr .rdi + BitVec.ofNat 64 (mk + i)) = s.mem (s.gpr .rdi + BitVec.ofNat 64 (mk + i))) :
    MaskOk t mk f := fun i h1 h8 l hl => by
  rw [hd, show mk + i - 1 = mk + (i - 1) by omega, hm _ (by omega), ← show mk + i - 1 = mk + (i - 1) by omega]
  exact h i h1 h8 l hl

/-- The groups' choices: the masks the digits wrote, still in place when the chain starts, choose the entries
`selF` of `B`, with signs `selS`. -/
theorem gsel_of {b : Nat → Bool} {B : Nat} (hb : ∀ t < 384, b (1 + t) = B.testBit t)
    {sd s₀ : State} {v : Nat} (hv : v < 6) (I : Nat → OddIn Spec.P384.p)
    (hM : ∀ j < 4, MaskOk sd (32 * v + (MK + 8 * j)) (eOf (Bg b v j)) ∧
      ∀ l < 4, (sd.mem (sd.gpr .rdi + BitVec.ofNat 64 (32 * v + (MK + 8 * j) + 7))).getLsbD l = Bg b v j l 3)
    (hd : s₀.gpr .rdi = sd.gpr .rdi)
    (hm : ∀ d, MK ≤ d → d < MK + 192 → s₀.mem (sd.gpr .rdi + BitVec.ofNat 64 d) = sd.mem (sd.gpr .rdi + BitVec.ofNat 64 d)) :
    GSel0 (grpIn I B v) s₀ v (fun j l => selF B v j l) := by
  have key : ∀ j < 4, ∀ l < 4, ∀ k < 4, Bg b v j l k = B.testBit (96 * j + 16 * v + 4 * l + k) := fun j hj l hl k hk => by
    unfold Bg
    rw [show 1 + 96 * j + 16 * v + 4 * l + k = 1 + (96 * j + 16 * v + 4 * l + k) by omega]
    exact hb _ (by omega)
  have ee : ∀ j < 4, eOf (Bg b v j) = fun l => if l < 4 then selF B v j l else eOf (Bg b v j) l := fun j hj => funext fun l => by
    split
    · rename_i hl
      unfold eOf selF
      rw [key j hj l hl 0 (by decide), key j hj l hl 1 (by decide), key j hj l hl 2 (by decide), key j hj l hl 3 (by decide),
        Nat.add_zero]
    · rfl
  have eD : ∀ j, VG.Impl.Fe48.X86_64.P384ChainLoop.DM + 32 * v + 8 * j = 32 * v + (MK + 8 * j) := fun j => by
    simp only [VG.Impl.Fe48.X86_64.P384ChainLoop.DM, MK]; omega
  refine ⟨fun j hj => ?_, fun j _ l _ => dIxB_lt _ _ _ _, fun _ _ _ _ => rfl, fun j hj l hl => ?_⟩
  · rw [eD]
    have h := maskOk_carry (hM j hj).1 hd fun i hi => hm _ (by omega) (by omega)
    intro i h1 h8 l hl
    have := h i h1 h8 l hl
    rw [ee j hj] at this
    simpa only [hl, ↓reduceIte] using this
  · show (if selS B v j l then _ else _) = if (s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (VG.Impl.Fe48.X86_64.P384ChainLoop.DM + 32 * v + 8 * j + 7))).getLsbD l then _ else _
    rw [eD, hd, hm _ (by omega) (by omega), (hM j hj).2 l hl, key j hj l hl 3 (by decide)]
    rfl

end

/-! ## From the chain to its end -/

section
open VG.Proof.Fe48.X86_64.P384ChainExit (xK0 xS0 xEnv xVal)
open VG.Proof.Fe48.X86_64.P384ChainLoop (kR kRv wv)
variable {m : Nat} [NeZero m]

theorem xK0_kR : ∀ i < 15, xK0.getD i .zero = kR.getD i .zero := by decide +kernel

theorem xK0_len : xK0.length = 22 := by decide +kernel

theorem kR_len : kR.length = 24 := by decide +kernel

theorem xK0_tail : ∀ i < 7, xK0.getD (15 + i) .zero =
    [⟨160, 0, 1, 0⟩, ⟨160, 1, 1, 0⟩, ⟨160, 2, 1, 0⟩, ⟨142, 0, 2, -1⟩, ⟨142, 1, 2, -1⟩, ⟨142, 2, 2, -1⟩,
      ⟨142, 3, 2, -1⟩].getD i .zero := by decide +kernel

theorem x_vals (W : P384Chain.WinIn m) (kb kr : Fin m) : ∀ i < 22, evF (xEnv (exitOf W kb kr)) (xS0.getD i []) =
    [W.X, W.N, W.H, W.L, W.xc, W.nc, W.zc, W.U0, W.C, W.U2, W.U3, 0, 0, 0, 0, kb, 3, kr, 0, 0, 0, 0].getD i 0 := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨
    i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
  simp only [xS0, List.getD_cons_succ, List.getD_cons_zero, evF, xEnv, xVal, exitOf, Bool.cond_false, fin1,
    Fin.one_mul, Fin.zero_add] <;> rfl

/-- The chain's end's inputs: the chain's last window, the constants `3 b`, 3 and `KR` in place 160, the bias. -/
theorem exit_in {s : State} {W : P384Chain.WinIn m} {G : Nat → Nat → Fin m} {kb kr : Fin m}
    (Hk : HoldsS U 0 8 s kR (kRv W G)) (H160 : ∀ k < 3, HdS U 0 8 s ⟨160, k, 1, 0⟩ ([kb, 3, kr].getD k 0))
    (HB : ∀ k < 4, HdS U 0 8 s ⟨142, k, 2, -1⟩ (0 : Fin m)) :
    HoldsS U 0 8 s xK0 fun i => evF (xEnv (exitOf W kb kr)) (xS0.getD i []) := by
  intro i hi
  rw [xK0_len] at hi
  show HdS U 0 8 s _ (evF (xEnv (exitOf W kb kr)) (xS0.getD i []))
  rw [x_vals W kb kr i hi]
  by_cases h15 : i < 15
  · rw [xK0_kR i h15]
    have := Hk i (by rw [kR_len]; omega)
    have e : kRv W G i = [W.X, W.N, W.H, W.L, W.xc, W.nc, W.zc, W.U0, W.C, W.U2, W.U3, 0, 0, 0, 0, kb, 3, kr, 0, 0, 0,
        0].getD i 0 := by
      simp only [kRv, h15, ↓reduceIte, wv]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
        i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [← e]; exact this
  · obtain ⟨j, rfl⟩ : ∃ j, i = 15 + j := ⟨i - 15, by omega⟩
    rw [xK0_tail j (by omega)]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact H160 0 (by decide)
    · exact H160 1 (by decide)
    · exact H160 2 (by decide)
    · exact HB 0 (by decide)
    · exact HB 1 (by decide)
    · exact HB 2 (by decide)
    · exact HB 3 (by decide)

end

/-! ## The vector code -/

/-- `cExit`: `3 b`, 3 and `2^384` modulo `p` in lanes 0 to 2 of place 160. -/
theorem cExit_ok {base : Addr} {s : State} (hs : Scr s base 8192) :
    WP isa (.block VG.Impl.Fe48.X86_64.P384Ecdh.cExit) s fun t => (∀ k < 3, HdS U 0 8 t ⟨160, k, 1, 0⟩
      ([Fin.ofNat Spec.P384.p VG.Impl.Fe48.X86_64.P384Ecdh.b3, 3,
        Fin.ofNat Spec.P384.p VG.Impl.Fe48.X86_64.P384Ecdh.rModP].getD k 0)) ∧
      KeepRegs [.rax] s t ∧ VG.Proof.Weierstrass.Unch base [(4096, 256)] s.mem t.mem := by
  rw [VG.Impl.Fe48.X86_64.P384Ecdh.cExit, setConst_eq]
  refine WP.mono (constSteps_ok hs 32 (by decide)) fun t ⟨⟨hw, _⟩, k, O⟩ => ?_
  have hdi : t.gpr .rdi = base := (hs.of_keepRegs k (by decide)).rdi
  exact ⟨fun l hl => hdS_words hdi hw (q := 160) (i0 := 0) (by decide) (by decide) (by omega) (by decide)
    (VG.Proof.Fe48.X86_64.P384Ecdh.ex_lanes l hl).1 (VG.Proof.Fe48.X86_64.P384Ecdh.ex_lanes l hl).2, k, O.unch⟩

theorem holdsS_unchZ {m : Nat} [NeZero m] {base : Addr} {zs : List (Nat × Nat)} {s t : State} {K : List EntS}
    {x : Nat → Fin m} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base)
    (hm : VG.Proof.Weierstrass.Unch base zs s.mem t.mem) (hK : ∀ a ∈ K, Slot 0 8 zs a.ent) (H : HoldsS U 0 8 s K x) :
    HoldsS U 0 8 t K x := fun i hi =>
  hdS_carry hs ht hm (hK _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi)) (H i hi)

end VG.Proof.Fe48.X86_64.P384EcdhWin
