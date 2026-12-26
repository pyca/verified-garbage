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
public import VerifiedGarbage.Proof.Fe48.X86_64.Slots
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Mont.X86_64.Csub
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Win
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.P256.X86_64.Ifma.Sym
import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.ESym
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacOddState
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Weierstrass.Law3
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed

-- separate module: its proofs build in parallel with `WinJacOddG`'s, which `Comb` also imports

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

theorem constsWords_length : constsWords.length = kwLitP.length + 32 := by
  rw [constsWords, List.length_append, List.length_map, selWords, List.length_map, List.length_range]
  exact congrArg (· + 32) (congrArg List.length kwLitP_eq.symm)

theorem parF_cst : parF.cst = kwLitP := rfl

theorem constsWords_small : constsWords.length < 2 ^ 32 := by rw [constsWords_length]; decide +kernel

theorem constsWords_getD {i : Nat} (hi : i < kwLitP.length) :
    constsWords.getD i 0 = BitVec.ofNat 64 (kwLitP.getD i 0) := by
  rw [constsWords, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [List.length_map, ← kwLitP_eq]; exact hi), kwLitP_eq, List.getElem?_map,
    List.getD_eq_getElem?_getD]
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
    rw [parF_cst] at hd
    replace hd : d + 32 ≤ 8 * constsWords.length := by rw [constsWords_length]; omega
    show InRegions _ (s.gpr .r10 + _) 32
    rw [h10]
    exact CallLay.inRegions_sub hC.mem.rd hd (by have := constsWords_small; omega)
  csep d hd z hz := by
    rw [parF_cst] at hd
    replace hd : d + 32 ≤ 8 * constsWords.length := by rw [constsWords_length]; omega
    simp only [parF, List.mem_singleton] at hz
    subst hz
    show Mem.Sep (s.gpr .r10 + _) 32 (s.gpr .rdi + _) 8192
    rw [h10, hs.rdi]
    exact sep_far hC.nowrap hs.nowrap hC.far hd (by decide)
  cst i hi := by
    rw [parF_cst] at hi ⊢
    show s.mem.readW (s.gpr .r10 + _) 64 = _
    rw [h10, hC.mem.val i (by rw [constsWords_length]; omega), constsWords_getD hi]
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

/-- The static's address in `r10`. -/
theorem pre_ok (s : State) : WP isa (.block [.leaSym .r10 constsName]) s fun t =>
    (t.gpr .r10 = s.syms constsName ∧ t.mem = s.mem) ∧ KeepRegs [.r10] s t := by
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
    WP isa (.block (([.leaSym .r10 constsName] : List Instr) ++ cLo ++ cHi ++ entryP a b ++
      VG.Impl.Fe48.X86_64.LanesK.kInit)) s fun t =>
      Ctx parF t ∧ KOk kFix t ∧ t.gpr .r10 = T ∧ t.gpr .rsi = s.gpr .rsi ∧
      HoldsS U 0 8 t P384Plane.entK (P384Plane.entV (Fin.ofNat Spec.P384.p (wordsVal s.mem base a 6))
        (Fin.ofNat Spec.P384.p (wordsVal s.mem base b 6)) (Fin.ofNat Spec.P384.p VG.Impl.Fe48.X86_64.P384.rInv)) ∧
      HoldsS U 0 8 t cK cV ∧ KeepRegs [.rax, .rcx, .rdx, .r8, .r9, .rsi, .r10] s t ∧ t.syms = s.syms ∧
      VG.Proof.Weierstrass.Unch base setW s.mem t.mem := by
  have hn := hs.nowrap
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (pre_ok s) fun s₁ ⟨⟨t1, m1⟩, k1⟩ y1 => ?_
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
    k2.gpr _ (by decide), k1.gpr _ (by decide)], ?_, ?_, K, yt, Ut⟩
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
    (B v : Nat) : HoldsS U 0 8 s kSt (P384ChainLoop.stV (grpIn I B v)) :=
  holdsS_map H _ kSt_oK10 fun i hi => by
    have hi : i < 68 := by rw [P384ChainLoop.kSt_len] at hi; exact hi
    by_cases h4 : i < 4
    · simp only [P384ChainLoop.stV, h4, ↓reduceIte]
      exact (odd_bias I (Or.inr ⟨by omega, by omega⟩)).symm
    · simp only [P384ChainLoop.stV, h4, ↓reduceIte]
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

/-! ## The window, with its result in Montgomery words -/

section Run
open VG.Proof.Bignum.X86_64.Ifma (qv qv_setVy gpr_setVy)
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)

theorem fixWords_length : fixWords.length = 32 := by decide +kernel

theorem q256_0 (a b c d : BitVec 64) : qword256 ((a ++ b) ++ (c ++ d)) 0 = d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword256, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hi, Bool.true_and]
  (repeat' split) <;> first | omega | exact congrArg _ (by omega_using [])

theorem q256_1 (a b c d : BitVec 64) : qword256 ((a ++ b) ++ (c ++ d)) 1 = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword256, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hi, Bool.true_and]
  (repeat' split) <;> first | omega | exact congrArg _ (by omega_using [])

theorem q256_2 (a b c d : BitVec 64) : qword256 ((a ++ b) ++ (c ++ d)) 2 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword256, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hi, Bool.true_and]
  (repeat' split) <;> first | omega | exact congrArg _ (by omega_using [])

theorem q256_3 (a b c d : BitVec 64) : qword256 ((a ++ b) ++ (c ++ d)) 3 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword256, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hi, Bool.true_and]
  (repeat' split) <;> first | omega | exact congrArg _ (by omega_using [])

theorem ex_lo (a b c d : BitVec 64) : ((a ++ b) ++ (c ++ d)).extractLsb' 0 128 = c ++ d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hi, Bool.true_and]
  (repeat' split) <;> first | omega | exact congrArg _ (by omega_using [])

theorem ex_hi (a b c d : BitVec 64) : ((a ++ b) ++ (c ++ d)).extractLsb' 128 128 = a ++ b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hi, Bool.true_and]
  (repeat' split) <;> first | omega | exact congrArg _ (by omega_using [])

/-- Load `j` of the restore. -/
def tblI (j : Nat) : Instr :=
  .vmovdquTbl ([XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7].getD j .xmm0)
    { base := .r11, disp := ((32 * j : Nat) : Int) } fixName fixWords

/-- Its value. -/
def fixV (j : Nat) : BitVec 256 :=
  (fixWords.getD (4 * j + 3) 0 ++ fixWords.getD (4 * j + 2) 0) ++ (fixWords.getD (4 * j + 1) 0 ++ fixWords.getD (4 * j) 0)

theorem vreg_lo : ∀ j < 8, vreg j = .lo ([XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7].getD j .xmm0) := by
  decide

theorem fixV_q {j k : Nat} (hk : k < 4) : qword256 (fixV j) k = fixWords.getD (4 * j + k) 0 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · exact q256_0 ..
  · exact q256_1 ..
  · exact q256_2 ..
  · exact q256_3 ..

theorem tblI_ok {s : State} {j : Nat} (hj : j < 8) (hb : s.gpr .r11 = s.syms fixName) :
    WP isa (.block [tblI j]) s fun t => t = s.setVy (vreg j) (fixV j) := by
  have hn : (s.ea { base := .r11, disp := ((32 * j : Nat) : Int) } - s.syms fixName).toNat = 32 * j := by
    rw [State.ea]
    dsimp only
    rw [hb, VG.Offset.add_sub_cancel_left, BitVec.toNat_ofInt]
    omega
  refine WP.block_cons_iff.mpr ⟨_, ?_, WP.block_nil rfl⟩
  simp only [tblI, exec, hb, hn, fixWords_length, true_and, show 32 * j % 8 = 0 by omega,
    vreg_lo j hj, State.setVy, fixV, ex_lo, ex_hi, show 32 * j / 8 = 4 * j by omega, Nat.add_zero,
    show 4 * j + 4 ≤ 32 by omega, ↓reduceIte]

theorem syms_setVy (s : State) (d : VReg) (v : BitVec 256) : (s.setVy d v).syms = s.syms := by cases d <;> rfl

/-- The loads: the registers from `ymm0` hold the static's words. -/
structure TblInv (s : State) (n : Nat) (t : State) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  syms : t.syms = s.syms
  ld : ∀ j < n, ∀ k < 4, qv t (vreg j) k = fixWords.getD (4 * j + k) 0

theorem tbls_ok {s : State} (hb : s.gpr .r11 = s.syms fixName) :
    ∀ n ≤ 8, WP isa (.block ((List.range n).map tblI)) s (TblInv s n)
  | 0, _ => WP.block_nil ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (tbls_ok hb n (by omega)) fun t ht => ?_
    refine WP.mono (tblI_ok (s := t) (j := n) (by omega) (by rw [ht.gpr, ht.syms, hb])) fun u hu => ?_
    subst hu
    refine ⟨?_, by rw [VG.Proof.P256.X86_64.Ifma.mem_setVy, ht.mem], by rw [rd_setVy, ht.rd],
      by rw [wr_setVy, ht.wr], by rw [syms_setVy, ht.syms], fun j hj k hk => ?_⟩
    · funext r; rw [gpr_setVy, ht.gpr]
    · rw [qv_setVy]
      by_cases e : j = n
      · subst e
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), fixV_q hk]
      · have ne : vreg j ≠ vreg n := fun h => e (vreg_inj32 _ (by omega) _ (by omega) h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false ne)]
        exact ht.ld j (by omega) k hk

theorem restore_eq : restore = ([.leaSym .r11 fixName] : List Instr) ++ (List.range 8).map tblI ++
    ([.lea .r11 { base := .rdi, disp := 384 }] : List Instr) ++ stV .r11 0 8 := rfl

/-- The restore: the static's words at `[384, 640)`, and nothing else written but `r11` and vector registers. -/
theorem restore_ok {base : Addr} {s : State} (hs : Scr s base 8192) :
    WP isa (.block restore) s fun t =>
      (∀ i < 32, t.mem.readW (base + BitVec.ofNat 64 (384 + 8 * i)) 64 = fixWords.getD i 0) ∧
      KeepRegs [.r11] s t ∧ VG.Proof.Weierstrass.Unch base [(384, 256)] s.mem t.mem ∧ t.syms = s.syms := by
  rw [restore_eq, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩
  refine WP.mono (tbls_ok (s := s.setReg .r11 (s.syms fixName)) (VG.X86_64.RegUpd.gpr_setReg_self _ _ _) 8 (Nat.le_refl _)) fun t ht => ?_
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩
  have hdi : t.gpr .rdi = base := by
    rw [ht.gpr, VG.X86_64.RegUpd.gpr_setReg_of_ne _ _ (by decide), hs.rdi]
  have h11 : (t.setReg .r11 (t.ea { base := .rdi, disp := 384 })).gpr .r11 = base + BitVec.ofNat 64 384 := by
    rw [VG.X86_64.RegUpd.gpr_setReg_self, State.ea]
    dsimp only
    rw [hdi]; rfl
  have hw : (t.setReg .r11 (t.ea { base := .rdi, disp := 384 })).wr = s.wr := by
    rw [VG.X86_64.RegUpd.wr_setReg, ht.wr]; rfl
  have hn := hs.nowrap
  refine WP.mono (stV_ok (b := 0) h11 8 (by decide) fun j hj => by
    rw [hw]
    exact ⟨_, hs.wr, Offset.contains_base _ (show 384 + 32 * j + 32 ≤ 8192 by omega) (by omega)⟩) fun v hv => ?_
  have hvg : v.gpr = (t.setReg .r11 (t.ea { base := .rdi, disp := 384 })).gpr := by rw [hv.eq]
  refine ⟨fun i hi => ?_, ⟨fun r hr => ?_, ?_, ?_⟩, ?_, ?_⟩
  · have e := hv.st (i / 4) (by omega) (i % 4) (Nat.mod_lt _ (by decide))
    rw [show 384 + 32 * (i / 4) + 8 * (i % 4) = 384 + 8 * i by omega, Nat.zero_add] at e
    rw [e]
    have q := ht.ld (i / 4) (by omega) (i % 4) (Nat.mod_lt _ (by decide))
    rw [show 4 * (i / 4) + i % 4 = i by omega] at q
    exact q
  · have hne : ¬r = .r11 := fun e => hr (by rw [e]; exact List.mem_singleton_self _)
    rw [hvg, VG.X86_64.RegUpd.gpr_setReg_of_ne _ _ hne, ht.gpr, VG.X86_64.RegUpd.gpr_setReg_of_ne _ _ hne]
  · rw [hv.eq]; exact ht.rd
  · rw [hv.eq]; exact ht.wr
  · have hm : (t.setReg .r11 (t.ea { base := .rdi, disp := 384 })).mem = s.mem := by
      rw [VG.X86_64.RegUpd.mem_setReg, ht.mem]; rfl
    rw [← hm]; exact hv.unch
  · rw [hv.eq]; exact ht.syms

/-! ## The result, packed -/

theorem p_lt' : 2 ^ 384 - 2 ^ 130 < Spec.P384.p := by decide +kernel

theorem ln_ltU {base : Addr} {m : Mem} {l : Nat} (h : ∀ i < 8, (P384.lw base m l i).toNat ≤ 2 ^ 48 + 2 ^ 45) :
    P384.ln base m l < 2 * Spec.P384.p := by
  have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide); have := h 3 (by decide)
  have := h 4 (by decide); have := h 5 (by decide); have := h 6 (by decide); have := h 7 (by decide)
  have := p_lt'
  unfold P384.ln
  omega

/-- A lane of place 126 as the exit leaves it: its number, below `2 p`, is the element. -/
theorem hdS_ln {s : State} {base : Addr} (hd : s.gpr .rdi = base) {l : Nat} {v : Fin Spec.P384.p}
    (h : HdS P384N.U 0 8 s ⟨126, l, 1, 0⟩ v) :
    P384.ln base s.mem l < 2 * Spec.P384.p ∧ Fin.ofNat Spec.P384.p (P384.ln base s.mem l) = v := by
  have e : ∀ i < 8, pl 0 s (126 + i) l = ((P384.lw base s.mem l i).toNat : Int) := fun i hi => by
    rw [pl_slot hd (by omega), show 32 * (126 + i - 32) + 8 * l = 3008 + 32 * i + 8 * l by omega]
    have hb := h.bd i hi
    dsimp only at hb
    rw [pl_slot hd (by omega), show 32 * (126 + i - 32) + 8 * l = 3008 + 32 * i + 8 * l by omega] at hb
    have hl := (Mont.word s.mem base (3008 + 32 * i + 8 * l)).isLt
    show _ = ((Mont.word s.mem base (3008 + 32 * i + 8 * l)).toNat : Int)
    rw [BitVec.toInt_eq_toNat_cond] at hb ⊢
    split <;> omega
  have hb : ∀ i < 8, (P384.lw base s.mem l i).toNat ≤ 2 ^ 48 + 2 ^ 45 := fun i hi => by
    have := (h.bd i hi).2
    dsimp only at this
    rw [e i hi] at this
    have u : ((P384N.U : Nat) : Int) = 2 ^ 48 + 2 ^ 45 := by decide
    rw [u] at this
    omega
  refine ⟨ln_ltU hb, ?_⟩
  rw [← h.val, ← P256.X86_64.Ifma.ofI_natCast, P384.ln_val (v := fun i => pl 0 s (126 + i) l) fun i hi => (e i hi).symm]

/-! ## The window -/

theorem word_of {m : Mem} {base : Addr} {o v : Nat} (h : Mont.wordsVal m base o 6 = v) {j : Nat} (hj : j < 6) :
    Mont.word m base (o + 8 * j) = wordN v j := by
  apply BitVec.eq_of_toNat_eq
  rw [← Mont.wordsVal_word hj, h, wordN, BitVec.toNat_ofNat]

/-- The constants that the window overwrites and restores, as the signer's fixed slots hold them. -/
theorem fix_words {base : Addr} {g : Reg → BitVec 64} {m : Mem}
    (hX : VG.Proof.Ecdsa.X86_64.Fixed VG.Impl.Ecdsa.X86_64.p384x base g m) :
    ∀ i < 32, Mont.word m base (384 + 8 * i) = fixWords.getD i 0 := by
  obtain ⟨A, hA, eA⟩ : ∃ A, Mont.wordsVal m base 352 6 = A ∧ A = _ := ⟨_, hX.ap, rfl⟩
  obtain ⟨B, hB, eB⟩ : ∃ B, Mont.wordsVal m base 400 6 = B ∧ B = _ := ⟨_, hX.b3p, rfl⟩
  obtain ⟨G, hG, eG⟩ : ∃ G, Mont.wordsVal m base 448 6 = G ∧ G = _ := ⟨_, hX.gx, rfl⟩
  obtain ⟨H, hH, eH⟩ : ∃ H, Mont.wordsVal m base 496 6 = H ∧ H = _ := ⟨_, hX.gy, rfl⟩
  obtain ⟨R, hR, eR⟩ : ∃ R, Mont.wordsVal m base 544 6 = R ∧ R = _ := ⟨_, hX.r2n, rfl⟩
  obtain ⟨O, hO, eO⟩ : ∃ O, Mont.wordsVal m base 592 6 = O ∧ O = _ := ⟨_, hX.onen, rfl⟩
  have e : fixWords = [wordN A 4, wordN A 5] ++ w6 B ++ w6 G ++ w6 H ++ w6 R ++ w6 O := by
    rw [eA, eB, eG, eH, eR, eO]; dsimp only [fixWords]
  rw [e]
  simp only [w6, List.cons_append, List.nil_append]
  intro i hi
  match i, hi with
  | 0, _ => simp only [List.getD_cons_zero]; exact word_of hA (j := 4) (by decide)
  | 1, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hA (j := 5) (by decide)
  | 2, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hB (j := 0) (by decide)
  | 3, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hB (j := 1) (by decide)
  | 4, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hB (j := 2) (by decide)
  | 5, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hB (j := 3) (by decide)
  | 6, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hB (j := 4) (by decide)
  | 7, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hB (j := 5) (by decide)
  | 8, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hG (j := 0) (by decide)
  | 9, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hG (j := 1) (by decide)
  | 10, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hG (j := 2) (by decide)
  | 11, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hG (j := 3) (by decide)
  | 12, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hG (j := 4) (by decide)
  | 13, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hG (j := 5) (by decide)
  | 14, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hH (j := 0) (by decide)
  | 15, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hH (j := 1) (by decide)
  | 16, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hH (j := 2) (by decide)
  | 17, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hH (j := 3) (by decide)
  | 18, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hH (j := 4) (by decide)
  | 19, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hH (j := 5) (by decide)
  | 20, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hR (j := 0) (by decide)
  | 21, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hR (j := 1) (by decide)
  | 22, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hR (j := 2) (by decide)
  | 23, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hR (j := 3) (by decide)
  | 24, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hR (j := 4) (by decide)
  | 25, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hR (j := 5) (by decide)
  | 26, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hO (j := 0) (by decide)
  | 27, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hO (j := 1) (by decide)
  | 28, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hO (j := 2) (by decide)
  | 29, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hO (j := 3) (by decide)
  | 30, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hO (j := 4) (by decide)
  | 31, _ => simp only [List.getD_cons_succ, List.getD_cons_zero]; exact word_of hO (j := 5) (by decide)
  | _ + 32, h => exact absurd h (by omega)

section Out
open VG.Proof.Weierstrass (Rep Law AM3 PrimeOrder toM rinv UnitMod mul_rinv ptX ptY zmul zmul_natCast)
open VG.Proof.Fe48.X86_64.P384Plane (entPS)
open VG.Proof.Fe48.X86_64.P384Chain (digB acc N381 acc_digits)
open VG.Proof.Fe48.X86_64.P384ChainLoop (chainW)
open VG.Proof.Fe48.X86_64.P384ChainExit (xL_Xr xL_Yr xL_Zr xP_Xf xP_Yf xP_Zf)

/-- The window's result in Montgomery's form, from the point's: `acc 24` times `P`. -/
theorem rep_out {C : Spec.Weierstrass.Curve} {m : Nat} [NeZero m] (hm : C.p = m) (hC : Law C) (hO : PrimeOrder C)
    (ha : AM3 C) (h2 : (2 : Spec.Weierstrass.Fe C) ≠ 0) (h12 : (12 : Spec.Weierstrass.Fe C) ≠ 0) (hn : N381 ≤ C.n)
    (hno : C.n % 2 = 1) {P : Spec.Weierstrass.Point C} (hP : Spec.Weierstrass.onCurve C P = true)
    (hP0 : P ≠ .infinity) (hp : m % 2 = 1) {e : Nat} {px py pz : Nat}
    (hpt : Rep C (toM C.p (2 ^ e) px) (toM C.p (2 ^ e) py) (toM C.p (2 ^ e) pz) P) (hpz : toM C.p (2 ^ e) pz = 1)
    (B : Nat) (u2 u3 : Fin m) {e' : Nat} (hee : e = e') {kb kr ri : Fin m} (hkb : kb = Fin.ofNat m (3 * C.b))
    (hkr : kr = Fin.ofNat m (2 ^ e')) (hri : Fin.ofNat m (2 ^ e') * ri = 1) {wx wy wz : Nat}
    (ex : Fin.ofNat m wx = xP_Xf (exitOf (chainW (grpIn (oddI ((entPS (Fin.ofNat m px * ri) (Fin.ofNat m py * ri)).dbls 290)
      (Fin.ofNat m px * ri) (Fin.ofNat m py * ri)) B) u2 u3) kb kr))
    (ey : Fin.ofNat m wy = xP_Yf (exitOf (chainW (grpIn (oddI ((entPS (Fin.ofNat m px * ri) (Fin.ofNat m py * ri)).dbls 290)
      (Fin.ofNat m px * ri) (Fin.ofNat m py * ri)) B) u2 u3) kb kr))
    (ez : Fin.ofNat m wz = xP_Zf (exitOf (chainW (grpIn (oddI ((entPS (Fin.ofNat m px * ri) (Fin.ofNat m py * ri)).dbls 290)
      (Fin.ofNat m px * ri) (Fin.ofNat m py * ri)) B) u2 u3) kb kr)) :
    Rep C (toM C.p (2 ^ e) wx) (toM C.p (2 ^ e) wy) (toM C.p (2 ^ e) wz) (zmul (acc (digB B) 24) P) := by
  subst hm hkb hkr hee
  have hR : UnitMod C.p (2 ^ e) := VG.Proof.Weierstrass.unitMod_pow_two hp e
  have k1 : Fin.ofNat C.p (2 ^ e) * rinv C.p (2 ^ e) = 1 := mul_rinv hR
  have hri : ri = rinv C.p (2 ^ e) := by
    generalize Fin.ofNat C.p (2 ^ e) = a at k1 hri
    generalize rinv C.p (2 ^ e) = b at k1 ⊢
    grind
  subst hri
  have hx : Fin.ofNat C.p px * rinv C.p (2 ^ e) = ptX P ∧ Fin.ofNat C.p py * rinv C.p (2 ^ e) = ptY P := by
    cases P with
    | infinity => exact absurd rfl hP0
    | affine x y =>
      obtain ⟨_, hx, hy⟩ := hpt
      rw [hpz, Lean.Grind.Semiring.mul_one] at hx hy
      exact ⟨hx, hy⟩
  rw [hx.1, hx.2] at ex ey ez
  have ev (w : Nat) (v : Fin C.p) (h : Fin.ofNat C.p w = v * Fin.ofNat C.p (2 ^ e)) : toM C.p (2 ^ e) w = v := by
    unfold toM; rw [h, Lean.Grind.Semiring.mul_assoc, k1, Lean.Grind.Semiring.mul_one]
  rw [ev wx _ ex, ev wy _ ey, ev wz _ ez]
  exact win_math hC hO ha h2 h12 hP hP0 hn hno B _ u2 u3 _

/-- The scalar the digits make: `k - 2^384`. -/
theorem scal_out {C : Spec.Weierstrass.Curve} {P : Spec.Weierstrass.Point C} {k B : Nat}
    (hB : B = VG.Proof.Weierstrass.OddWin.oq 78 k % 2 ^ 384) (hk1 : k % 2 = 1) (hk2 : 2 ^ 384 < k)
    (hk3 : k < 2 ^ 384 + C.n) (hn : C.n ≤ 2 ^ 384) :
    zmul (acc (digB B) 24) P = Spec.Weierstrass.mul (k - 2 ^ 384) P := by
  have e32 : 32 ^ 78 = 2 ^ 384 * 64 :=
    calc (32 : Nat) ^ 78 = (2 ^ 5) ^ 78 := congrArg (· ^ 78) (show (32 : Nat) = 2 ^ 5 from rfl)
      _ = 2 ^ (5 * 78) := (Nat.pow_mul 2 5 78).symm
      _ = 2 ^ (384 + 6) := by rw [show 5 * 78 = 384 + 6 from rfl]
      _ = 2 ^ 384 * 2 ^ 6 := Nat.pow_add 2 384 6
      _ = 2 ^ 384 * 64 := by rw [show (2 : Nat) ^ 6 = 64 from rfl]
  have hNI : (2 : Int) ^ 384 = ((2 ^ 384 : Nat) : Int) := (Int.natCast_pow 2 384).symm
  have hA := acc_digits (m := ((k - 2 ^ 384 : Nat) : Int))
  rw [hNI] at hA
  have hev : ∀ n, 2 ^ (n + 1) % 2 = 0 := fun n => by rw [Nat.pow_succ]; exact Nat.mul_mod_left _ _
  have hev := hev 383
  rw [show 383 + 1 = 384 from rfl] at hev
  rw [hB, VG.Proof.Weierstrass.OddWin.oq, e32]
  generalize (2 : Nat) ^ 384 = N at hk2 hk3 hn hA hev ⊢
  have hA := hA (by omega) (by omega) (by omega)
  rw [show (((k - N : Nat) : Int) + (N : Int) - 1).toNat / 2 = (k - 1) / 2 by omega] at hA
  rw [show (k + (N * 64 - 1)) / 2 = (k - 1) / 2 + N * 32 by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega), hA, zmul_natCast]

theorem modG (a p : Nat) [NeZero p] : Fin.ofNat p (a % p) = Fin.ofNat p a :=
  Fin.ext (by rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_mod])

theorem kbE : Fin.ofNat Spec.P384.p VG.Impl.Fe48.X86_64.P384Ecdh.b3 = Fin.ofNat Spec.P384.p (3 * Spec.P384.curve.b) :=
  modG _ _

theorem krE : Fin.ofNat Spec.P384.p VG.Impl.Fe48.X86_64.P384Ecdh.rModP = Fin.ofNat Spec.P384.p (2 ^ 384) := by
  unfold VG.Impl.Fe48.X86_64.P384Ecdh.rModP
  exact modG (2 ^ 384) Spec.P384.p

theorem riE : Fin.ofNat Spec.P384.p (2 ^ 384) * Fin.ofNat Spec.P384.p VG.Impl.Fe48.X86_64.P384.rInv = 1 :=
  Fin.ext (by decide +kernel)

end Out

section Win
open VG.Proof.Weierstrass (Unch Rep Law AM3 PrimeOrder)
open VG.Proof.Weierstrass.X86_64 (JacWinFixedO tmv)

/-- The window's configuration. -/
abbrev KW : VG.Impl.Weierstrass.X86_64.JacWinCfg := Impl.Ecdh.X86_64.Cfg.jwinCfgO Impl.Ecdsa.X86_64.p384x

theorem kw_vals : KW.P.x = 1888 ∧ KW.P.y = 2128 ∧ KW.P.z = 304 ∧ KW.R.x = 736 ∧ KW.R.y = 784 ∧ KW.R.z = 832 ∧
    KW.bits = 3569 ∧ KW.M.n = 6 ∧ KW.M.tmp = 4048 ∧ KW.M.mo = 64 ∧ KW.J = 78 := by decide +kernel

/-- What the window writes, but the constants at `[384, 640)` it puts back. -/
def combV : List (Nat × Nat) := [(640, 960), (1664, 512), (2240, 5952)]

theorem dinv_unch {wb mk : Nat} {b : Nat → Bool} {base : Addr} {s₀ s : State} {v : Nat}
    (h : P384Sel.DInv wb mk b base s₀ s v) : Unch base [(mk, 32 * v)] s₀.mem s.mem := fun x hx => by
  have hx := hx _ (List.mem_singleton_self _)
  have e : base + BitVec.ofNat 64 (Mont.ofs base x) = x := by
    simp only [Mont.ofs, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rw [← e]
  exact h.unch _ (BitVec.isLt _) (by dsimp only at hx; omega)

theorem byteW (m : Mem) (a : Addr) {i : Nat} (hi : i < 8) :
    m (a + BitVec.ofNat 64 i) = (m.readW a 64).extractLsb' (8 * i) 8 := by
  rw [← Mem.extractLsb'_read m a (n := 8) hi]
  simp only [Mem.readW]
  rfl

/-- What the window changes: the ranges `L`, of which the constants' bytes `[384, 640)` come back. -/
theorem unch_fix {base : Addr} {m m' : Mem} {L : List (Nat × Nat)} (hU : Unch base L m m')
    (hL : ∀ w ∈ L, 384 ≤ w.1 ∧ (w.1 + w.2 ≤ 1600 ∨ 1664 ≤ w.1) ∧ (w.1 + w.2 ≤ 2176 ∨ 2240 ≤ w.1) ∧ w.1 + w.2 ≤ 8192)
    (hw : ∀ i < 32, Mont.word m' base (384 + 8 * i) = Mont.word m base (384 + 8 * i)) : Unch base combV m m' := by
  intro x hx
  have h1 := hx _ (List.mem_cons_self ..)
  have h2 := hx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := hx _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  dsimp only at h1 h2 h3
  by_cases hin : 384 ≤ Mont.ofs base x ∧ Mont.ofs base x < 640
  · have e : base + BitVec.ofNat 64 (Mont.ofs base x) = x := by
      simp only [Mont.ofs, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    obtain ⟨i, j, hi, hj, ho⟩ : ∃ i j, i < 32 ∧ j < 8 ∧ Mont.ofs base x = 384 + 8 * i + j :=
      ⟨(Mont.ofs base x - 384) / 8, (Mont.ofs base x - 384) % 8, by omega, by omega, by omega⟩
    rw [← e, ho, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, byteW m' _ hj, byteW m _ hj]
    exact congrArg (fun v : BitVec 64 => v.extractLsb' (8 * j) 8) (hw i hi)
  · exact hU x fun w hw => by have := hL w hw; omega

/-- Instructions of `setConst`. -/
def constI : Instr → Bool
  | .alu32 .. | .mov32 .. | .movImm64 .. | .store .. => true
  | _ => false

theorem exec_kregC {i : Instr} (hi : constI i = true) {s t : State} (h : exec i s = some t) : t.kreg = s.kreg := by
  cases i <;> simp only [constI, Bool.false_eq_true] at hi
  all_goals simp only [reduceExec, Option.map_eq_some_iff] at h
  all_goals first
    | (obtain ⟨v, -, rfl⟩ := h; rfl)
    | (simp only [Option.some.injEq] at h; subst h; rfl)
    | (unfold State.store64 at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; subst h; rfl)
    | (unfold execAlu at h
       simp only [Option.bind_eq_some_iff] at h
       obtain ⟨b, -, h⟩ := h
       split at h <;> (try simp only [Option.map_eq_some_iff] at h) <;> obtain ⟨v, -, rfl⟩ := h <;> rfl)
    | (unfold execAlu32 at h
       simp only [Option.bind_eq_some_iff] at h
       obtain ⟨b, -, h⟩ := h
       split at h <;> (try simp only [Option.map_eq_some_iff, Option.some.injEq] at h) <;>
         first | (obtain ⟨v, -, rfl⟩ := h; rfl) | (subst h; rfl))

theorem execBlock_kregC : ∀ {is : List Instr}, is.all constI = true → ∀ {s s' : State} {t : List Leak},
    execBlock isa is s = some (s', t) → s'.kreg = s.kreg
  | [], _, _, _, _, h => by simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
  | i :: is, hs, s, s', t, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ he
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨s₂, t₂, h, he'⟩ := h
      simp only [Prod.mk.injEq] at he'
      rw [← he'.1, execBlock_kregC hs.2 h, exec_kregC hs.1 he]

theorem WP.kregC {is : List Instr} (hc : is.all constI = true) {s : State} {Q : State → Prop} (h : WP isa (.block is) s Q) :
    WP isa (.block is) s fun t => Q t ∧ t.kreg = s.kreg := by
  obtain ⟨t, s', e, q⟩ := h
  refine ⟨t, s', e, q, ?_⟩
  cases e with
  | block e => exact execBlock_kregC hc e

theorem oK10_142 : ∀ k < 4, 72 + k < P384Odd.oK10.length ∧ P384Odd.oK10.getD (72 + k) .zero = ⟨142, k, 2, -1⟩ := by
  decide +kernel

theorem hb_of {m : Nat} [NeZero m] {s : State} {I : Nat → P384Odd.OddIn m}
    (H : HoldsS P384N.U 0 8 s P384Odd.oK10 fun i => evF (P384Odd.oEnv I) (P384Odd.oS10.getD i [])) :
    ∀ k < 4, HdS P384N.U 0 8 s ⟨142, k, 2, -1⟩ (0 : Fin m) := fun k hk => by
  have := H (72 + k) (oK10_142 k hk).1
  rw [(oK10_142 k hk).2] at this
  exact (odd_bias I (i := 72 + k) (Or.inr ⟨by omega, by omega⟩)) ▸ this

theorem curve_p : Spec.P384.curve.p = Spec.P384.p := by unfold Spec.P384.curve; rfl

theorem kT_ofE {C : Spec.Weierstrass.Curve} {m : Nat} [NeZero m] (hm : C.p = m) {s : State} {I : Nat → P384Odd.OddIn m}
    (H : HoldsS P384N.U 0 8 s P384Odd.oK10 fun i => evF (P384Odd.oEnv I) (P384Odd.oS10.getD i [])) :
    HoldsS P384N.U 0 8 s P384ChainLoop.kT (P384ChainLoop.tV (P384Odd.oZ I) (P384Odd.oZ I) (P384Odd.oZ I)) := by
  subst hm; exact kT_of H

theorem xKE_ent : ∀ l < 3, P384ChainExit.xKE.getD l .zero = ⟨126, l, 1, 0⟩ := by decide

/-- The window's last block: the constants put back, then the point packed into `R`. -/
theorem final_ok {base : Addr} {s : State} (hs : Scr s base 8192) (hM : Mont.ModOkW KW.M 8192 Spec.P384.p s.mem base)
    {X Y Z : Fin Spec.P384.p} (H : HoldsS P384N.U 0 8 s P384ChainExit.xKE fun i => [X, Y, Z].getD i 0) :
    WP isa (.block (restore ++ VG.Impl.Fe48.X86_64.vzOut ++ VG.Impl.Fe48.X86_64.P384.pack KW.M 0 KW.R.x ++
      VG.Impl.Fe48.X86_64.P384.pack KW.M 1 KW.R.y ++ VG.Impl.Fe48.X86_64.P384.pack KW.M 2 KW.R.z)) s fun t =>
      KeepRegs [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧
      Unch base [(384, 256), (736, 48), (784, 48), (832, 48), (4048, 48)] s.mem t.mem ∧
      (∀ i < 32, Mont.word t.mem base (384 + 8 * i) = fixWords.getD i 0) ∧
      Mont.ModOkW KW.M 8192 Spec.P384.p t.mem base ∧
      (∀ x ∈ [KW.R.x, KW.R.y, KW.R.z], Mont.wordsVal t.mem base x 6 < Spec.P384.p) ∧
      Fin.ofNat Spec.P384.p (Mont.wordsVal t.mem base KW.R.x 6) = X ∧
      Fin.ofNat Spec.P384.p (Mont.wordsVal t.mem base KW.R.y 6) = Y ∧
      Fin.ofNat Spec.P384.p (Mont.wordsVal t.mem base KW.R.z 6) = Z := by
  obtain ⟨-, -, -, eRx, eRy, eRz, -, eN, eT, eMo, -⟩ := kw_vals
  have hn := hs.nowrap
  have L : ∀ l < 3, P384.ln base s.mem l < 2 * Spec.P384.p ∧
      Fin.ofNat Spec.P384.p (P384.ln base s.mem l) = [X, Y, Z].getD l 0 := fun l hl => by
    have := H l (by simp only [P384ChainExit.xKE, List.length_cons, List.length_nil]; omega)
    rw [xKE_ent l hl] at this
    exact hdS_ln hs.rdi this
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (restore_ok hs) fun a ⟨a1, ka, Ua, _⟩ => ?_
  have ha : Scr a base 8192 := hs.of_keepRegs ka (by decide)
  refine WP.mono (vzOut_ok a) fun b ⟨bm, kb⟩ => ?_
  have hb : Scr b base 8192 := ha.of_keepRegs kb (by decide)
  have Ub : Unch base [(384, 256)] s.mem b.mem := by rw [bm]; exact Ua
  have lnb : ∀ l < 4, P384.ln base b.mem l = P384.ln base s.mem l := fun l hl =>
    P384.ln_eq Ub (by decide) hl
  have hMb : Mont.ModOkW KW.M 8192 Spec.P384.p b.mem base := hM.unch Ub (by rw [eMo, eN]; decide) hn
  have sep (o : Nat) (h1 : 112 ≤ o) (h2 : o + 48 ≤ 2240) : ∀ w ∈ [(o, 48), (4048, 48)], KW.M.mo + 8 * KW.M.n ≤ w.1 ∨
      w.1 + w.2 ≤ KW.M.mo := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rw [eMo, eN]
    rcases hw with rfl | rfl <;> omega
  have hW (o : Nat) (h2 : o + 48 ≤ 2240) : ∀ w ∈ [(o, 48), (4048, 48)], w.1 + w.2 ≤ 2240 ∨ 3536 ≤ w.1 := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega
  refine WP.mono (P384.pack_ok (M := KW.M) (m := Spec.P384.p) hb (by decide) eN hMb (by rw [eT]; decide) (l := 0)
    (o := KW.R.x) (by decide) (by rw [eRx]; decide) (by rw [eRx]; decide) (by rw [eMo, eRx]; decide)
    (by rw [lnb 0 (by decide)]; exact (L 0 (by decide)).1)) fun c ⟨c1, kc, Uc⟩ => ?_
  have hc : Scr c base 8192 := hb.of_keepRegs kc (by decide)
  have hMc := hMb.unch Uc (by rw [eRx]; exact sep 736 (by decide) (by decide)) hn
  refine WP.mono (P384.pack_ok (M := KW.M) (m := Spec.P384.p) hc (by decide) eN hMc (by rw [eT]; decide) (l := 1)
    (o := KW.R.y) (by decide) (by rw [eRy]; decide) (by rw [eRy]; decide) (by rw [eMo, eRy]; decide)
    (by rw [P384.ln_eq Uc (by rw [eRx]; exact hW 736 (by decide)) (by decide), lnb 1 (by decide)]
        exact (L 1 (by decide)).1)) fun d ⟨d1, kd, Ud⟩ => ?_
  have hd : Scr d base 8192 := hc.of_keepRegs kd (by decide)
  have hMd := hMc.unch Ud (by rw [eRy]; exact sep 784 (by decide) (by decide)) hn
  refine WP.mono (P384.pack_ok (M := KW.M) (m := Spec.P384.p) hd (by decide) eN hMd (by rw [eT]; decide) (l := 2)
    (o := KW.R.z) (by decide) (by rw [eRz]; decide) (by rw [eRz]; decide) (by rw [eMo, eRz]; decide)
    (by rw [P384.ln_eq Ud (by rw [eRy]; exact hW 784 (by decide)) (by decide),
          P384.ln_eq Uc (by rw [eRx]; exact hW 736 (by decide)) (by decide), lnb 2 (by decide)]
        exact (L 2 (by decide)).1)) fun e ⟨e1, ke, Ue⟩ => ?_
  have hMe := hMd.unch Ue (by rw [eRz]; exact sep 832 (by decide) (by decide)) hn
  rw [eRx] at Uc c1; rw [eRy] at Ud d1; rw [eRz] at Ue e1
  rw [P384.ln_eq Uc (hW 736 (by decide)) (by decide), lnb 1 (by decide)] at d1
  rw [P384.ln_eq Ud (hW 784 (by decide)) (by decide), P384.ln_eq Uc (hW 736 (by decide)) (by decide),
    lnb 2 (by decide)] at e1
  rw [lnb 0 (by decide)] at c1
  have cx : Mont.wordsVal e.mem base 736 6 = P384.ln base s.mem 0 % Spec.P384.p := by
    rw [Ue.wordsVal (by decide) (by omega), Ud.wordsVal (by decide) (by omega)]; exact c1
  have cy : Mont.wordsVal e.mem base 784 6 = P384.ln base s.mem 1 % Spec.P384.p := by
    rw [Ue.wordsVal (by decide) (by omega)]; exact d1
  have pp0 : 0 < Spec.P384.p := Nat.pos_of_neZero _
  have ofm (n : Nat) : Fin.ofNat Spec.P384.p (n % Spec.P384.p) = Fin.ofNat Spec.P384.p n := by
    apply Fin.ext; simp only [Fin.val_ofNat, Nat.mod_mod]
  refine ⟨((ka.mono (by decide)).trans ((kb.mono (by decide)).trans (kc.trans (kd.trans ke)))), ?_, ?_, hMe, ?_, ?_⟩
  · have U := Ub.trans (Uc.trans (Ud.trans Ue))
    exact U.mono (by decide)
  · intro i hi
    rw [Ue.word (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> omega) (by omega),
      Ud.word (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> omega) (by omega),
      Uc.word (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> omega) (by omega),
      bm]
    exact a1 i hi
  · intro x hx
    simp only [eRx, eRy, eRz, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [cx]; exact Nat.mod_lt _ pp0
    · rw [cy]; exact Nat.mod_lt _ pp0
    · rw [e1]; exact Nat.mod_lt _ pp0
  · rw [eRx, eRy, eRz, cx, cy, e1, ofm, ofm, ofm]
    exact ⟨(L 0 (by decide)).2, (L 1 (by decide)).2, (L 2 (by decide)).2⟩

/-- The window after its first instruction (`out` into `rsi`). -/
def combBody : Prog isa :=
  (.seq (VG.Impl.Fe48.X86_64.P384Sel.digits WB MK) (.seq (.block ([.leaSym .r10 constsName] ++ VG.Impl.Fe48.X86_64.P384Ecdh.cLo ++ VG.Impl.Fe48.X86_64.P384Ecdh.cHi ++
    VG.Impl.Fe48.X86_64.P384Ecdh.entryP KW.P.x KW.P.y ++ VG.Impl.Fe48.X86_64.LanesK.kInit))
    (.seq VG.Impl.Fe48.X86_64.P384Plane.plane.inlineAll (.seq VG.Impl.Fe48.X86_64.P384Odd.oddCode.inlineAll
    (.seq VG.Impl.Fe48.X86_64.P384ChainLoop.chain.inlineAll (.seq (.block VG.Impl.Fe48.X86_64.P384Ecdh.cExit)
    (.seq VG.Impl.Fe48.X86_64.P384ChainExit.exitCode.inlineAll (.block (restore ++ VG.Impl.Fe48.X86_64.vzOut ++
      VG.Impl.Fe48.X86_64.P384.pack KW.M 0 KW.R.x ++ VG.Impl.Fe48.X86_64.P384.pack KW.M 1 KW.R.y ++
      VG.Impl.Fe48.X86_64.P384.pack KW.M 2 KW.R.z)))))))))

theorem combBody_ok {base T : Addr} {s : State} {g : Reg → BitVec 64} {P : Spec.Weierstrass.Point Spec.P384.curve} {k : Nat}
    (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) (hA : AM3 Spec.P384.curve)
    (hs : Scr s base 8192) (hC : ConstsAt base T s) (hM : Mont.ModOkW KW.M 8192 Spec.P384.p s.mem base)
    (hF : JacWinFixedO KW Spec.P384.curve base s P k) (hX : VG.Proof.Ecdsa.X86_64.Fixed Impl.Ecdsa.X86_64.p384x base g s.mem)
    (hP : Spec.Weierstrass.onCurve Spec.P384.curve P = true) :
    WP isa combBody s fun s' => KeepRegs (Weierstrass.X86_64.powClob 6) s s' ∧
      Unch base combV s.mem s'.mem ∧ Mont.ModOkW KW.M 8192 Spec.P384.p s'.mem base ∧
      (∀ x ∈ [KW.R.x, KW.R.y, KW.R.z], Mont.wordsVal s'.mem base x 6 < Spec.P384.p) ∧
      (k % 2 = 1 ∧ 2 ^ 384 < k ∧ k < 2 ^ 384 + Spec.P384.curve.n →
        Rep Spec.P384.curve (tmv Spec.P384.curve 6 base s' KW.R.x) (tmv Spec.P384.curve 6 base s' KW.R.y)
          (tmv Spec.P384.curve 6 base s' KW.R.z) (Spec.Weierstrass.mul (k - 2 ^ 384) P)) := by
  obtain ⟨ePx, ePy, ePz, eRx, eRy, eRz, eB, eN, eT, eMo, eJ⟩ := kw_vals
  have hn := hs.nowrap
  have hdi := hs.rdi
  -- the table's bits
  obtain ⟨b, hbd⟩ : ∃ b : Nat → Bool, ∀ t, b t = (VG.Proof.Weierstrass.OddWin.oq KW.J k).testBit (t - 1) :=
    ⟨_, fun _ => rfl⟩
  unfold combBody
  -- the digits' masks
  have hR : ∀ t < 385, 1 ≤ t → InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (WB + t)) 1 := fun t ht _ => by
    have e : WB = 3568 := rfl
    rw [hdi]; exact ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (show WB + t + 1 ≤ 8192 by
      omega) (by omega)⟩
  have hMb : ∀ t < 385, 1 ≤ t → s.mem (s.gpr .rdi + BitVec.ofNat 64 (WB + t)) = if b t then 1 else 0 := fun t ht h1 => by
    have := hF.bits (t - 1) (by rw [eJ]; omega)
    rw [eB, show 3569 + (t - 1) = WB + t by unfold WB; omega] at this
    rw [hdi, hbd]; exact this
  have hW : ∀ v < 6, ∀ j < 4, InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 (32 * v + (MK + 8 * j))) 8 :=
    fun v hv j hj => by
      have e : MK = 1408 := rfl
      rw [hdi]; exact ⟨_, hs.wr, Offset.contains_base base (show 32 * v + (MK + 8 * j) + 8 ≤ 8192 by
        omega) (by omega)⟩
  refine WP.seq (WP.mono_syms (VG.Proof.Fe48.X86_64.P384Sel.digits_ok (b := b) (by decide) (by decide) (by decide)
    hR hMb hW) fun s₁ D₁ y₁ => ?_)
  have U₁ : Unch base [(MK, 192)] s.mem s₁.mem := by rw [← hdi]; exact dinv_unch D₁
  have h₁ : Scr s₁ base 8192 := ⟨D₁.rdi.trans hdi, D₁.keep.2.2 ▸ hs.wr, hn⟩
  have C₁ : ConstsAt base T s₁ := hC.unch y₁ (by rw [D₁.keep.2.1, D₁.keep.2.2]) U₁ (by decide)
  -- the set-up
  refine WP.seq (WP.mono_syms (setup_ok h₁ C₁ (a := KW.P.x) (b := KW.P.y) (by rw [ePx]; decide) (by rw [ePx]; decide)
    (by rw [ePx]; decide) (by rw [ePy]; decide) (by rw [ePy]; decide) (by rw [ePy]; decide))
    fun s₂ ⟨c₂, k₂, r₂, i₂, E₂, K₂, R₂, y₂, U₂⟩ y₂' => ?_)
  have h₂ : Scr s₂ base 8192 := h₁.of_keepRegs R₂ (by decide)
  have C₂ : ConstsAt base T s₂ := C₁.unch y₂ (by rw [R₂.rd, R₂.wr]) U₂ (by decide)
  -- the plane
  refine WP.seq (WP.mono_syms (P384Plane.plane_ok
    (VG.Proof.P256.X86_64.Ifma.Ctx.zs (P := parF) (zs := P384Plane.zQ) (by decide) (by decide) c₂) k₂ E₂)
    fun s₃ ⟨L₃, F₃, Q₃⟩ y₃ => ?_)
  have d₃ : s₃.gpr .rdi = base := (L₃.gpr .rdi rfl (by decide)).trans h₂.rdi
  have h₃ : Scr s₃ base 8192 := ⟨d₃, L₃.wr ▸ h₂.wr, hn⟩
  have U₃ : Unch base P384Plane.zQ s₂.mem s₃.mem := by rw [← h₂.rdi]; exact L₃.mem
  have C₃ : ConstsAt base T s₃ := C₂.unch y₃ (by rw [L₃.rd, L₃.wr]) U₃ (by decide)
  have r₃ : s₃.gpr .r10 = T := (L₃.gpr .r10 rfl (by decide)).trans r₂
  have K₃ : HoldsS P384N.U 0 8 s₃ P384Odd.cK P384Odd.cV := holdsS_unchZ h₂.rdi d₃ U₃ (by decide) K₂
  -- the odd tables
  refine WP.seq (WP.mono_syms (P384Odd.odd_ok _
    (VG.Proof.P256.X86_64.Ifma.Ctx.zs (P := parF) (zs := P384Odd.zO) (by decide) (by decide) (ctxF h₃ r₃ C₃))
    L₃.kk (P384Odd.odd_in F₃ Q₃ K₃)) fun s₄ ⟨V₄, _, k₄, H₄⟩ y₄ => ?_)
  have d₄ : s₄.gpr .rdi = base := V₄.rdi.trans d₃
  have h₄ : Scr s₄ base 8192 := ⟨d₄, V₄.wr ▸ h₃.wr, hn⟩
  have U₄ : Unch base P384Odd.zO s₃.mem s₄.mem := by rw [← d₃]; exact V₄.mem
  have C₄ : ConstsAt base T s₄ := C₃.unch y₄ (by rw [V₄.rd, V₄.wr]) U₄ (by decide)
  have r₄ : s₄.gpr .r10 = T := (V₄.gpr .r10 rfl).trans r₃
  -- the chain
  obtain ⟨B, hBd⟩ : ∃ B : Nat, B = VG.Proof.Weierstrass.OddWin.oq KW.J k % 2 ^ 384 := ⟨_, rfl⟩
  have hb : ∀ t < 384, b (1 + t) = B.testBit t := fun t ht => by
    rw [hbd, hBd, Nat.testBit_mod_two_pow (VG.Proof.Weierstrass.OddWin.oq KW.J k) 384 t, show 1 + t - 1 = t by omega]
    simp only [ht, decide_true, Bool.true_and]
  have U₁₄ : Unch base (setW ++ P384Plane.zQ ++ P384Odd.zO) s₁.mem s₄.mem := (U₂.trans U₃).trans U₄
  have ap : ∀ w ∈ setW ++ P384Plane.zQ ++ P384Odd.zO, 1600 ≤ w.1 ∨ w.1 + w.2 ≤ 1408 := by decide
  have hm : ∀ d, MK ≤ d → d < MK + 192 → s₄.mem (s₁.gpr .rdi + BitVec.ofNat 64 d) =
      s₁.mem (s₁.gpr .rdi + BitVec.ofNat 64 d) := fun d h1 h2 => by
    have e : MK = 1408 := rfl
    rw [h₁.rdi]
    exact U₁₄.byte (fun w hw => by have := ap w hw; omega) (by omega)
  refine WP.seq (WP.mono_syms (P384ChainLoop.chain_run (P384EcdhWin.grpIn _ B)
    ⟨VG.Proof.P256.X86_64.Ifma.Ctx.zs (P := parF) (zs := P384ChainLoop.zA) (by decide) (by decide) (ctxF h₄ r₄ C₄), k₄⟩
    (kT_ofE curve_p H₄) (fun v _ => kSt_of H₄ B v) (fun _ _ => rfl)
    (fun v hv => gsel_of hb hv _ (fun j hj => P384Sel.DInv.mask D₁ (by decide) hv hj) (d₄.trans h₁.rdi.symm) hm)
    (u2 := P384Odd.oZ _) (u3 := P384Odd.oZ _)) fun s₅ ⟨CK₅, R₅⟩ y₅ => ?_)
  have d₅ : s₅.gpr .rdi = base := (CK₅.gpr .rdi rfl).trans d₄
  have h₅ : Scr s₅ base 8192 := ⟨d₅, CK₅.wr ▸ h₄.wr, hn⟩
  have U₅ : Unch base P384ChainLoop.zA s₄.mem s₅.mem := by rw [← d₄]; exact CK₅.mem
  have C₅ : ConstsAt base T s₅ := C₄.unch y₅ (by rw [CK₅.rd, CK₅.wr]) U₅ (by decide)
  have r₅ : s₅.gpr .r10 = T := (CK₅.gpr .r10 rfl).trans r₄
  have HB₅ : ∀ k < 4, HdS P384N.U 0 8 s₅ ⟨142, k, 2, -1⟩ (0 : Fin Spec.P384.p) := fun k hk =>
    hdS_carry d₄ d₅ U₅ (by rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide)
      (hb_of H₄ k hk)
  -- the constants of the chain's end
  refine WP.seq (WP.mono_syms (WP.kregC (by decide) (cExit_ok h₅)) fun s₆ ⟨⟨H₆, R₆, U₆⟩, e₆⟩ y₆ => ?_)
  have d₆ : s₆.gpr .rdi = base := (R₆.gpr .rdi (by decide)).trans d₅
  have h₆ : Scr s₆ base 8192 := ⟨d₆, R₆.wr ▸ h₅.wr, hn⟩
  have C₆ : ConstsAt base T s₆ := C₅.unch y₆ (by rw [R₆.rd, R₆.wr]) U₆ (by decide)
  have r₆ : s₆.gpr .r10 = T := (R₆.gpr .r10 (by decide)).trans r₅
  have HB₆ : ∀ k < 4, HdS P384N.U 0 8 s₆ ⟨142, k, 2, -1⟩ (0 : Fin Spec.P384.p) := fun k hk =>
    hdS_carry d₅ d₆ U₆ (by rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide)
      (HB₅ k hk)
  have K₆ := holdsS_unchZ d₅ d₆ U₆ (by decide) R₅
  -- the chain's end
  refine WP.seq (WP.mono_syms (P384ChainExit.exit_wp _
    (VG.Proof.P256.X86_64.Ifma.Ctx.zs (P := parF) (zs := P384Chain.zW) (by decide) (by decide) (ctxF h₆ r₆ C₆))
    (KOk.kreg CK₅.kk e₆) (exit_in K₆ H₆ HB₆)) fun s₇ ⟨V₇, _, k₇, H₇⟩ y₇ => ?_)
  have d₇ : s₇.gpr .rdi = base := V₇.rdi.trans d₆
  have h₇ : Scr s₇ base 8192 := ⟨d₇, V₇.wr ▸ h₆.wr, hn⟩
  have U₇ : Unch base P384Chain.zW s₆.mem s₇.mem := by rw [← d₆]; exact V₇.mem
  -- the result, packed
  have Hx := holdsS_map H₇ id (fun i hi => ⟨hi, rfl⟩) (fun i hi => (P384ChainExit.exit_out _ i hi).symm)
  have Uall := U₁.trans (U₂.trans (U₃.trans (U₄.trans (U₅.trans (U₆.trans U₇)))))
  have hM₇ : Mont.ModOkW KW.M 8192 Spec.P384.p s₇.mem base := hM.unch Uall (by rw [eMo, eN]; decide) hn
  refine WP.mono (final_ok h₇ hM₇ Hx) fun s₈ ⟨K₈, U₈, F₈, M₈, L₈, ex, ey, ez⟩ => ?_
  refine ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_, M₈, L₈, fun ⟨hk1, hk2, hk3⟩ => ?_⟩
  · have hr' : VG.Proof.Fe48.X86_64.scr r = false ∧ r ≠ .rbx ∧ r ∉ [Reg.rax, .rcx, .rdx, .r8, .r9, .r11, .rbx, .r10] ∧
        r ∉ [Reg.rax, .rcx, .rdx, .r8, .r9, .rsi, .r10] ∧ r ∉ [Reg.rax] ∧
        r ∉ [Reg.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] := by
      revert hr; cases r <;> decide
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hr'
    rw [K₈.gpr r a6, V₇.gpr r a1, R₆.gpr r a5, CK₅.gpr r a1, V₄.gpr r a1, L₃.gpr r a1 a2, R₂.gpr r a4, D₁.keep.1 r a3]
  · rw [K₈.rd, V₇.rd, R₆.rd, CK₅.rd, V₄.rd, L₃.rd, R₂.rd, D₁.keep.2.1]
  · rw [K₈.wr, V₇.wr, R₆.wr, CK₅.wr, V₄.wr, L₃.wr, R₂.wr, D₁.keep.2.2]
  · exact unch_fix (Uall.trans U₈) (by decide) fun i hi => by rw [F₈ i hi, fix_words hX i hi]
  · rw [eJ] at hBd
    have hsc := scal_out (C := Spec.P384.curve) (P := P) hBd
    have hsc := hsc hk1
    have hsc := hsc hk2
    have hsc := hsc hk3
    have hsc := hsc (by decide +kernel)
    rw [← hsc]
    have hpt := hF.pt
    have hpz := hF.pz
    rw [eN] at hpt hpz
    have w (x : Nat) (hx : x = KW.P.x ∨ x = KW.P.y) : Mont.wordsVal s₁.mem base x 6 = Mont.wordsVal s.mem base x 6 := by
      rw [ePx, ePy] at hx
      exact U₁.wordsVal (by rcases hx with rfl | rfl <;> decide) (by rcases hx with rfl | rfl <;> omega)
    rw [w _ (.inl rfl), w _ (.inr rfl)] at ex ey ez
    exact rep_out curve_p hL hO hA (fun h => absurd (congrArg Fin.val h) (by decide +kernel))
      (fun h => absurd (congrArg Fin.val h) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hP
      (hF.ne_infinity hL) (by decide +kernel) hpt hpz B _ _ (show 64 * 6 = 384 from rfl) kbE krE riE ex ey ez

theorem movq_ok (s : State) : WP isa (.block [.movqR .rsi .xmm10]) s fun t => t.mem = s.mem ∧ KeepRegs [.rsi] s t := by
  refine wpk _ ?_ rfl
  xrun []
  all_goals rfl

theorem fixedO_mem {K : VG.Impl.Weierstrass.X86_64.JacWinCfg} {C : Spec.Weierstrass.Curve} {base : Addr} {s t : State}
    {P : Spec.Weierstrass.Point C} {k : Nat} (h : JacWinFixedO K C base s P k) (hm : t.mem = s.mem) :
    JacWinFixedO K C base t P k := by
  obtain ⟨⟨a, b, c, d⟩, e⟩ := h
  exact ⟨⟨by rw [hm]; exact a, by rw [hm]; exact b, by simp only [tmv, hm]; exact c, by simp only [tmv, hm]; exact d⟩,
    by rw [hm]; exact e⟩

theorem combWin_ok {base T : Addr} {s : State} {g : Reg → BitVec 64} {P : Spec.Weierstrass.Point Spec.P384.curve} {k : Nat}
    (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) (hA : AM3 Spec.P384.curve)
    (hs : Scr s base 8192) (hC : ConstsAt base T s) (hM : Mont.ModOkW KW.M 8192 Spec.P384.p s.mem base)
    (hF : JacWinFixedO KW Spec.P384.curve base s P k) (hX : VG.Proof.Ecdsa.X86_64.Fixed Impl.Ecdsa.X86_64.p384x base g s.mem)
    (hP : Spec.Weierstrass.onCurve Spec.P384.curve P = true) :
    WP isa (combWin KW).inlineAll s fun s' => KeepRegs (Weierstrass.X86_64.powClob 6) s s' ∧
      Unch base combV s.mem s'.mem ∧ Mont.ModOkW KW.M 8192 Spec.P384.p s'.mem base ∧
      (∀ x ∈ [KW.R.x, KW.R.y, KW.R.z], Mont.wordsVal s'.mem base x 6 < Spec.P384.p) ∧
      (k % 2 = 1 ∧ 2 ^ 384 < k ∧ k < 2 ^ 384 + Spec.P384.curve.n →
        Rep Spec.P384.curve (tmv Spec.P384.curve 6 base s' KW.R.x) (tmv Spec.P384.curve 6 base s' KW.R.y)
          (tmv Spec.P384.curve 6 base s' KW.R.z) (Spec.Weierstrass.mul (k - 2 ^ 384) P)) := by
  show WP isa (.seq (.block [.movqR .rsi .xmm10]) combBody) s _
  refine WP.seq (WP.mono_syms (movq_ok s) fun s₀ ⟨m₀, k₀⟩ y₀ => ?_)
  have hs₀ : Scr s₀ base 8192 := hs.of_keepRegs k₀ (by decide)
  have hC₀ : ConstsAt base T s₀ := hC.unch y₀ (by rw [k₀.rd, k₀.wr]) (W := []) (fun x _ => by rw [m₀]) (by decide)
  have hM₀ : Mont.ModOkW KW.M 8192 Spec.P384.p s₀.mem base := by rw [m₀]; exact hM
  have hX₀ : VG.Proof.Ecdsa.X86_64.Fixed Impl.Ecdsa.X86_64.p384x base g s₀.mem := by rw [m₀]; exact hX
  refine WP.mono (combBody_ok hL hO hA hs₀ hC₀ hM₀ (fixedO_mem hF m₀) hX₀ hP) fun s' ⟨a, b, c, d, e⟩ =>
    ⟨(k₀.mono (by decide)).trans a, by rw [← m₀]; exact b, c, d, e⟩

end Win

end Run

end VG.Proof.Fe48.X86_64.P384EcdhWin
