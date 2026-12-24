module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384EcdhWin
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainLoop
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainEnd
public import VerifiedGarbage.Proof.Fe48.X86_64.P384OddLink
public import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhConst
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombLay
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

end VG.Proof.Fe48.X86_64.P384EcdhWin
