module

public import VerifiedGarbage.Impl.Bignum.AArch64.ProductCalls
public import VerifiedGarbage.Proof.Bignum.AArch64.MontCore
public import VerifiedGarbage.Proof.Framework.AArch64.CallInline
public import VerifiedGarbage.Proof.Bignum.AArch64.SquareEightMont
public import VerifiedGarbage.Proof.Bignum.AArch64.BlockedRedcMont
public import VerifiedGarbage.Impl.Bignum.AArch64.SquareEightDispatch
import VerifiedGarbage.Proof.Framework.KernelRfl

/-! # The Montgomery products' pieces, called, on AArch64

`ProductCalls`' products are Montgomery multiplications, as the code they are
with their pieces in place is (`Mont.called`). -/

@[expose] public section

namespace VG.Proof.Bignum.AArch64
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public VG.Proof.Bignum
open VG.Proof.MlKem.AArch64 (Keep)

namespace ProductCalls
open VG.Impl.Bignum.AArch64.ProductCalls

/-- Where the products and the pieces keep the link register. -/
abbrev lanes : List Dirty.Lane := [(.v30, 1), (.v29, 1)]

theorem blockedMm_inl (o a b : Nat) : (blockedMm o a b).inl.nrm = (VG.Impl.Bignum.AArch64.BlockedRedc.mm o a b).nrm := by
  unfold blockedMm blocked VG.Impl.Bignum.AArch64.BlockedRedc.mm wordsMm VG.Impl.Bignum.AArch64.Square.montMul
  by_cases h : a = b
  · by_cases h' : o = aN
    · simp only [h, h', ne_eq, not_true_eq_false, and_false, ↓reduceIte]; kernel_rfl
    · simp only [h, h', ne_eq, not_false_eq_true, and_self, ↓reduceIte]; kernel_rfl
  · simp only [h, false_and, ↓reduceIte]; kernel_rfl

theorem blockedMm_ok (o a b : Nat) : Dirty.okK lanes (blockedMm o a b) = true := by
  unfold blockedMm blocked wordsMm
  by_cases h : a = b
  · by_cases h' : o = aN
    · simp only [h, h', ne_eq, not_true_eq_false, and_false, ↓reduceIte]; kernel_rfl
    · simp only [h, h', ne_eq, not_false_eq_true, and_self, ↓reduceIte]; kernel_rfl
  · simp only [h, false_and, ↓reduceIte]; kernel_rfl

theorem eightMm_inl (o a b : Nat) : (eightMm o a b).inl.nrm = (VG.Impl.Bignum.AArch64.SquareEightDispatch.mm o a b).nrm := by
  unfold eightMm eight VG.Impl.Bignum.AArch64.SquareEightDispatch.mm VG.Impl.Bignum.AArch64.SquareEightDispatch.guarded
    blocked VG.Impl.Bignum.AArch64.BlockedRedc.mm wordsMm VG.Impl.Bignum.AArch64.Square.montMul
  by_cases h : a = b
  · by_cases h' : o = aN
    · simp only [h, h', ne_eq, not_true_eq_false, and_false, ↓reduceIte]; kernel_rfl
    · simp only [h, h', ne_eq, not_false_eq_true, and_self, ↓reduceIte]; kernel_rfl
  · simp only [h, false_and, ↓reduceIte]; kernel_rfl

theorem eightMm_ok (o a b : Nat) : Dirty.okK lanes (eightMm o a b) = true := by
  unfold eightMm eight blocked wordsMm
  by_cases h : a = b
  · by_cases h' : o = aN
    · simp only [h, h', ne_eq, not_true_eq_false, and_false, ↓reduceIte]; kernel_rfl
    · simp only [h, h', ne_eq, not_false_eq_true, and_self, ↓reduceIte]; kernel_rfl
  · simp only [h, false_and, ↓reduceIte]; kernel_rfl

theorem multiplyMm_inl (o a b : Nat) :
    (multiplyMm o a b).inl.nrm = (VG.Impl.Bignum.AArch64.ProductEight.multiply o a b).nrm := by kernel_rfl

theorem multiplyMm_ok (o a b : Nat) : Dirty.okK lanes (multiplyMm o a b) = true := by kernel_rfl

/-- What calls leave unknown is none of what a product keeps. -/
theorem keep_of_end {vs : List Dirty.Lane} {s t t' : State} (he : Dirty.End vs t t') (hx : t.gpr .x30 = s.gpr .x30)
    (hv : ∀ w ∈ preservedV, (w, 0) ∉ vs) {rs : List Reg} (h16 : Reg.x16 ∈ rs) (h17 : Reg.x17 ∈ rs) (hk : Keep rs s t') :
    Keep rs s t where
  gpr r hr := by
    by_cases h30 : r = .x30
    · rw [h30]; exact hx
    · rw [he.gpr r (by rintro rfl; exact hr h16) (by rintro rfl; exact hr h17) h30]; exact hk.gpr r hr
  rd := he.rd.trans hk.rd
  wr := he.wr.trans hk.wr
  sp := he.sp.trans hk.sp
  vcs w hw := (he.v w 0 (by decide) (hv w hw)).trans (hk.vcs w hw)

theorem lanes_free : ∀ w ∈ preservedV, (w, 0) ∉ lanes := by decide

end ProductCalls

/-- A Montgomery multiplication, with its pieces called. -/
def Mont.called (M : Mont) (mm : Nat → Nat → Nat → Prog isa) (hi : ∀ o a b, (mm o a b).inl.nrm = (M.mm o a b).nrm)
    (hk : ∀ o a b, Dirty.okK ProductCalls.lanes (mm o a b) = true) : Mont where
  mm := mm
  ok := by
    intro s B Z w minv hg hz hw hw' o a b ho ha hb d1 d2 d3 d4 d5 d6 hinv hB
    refine WP.mono (WP.of_inlK _ (hi o a b) (hk o a b) (M.ok hg hz hw hw' ho ha hb d1 d2 d3 d4 d5 d6 hinv hB))
      fun t ⟨t', ⟨hgt, hn, hv, hf, kt⟩, he, hx⟩ => ?_
    rw [← he.mem] at hn hv hf
    exact ⟨⟨hgt.scr.congr he.wr, (he.gpr .x0 (by decide) (by decide) (by decide)).trans hgt.x0, he.mem ▸ hgt.hdr⟩, hn, hv,
      hf, ProductCalls.keep_of_end he hx ProductCalls.lanes_free (by decide) (by decide) kt⟩
  ct h := RelCT.of_inlK _ (hi _ _ _) (hk _ _ _) (M.ct h)

/-- `Mont.blocked` and `Mont.squareEight`, their pieces called. -/
def Mont.blockedC : Mont := Mont.called Mont.blocked _ ProductCalls.blockedMm_inl ProductCalls.blockedMm_ok
def Mont.squareEightC : Mont := Mont.called Mont.squareEight _ ProductCalls.eightMm_inl ProductCalls.eightMm_ok

end VG.Proof.Bignum.AArch64
