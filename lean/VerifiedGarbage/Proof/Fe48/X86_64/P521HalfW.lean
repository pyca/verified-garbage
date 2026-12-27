module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521W
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HalfKCode

/-!
# P-521's product that loads its factors first, for the comb's blocks

`P521Half.mulKLit`, the product that also runs as eight lanes (`Impl/Fe48/X86_64/P521Half.lean`), checked as
`P521W.lean` checks `mulKLit`, with the same bounds and carries; its spills take one more slot (`zKH`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521HalfW

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.P521W
open VG.Impl.Fe48.X86_64.P521K (carsW carA carB)
open VG.Spec.P521 (p)

/-- The products' own part of the working space: their 26 spills. -/
def zKH : List (Nat × Nat) := [(4736, 832)]

noncomputable abbrev parZH : Par := { parW with zs := zKH }

theorem subH : SubZ zKH zK := by decide

/-- Arguments clear of the larger part are clear of the smaller. -/
theorem argsSub {al n yb : Nat} {YA YB : Int} {zs ys : List (Nat × Nat)} {c : Nat} {K : List EntS} (hz : SubZ zs ys)
    (h : ArgsW al n yb YA YB zs c K) : ArgsW al n yb YA YB ys c K :=
  ⟨h.len, h.reg, fun a ha => by
    obtain ⟨b, e, z, k⟩ := h.slot a ha
    refine ⟨b, e, fun y hy => ?_, k⟩
    obtain ⟨w, hw, h1⟩ := hz y hy
    have := z w hw
    omega⟩

theorem mulK_chk : checkW parZH p (bdW 22 (fun _ => 0) (-2 ^ 63)) (bdW 22 (hiF Ya Yb) (2 ^ 63 - 1))
    (mulR (p - 1) (wds 11) (wds 11) (rg 0 11) (rg 11 11)) (wds 11) (rg 0 11) (fun _ => ivO) hiP
    VG.Impl.Fe48.X86_64.P521Half.mulKLit = some () := by
  decide +kernel

/-- The product of factors in registers. -/
theorem mulK_ok {a b : Nat → Fin p} {s : State} (hc : Ctx parZH s) (ha : FacO 0 Ya a s) (hb : FacO 11 Yb b s) :
    WP isa (.block VG.Impl.Fe48.X86_64.P521Half.mulKLit) s fun t => Vs parZH s t ∧ FacO 0 Yo (fun k => a k * b k) t :=
  WP.mono (prod_okW (o := 11) (n := 11) hc (FacO.within ha hb) (by omega) (by omega) (fun _ _ => by unfold ivO; omega) hiP_lt
    mulK_chk) fun _ ⟨v, h⟩ => ⟨v, fun k hk =>
      ⟨out_ok (Int.le_refl _) (fun _ => rfl) (fun j _ => hiP_le j) (h k hk).2, by rw [(h k hk).1, (ha k hk).2, (hb k hk).2]⟩⟩

/-- A product's code: its factors' carries, then `P521Half.mulKLit` (with its call inlined). -/
def mlH (ca cb : Bool) : Prog isa := .seq (.block (carsW ca cb)) (.block VG.Impl.Fe48.X86_64.P521Half.mulKLit)

/-- `carA` and `mlH`, for any parts of the working space with the blocks' slots that the products' own part is in. -/
theorem prodsH {zs0 : List (Nat × Nat)} (hs : SubZ zs0 zKH) :
    ProdsW { parW with zs := zs0 } p 11 11 UW Ya Yb Yc Yo zKH (.block carA) mlH := by
  have hw : ∀ z ∈ zKH, z.1 + z.2 < 2 ^ 62 := by decide
  have hs' : SubZ zs0 zK := fun y hy => by
    obtain ⟨z, hz, h1⟩ := subH y hy
    obtain ⟨w, hw', h2⟩ := hs z hz
    exact ⟨w, hw', by omega⟩
  refine ⟨(prodsW hs').cst, fun {s₀} hc {K x} hA hH => ?_, fun ca cb {s₀} hc {K x} hA hH => ?_⟩
  · exact (prodsW hs').car_ok hc (argsSub subH hA) hH
  have hcH : Ctx parZH s₀ := hc.zs hs hw
  have hc' : Ctx parZ s₀ := hcH.zs subH (by decide)
  have fa := facA hA hH (by omega)
  have fb := facB hA hH (Nat.le_refl 8)
  unfold mlH carsW
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (stepA ca hc' fa fb) fun s₁ ⟨v₁, a₁, b₁⟩ => ?_
  have c₁ := hc'.vs hcst v₁
  refine WP.mono (stepB cb c₁ a₁ b₁) fun s₂ ⟨v₂, a₂, b₂⟩ => ?_
  have v₁₂ : Vs parZH s₀ s₂ := Vs.mono (P := parZH) subH (v₁.trans v₂)
  have c₂ := hcH.vs hcst v₁₂
  refine WP.mono (mulK_ok c₂ a₂ b₂) fun t ⟨v₃, f⟩ => ?_
  have v := v₁₂.trans v₃
  exact ⟨Vs.mono (P := { parW with zs := zs0 }) hs v, holds_prodW v hA hH fun k hk => hdW_out (f k hk)⟩

end VG.Proof.Fe48.X86_64.P521HalfW
