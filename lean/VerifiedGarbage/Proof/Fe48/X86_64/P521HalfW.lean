module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521W
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HalfKCode

-- separate module: the product's kernel check builds alongside `FldSym`, which `P521HalfData` also imports

/-!
# P-521's product that loads its factors first, for the comb's blocks

`P521Half.mulKLit`, the product that also runs as eight lanes (`Impl/Fe48/X86_64/P521Half.lean`), checked as
`P521W.lean` checks `mulKLit`, with the same bounds and carries, in the window of a half of the working space (`winH`);
its spills take one more slot (`zKH`).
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

/-- The window of each half of the working space: half of `[3328, 28672)`. -/
def winH : Nat := 12288

/-- The products' working space in a half, with their own part. -/
noncomputable abbrev parZH : Par := { parW with win := winH, zs := zKH }

theorem mulK_chk : checkW parZH p (bdW 22 (fun _ => 0) (-2 ^ 63)) (bdW 22 (hiF Ya Yb) (2 ^ 63 - 1))
    (mulR (p - 1) (wds 11) (wds 11) (rg 0 11) (rg 11 11)) (wds 11) (rg 0 11) (fun _ => ivO) hiP
    VG.Impl.Fe48.X86_64.P521Half.mulKLit = some () := by
  decide +kernel

theorem carA_chk : checkWK parZH p (bdW 11 (fun _ => 0) (-2 ^ 63)) (bdW 11 (hiF Yc Yc) (2 ^ 63 - 1))
    (linR (p - 1) (wds 11) (rg 0 11)) (wds 11) (rg 0 11) (fun _ => ivO) (hiC 0) (rg 11 11) carA.lit = some () := by
  decide +kernel

theorem carB_chk : checkWK parZH p (bdW 22 (fun _ => 0) (-2 ^ 63)) (bdW 22 (hiF Ya Yc) (2 ^ 63 - 1))
    (linR (p - 1) (wds 11) (rg 11 11)) (wds 11) (rg 11 11) (fun _ => ivO) (hiC 11) (rg 0 11) carB.lit = some () := by
  decide +kernel

/-- A carry of the 11 registers from `o`, keeping the registers `Kr`, as `P521W.car_ok`. -/
theorem car_ok {o N : Nat} {l h : Nat → Int} {Kr : List Nat} {is : List Instr} {Y : Int} (hY : Yo ≤ Y) {a : Nat → Fin p} {s : State}
    (hc : Ctx parZH s) (hw : WithinW N l h s) (ho : o + 11 ≤ 32) (hK : ∀ r ∈ Kr, r < 32) (hA : FacO o Yc a s)
    (e : checkWK parZH p (bdW N l (-2 ^ 63)) (bdW N h (2 ^ 63 - 1)) (linR (p - 1) (wds 11) (rg o 11)) (wds 11) (rg o 11)
      (fun _ => ivO) (hiC o) Kr is = some ()) :
    WP isa (.block is) s fun t => Vs parZH s t ∧ FacO o Y a t ∧ ∀ r ∈ Kr, ∀ k < 4, (envOf t).v r k = (envOf s).v r k := by
  refine WP.mono (carry_okWK hc hw ho hK (fun _ _ => by unfold ivO; omega) (fun r _ => ?_) e) fun t ⟨v, h1, h2⟩ =>
    ⟨v, fun k hk => ⟨out_ok hY (fun _ => rfl) (fun j _ => Int.le_of_eq (hiC_eq o j)) (h1 k hk).2, by rw [(h1 k hk).1, (hA k hk).2]⟩, h2⟩
  · unfold hiC ivO
    have := wj_le (r - o)
    have : 2 ^ wj (r - o) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) this
    omega

theorem carA_chk' : checkWK parZH p (bdW 11 (fun _ => 0) (-2 ^ 63)) (bdW 11 (hiF Yc Yc) (2 ^ 63 - 1))
    (linR (p - 1) (wds 11) (rg 0 11)) (wds 11) (rg 0 11) (fun _ => ivO) (hiC 0) (rg 11 11) carA = some () := by
  rw [carA.lit_eq]; exact carA_chk

theorem carB_chk' : checkWK parZH p (bdW 22 (fun _ => 0) (-2 ^ 63)) (bdW 22 (hiF Ya Yc) (2 ^ 63 - 1))
    (linR (p - 1) (wds 11) (rg 11 11)) (wds 11) (rg 11 11) (fun _ => ivO) (hiC 11) (rg 0 11) carB = some () := by
  rw [carB.lit_eq]; exact carB_chk

/-- The first factor's carry, if any. -/
theorem stepA (ca : Bool) {YB : Int} {a b : Nat → Fin p} {s : State} (hc : Ctx parZH s) (ha : FacO 0 (if ca then Yc else Ya) a s)
    (hb : FacO 11 YB b s) :
    WP isa (.block (if ca then carA else [])) s fun t => Vs parZH s t ∧ FacO 0 Ya a t ∧ FacO 11 YB b t := by
  refine opt_block (fun h => ?_) (fun h => ?_) <;> subst h
  · exact ⟨Vs.refl _ _, ha, hb⟩
  · exact WP.mono (car_ok yoa hc (FacO.within11 ha) (by omega) (rg_ltW (by omega)) ha carA_chk') fun _ ⟨v, f, e⟩ =>
      ⟨v, f, hb.keep e⟩

/-- The second factor's carry, if any. -/
theorem stepB (cb : Bool) {a b : Nat → Fin p} {s : State} (hc : Ctx parZH s) (ha : FacO 0 Ya a s)
    (hb : FacO 11 (if cb then Yc else Yb) b s) :
    WP isa (.block (if cb then carB else [])) s fun t => Vs parZH s t ∧ FacO 0 Ya a t ∧ FacO 11 Yb b t := by
  refine opt_block (fun h => ?_) (fun h => ?_) <;> subst h
  · exact ⟨Vs.refl _ _, ha, hb⟩
  · exact WP.mono (car_ok yob hc (FacO.within ha hb) (by omega) (rg_ltW (by omega)) hb carB_chk') fun _ ⟨v, f, e⟩ =>
      ⟨v, ha.keep e, f⟩

/-- The product of factors in registers. -/
theorem mulK_ok {a b : Nat → Fin p} {s : State} (hc : Ctx parZH s) (ha : FacO 0 Ya a s) (hb : FacO 11 Yb b s) :
    WP isa (.block VG.Impl.Fe48.X86_64.P521Half.mulKLit) s fun t => Vs parZH s t ∧ FacO 0 Yo (fun k => a k * b k) t :=
  WP.mono (prod_okW (o := 11) (n := 11) hc (FacO.within ha hb) (by omega) (by omega) (fun _ _ => by unfold ivO; omega) hiP_lt
    mulK_chk) fun _ ⟨v, h⟩ => ⟨v, fun k hk =>
      ⟨out_ok (Int.le_refl _) (fun _ => rfl) (fun j _ => hiP_le j) (h k hk).2, by rw [(h k hk).1, (ha k hk).2, (hb k hk).2]⟩⟩

/-- A product's code: its factors' carries, then `P521Half.mulKLit` (with its call inlined). -/
def mlH (ca cb : Bool) : Prog isa := .seq (.block (carsW ca cb)) (.block VG.Impl.Fe48.X86_64.P521Half.mulKLit)

/-- `carA` and `mlH` in a half's window, for any parts of it with the blocks' slots that the products' own part is in. -/
theorem prodsH {zs0 : List (Nat × Nat)} (hs : SubZ zs0 zKH) :
    ProdsW { parW with win := winH, zs := zs0 } p 11 11 UW Ya Yb Yc Yo zKH (.block carA) mlH := by
  have hw : ∀ z ∈ zKH, z.1 + z.2 < 2 ^ 62 := by decide
  refine ⟨hcst, fun {s₀} hc {K x} hA hH => ?_, fun ca cb {s₀} hc {K x} hA hH => ?_⟩
  · have hc' : Ctx parZH s₀ := hc.zs hs hw
    have fa := facA hA hH (Nat.le_refl 4)
    refine WP.mono (car_ok (Int.le_refl _) hc' (FacO.within11 fa) (by omega) (rg_ltW (by omega)) fa carA_chk')
      fun t ⟨v, f, _⟩ => ⟨Vs.mono (P := { parW with win := winH, zs := zs0 }) hs v, holds_prodW v hA hH fun k hk => hdW_out (f k hk)⟩
  · have hc' : Ctx parZH s₀ := hc.zs hs hw
    have fa := facA hA hH (by omega)
    have fb := facB hA hH (Nat.le_refl 8)
    unfold mlH carsW
    refine WP.seq ?_
    rw [WP.block_append_iff]
    refine WP.mono (stepA ca hc' fa fb) fun s₁ ⟨v₁, a₁, b₁⟩ => ?_
    have c₁ := hc'.vs hcst v₁
    refine WP.mono (stepB cb c₁ a₁ b₁) fun s₂ ⟨v₂, a₂, b₂⟩ => ?_
    have c₂ := c₁.vs hcst v₂
    refine WP.mono (mulK_ok c₂ a₂ b₂) fun t ⟨v₃, f⟩ => ?_
    have v := v₁.trans (v₂.trans v₃)
    exact ⟨Vs.mono (P := { parW with win := winH, zs := zs0 }) hs v, holds_prodW v hA hH fun k hk => hdW_out (f k hk)⟩

end VG.Proof.Fe48.X86_64.P521HalfW
