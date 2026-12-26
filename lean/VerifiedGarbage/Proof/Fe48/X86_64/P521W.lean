module

public import VerifiedGarbage.Proof.Fe48.X86_64.FldW
public import VerifiedGarbage.Impl.Fe48.X86_64.P521K
public import VerifiedGarbage.Impl.Fe48.X86_64.P521KCode
public import VerifiedGarbage.Spec.P521
public import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.Lit
public meta import VerifiedGarbage.Proof.Fe48.X86_64.FldW
public meta import VerifiedGarbage.Impl.Fe48.X86_64.P521K
public meta import VerifiedGarbage.Impl.Fe48.X86_64.P521KCode
public meta import VerifiedGarbage.Spec.P521
public meta import VerifiedGarbage.Proof.Framework.Lit
public meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# P-521's product and carry, for the comb's blocks

`mulKLit` (`Impl/Fe48/X86_64/P521KCode.lean`) and the carries `carW 0` and `carW 11`, checked with bounds in units of each limb's own
(`UW j`, a 2⁻²⁴ of the limb's range), as `FldW.lean`'s `ProdsW`: a carry takes limbs within `2 ^ 38` units, and a product
first factors within `2 ^ 25 − 2 ^ 16` units and second within `2 ^ 26`, all not negative, and both give limbs within
`2 ^ 24 + 1` units.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521K

/-- The carry of the first factor's limbs. -/
def carA : List VG.X86_64.Instr := carW 0
/-- The carry of the second factor's limbs. -/
def carB : List VG.X86_64.Instr := carW 11

end VG.Impl.Fe48.X86_64.P521K

namespace VG

materialize_value Impl.Fe48.X86_64.P521K.carA
materialize_value Impl.Fe48.X86_64.P521K.carB
materialize_value Impl.Fe48.X86_64.P521K.kwordsK

end VG

namespace VG.Proof.Fe48.X86_64.P521W

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64.P521K
open VG.Spec.P521 (p)

/-- The bits of limb `j`. -/
def wj (j : Nat) : Nat := (wds 11).getD j 0

/-- The unit of limb `j`. -/
def UW (j : Nat) : Nat := 2 ^ (wj j - 24)

def Ya : Int := 2 ^ 25 - 2 ^ 16
def Yb : Int := 2 ^ 26
def Yc : Int := 2 ^ 38
def Yo : Int := 2 ^ 24 + 1

/-- The products' own part of the working space: their spills. -/
def zK : List (Nat × Nat) := [(4736, 800)]

/-- The working space is 16 KB, and the constants are at `r10`. -/
noncomputable def parW : Par := ⟨.r10, kwordsK.lit, fun _ => 0, 16384, zK, 0⟩

/-- The bounds of a factor's limbs, above: `YA` units for the first's, `YB` for the second's. -/
def hiF (YA YB : Int) (r : Nat) : Int := if r < 11 then YA * UW r else YB * UW (r - 11)

/-- A carry's limbs, below `2 ^ w + 2 ^ 14`. -/
def hiC (o r : Nat) : Nat := ivO + 2 ^ wj (r - o) + 2 ^ 14

/-- A product's limbs, below `2 ^ w + 2 ^ 12`. -/
def hiP (r : Nat) : Nat := ivO + 2 ^ wj r + 2 ^ 12

theorem mulK_chk : checkW { parW with zs := zK } p (bdW 22 (fun _ => 0) (-2 ^ 63)) (bdW 22 (hiF Ya Yb) (2 ^ 63 - 1))
    (mulR (p - 1) (wds 11) (wds 11) (rg 0 11) (rg 11 11)) (wds 11) (rg 0 11) (fun _ => ivO) hiP mulKLit = some () := by
  decide +kernel

theorem carA_chk : checkWK { parW with zs := zK } p (bdW 11 (fun _ => 0) (-2 ^ 63)) (bdW 11 (hiF Yc Yc) (2 ^ 63 - 1))
    (linR (p - 1) (wds 11) (rg 0 11)) (wds 11) (rg 0 11) (fun _ => ivO) (hiC 0) (rg 11 11) carA.lit = some () := by
  decide +kernel

theorem carB_chk : checkWK { parW with zs := zK } p (bdW 22 (fun _ => 0) (-2 ^ 63)) (bdW 22 (hiF Ya Yc) (2 ^ 63 - 1))
    (linR (p - 1) (wds 11) (rg 11 11)) (wds 11) (rg 11 11) (fun _ => ivO) (hiC 11) (rg 0 11) carB.lit = some () := by
  decide +kernel

/-- Lane `k` of the 11 registers from `o`, not negative and within `Y` units, holds `a k`. -/
def FacO (o : Nat) (Y : Int) (a : Nat → Fin p) (s : State) : Prop :=
  ∀ k < 4, (∀ j < 11, 0 ≤ (envOf s).v (o + j) k ∧ (envOf s).v (o + j) k ≤ Y * UW j) ∧ ofI p (nR 11 s o k) = a k

theorem FacO.mono {o : Nat} {Y Y' : Int} {a : Nat → Fin p} {s : State} (h : FacO o Y a s) (hY : Y ≤ Y') : FacO o Y' a s :=
  fun k hk => ⟨fun j hj => ⟨((h k hk).1 j hj).1,
    Int.le_trans ((h k hk).1 j hj).2 (Int.mul_le_mul_of_nonneg_right hY (Int.natCast_nonneg _))⟩, (h k hk).2⟩

theorem FacO.keep {o : Nat} {Y : Int} {a : Nat → Fin p} {s t : State} (h : FacO o Y a s)
    (e : ∀ r ∈ rg o 11, ∀ k < 4, (envOf t).v r k = (envOf s).v r k) : FacO o Y a t := by
  intro k hk
  have e' : ∀ j < 11, (envOf t).v (o + j) k = (envOf s).v (o + j) k := fun j hj => e _ (mem_rg hj) k hk
  refine ⟨fun j hj => by rw [e' j hj]; exact (h k hk).1 j hj, ?_⟩
  rw [← (h k hk).2]
  show ofI p (numL _ 11) = ofI p (numL _ 11)
  exact congrArg _ (sumL_congr fun j hj => e' j (List.mem_range.1 hj))

theorem FacO.within {Y Y' : Int} {a b : Nat → Fin p} {s : State} (ha : FacO 0 Y a s) (hb : FacO 11 Y' b s) :
    WithinW 22 (fun _ => 0) (hiF Y Y') s := by
  intro r hr k hk
  unfold hiF
  by_cases h : r < 11
  · simp only [h, ↓reduceIte]
    have := (ha k hk).1 r h
    rwa [Nat.zero_add] at this
  · simp only [h, ↓reduceIte]
    have := (hb k hk).1 (r - 11) (by omega)
    rwa [show 11 + (r - 11) = r by omega] at this

theorem FacO.within11 {Y : Int} {a : Nat → Fin p} {s : State} (ha : FacO 0 Y a s) : WithinW 11 (fun _ => 0) (hiF Y Y) s := by
  intro r hr k hk
  unfold hiF
  simp only [hr, ↓reduceIte]
  have := (ha k hk).1 r hr
  rwa [Nat.zero_add] at this

theorem hYo : ∀ j < 11, ((2 ^ wj j : Nat) : Int) + 2 ^ 14 ≤ Yo * UW j := by decide +kernel

theorem wj_le (q : Nat) : wj q ≤ 48 := by
  by_cases hq : q < 11
  · have : ∀ q < 11, wj q ≤ 48 := by decide +kernel
    exact this q hq
  · have hl : (wds 11).length ≤ q := by
      have : (wds 11).length = 11 := rfl
      omega
    simp only [wj, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl, Option.getD_none]
    decide

theorem hiC_eq (o j : Nat) : ((hiC o (o + j) : Nat) : Int) - ivO = ((2 ^ wj j : Nat) : Int) + 2 ^ 14 := by
  unfold hiC
  rw [Nat.add_sub_cancel_left]
  generalize 2 ^ wj j = W
  omega

theorem hiP_le (j : Nat) : ((hiP (0 + j) : Nat) : Int) - ivO ≤ ((2 ^ wj j : Nat) : Int) + 2 ^ 14 := by
  unfold hiP
  rw [Nat.zero_add]
  generalize 2 ^ wj j = W
  omega

theorem out_ok {o : Nat} {Y : Int} (hY : Yo ≤ Y) {L H : Nat → Nat} (hL : ∀ r, L r = ivO)
    (hH : ∀ j < 11, ((H (o + j) : Nat) : Int) - ivO ≤ ((2 ^ wj j : Nat) : Int) + 2 ^ 14) {s : State} {k : Nat}
    (h : ∀ j < 11, (L (o + j) : Int) - ivO ≤ (envOf s).v (o + j) k ∧ (envOf s).v (o + j) k ≤ (H (o + j) : Int) - ivO) :
    ∀ j < 11, 0 ≤ (envOf s).v (o + j) k ∧ (envOf s).v (o + j) k ≤ Y * UW j := by
  intro j hj
  obtain ⟨h1, h2⟩ := h j hj
  rw [hL] at h1
  have h3 := hH j hj
  have h4 := hYo j hj
  have h5 := Int.mul_le_mul_of_nonneg_right hY (Int.natCast_nonneg (UW j))
  generalize ((2 ^ wj j : Nat) : Int) = W at *
  generalize (envOf s).v (o + j) k = v at *
  constructor <;> omega

/-- The products' working space, with its own part. -/
noncomputable abbrev parZ : Par := { parW with zs := zK }

theorem hcst : 4 ≤ parW.cst.length := by
  show 4 ≤ kwordsK.lit.length
  rw [← kwordsK.lit_eq]
  decide +kernel

/-- A carry of the 11 registers from `o`, keeping the registers `Kr`. -/
theorem car_ok {o N : Nat} {l h : Nat → Int} {Kr : List Nat} {is : List Instr} {Y : Int} (hY : Yo ≤ Y) {a : Nat → Fin p} {s : State}
    (hc : Ctx parZ s) (hw : WithinW N l h s) (ho : o + 11 ≤ 32) (hK : ∀ r ∈ Kr, r < 32) (hA : FacO o Yc a s)
    (e : checkWK parZ p (bdW N l (-2 ^ 63)) (bdW N h (2 ^ 63 - 1)) (linR (p - 1) (wds 11) (rg o 11)) (wds 11) (rg o 11)
      (fun _ => ivO) (hiC o) Kr is = some ()) :
    WP isa (.block is) s fun t => Vs parZ s t ∧ FacO o Y a t ∧ ∀ r ∈ Kr, ∀ k < 4, (envOf t).v r k = (envOf s).v r k := by
  refine WP.mono (carry_okWK hc hw ho hK (fun _ _ => by unfold ivO; omega) (fun r _ => ?_) e) fun t ⟨v, h1, h2⟩ =>
    ⟨v, fun k hk => ⟨out_ok hY (fun _ => rfl) (fun j _ => Int.le_of_eq (hiC_eq o j)) (h1 k hk).2, by rw [(h1 k hk).1, (hA k hk).2]⟩, h2⟩
  · unfold hiC ivO
    have := wj_le (r - o)
    have : 2 ^ wj (r - o) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) this
    omega

/-- A factor's limbs, from its bounds in units. -/
theorem fac_of {al c i o : Nat} {zs : List (Nat × Nat)} {YA YB : Int} {K : List EntS} {x : Nat → Fin p} {s : State}
    (hA : ArgsW al 11 11 YA YB zs c K) (hH : HoldsW UW al 11 s K x) (hi : i < c) (ho : o = if i < 4 then 0 else 11) :
    (∀ j < 11, 0 ≤ (envOf s).v (o + j) (i % 4) ∧ (envOf s).v (o + j) (i % 4) ≤ (if i < 4 then YA else YB) * UW j) ∧
      ofI p (nR 11 s o (i % 4)) = x i := by
  have h1 := hH i (by have := hA.len; omega)
  obtain ⟨e1, e2, e3, e4⟩ := hA.reg i hi
  generalize K.getD i .zero = a at *
  obtain ⟨b, k, u, v⟩ := a
  obtain rfl : b = _ := e1
  obtain rfl : k = _ := e2
  rw [← ho] at h1
  obtain ⟨h2, h3⟩ := (hdW_reg (by split at ho <;> omega)).1 h1
  refine ⟨fun j hj => ?_, h3⟩
  obtain ⟨a1, a2⟩ := h2 j hj
  have e3 : u ≤ _ := e3
  have e4 : v ≤ 0 := e4
  have := Int.mul_le_mul_of_nonneg_right e3 (Int.natCast_nonneg (UW j))
  have := Int.mul_le_mul_of_nonneg_right e4 (Int.natCast_nonneg (UW j))
  rw [Int.zero_mul] at this
  constructor <;> omega

theorem facA {al c : Nat} {zs : List (Nat × Nat)} {YA YB : Int} {K : List EntS} {x : Nat → Fin p} {s : State}
    (hA : ArgsW al 11 11 YA YB zs c K) (hH : HoldsW UW al 11 s K x) (hc : 4 ≤ c) : FacO 0 YA x s := fun k hk => by
  have := fac_of (i := k) (o := 0) hA hH (by omega) (by simp only [hk, ↓reduceIte])
  simp only [hk, ↓reduceIte, Nat.mod_eq_of_lt hk] at this
  exact this

theorem facB {al c : Nat} {zs : List (Nat × Nat)} {YA YB : Int} {K : List EntS} {x : Nat → Fin p} {s : State}
    (hA : ArgsW al 11 11 YA YB zs c K) (hH : HoldsW UW al 11 s K x) (hc : 8 ≤ c) : FacO 11 YB (fun k => x (4 + k)) s := fun k hk => by
  have h4 : ¬ 4 + k < 4 := by omega
  have := fac_of (i := 4 + k) (o := 11) hA hH (by omega) (by simp only [h4, ↓reduceIte])
  simp only [h4, ↓reduceIte, show (4 + k) % 4 = k by omega] at this
  exact this

theorem hiP_lt : ∀ r ∈ rg 0 11, hiP r < ivO + 2 ^ 63 := fun r _ => by
  unfold hiP ivO
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (wj_le r)
  omega

/-- The product of factors in registers. -/
theorem mulK_ok {a b : Nat → Fin p} {s : State} (hc : Ctx parZ s) (ha : FacO 0 Ya a s) (hb : FacO 11 Yb b s) :
    WP isa (.block mulKLit) s fun t => Vs parZ s t ∧ FacO 0 Yo (fun k => a k * b k) t :=
  WP.mono (prod_okW (o := 11) (n := 11) hc (FacO.within ha hb) (by omega) (by omega) (fun _ _ => by unfold ivO; omega) hiP_lt
    mulK_chk) fun _ ⟨v, h⟩ => ⟨v, fun k hk =>
      ⟨out_ok (Int.le_refl _) (fun _ => rfl) (fun j _ => hiP_le j) (h k hk).2, by rw [(h k hk).1, (ha k hk).2, (hb k hk).2]⟩⟩

theorem carA_chk' : checkWK parZ p (bdW 11 (fun _ => 0) (-2 ^ 63)) (bdW 11 (hiF Yc Yc) (2 ^ 63 - 1))
    (linR (p - 1) (wds 11) (rg 0 11)) (wds 11) (rg 0 11) (fun _ => ivO) (hiC 0) (rg 11 11) carA = some () := by
  rw [carA.lit_eq]; exact carA_chk

theorem carB_chk' : checkWK parZ p (bdW 22 (fun _ => 0) (-2 ^ 63)) (bdW 22 (hiF Ya Yc) (2 ^ 63 - 1))
    (linR (p - 1) (wds 11) (rg 11 11)) (wds 11) (rg 11 11) (fun _ => ivO) (hiC 11) (rg 0 11) carB = some () := by
  rw [carB.lit_eq]; exact carB_chk

theorem opt_block {b : Bool} {is : List Instr} {s : State} {Q : State → Prop} (h0 : b = false → Q s)
    (h1 : b = true → WP isa (.block is) s Q) : WP isa (.block (if b then is else [])) s Q := by
  cases b
  · exact WP.block_nil (h0 rfl)
  · exact h1 rfl

theorem yoa : Yo ≤ Ya := by decide
theorem yob : Yo ≤ Yb := by decide

/-- The first factor's carry, if any. -/
theorem stepA (ca : Bool) {YB : Int} {a b : Nat → Fin p} {s : State} (hc : Ctx parZ s) (ha : FacO 0 (if ca then Yc else Ya) a s)
    (hb : FacO 11 YB b s) :
    WP isa (.block (if ca then carA else [])) s fun t => Vs parZ s t ∧ FacO 0 Ya a t ∧ FacO 11 YB b t := by
  refine opt_block (fun h => ?_) (fun h => ?_) <;> subst h
  · exact ⟨Vs.refl _ _, ha, hb⟩
  · exact WP.mono (car_ok yoa hc (FacO.within11 ha) (by omega) (rg_ltW (by omega)) ha carA_chk') fun _ ⟨v, f, e⟩ =>
      ⟨v, f, hb.keep e⟩

/-- The second factor's carry, if any. -/
theorem stepB (cb : Bool) {a b : Nat → Fin p} {s : State} (hc : Ctx parZ s) (ha : FacO 0 Ya a s)
    (hb : FacO 11 (if cb then Yc else Yb) b s) :
    WP isa (.block (if cb then carB else [])) s fun t => Vs parZ s t ∧ FacO 0 Ya a t ∧ FacO 11 Yb b t := by
  refine opt_block (fun h => ?_) (fun h => ?_) <;> subst h
  · exact ⟨Vs.refl _ _, ha, hb⟩
  · exact WP.mono (car_ok yob hc (FacO.within ha hb) (by omega) (rg_ltW (by omega)) hb carB_chk') fun _ ⟨v, f, e⟩ =>
      ⟨v, ha.keep e, f⟩

/-- A product's code: its factors' carries, where they need them, then `mulK`. -/
def mlW (ca cb : Bool) : List Instr := (if ca then carA else []) ++ ((if cb then carB else []) ++ mulKLit)

theorem hdW_out {s : State} {k : Nat} {y : Fin p} (h : (∀ j < 11, 0 ≤ (envOf s).v (0 + j) k ∧ (envOf s).v (0 + j) k ≤ Yo * UW j) ∧
    ofI p (nR 11 s 0 k) = y) : HdW UW 0 11 s ⟨0, k, Yo, 0⟩ y :=
  (hdW_reg (by omega)).2 ⟨fun j hj => by rw [Int.zero_mul, Int.neg_zero]; exact h.1 j hj, h.2⟩

/-- `carA` and `mlW`, for any parts of the working space with the blocks' slots that the products' own part is in. -/
theorem prodsW {zs0 : List (Nat × Nat)} (hs : SubZ zs0 zK) : ProdsW { parW with zs := zs0 } p 11 11 UW Ya Yb Yc Yo zK carA mlW := by
  have hw : ∀ z ∈ zK, z.1 + z.2 < 2 ^ 62 := by decide
  refine ⟨hcst, fun {s₀} hc {K x} hA hH => ?_, fun ca cb {s₀} hc {K x} hA hH => ?_⟩
  · have hc' : Ctx parZ s₀ := hc.zs hs hw
    have fa := facA hA hH (Nat.le_refl 4)
    refine WP.mono (car_ok (Int.le_refl _) hc' (FacO.within11 fa) (by omega) (rg_ltW (by omega)) fa carA_chk')
      fun t ⟨v, f, _⟩ => ⟨Vs.mono (P := { parW with zs := zs0 }) hs v, holds_prodW v hA hH fun k hk => hdW_out (f k hk)⟩
  · have hc' : Ctx parZ s₀ := hc.zs hs hw
    have fa := facA hA hH (by omega)
    have fb := facB hA hH (Nat.le_refl 8)
    unfold mlW
    rw [WP.block_append_iff]
    refine WP.mono (stepA ca hc' fa fb) fun s₁ ⟨v₁, a₁, b₁⟩ => ?_
    have c₁ := hc'.vs hcst v₁
    rw [WP.block_append_iff]
    refine WP.mono (stepB cb c₁ a₁ b₁) fun s₂ ⟨v₂, a₂, b₂⟩ => ?_
    have c₂ := c₁.vs hcst v₂
    refine WP.mono (mulK_ok c₂ a₂ b₂) fun t ⟨v₃, f⟩ => ?_
    have v := v₁.trans (v₂.trans v₃)
    exact ⟨Vs.mono (P := { parW with zs := zs0 }) hs v, holds_prodW v hA hH fun k hk => hdW_out (f k hk)⟩

end VG.Proof.Fe48.X86_64.P521W
