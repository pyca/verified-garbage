module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521W
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Plane
public import VerifiedGarbage.Proof.Fe48.X86_64.P521DuoRun
public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.X25519.X86_64.Iter
-- separate module: the plane doubling's kernel checks, which a change to the window's other proofs should not repeat

/-!
# P-521 on x86-64 with AVX512_IFMA: the six-base comb's plane

`n` doublings in the slope plane (`dbls_okF`): `P521Duo.dbls_ok`'s function, then a product, a checked block (`mul_run`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W
open VG.Impl.Fe48.X86_64.P521C6 VG.Impl.Fe48.X86_64.P521K VG.Impl.Fe48.X86_64
open VG.Proof.Fe48.X86_64.P384Plane (psV)
open VG.Spec.P521 (p)

/-- What the product after the doublings writes: the products' own part and the state's slot. -/
def zD : List (Nat × Nat) := [(4736, 800), (4032, 352)]

noncomputable def parD : Par := { parW with zs := zD }

theorem parD_sub : SubZ zD zK := by decide

theorem prodsD : ProdsW parD p 11 11 UW Ya Yb Yc Yo zK (.block carA) mlW := prodsW parD_sub

theorem parL_D : ParL parD := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

/-- The state's lanes `(s, η, t, H)` in the slot `ST`, and 1 in lanes 2 and 3 of the slot `PS`. -/
def dbK : List EntS := [⟨158, 0, 16777217, 0⟩, ⟨158, 1, 16777217, 0⟩, ⟨158, 2, 16777217, 0⟩, ⟨158, 3, 16777217, 0⟩,
  ⟨271, 2, 1, 0⟩, ⟨271, 3, 1, 0⟩]

/-- Their values, for the state `S`. -/
def psW {m : Nat} [NeZero m] (S : P384Plane.PS m) (i : Nat) : Fin m := if i < 4 then psV S i else 1

/-- What the doublings leave: `(s, h, t, H)` and `(1, F, 1, 1)`. -/
def mK : List EntS := [⟨158, 0, 134217728, 0⟩, ⟨158, 1, 134217728, 0⟩, ⟨158, 2, 134217728, 0⟩, ⟨158, 3, 134217728, 0⟩,
  ⟨271, 0, 134217728, 0⟩, ⟨271, 1, 134217728, 0⟩, ⟨271, 2, 1, 0⟩, ⟨271, 3, 1, 0⟩]

def mO : List Out := [⟨158, 0, [⟨0, 1, false⟩]⟩, ⟨158, 1, [⟨1, 1, false⟩]⟩, ⟨158, 2, [⟨2, 1, false⟩]⟩, ⟨158, 3, [⟨3, 1, false⟩]⟩,
  ⟨271, 0, [⟨4, 1, false⟩]⟩, ⟨271, 1, [⟨5, 1, false⟩]⟩, ⟨271, 2, [⟨6, 1, false⟩]⟩, ⟨271, 3, [⟨7, 1, false⟩]⟩,
  ⟨271, 2, [⟨6, 1, false⟩]⟩, ⟨271, 3, [⟨7, 1, false⟩]⟩]

def mL : List BlkW := [.lin mO 16 16 [], .prod (.mul true true) 4032 7648 4032]

theorem mul_run : RunW parD Ya Yb Yc Yo (2 ^ 39 - 1) zK mK mL dbK := by decide +kernel

theorem mul_eq : (steps [.mul true true P521C6.ST P521C6.PS P521C6.ST]).inlineAll = seqCW (.block carA) mlW mL := by kernel_rfl

def mV {m : Nat} [NeZero m] (S : P384Plane.PS m) (h F : Fin m) (i : Nat) : Fin m := [S.s, h, S.t, S.H, 1, F, 1, 1].getD i 0

theorem mulX {m : Nat} [NeZero m] {S : P384Plane.PS m} {h F : Fin m} (e : h * F = S.eta) :
    ∀ i < 6, seqX (mV S h F) (mL.flatMap BlkW.blks) i = psW S i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [mL, List.flatMap_cons, List.flatMap_nil, BlkW.blks, PK.blks, List.append_nil, List.cons_append,
      List.nil_append, seqX, Blk.val, outX, mO, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, mV, psW, psV,
      Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1,
      Fin.zero_add, Fin.one_mul]
  all_goals grind -lia


/-! ## The plane's phase -/

section Plane
open VG.Proof.Weierstrass (Unch)
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono movRbx_ok)
open VG.Proof.Weierstrass.X86_64 (countLoop_ok decRbx_ok testRbx_ok)
open VG.Proof.Fe48.X86_64.P384Plane (PS PS.dbl PS.dbls PS.dbls_add idOuts outX_idOuts aO outX_aO cat)
open VG.Proof.Fe48.X86_64.P521Duo (DCtx zF SSlot DSlots)

/-- What the phase writes: the doublings', the saved states' slots and the rows. -/
def zS : List (Nat × Nat) := [(4736, 800), (4032, 352), (5536, 2112), (7648, 352), (8000, 576)]

noncomputable def parS : Par := { parW with zs := zS }

theorem parS_sub : SubZ zS zK := by decide

theorem prodsS : ProdsW parS p 11 11 UW Ya Yb Yc Yo zK (.block carA) mlW := prodsW parS_sub

theorem parL_S : ParL parS := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

theorem ctxD_of {s : State} (hc : Ctx parS s) : Ctx parD s := Ctx.zs (P := parS) (zs := zD) (by decide) (by decide) hc

theorem vsS_of {s₀ s : State} (h : VsL parD s₀ s) : VsL parS s₀ s := VsL.mono (P := parS) (zs := zD) (by decide) h

/-- What the phase keeps: the context, the memory outside `zS`, and every general register but the scratch ones and
`rbx`. -/
structure PF (s₀ s : State) : Prop where
  ctx : Ctx parS s
  dc : DCtx zS s
  kk : KOk kFix s
  mem : Unch (s₀.gpr .rdi) zS s₀.mem s.mem
  gpr : ∀ r, scr r = false → r ≠ .rbx → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem PF.trans {s₀ s₁ s₂ : State} (h : PF s₀ s₁) (h' : PF s₁ s₂) : PF s₀ s₂ := by
  have hd : s₁.gpr .rdi = s₀.gpr .rdi := h.gpr _ rfl (by decide)
  refine ⟨h'.ctx, h'.dc, h'.kk, fun x hx => ?_, fun r hs hr => by rw [h'.gpr r hs hr, h.gpr r hs hr], by rw [h'.rd, h.rd],
    by rw [h'.wr, h.wr]⟩
  rw [h'.mem x (by rw [hd]; exact hx), h.mem x hx]

theorem dctx_unch {s t : State} (hc : DCtx zS s) (hd : t.gpr .rdi = s.gpr .rdi) (h10 : t.gpr .r10 = s.gpr .r10) (hr : t.rd = s.rd)
    (hw : t.wr = s.wr) (hm : Unch (s.gpr .rdi) zS s.mem t.mem) : DCtx zS t := by
  let u : State := { s with mem := t.mem }
  have h : DCtx zS u := hc.fr (by decide) ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, hm⟩
  exact ⟨by rw [hd, hw]; exact h.wr, by rw [h10, hr, hw]; exact h.rd, by rw [hd, h10]; exact h.sep, by rw [h10]; exact h.cst⟩

theorem ctx_unchS {s t : State} (hc : Ctx parS s) (hd : t.gpr .rdi = s.gpr .rdi) (h10 : t.gpr .r10 = s.gpr .r10) (hr : t.rd = s.rd)
    (hw : t.wr = s.wr) (hm : Unch (s.gpr .rdi) zS s.mem t.mem) : Ctx parS t := by
  have hc' : Ctx parS (vm s t) := hc.vs parL_S.cst ⟨rfl, hm⟩
  exact ctx_congr hc' (by rw [hr]; rfl) (by rw [hw]; rfl) rfl fun b hb => by
    rcases hb with rfl | rfl | hb
    · exact hd
    · exact h10
    · exact absurd rfl hb

theorem PF.of_vs {s₀ s : State} (hc : Ctx parS s₀) (hd : DCtx zS s₀) (hk : KOk kFix s) (v : VsL parS s₀ s) : PF s₀ s :=
  ⟨Ctx.vsL parL_S hc v, dctx_unch hd (v.gpr _ rfl) (v.gpr _ rfl) v.rd v.wr v.mem, hk, v.mem, fun r h _ => v.gpr r h, v.rd, v.wr⟩

/-- What the doublings' function keeps. -/
theorem PF.of_fr {s₀ s : State} (hc : Ctx parS s₀) (hd : DCtx zS s₀) (hk : KOk kFix s₀) (f : P521Duo.Fr zF s₀ s) : PF s₀ s := by
  have g1 := f.gpr .rdi (by decide) (by decide)
  have g2 := f.gpr .r10 (by decide) (by decide)
  have hm : Unch (s₀.gpr .rdi) zS s₀.mem s.mem := f.mem.cover (by decide)
  refine ⟨ctx_unchS hc g1 g2 f.rd f.wr hm, dctx_unch hd g1 g2 f.rd f.wr hm, fun k m e => ?_, hm, fun r h1 h2 => f.gpr r ?_ h2, f.rd, f.wr⟩
  · have h6 : k ≠ .k6 := by rintro rfl; simp only [kFix, kmOf, reduceCtorEq, ↓reduceIte] at e
    have h7 : k ≠ .k7 := by rintro rfl; simp only [kFix, kmOf, reduceCtorEq, ↓reduceIte] at e
    rw [f.kreg k h6 h7]; exact hk k m e
  · rintro rfl; cases h1

/-- An element in a slot outside the parts written is kept. -/
theorem hdW_out {zs : List (Nat × Nat)} {s t : State} (hd : t.gpr .rdi = s.gpr .rdi) (hm : Unch (s.gpr .rdi) zs s.mem t.mem) {a : EntS}
    {x : Fin p} (ha : Slot 0 11 zs a.ent) (H : HdW UW 0 11 s a x) : HdW UW 0 11 t a x :=
  HdW.keepL (P := parW) (zs := zs) (s₀ := s) (s := { s with mem := t.mem }) ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, hm⟩ ha H |> fun h =>
    hdW_mv (fun j _ => by
      obtain ⟨h1, -⟩ := ha
      have h1 : 32 ≤ a.b := h1
      show pl 0 t _ _ = pl 0 _ _ _
      rw [pl_slot hd (by omega), pl_slot rfl (by omega)]) (Int.le_refl _) (Int.le_refl _) h

theorem holdsW_out {zs : List (Nat × Nat)} {s t : State} (hd : t.gpr .rdi = s.gpr .rdi) (hm : Unch (s.gpr .rdi) zs s.mem t.mem)
    {K : List EntS} {x : Nat → Fin p} (hK : ∀ a ∈ K, Slot 0 11 zs a.ent) (H : HoldsW UW 0 11 s K x) : HoldsW UW 0 11 t K x := fun i hi =>
  hdW_out hd hm (hK _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi)) (H i hi)

/-- What the doublings and their product write. -/
def zN : List (Nat × Nat) := [(4736, 800), (4032, 352), (7648, 352), (8000, 576)]

/-- `n` doublings, keeping other elements in slots. -/
theorem dbls_okF {n : Nat} (hn : 1 ≤ n) (hn' : n < 2 ^ 31) {S : PS p} {s₀ : State} {Sv : List EntS}
    (hS : ∀ a ∈ Sv, Slot 0 11 zN a.ent) {sv : Nat → Fin p} (hc : Ctx parS s₀) (hd : DCtx zS s₀) (hk : KOk kFix s₀)
    (hH : HoldsW UW 0 11 s₀ dbK (psW S)) (hV : HoldsW UW 0 11 s₀ Sv sv) :
    WP isa (dbls n).inlineAll s₀ fun s => PF s₀ s ∧ HoldsW UW 0 11 s dbK (psW (S.dbls n)) ∧
      HoldsW UW 0 11 s Sv sv := by
  show WP isa (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 n))])
    (.seq (P521Duo.dblsCode 4032 7648) (steps [.mul true true P521C6.ST P521C6.PS P521C6.ST]).inlineAll)) s₀ _
  refine WP.seq (WP.mono (WP.kregAlu rfl (vk rfl (movRbx_ok s₀ _))) fun s₁ ⟨⟨⟨hb₁, k₁⟩, v₁⟩, kr₁⟩ => ?_)
  have d1 := k₁.1 .rdi (by decide)
  have m1 : Unch (s₀.gpr .rdi) zS s₀.mem s₁.mem := fun x _ => by rw [k₁.2.1]
  have F₁ : PF s₀ s₁ := ⟨ctx_unchS hc d1 (k₁.1 _ (by decide)) k₁.2.2.1 k₁.2.2.2 m1,
    dctx_unch hd d1 (k₁.1 _ (by decide)) k₁.2.2.1 k₁.2.2.2 m1, KOk.kreg hk kr₁, m1, fun r _ hr => k₁.1 r (by simpa using hr),
    k₁.2.2.1, k₁.2.2.2⟩
  have H₁ := holdsW_vk v₁ k₁.2.1 d1 hH
  have V₁ := holdsW_vk v₁ k₁.2.1 d1 hV
  have hb : s₁.gpr .rbx = BitVec.ofNat 64 n := by
    rw [hb₁]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  have dz : DCtx zF s₁ := ⟨F₁.dc.wr, F₁.dc.rd, fun c h z hz => F₁.dc.sep c h z ((by decide : ∀ z ∈ zF, z ∈ zS) z hz), F₁.dc.cst⟩
  refine WP.seq (WP.mono (P521Duo.dbls_ok hn hn' dz (S := S) ⟨H₁ 0 (by decide), H₁ 1 (by decide), H₁ 2 (by decide), H₁ 3 (by decide)⟩ hb)
    fun s₂ ⟨f₂, ⟨h, F, D0, D1, D2, D3, D4, D5, e⟩, w₂⟩ => ?_)
  have F₂ := PF.of_fr F₁.ctx F₁.dc F₁.kk f₂
  have d2 := f₂.gpr .rdi (by decide) (by decide)
  have one (k : Nat) (h2 : 2 ≤ k) (h4 : k < 4) (H : HdW UW 0 11 s₁ ⟨271, k, 1, 0⟩ (1 : Fin p)) : HdW UW 0 11 s₂ ⟨271, k, 1, 0⟩ (1 : Fin p) :=
    hdW_mv (fun j hj => by
      show pl 0 s₂ (271 + j) k = pl 0 s₁ (271 + j) k
      rw [pl_slot d2 (by omega), pl_slot rfl (by omega)]
      have := w₂ j hj k h2 h4
      rw [show 32 * (271 + j - 32) + 8 * k = 7648 + 32 * j + 8 * k by omega, this]) (Int.le_refl _) (Int.le_refl _) H
  have M₂ : HoldsW UW 0 11 s₂ mK (mV (S.dbls n) h F) := fun i hi => by
    rcases (by have : i < 8 := hi; omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [D0, D1, D2, D3, D4, D5, one 2 (by decide) (by decide) (H₁ 4 (by decide)), one 3 (by decide) (by decide) (H₁ 5 (by decide))]
  have V₂ := holdsW_out d2 (f₂.mem.cover (W' := zN) (by decide)) hS V₁
  rw [mul_eq]
  refine WP.mono (run_okW parL_D hX39 (by decide) prodsD mul_run (ctxD_of F₂.ctx) F₂.kk M₂ (y := psW (S.dbls n)) fun i hi => mulX e i hi)
    fun s₃ ⟨v₃, _, k₃, H₃⟩ => ⟨F₁.trans (F₂.trans (PF.of_vs F₂.ctx F₂.dc k₃ (vsS_of v₃))), H₃,
      holdsW_out (v₃.gpr _ rfl) (v₃.mem.cover (W' := zN) (by decide)) hS V₂⟩

/-! ### The saves -/

/-- Where the states go (places), and after how many doublings. -/
def svP : List Nat := [205, 216, 227, 238, 249, 260]
def svN : List Nat := [0, 1, 87, 174, 261, 348]

/-- A saved state's lanes in the slot at `q`. -/
def svK (q : Nat) : List EntS := (List.range 4).map fun k => ⟨q, k, 16777217, 0⟩

/-- The states saved before the `j`-th save. -/
def svPre (j : Nat) : List EntS := (List.range j).flatMap fun i => svK (svP.getD i 0)

/-- Their values, from the plane's first state `S`. -/
def svVal {m : Nat} [NeZero m] (S : PS m) (i : Nat) : Fin m := psV (S.dbls (svN.getD (i / 4) 0)) (i % 4)

/-- A save's block: the state's lanes into the slot at `q`, the other elements kept. -/
def blkS (q : Nat) (pre : List EntS) : BlkW :=
  .loop (idOuts (dbK ++ pre) ++ aO q) (LanesK.loopM6 0 0 0 [158] [⟨q, idLanes⟩])
    (LanesK.loopM7 0 0 0 [158] [⟨q, idLanes⟩]) (LanesK.loopBody 0 0 0 [158] [⟨q, idLanes⟩])

theorem save_eq (d : Nat) (pre : List EntS) :
    (saveSt d).inlineAll = seqCW (.block carA) mlW [blkS (d / 32 + 32) pre] := rfl

theorem sv_run : ∀ j < 6, RunW parS Ya Yb Yc Yo (2 ^ 39 - 1) zK (dbK ++ svPre j) [blkS (svP.getD j 0) (svPre j)]
    (dbK ++ (svPre j ++ svK (svP.getD j 0))) := by decide +kernel

theorem sv_slot : ∀ a ∈ svPre 6, Slot 0 11 zN a.ent := by decide +kernel

theorem svK_len (q : Nat) : (svK q).length = 4 := by simp [svK]

theorem dbK_length : dbK.length = 6 := rfl

theorem svPre_succ (j : Nat) : svPre (j + 1) = svPre j ++ svK (svP.getD j 0) := by
  simp only [svPre, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem svPre_length (j : Nat) : (svPre j).length = 4 * j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [svPre_succ, List.length_append, ih, svK_len]; omega

theorem svPre_sub {j : Nat} (hj : j ≤ 6) : ∀ a ∈ svPre j, a ∈ svPre 6 := by
  intro a ha
  simp only [svPre, List.mem_flatMap, List.mem_range] at ha ⊢
  obtain ⟨i, hi, h⟩ := ha
  exact ⟨i, by omega, h⟩

theorem sl_of {j : Nat} (hj : j ≤ 6) : ∀ a ∈ svPre j, Slot 0 11 zN a.ent := fun a ha => sv_slot a (svPre_sub hj a ha)

theorem holdsW_cat {s : State} {K K' : List EntS} {x y : Nat → Fin p} (h : HoldsW UW 0 11 s K x)
    (h' : HoldsW UW 0 11 s K' y) : HoldsW UW 0 11 s (K ++ K') (cat K.length x y) := h.mk h'

theorem holdsW_uncat {s : State} {K K' : List EntS} {x y : Nat → Fin p}
    (h : HoldsW UW 0 11 s (K ++ K') (cat K.length x y)) : HoldsW UW 0 11 s K x ∧ HoldsW UW 0 11 s K' y := by
  obtain ⟨h1, h2⟩ := h.app
  exact ⟨h1.congr fun i hi => by simp only [cat, hi, ↓reduceIte], h2.congr fun i _ => by
    simp only [cat, show ¬(K.length + i < K.length) by omega, ↓reduceIte, Nat.add_sub_cancel_left]⟩

theorem holdsW_nil {s : State} {x : Nat → Fin p} : HoldsW UW 0 11 s [] x := fun _ h => absurd h (Nat.not_lt_zero _)

/-- The `j`-th save, after the states before it. -/
theorem save_ok {j : Nat} (hj : j < 6) {S : PS p} {s₀ : State} (hc : Ctx parS s₀) (hd : DCtx zS s₀) (hk : KOk kFix s₀)
    (hH : HoldsW UW 0 11 s₀ dbK (psW (S.dbls (svN.getD j 0)))) (hP : HoldsW UW 0 11 s₀ (svPre j) (svVal S)) :
    WP isa (saveSt (32 * (svP.getD j 0 - 32))).inlineAll s₀ fun s => PF s₀ s ∧
      HoldsW UW 0 11 s dbK (psW (S.dbls (svN.getD j 0))) ∧ HoldsW UW 0 11 s (svPre (j + 1)) (svVal S) := by
  have hq : 32 * (svP.getD j 0 - 32) / 32 + 32 = svP.getD j 0 := by
    have : 32 ≤ svP.getD j 0 := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    omega
  rw [save_eq _ (svPre j), hq]
  have hA := holdsW_cat hH hP
  rw [dbK_length] at hA
  have hl := svK_len (svP.getD j 0)
  refine WP.mono (run_okW parL_S hX39 (by decide) prodsS (sv_run j hj) hc hk hA
    (y := cat (dbK ++ svPre j).length (cat 6 (psW (S.dbls (svN.getD j 0))) (svVal S)) (psV (S.dbls (svN.getD j 0))))
    fun i hi => ?_) fun s ⟨v, c, k, H⟩ => ⟨PF.of_vs hc hd k v, ?_⟩
  · have hL : i < (dbK ++ svPre j).length + 4 := by
      simp only [List.length_append, hl] at hi ⊢; omega
    show outX _ (idOuts (dbK ++ svPre j) ++ aO _) i = _
    rw [outX_idOuts]
    generalize (dbK ++ svPre j).length = L at hL ⊢
    simp only [cat]
    by_cases h : i < L
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      rw [outX_aO _ _ _ (by omega)]
      simp only [cat, psW, show i - L < 6 by omega, show i - L < 4 by omega, ↓reduceIte]
  · rw [← List.append_assoc] at H
    obtain ⟨H₁, A⟩ := holdsW_uncat H
    obtain ⟨H₂, P₂⟩ := holdsW_uncat (K := dbK) H₁
    refine ⟨H₂, ?_⟩
    rw [svPre_succ]
    refine (holdsW_cat P₂ A).congr fun i hi => ?_
    rw [List.length_append, svPre_length, hl] at hi
    simp only [cat, svPre_length, svVal]
    by_cases h : i < 4 * j
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      rw [show i / 4 = j by omega, show (i - 4 * j) = i % 4 by omega]

/-- `n` doublings after a save, then the next save. -/
theorem loopSave {j n : Nat} (hj : j + 1 < 6) (hn : 1 ≤ n) (hn' : n < 2 ^ 31)
    (he : svN.getD (j + 1) 0 = svN.getD j 0 + n) {S : PS p} {s₀ : State} (hc : Ctx parS s₀) (hd : DCtx zS s₀) (hk : KOk kFix s₀)
    (hH : HoldsW UW 0 11 s₀ dbK (psW (S.dbls (svN.getD j 0)))) (hP : HoldsW UW 0 11 s₀ (svPre (j + 1)) (svVal S))
    {c : Prog isa} {Q : State → Prop}
    (k : ∀ s, PF s₀ s → HoldsW UW 0 11 s dbK (psW (S.dbls (svN.getD (j + 1) 0))) →
      HoldsW UW 0 11 s (svPre (j + 2)) (svVal S) → WP isa c s Q) :
    WP isa (.seq (dbls n).inlineAll (.seq (saveSt (32 * (svP.getD (j + 1) 0 - 32))).inlineAll c)) s₀ Q := by
  refine WP.seq (WP.mono (dbls_okF hn hn' (sl_of (by omega)) hc hd hk hH hP) fun s₁ ⟨F₁, H₁, P₁⟩ => ?_)
  rw [PS.dbls_add, ← he] at H₁
  exact WP.seq (WP.mono (save_ok hj F₁.ctx F₁.dc F₁.kk H₁ P₁) fun s ⟨F, H, P⟩ => k s (F₁.trans F) H P)

/-- The plane after its constants: from the state in `ST` (and the constants in `PS`), the states of `2^e` times
the first for `e` = 0, 1, 87, 174, 261, 348 saved, and for 435 left in `ST`. -/
def planeR : Prog isa :=
  .seq (saveSt 5536) <| .seq (dbls 1) <| .seq (saveSt 5888) <| .seq (dbls 86) <|
  .seq (saveSt 6240) <| .seq (dbls 87) <| .seq (saveSt 6592) <| .seq (dbls 87) <| .seq (saveSt 6944) <|
  .seq (dbls 87) <| .seq (saveSt 7296) <| dbls 87

theorem plane_eq : (plane : Prog isa) = .seq (.block setPS) planeR := rfl

theorem planeR_ok {S : PS p} {s₀ : State} (hc : Ctx parS s₀) (hd : DCtx zS s₀) (hk : KOk kFix s₀) (hH : HoldsW UW 0 11 s₀ dbK (psW S)) :
    WP isa planeR.inlineAll s₀ fun s => PF s₀ s ∧ HoldsW UW 0 11 s dbK (psW (S.dbls 435)) ∧
      HoldsW UW 0 11 s (svPre 6) (svVal S) := by
  show WP isa (.seq (saveSt (32 * (svP.getD 0 0 - 32))).inlineAll <| .seq (dbls 1).inlineAll <|
    .seq (saveSt (32 * (svP.getD 1 0 - 32))).inlineAll <| .seq (dbls 86).inlineAll <|
    .seq (saveSt (32 * (svP.getD 2 0 - 32))).inlineAll <| .seq (dbls 87).inlineAll <|
    .seq (saveSt (32 * (svP.getD 3 0 - 32))).inlineAll <| .seq (dbls 87).inlineAll <|
    .seq (saveSt (32 * (svP.getD 4 0 - 32))).inlineAll <| .seq (dbls 87).inlineAll <|
    .seq (saveSt (32 * (svP.getD 5 0 - 32))).inlineAll (dbls 87).inlineAll) s₀ _
  have hH0 : HoldsW UW 0 11 s₀ dbK (psW (S.dbls (svN.getD 0 0))) := hH
  refine WP.seq (WP.mono (save_ok (j := 0) (S := S) (by decide) hc hd hk hH0 holdsW_nil) fun s₂ ⟨F₂, H₂, P₂⟩ => ?_)
  refine WP.seq (WP.mono (dbls_okF (by decide) (by decide) (sl_of (j := 1) (by decide)) F₂.ctx F₂.dc F₂.kk H₂ P₂)
    fun s₃ ⟨F₃, H₃, P₃⟩ => ?_)
  refine WP.seq (WP.mono (save_ok (j := 1) (S := S) (by decide) F₃.ctx F₃.dc F₃.kk H₃ P₃) fun s₄ ⟨F₄, H₄, P₄⟩ => ?_)
  have G := F₂.trans (F₃.trans F₄)
  refine loopSave (j := 1) (by decide) (by decide) (by decide) rfl F₄.ctx F₄.dc F₄.kk H₄ P₄ fun s₅ F₅ H₅ P₅ => ?_
  refine loopSave (j := 2) (by decide) (by decide) (by decide) rfl F₅.ctx F₅.dc F₅.kk H₅ P₅ fun s₆ F₆ H₆ P₆ => ?_
  refine loopSave (j := 3) (by decide) (by decide) (by decide) rfl F₆.ctx F₆.dc F₆.kk H₆ P₆ fun s₇ F₇ H₇ P₇ => ?_
  refine loopSave (j := 4) (by decide) (by decide) (by decide) rfl F₇.ctx F₇.dc F₇.kk H₇ P₇ fun s₈ F₈ H₈ P₈ => ?_
  refine WP.mono (dbls_okF (by decide) (by decide) (sl_of (j := 6) (by decide)) F₈.ctx F₈.dc F₈.kk H₈ P₈)
    fun s ⟨F, H, P⟩ => ⟨G.trans (F₅.trans (F₆.trans (F₇.trans (F₈.trans F)))), ?_, P⟩
  rw [PS.dbls_add] at H
  exact H

end Plane


/-! ## The entry: the plane's first state from `P` -/

section Entry
open VG.Proof.Fe48.X86_64.P384Plane (PS entPS)

/-- What the entry writes: the products' own part, the state's slot and the slots after `PS`. -/
def zE : List (Nat × Nat) := [(4736, 800), (4032, 352), (7648, 3520)]

noncomputable def parE : Par := { parW with zs := zE }

theorem parE_sub : SubZ zE zK := by decide

theorem prodsE : ProdsW parE p 11 11 UW Ya Yb Yc Yo zK (.block carA) mlW := prodsW parE_sub

theorem parL_E : ParL parE := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

def eK : List EntS := [⟨136, 0, 16777216, 0⟩, ⟨136, 1, 16777216, 0⟩, ⟨136, 2, 16777216, 0⟩, ⟨136, 3, 16777216, 0⟩, ⟨147, 0, 16777216, -16777215⟩, ⟨147, 1, 134217728, -134217727⟩, ⟨147, 2, 1073741824, -1073741823⟩, ⟨147, 3, 11883862, 0⟩]

def eL : List BlkW := [
  .loop [⟨271, 0, [⟨0, 1, false⟩]⟩, ⟨271, 1, [⟨1, 2, false⟩]⟩, ⟨271, 2, [⟨3, 1, false⟩]⟩, ⟨271, 3, []⟩, ⟨147, 0, [⟨4, 1, false⟩]⟩, ⟨147, 1, [⟨5, 1, false⟩]⟩, ⟨147, 2, [⟨6, 1, false⟩]⟩, ⟨147, 3, [⟨7, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [136] [⟨271, [[⟨0, 0, 1, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 3, 1, false⟩], []]⟩]) (LanesK.loopM7 0 0 0 [136] [⟨271, [[⟨0, 0, 1, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 3, 1, false⟩], []]⟩])
    (LanesK.loopBody 0 0 0 [136] [⟨271, [[⟨0, 0, 1, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 3, 1, false⟩], []]⟩]),
  .loop [⟨282, 0, [⟨0, 1, false⟩, ⟨2, 1, true⟩, ⟨4, 2, false⟩]⟩, ⟨282, 1, [⟨1, 1, false⟩]⟩, ⟨282, 2, []⟩, ⟨282, 3, []⟩, ⟨293, 0, [⟨0, 3, false⟩, ⟨2, 3, false⟩]⟩, ⟨293, 1, [⟨1, 1, false⟩]⟩, ⟨293, 2, []⟩, ⟨293, 3, []⟩, ⟨271, 0, [⟨0, 1, false⟩]⟩, ⟨271, 1, [⟨1, 1, false⟩]⟩, ⟨271, 2, [⟨2, 1, false⟩]⟩, ⟨271, 3, [⟨3, 1, false⟩]⟩, ⟨147, 0, [⟨4, 1, false⟩]⟩, ⟨147, 1, [⟨5, 1, false⟩]⟩, ⟨147, 2, [⟨6, 1, false⟩]⟩, ⟨147, 3, [⟨7, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [271, 147] [⟨282, [[⟨0, 0, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, false⟩], [], []]⟩,
    ⟨293, [[⟨0, 0, 3, false⟩, ⟨0, 2, 3, false⟩], [⟨0, 1, 1, false⟩], [], []]⟩]) (LanesK.loopM7 0 0 0 [271, 147] [⟨282, [[⟨0, 0, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, false⟩], [], []]⟩,
    ⟨293, [[⟨0, 0, 3, false⟩, ⟨0, 2, 3, false⟩], [⟨0, 1, 1, false⟩], [], []]⟩])
    (LanesK.loopBody 0 0 0 [271, 147] [⟨282, [[⟨0, 0, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, false⟩], [], []]⟩,
    ⟨293, [[⟨0, 0, 3, false⟩, ⟨0, 2, 3, false⟩], [⟨0, 1, 1, false⟩], [], []]⟩]),
  .lin [⟨282, 0, [⟨0, 1, false⟩]⟩, ⟨282, 1, [⟨1, 1, false⟩]⟩, ⟨282, 2, [⟨2, 1, false⟩]⟩, ⟨282, 3, [⟨3, 1, false⟩]⟩, ⟨293, 0, [⟨4, 1, false⟩]⟩, ⟨293, 1, [⟨5, 1, false⟩]⟩, ⟨293, 2, [⟨6, 1, false⟩]⟩, ⟨293, 3, [⟨7, 1, false⟩]⟩, ⟨271, 0, [⟨8, 1, false⟩]⟩, ⟨271, 1, [⟨9, 1, false⟩]⟩, ⟨271, 2, [⟨10, 1, false⟩]⟩, ⟨271, 3, [⟨11, 1, false⟩]⟩, ⟨147, 0, [⟨12, 1, false⟩]⟩, ⟨147, 1, [⟨13, 1, false⟩]⟩, ⟨147, 2, [⟨14, 1, false⟩]⟩, ⟨147, 3, [⟨15, 1, false⟩]⟩] 16 16 [],
  .prod (.mul true true) 8000 8352 8000,
  .loop [⟨304, 0, [⟨0, 1, false⟩]⟩, ⟨304, 1, [⟨4, 1, false⟩]⟩, ⟨304, 2, [⟨1, 1, false⟩]⟩, ⟨304, 3, []⟩, ⟨315, 0, [⟨0, 1, false⟩]⟩, ⟨315, 1, [⟨1, 1, false⟩]⟩, ⟨315, 2, [⟨1, 1, false⟩]⟩, ⟨315, 3, []⟩, ⟨282, 0, [⟨0, 1, false⟩]⟩, ⟨282, 1, [⟨1, 1, false⟩]⟩, ⟨282, 2, [⟨2, 1, false⟩]⟩, ⟨282, 3, [⟨3, 1, false⟩]⟩, ⟨271, 0, [⟨4, 1, false⟩]⟩, ⟨271, 1, [⟨5, 1, false⟩]⟩, ⟨271, 2, [⟨6, 1, false⟩]⟩, ⟨271, 3, [⟨7, 1, false⟩]⟩, ⟨147, 0, [⟨8, 1, false⟩]⟩, ⟨147, 1, [⟨9, 1, false⟩]⟩, ⟨147, 2, [⟨10, 1, false⟩]⟩, ⟨147, 3, [⟨11, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [282, 271] [⟨304, [[⟨0, 0, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩,
    ⟨315, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩]) (LanesK.loopM7 0 0 0 [282, 271] [⟨304, [[⟨0, 0, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩,
    ⟨315, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩])
    (LanesK.loopBody 0 0 0 [282, 271] [⟨304, [[⟨0, 0, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩,
    ⟨315, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩]),
  .lin [⟨304, 0, [⟨0, 1, false⟩]⟩, ⟨304, 1, [⟨1, 1, false⟩]⟩, ⟨304, 2, [⟨2, 1, false⟩]⟩, ⟨304, 3, [⟨3, 1, false⟩]⟩, ⟨315, 0, [⟨4, 1, false⟩]⟩, ⟨315, 1, [⟨5, 1, false⟩]⟩, ⟨315, 2, [⟨6, 1, false⟩]⟩, ⟨315, 3, [⟨7, 1, false⟩]⟩, ⟨282, 0, [⟨8, 1, false⟩]⟩, ⟨282, 1, [⟨9, 1, false⟩]⟩, ⟨282, 2, [⟨10, 1, false⟩]⟩, ⟨282, 3, [⟨11, 1, false⟩]⟩, ⟨271, 0, [⟨12, 1, false⟩]⟩, ⟨271, 1, [⟨13, 1, false⟩]⟩, ⟨271, 2, [⟨14, 1, false⟩]⟩, ⟨271, 3, [⟨15, 1, false⟩]⟩, ⟨147, 0, [⟨16, 1, false⟩]⟩, ⟨147, 1, [⟨17, 1, false⟩]⟩, ⟨147, 2, [⟨18, 1, false⟩]⟩, ⟨147, 3, [⟨19, 1, false⟩]⟩] 16 16 [],
  .prod (.mul false false) 8704 9056 8704,
  .loop [⟨326, 0, [⟨1, 3, false⟩, ⟨0, 1, true⟩, ⟨12, 2, false⟩]⟩, ⟨326, 1, [⟨4, 1, false⟩]⟩, ⟨326, 2, []⟩, ⟨326, 3, []⟩, ⟨337, 0, [⟨1, 3, false⟩, ⟨0, 1, true⟩, ⟨12, 2, false⟩]⟩, ⟨337, 1, [⟨1, 3, false⟩, ⟨0, 1, true⟩, ⟨12, 2, false⟩]⟩, ⟨337, 2, []⟩, ⟨337, 3, []⟩, ⟨304, 0, [⟨0, 1, false⟩]⟩, ⟨304, 1, [⟨1, 1, false⟩]⟩, ⟨304, 2, [⟨2, 1, false⟩]⟩, ⟨304, 3, [⟨3, 1, false⟩]⟩, ⟨271, 0, [⟨8, 1, false⟩]⟩, ⟨271, 1, [⟨9, 1, false⟩]⟩, ⟨271, 2, [⟨10, 1, false⟩]⟩, ⟨271, 3, [⟨11, 1, false⟩]⟩, ⟨147, 0, [⟨12, 1, false⟩]⟩, ⟨147, 1, [⟨13, 1, false⟩]⟩, ⟨147, 2, [⟨14, 1, false⟩]⟩, ⟨147, 3, [⟨15, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [304, 147, 282] [⟨326, [[⟨0, 1, 3, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨2, 0, 1, false⟩], [], []]⟩,
    ⟨337, [[⟨0, 1, 3, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 3, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [], []]⟩]) (LanesK.loopM7 0 0 0 [304, 147, 282] [⟨326, [[⟨0, 1, 3, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨2, 0, 1, false⟩], [], []]⟩,
    ⟨337, [[⟨0, 1, 3, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 3, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [], []]⟩])
    (LanesK.loopBody 0 0 0 [304, 147, 282] [⟨326, [[⟨0, 1, 3, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨2, 0, 1, false⟩], [], []]⟩,
    ⟨337, [[⟨0, 1, 3, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 3, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [], []]⟩]),
  .lin [⟨326, 0, [⟨0, 1, false⟩]⟩, ⟨326, 1, [⟨1, 1, false⟩]⟩, ⟨326, 2, [⟨2, 1, false⟩]⟩, ⟨326, 3, [⟨3, 1, false⟩]⟩, ⟨337, 0, [⟨4, 1, false⟩]⟩, ⟨337, 1, [⟨5, 1, false⟩]⟩, ⟨337, 2, [⟨6, 1, false⟩]⟩, ⟨337, 3, [⟨7, 1, false⟩]⟩, ⟨304, 0, [⟨8, 1, false⟩]⟩, ⟨304, 1, [⟨9, 1, false⟩]⟩, ⟨304, 2, [⟨10, 1, false⟩]⟩, ⟨304, 3, [⟨11, 1, false⟩]⟩, ⟨271, 0, [⟨12, 1, false⟩]⟩, ⟨271, 1, [⟨13, 1, false⟩]⟩, ⟨271, 2, [⟨14, 1, false⟩]⟩, ⟨271, 3, [⟨15, 1, false⟩]⟩, ⟨147, 0, [⟨16, 1, false⟩]⟩, ⟨147, 1, [⟨17, 1, false⟩]⟩, ⟨147, 2, [⟨18, 1, false⟩]⟩, ⟨147, 3, [⟨19, 1, false⟩]⟩] 16 16 [],
  .prod (.mul true true) 9408 9760 9408,
  .loop [⟨348, 0, [⟨0, 1, false⟩]⟩, ⟨348, 1, [⟨9, 1, false⟩]⟩, ⟨348, 2, [⟨1, 2, false⟩, ⟨6, 1, true⟩, ⟨12, 2, false⟩]⟩, ⟨348, 3, [⟨1, 2, false⟩]⟩, ⟨359, 0, [⟨5, 3, false⟩, ⟨4, 1, true⟩, ⟨12, 2, false⟩]⟩, ⟨359, 1, [⟨1, 2, false⟩, ⟨6, 1, true⟩, ⟨12, 2, false⟩]⟩, ⟨359, 2, [⟨1, 2, false⟩, ⟨6, 1, true⟩, ⟨12, 2, false⟩]⟩, ⟨359, 3, [⟨1, 2, false⟩, ⟨6, 1, true⟩, ⟨12, 2, false⟩]⟩, ⟨147, 0, [⟨12, 1, false⟩]⟩, ⟨147, 1, [⟨13, 1, false⟩]⟩, ⟨147, 2, [⟨14, 1, false⟩]⟩, ⟨147, 3, [⟨15, 1, false⟩]⟩] (LanesK.loopM6 0 0 0 [326, 271, 304, 147] [⟨348, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩]]⟩,
    ⟨359, [[⟨2, 1, 3, false⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩]) (LanesK.loopM7 0 0 0 [326, 271, 304, 147] [⟨348, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩]]⟩,
    ⟨359, [[⟨2, 1, 3, false⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩])
    (LanesK.loopBody 0 0 0 [326, 271, 304, 147] [⟨348, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩]]⟩,
    ⟨359, [[⟨2, 1, 3, false⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩]),
  .lin [⟨348, 0, [⟨0, 1, false⟩]⟩, ⟨348, 1, [⟨1, 1, false⟩]⟩, ⟨348, 2, [⟨2, 1, false⟩]⟩, ⟨348, 3, [⟨3, 1, false⟩]⟩, ⟨359, 0, [⟨4, 1, false⟩]⟩, ⟨359, 1, [⟨5, 1, false⟩]⟩, ⟨359, 2, [⟨6, 1, false⟩]⟩, ⟨359, 3, [⟨7, 1, false⟩]⟩, ⟨147, 0, [⟨8, 1, false⟩]⟩, ⟨147, 1, [⟨9, 1, false⟩]⟩, ⟨147, 2, [⟨10, 1, false⟩]⟩, ⟨147, 3, [⟨11, 1, false⟩]⟩] 16 16 [],
  .prod (.mul true true) 10112 10464 10112,
  .loop [⟨370, 0, [⟨0, 1, false⟩]⟩, ⟨370, 1, [⟨1, 1, false⟩]⟩, ⟨370, 2, [⟨2, 1, false⟩]⟩, ⟨370, 3, [⟨3, 1, false⟩, ⟨2, 1, true⟩, ⟨4, 2, false⟩]⟩] (LanesK.loopM6 0 0 0 [348, 147] [⟨370, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 2, false⟩]]⟩]) (LanesK.loopM7 0 0 0 [348, 147] [⟨370, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 2, false⟩]]⟩])
    (LanesK.loopBody 0 0 0 [348, 147] [⟨370, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 2, false⟩]]⟩]),
  .lin [⟨370, 0, [⟨0, 1, false⟩]⟩, ⟨370, 1, [⟨1, 1, false⟩]⟩, ⟨370, 2, [⟨2, 1, false⟩]⟩, ⟨370, 3, [⟨3, 1, false⟩]⟩] 16 16 [],
  .prod .car 10816 0 4032]

def eK1 : List EntS := [⟨158, 0, 16777217, 0⟩, ⟨158, 1, 16777217, 0⟩, ⟨158, 2, 16777217, 0⟩, ⟨158, 3, 16777217, 0⟩]

theorem e_eq : (steps entSteps).inlineAll = seqCW (.block carA) mlW eL := by kernel_rfl

theorem e_run : RunW parE Ya Yb Yc Yo (2 ^ 39 - 1) zK eK eL eK1 := by decide +kernel

/-- The entry's inputs: `(x, y, 0, 1)` in the slot `IN`, and the constants (the biases, which are 0, and `c`). -/
def eV {m : Nat} [NeZero m] (x y c : Fin m) (i : Nat) : Fin m := [x, y, 0, 1, 0, 0, 0, c].getD i 0

theorem eXC {m : Nat} [NeZero m] (x y c : Fin m) : ∀ i < 4, seqX (eV x y c) (eL.flatMap BlkW.blks) i = psV (entPS x y) i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  all_goals simp only [eL, List.flatMap_cons, List.flatMap_nil, BlkW.blks, PK.blks, List.append_nil, List.cons_append,
      List.nil_append, seqX, Blk.val, outX, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, psV, entPS, eV,
      Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1,
      Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

/-- The entry. -/
theorem entC_ok {x y c : Fin p} {s₀ : State} (hc : Ctx parE s₀) (hk : KOk kFix s₀) (hH : HoldsW UW 0 11 s₀ eK (eV x y c)) :
    WP isa (steps entSteps).inlineAll s₀ fun s => VsL parE s₀ s ∧ Ctx parE s ∧ KOk kFix s ∧
      HoldsW UW 0 11 s eK1 (psV (entPS x y)) := by
  rw [e_eq]
  exact run_okW parL_E hX39 (by decide) prodsE e_run hc hk hH fun i hi => eXC x y c i hi

end Entry

end VG.Proof.Fe48.X86_64.P521C6
