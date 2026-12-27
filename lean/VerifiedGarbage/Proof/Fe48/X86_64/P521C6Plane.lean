module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521W
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Plane
public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Fe48.X86_64.LinLoop
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.X25519.X86_64.Iter
import VerifiedGarbage.Proof.Fe48.X86_64.FldWFast
-- separate module: the plane doubling's kernel checks, which a change to the window's other proofs should not repeat

/-!
# P-521 on x86-64 with AVX512_IFMA: the six-base comb's plane

A doubling in the slope plane (`P521C6.dblCode`) is a program of checked blocks (`dbl_run`) whose values are
`P384Plane.PS.dbl` of the state's (`dblX`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W
open VG.Impl.Fe48.X86_64.P521C6 VG.Impl.Fe48.X86_64.P521K VG.Impl.Fe48.X86_64
open VG.Proof.Fe48.X86_64.P384Plane (psV)
open VG.Spec.P521 (p)

/-- What a doubling writes: the products' own part and the state's slot. -/
def zD : List (Nat × Nat) := [(4736, 800), (4032, 352)]

noncomputable def parD : Par := { parW with zs := zD }

theorem parD_sub : SubZ zD zK := by decide

theorem prodsD : ProdsW parD p 11 11 UW Ya Yb Yc Yo zK (.block carA) mlW := prodsW parD_sub

theorem parL_D : ParL parD := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

/-- The state's lanes `(s, η, t, H)` in the slot `ST`, and the plane's constants `(3 p, 0, 2 p, 0)` in the slot
`PS`. -/
def dbK : List EntS := [⟨158, 0, 16777217, 0⟩, ⟨158, 1, 16777217, 0⟩, ⟨158, 2, 16777217, 0⟩, ⟨158, 3, 16777217, 0⟩,
  ⟨271, 0, 50331648, -50331647⟩, ⟨271, 1, 0, 0⟩, ⟨271, 2, 33554432, -33554431⟩, ⟨271, 3, 0, 0⟩]

def dO1 : List Out := [⟨0, 0, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩, ⟨4, 1, false⟩]⟩,
  ⟨0, 1, [⟨0, 1, false⟩, ⟨5, 1, false⟩]⟩, ⟨0, 2, [⟨3, 1, false⟩, ⟨0, 1, true⟩, ⟨6, 1, false⟩]⟩,
  ⟨0, 3, [⟨2, 1, false⟩, ⟨7, 1, false⟩]⟩,
  ⟨158, 0, [⟨0, 1, false⟩]⟩, ⟨158, 1, [⟨1, 1, false⟩]⟩, ⟨158, 2, [⟨2, 1, false⟩]⟩, ⟨158, 3, [⟨3, 1, false⟩]⟩,
  ⟨271, 0, [⟨4, 1, false⟩]⟩, ⟨271, 1, [⟨5, 1, false⟩]⟩, ⟨271, 2, [⟨6, 1, false⟩]⟩, ⟨271, 3, [⟨7, 1, false⟩]⟩]

def dO2 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩,
  ⟨11, 0, [⟨0, 1, false⟩]⟩, ⟨11, 1, [⟨0, 1, false⟩]⟩, ⟨11, 2, [⟨2, 1, false⟩]⟩, ⟨11, 3, [⟨3, 1, false⟩]⟩,
  ⟨158, 0, [⟨4, 1, false⟩]⟩, ⟨158, 1, [⟨5, 1, false⟩]⟩, ⟨158, 2, [⟨6, 1, false⟩]⟩, ⟨158, 3, [⟨7, 1, false⟩]⟩,
  ⟨271, 0, [⟨8, 1, false⟩]⟩, ⟨271, 1, [⟨9, 1, false⟩]⟩, ⟨271, 2, [⟨10, 1, false⟩]⟩, ⟨271, 3, [⟨11, 1, false⟩]⟩]

def dO3 : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨5, 1, false⟩]⟩,
  ⟨0, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨10, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩,
  ⟨11, 0, [⟨1, 1, false⟩]⟩, ⟨11, 1, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨10, 1, false⟩]⟩,
  ⟨11, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨10, 1, false⟩]⟩, ⟨11, 3, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨10, 1, false⟩]⟩,
  ⟨158, 0, [⟨4, 1, false⟩]⟩, ⟨158, 1, [⟨5, 1, false⟩]⟩, ⟨158, 2, [⟨6, 1, false⟩]⟩, ⟨158, 3, [⟨7, 1, false⟩]⟩,
  ⟨271, 0, [⟨8, 1, false⟩]⟩, ⟨271, 1, [⟨9, 1, false⟩]⟩, ⟨271, 2, [⟨10, 1, false⟩]⟩, ⟨271, 3, [⟨11, 1, false⟩]⟩]

def dO4 : List Out := [⟨158, 0, [⟨0, 1, false⟩]⟩, ⟨158, 1, [⟨1, 1, false⟩]⟩, ⟨158, 2, [⟨2, 1, false⟩]⟩,
  ⟨158, 3, [⟨3, 1, false⟩]⟩,
  ⟨271, 0, [⟨8, 1, false⟩]⟩, ⟨271, 1, [⟨9, 1, false⟩]⟩, ⟨271, 2, [⟨10, 1, false⟩]⟩, ⟨271, 3, [⟨11, 1, false⟩]⟩]

def dblL : List BlkW :=
  [.lin dO1 5 16 r1, .prod .car 0 0 0, .lin dO2 16 16 perm1, .prod (.mul false false) 0 0 0, .lin dO3 16 16 r2,
   .prod (.mul true false) 0 0 0, .lin dO4 16 16 stSt]

theorem dbl_run : RunW parD Ya Yb Yc Yo (2 ^ 39 - 1) zK dbK dblL dbK :=
  .of_fast (by decide) (by decide +kernel)

theorem dblCode_eq : dblP.inlineAll = seqCW (.block carA) mlW dblL := by kernel_rfl


open VG.Proof.Fe48.X86_64.P384Plane (PS PS.dbl) in
/-- A doubling's values. -/
theorem dblX {m : Nat} [NeZero m] (S : PS m) : ∀ i < 8, seqX (psV S) (dblL.flatMap BlkW.blks) i = psV S.dbl i := by
  intro i hi
  obtain ⟨s, eta, t, H⟩ := S
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [dblL, List.flatMap_cons, List.flatMap_nil, BlkW.blks, PK.blks, List.append_nil, List.cons_append,
      List.nil_append, seqX, Blk.val, outX, dO1, dO2, dO3, dO4, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, psV,
      PS.dbl, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1,
      Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

open VG.Proof.Fe48.X86_64.P384Plane (PS PS.dbl) in
/-- One doubling. -/
theorem dbl_ok {S : PS p} {s₀ : State} (hc : Ctx parD s₀) (hk : KOk kFix s₀) (hH : HoldsW UW 0 11 s₀ dbK (psV S)) :
    WP isa dblP.inlineAll s₀ fun s => VsL parD s₀ s ∧ Ctx parD s ∧ KOk kFix s ∧ HoldsW UW 0 11 s dbK (psV S.dbl) := by
  rw [dblCode_eq]
  exact run_okW parL_D hX39 (by decide) prodsD dbl_run hc hk hH fun i hi => dblX S i hi


/-! ## The plane's phase -/

section Plane
open VG.Proof.Weierstrass (Unch)
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono movRbx_ok)
open VG.Proof.Weierstrass.X86_64 (countLoop_ok decRbx_ok testRbx_ok)
open VG.Proof.Fe48.X86_64.P384Plane (PS PS.dbl PS.dbls PS.dbls_add idOuts outX_idOuts aO outX_aO decTest_ok cat)

/-- What the phase writes: the doublings', the saved states' slots and the plane's constants. -/
def zS : List (Nat × Nat) := [(4736, 800), (4032, 352), (5536, 2112), (7648, 352)]

noncomputable def parS : Par := { parW with zs := zS }

theorem parS_sub : SubZ zS zK := by decide

theorem prodsS : ProdsW parS p 11 11 UW Ya Yb Yc Yo zK (.block carA) mlW := prodsW parS_sub

theorem parL_S : ParL parS := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

theorem ctxD_of {s : State} (hc : Ctx parS s) : Ctx parD s := Ctx.zs (P := parS) (zs := zD) (by decide) (by decide) hc

theorem vsS_of {s₀ s : State} (h : VsL parD s₀ s) : VsL parS s₀ s := VsL.mono (P := parS) (zs := zD) (by decide) h

/-- One doubling, keeping other elements in slots. -/
theorem dbl_okF {S : PS p} {s₀ : State} {Sv : List EntS} (hS : ∀ a ∈ Sv, Slot 0 11 zD a.ent) {sv : Nat → Fin p}
    (hc : Ctx parS s₀) (hk : KOk kFix s₀) (hH : HoldsW UW 0 11 s₀ dbK (psV S)) (hV : HoldsW UW 0 11 s₀ Sv sv) :
    WP isa dblP.inlineAll s₀ fun s => VsL parS s₀ s ∧ Ctx parS s ∧ KOk kFix s ∧ HoldsW UW 0 11 s dbK (psV S.dbl) ∧
      HoldsW UW 0 11 s Sv sv :=
  WP.mono (dbl_ok (ctxD_of hc) hk hH) fun _ ⟨v, _, k, H⟩ =>
    ⟨vsS_of v, Ctx.vsL parL_S hc (vsS_of v), k, H, HoldsW.keepL (P := parW) (zs := zD) v hS hV⟩

/-- What the phase keeps: the context, the memory outside `zS`, and every general register but the scratch ones and
`rbx`. -/
structure PF (s₀ s : State) : Prop where
  ctx : Ctx parS s
  kk : KOk kFix s
  mem : Unch (s₀.gpr .rdi) zS s₀.mem s.mem
  gpr : ∀ r, scr r = false → r ≠ .rbx → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem PF.trans {s₀ s₁ s₂ : State} (h : PF s₀ s₁) (h' : PF s₁ s₂) : PF s₀ s₂ := by
  have hd : s₁.gpr .rdi = s₀.gpr .rdi := h.gpr _ rfl (by decide)
  refine ⟨h'.ctx, h'.kk, fun x hx => ?_, fun r hs hr => by rw [h'.gpr r hs hr, h.gpr r hs hr], by rw [h'.rd, h.rd],
    by rw [h'.wr, h.wr]⟩
  rw [h'.mem x (by rw [hd]; exact hx), h.mem x hx]

theorem PF.of_vs {s₀ s : State} (hc : Ctx parS s₀) (hk : KOk kFix s) (v : VsL parS s₀ s) : PF s₀ s :=
  ⟨Ctx.vsL parL_S hc v, hk, v.mem, fun r h _ => v.gpr r h, v.rd, v.wr⟩

/-- Scalar code that keeps all but `rbx` keeps the context. -/
theorem ctx_keeps {s t : State} (hc : Ctx parS s) (k : Keeps [.rbx] s t) : Ctx parS t :=
  ctx_of_cst (fun _ => rfl) hc (k.1 _ (by decide)) (k.1 _ (by decide)) k.2.2.1 k.2.2.2 fun _ _ => by rw [k.2.1]

/-- `n` doublings, keeping other elements in slots. -/
theorem dblLoop_ok {n : Nat} (hn : 1 ≤ n) (hn' : n < 2 ^ 31) {S : PS p} {s₀ : State} {Sv : List EntS}
    (hS : ∀ a ∈ Sv, Slot 0 11 zD a.ent) {sv : Nat → Fin p} (hc : Ctx parS s₀) (hk : KOk kFix s₀)
    (hH : HoldsW UW 0 11 s₀ dbK (psV S)) (hV : HoldsW UW 0 11 s₀ Sv sv) :
    WP isa (dblLoop n).inlineAll s₀ fun s => PF s₀ s ∧ HoldsW UW 0 11 s dbK (psV (S.dbls n)) ∧
      HoldsW UW 0 11 s Sv sv := by
  show WP isa (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 n))])
    (.loop (.seq dblP.inlineAll (.block [.alu .sub .rbx (.imm 1), .alu .test .rbx (.reg .rbx)])) .ne)) s₀ _
  refine WP.seq (WP.mono (WP.kregAlu rfl (vk rfl (movRbx_ok s₀ _))) fun s₁ ⟨⟨⟨hb₁, k₁⟩, v₁⟩, kr₁⟩ => ?_)
  let Inv (j : Nat) (s : State) : Prop :=
    PF s₀ s ∧ HoldsW UW 0 11 s dbK (psV (S.dbls (n - j))) ∧ HoldsW UW 0 11 s Sv sv ∧ s.gpr .rbx = BitVec.ofNat 64 j
  refine countLoop_ok (Inv := Inv) (fun j s hj hjn ⟨L, H, V, hb⟩ => ?_) (fun s ⟨L, H, V, _⟩ => ⟨L, H, V⟩) hn ?_
  · refine WP.seq (WP.mono (dbl_okF hS L.ctx L.kk H V) fun s' ⟨v', c', k', H', V'⟩ => ?_)
    have hb' : s'.gpr .rbx = BitVec.ofNat 64 j := by rw [v'.gpr _ rfl]; exact hb
    have hk : ∀ {t : State}, Keeps [.rbx] s' t → t.kreg = s'.kreg → PF s' t := fun k kr =>
      ⟨ctx_keeps c' k, KOk.kreg k' kr, fun x _ => by rw [k.2.1], fun r _ hr => k.1 r (by simpa using hr), k.2.2.1, k.2.2.2⟩
    refine WP.mono (WP.kregAlu rfl (decTest_ok s' hj (by omega) hb')) fun t ⟨⟨⟨hbt, hz, k⟩, vt⟩, kr⟩ =>
      ⟨⟨L.trans ((PF.of_vs L.ctx k' v').trans (hk k kr)), ?_, holdsW_vk vt k.2.1 (k.1 _ (by decide)) V', hbt⟩, hz⟩
    rw [show n - (j - 1) = (n - j) + 1 by omega]
    exact holdsW_vk vt k.2.1 (k.1 _ (by decide)) H'
  · refine ⟨⟨ctx_keeps hc k₁, KOk.kreg hk kr₁, fun x _ => by rw [k₁.2.1], fun r _ hr => k₁.1 r (by simpa using hr), k₁.2.2.1,
      k₁.2.2.2⟩, ?_, holdsW_vk v₁ k₁.2.1 (k₁.1 _ (by decide)) hV, ?_⟩
    · rw [Nat.sub_self]; exact holdsW_vk v₁ k₁.2.1 (k₁.1 _ (by decide)) hH
    · rw [hb₁]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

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

theorem sv_slot : ∀ a ∈ svPre 6, Slot 0 11 zD a.ent := by decide +kernel

theorem svK_len (q : Nat) : (svK q).length = 4 := by simp [svK]

theorem dbK_length : dbK.length = 8 := rfl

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

theorem sl_of {j : Nat} (hj : j ≤ 6) : ∀ a ∈ svPre j, Slot 0 11 zD a.ent := fun a ha => sv_slot a (svPre_sub hj a ha)

theorem holdsW_cat {s : State} {K K' : List EntS} {x y : Nat → Fin p} (h : HoldsW UW 0 11 s K x)
    (h' : HoldsW UW 0 11 s K' y) : HoldsW UW 0 11 s (K ++ K') (cat K.length x y) := h.mk h'

theorem holdsW_uncat {s : State} {K K' : List EntS} {x y : Nat → Fin p}
    (h : HoldsW UW 0 11 s (K ++ K') (cat K.length x y)) : HoldsW UW 0 11 s K x ∧ HoldsW UW 0 11 s K' y := by
  obtain ⟨h1, h2⟩ := h.app
  exact ⟨h1.congr fun i hi => by simp only [cat, hi, ↓reduceIte], h2.congr fun i _ => by
    simp only [cat, show ¬(K.length + i < K.length) by omega, ↓reduceIte, Nat.add_sub_cancel_left]⟩

theorem holdsW_nil {s : State} {x : Nat → Fin p} : HoldsW UW 0 11 s [] x := fun _ h => absurd h (Nat.not_lt_zero _)

/-- The `j`-th save, after the states before it. -/
theorem save_ok {j : Nat} (hj : j < 6) {S : PS p} {s₀ : State} (hc : Ctx parS s₀) (hk : KOk kFix s₀)
    (hH : HoldsW UW 0 11 s₀ dbK (psV (S.dbls (svN.getD j 0)))) (hP : HoldsW UW 0 11 s₀ (svPre j) (svVal S)) :
    WP isa (saveSt (32 * (svP.getD j 0 - 32))).inlineAll s₀ fun s => PF s₀ s ∧
      HoldsW UW 0 11 s dbK (psV (S.dbls (svN.getD j 0))) ∧ HoldsW UW 0 11 s (svPre (j + 1)) (svVal S) := by
  have hq : 32 * (svP.getD j 0 - 32) / 32 + 32 = svP.getD j 0 := by
    have : 32 ≤ svP.getD j 0 := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    omega
  rw [save_eq _ (svPre j), hq]
  have hA := holdsW_cat hH hP
  rw [dbK_length] at hA
  have hl := svK_len (svP.getD j 0)
  refine WP.mono (run_okW parL_S hX39 (by decide) prodsS (sv_run j hj) hc hk hA
    (y := cat (dbK ++ svPre j).length (cat 8 (psV (S.dbls (svN.getD j 0))) (svVal S)) (psV (S.dbls (svN.getD j 0))))
    fun i hi => ?_) fun s ⟨v, c, k, H⟩ => ⟨PF.of_vs hc k v, ?_⟩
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
      simp only [cat, show i - L < 8 by omega, ↓reduceIte]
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
    (he : svN.getD (j + 1) 0 = svN.getD j 0 + n) {S : PS p} {s₀ : State} (hc : Ctx parS s₀) (hk : KOk kFix s₀)
    (hH : HoldsW UW 0 11 s₀ dbK (psV (S.dbls (svN.getD j 0)))) (hP : HoldsW UW 0 11 s₀ (svPre (j + 1)) (svVal S))
    {c : Prog isa} {Q : State → Prop}
    (k : ∀ s, PF s₀ s → HoldsW UW 0 11 s dbK (psV (S.dbls (svN.getD (j + 1) 0))) →
      HoldsW UW 0 11 s (svPre (j + 2)) (svVal S) → WP isa c s Q) :
    WP isa (.seq (dblLoop n).inlineAll (.seq (saveSt (32 * (svP.getD (j + 1) 0 - 32))).inlineAll c)) s₀ Q := by
  refine WP.seq (WP.mono (dblLoop_ok hn hn' (sl_of (by omega)) hc hk hH hP) fun s₁ ⟨F₁, H₁, P₁⟩ => ?_)
  rw [PS.dbls_add, ← he] at H₁
  exact WP.seq (WP.mono (save_ok hj F₁.ctx F₁.kk H₁ P₁) fun s ⟨F, H, P⟩ => k s (F₁.trans F) H P)

/-- The plane after its constants: from the state in `ST` (and the constants in `PS`), the states of `2^e` times
the first for `e` = 0, 1, 87, 174, 261, 348 saved, and for 435 left in `ST`. -/
def planeR : Prog isa :=
  .seq (saveSt 5536) <| .seq dblP <| .seq (saveSt 5888) <| .seq (dblLoop 86) <|
  .seq (saveSt 6240) <| .seq (dblLoop 87) <| .seq (saveSt 6592) <| .seq (dblLoop 87) <| .seq (saveSt 6944) <|
  .seq (dblLoop 87) <| .seq (saveSt 7296) <| dblLoop 87

theorem plane_eq : (plane : Prog isa) = .seq (.block setPS) planeR := rfl

theorem planeR_ok {S : PS p} {s₀ : State} (hc : Ctx parS s₀) (hk : KOk kFix s₀) (hH : HoldsW UW 0 11 s₀ dbK (psV S)) :
    WP isa planeR.inlineAll s₀ fun s => PF s₀ s ∧ HoldsW UW 0 11 s dbK (psV (S.dbls 435)) ∧
      HoldsW UW 0 11 s (svPre 6) (svVal S) := by
  show WP isa (.seq (saveSt (32 * (svP.getD 0 0 - 32))).inlineAll <| .seq dblP.inlineAll <|
    .seq (saveSt (32 * (svP.getD 1 0 - 32))).inlineAll <| .seq (dblLoop 86).inlineAll <|
    .seq (saveSt (32 * (svP.getD 2 0 - 32))).inlineAll <| .seq (dblLoop 87).inlineAll <|
    .seq (saveSt (32 * (svP.getD 3 0 - 32))).inlineAll <| .seq (dblLoop 87).inlineAll <|
    .seq (saveSt (32 * (svP.getD 4 0 - 32))).inlineAll <| .seq (dblLoop 87).inlineAll <|
    .seq (saveSt (32 * (svP.getD 5 0 - 32))).inlineAll (dblLoop 87).inlineAll) s₀ _
  have hH0 : HoldsW UW 0 11 s₀ dbK (psV (S.dbls (svN.getD 0 0))) := hH
  refine WP.seq (WP.mono (save_ok (j := 0) (S := S) (by decide) hc hk hH0 holdsW_nil) fun s₂ ⟨F₂, H₂, P₂⟩ => ?_)
  refine WP.seq (WP.mono (dbl_okF (sl_of (j := 1) (by decide)) F₂.ctx F₂.kk H₂ P₂)
    fun s₃ ⟨v₃, c₃, k₃, H₃, P₃⟩ => ?_)
  have F₃ := PF.of_vs F₂.ctx k₃ v₃
  refine WP.seq (WP.mono (save_ok (j := 1) (S := S) (by decide) F₃.ctx F₃.kk H₃ P₃) fun s₄ ⟨F₄, H₄, P₄⟩ => ?_)
  have G := F₂.trans (F₃.trans F₄)
  refine loopSave (j := 1) (by decide) (by decide) (by decide) rfl F₄.ctx F₄.kk H₄ P₄ fun s₅ F₅ H₅ P₅ => ?_
  refine loopSave (j := 2) (by decide) (by decide) (by decide) rfl F₅.ctx F₅.kk H₅ P₅ fun s₆ F₆ H₆ P₆ => ?_
  refine loopSave (j := 3) (by decide) (by decide) (by decide) rfl F₆.ctx F₆.kk H₆ P₆ fun s₇ F₇ H₇ P₇ => ?_
  refine loopSave (j := 4) (by decide) (by decide) (by decide) rfl F₇.ctx F₇.kk H₇ P₇ fun s₈ F₈ H₈ P₈ => ?_
  refine WP.mono (dblLoop_ok (by decide) (by decide) (sl_of (j := 6) (by decide)) F₈.ctx F₈.kk H₈ P₈)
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

theorem e_run : RunW parE Ya Yb Yc Yo (2 ^ 39 - 1) zK eK eL eK1 :=
  .of_fast (by decide) (by decide +kernel)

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
