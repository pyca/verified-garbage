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

theorem dbl_run : RunW parD Ya Yb Yc Yo (2 ^ 39 - 1) zK dbK dblL dbK := by decide +kernel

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

end Plane

end VG.Proof.Fe48.X86_64.P521C6
