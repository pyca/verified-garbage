module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb8Front
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb8Data
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Syms

/-!
# The P-521 comb of eight lanes: the halves' code and the late leaves

From leaves 0 to 8, the halves' three parts with leaves 9 and 10 looked up between them (`mid8_ok`): each half's
elements `hK12` then hold its tree's results, from its leaves' atoms (`E0h`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Comb8

open VG VG.X86_64 VG.Impl.Fe48.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma VG.Proof.Fe48.X86_64.Wide
open VG.Proof.Fe48.X86_64.Halves (At Fr hview hmem hs)
open VG.Proof.Fe48.X86_64.P521.Comb (CR eW)
open VG.Proof.Fe48.X86_64.P521.HComb (LeafAt kwN cwN HEnt HTab Far24 lv leafHd cB cw_lanes)
open VG.Proof.Fe48.X86_64.P521W (UW)
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Spec.P521 (p)

section Mid
variable {base T : Addr}

theorem reset_ok {s : State} (hS : Scr s base 24576) :
    WP isa (.block P521Comb8.reset) s fun t => At W8 base t ∧ t.mem = s.mem ∧
      KeepRegs [.rax, .r8, .r9, .rdx, .r10, .r11] s t ∧ t.syms = s.syms := by
  refine WP.mono_syms (wpk (Q := fun t => t.mem = s.mem ∧ (∀ p, Halves.isPtr p = true → t.gpr p = 0) ∧
      (∀ k, Halves.symK k = true → t.kreg k = 0) ∧ t.gpr .rax = 0) [.rax, .r8, .r9, .rdx, .r10, .r11] ?_ rfl) fun t ⟨⟨tm, tp, tk, ta⟩, kt⟩ st => ?_
  · unfold P521Comb8.reset
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    xrun
    refine ⟨rfl, fun p hp => ?_, fun k hk => ?_, rfl⟩
    · cases p <;> first | rfl | exact absurd hp (by decide)
    · cases k <;> first | rfl | exact absurd hk (by decide)
  · refine ⟨⟨⟨by rw [kt.gpr .rdi (by decide)]; exact hS.rdi, by rw [kt.wr]; exact hS.wr, hS.nowrap⟩,
      fun p hp => by rw [tp p hp]; rfl, fun k hk => by rw [tk k hk]; intro j hj; simp, by rw [ta]; intro j hj; simp⟩,
      tm, kt, st⟩

/-- Elements in slots that writes elsewhere keep. -/
theorem holdsW_unchV {t t' : State} (hdi : t.gpr .rdi = base) (hdi' : t'.gpr .rdi = base) {K : List EntS}
    {x : Nat → Fin p} (h : HoldsW UW 0 11 t K x) {W : List (Nat × Nat)} (hU : Unch base W t.mem t'.mem)
    (hK : K.all (KeptIn W) = true) : HoldsW UW 0 11 t' K x := by
  intro i hi
  have hm : K.getD i .zero ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
  have hk := List.all_eq_true.1 hK _ hm
  simp only [KeptIn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
  have e : ∀ j < 11, pl 0 t' ((K.getD i .zero).b + j) (K.getD i .zero).k =
      pl 0 t ((K.getD i .zero).b + j) (K.getD i .zero).k := fun j hj => by
    rw [pl_slot hdi' (by omega), pl_slot hdi (by omega),
      hU.word (fun w hw => by have := h4 w hw; omega) (by omega)]
  exact hdW_mv (fun j hj => e j hj) (Int.le_refl _) (Int.le_refl _) (h i hi)

/-- Writes to the real working space, in regions twice a half's, seen from a half. -/
theorem unch_view2 {h : Nat} (hh : h < 2) {m m' : Mem} {Wv : List (Nat × Nat)}
    (hv : ∀ w ∈ Wv, w.1 % 32 = 0 ∧ w.2 % 32 = 0) (hU : Unch base (Wv.map fun w => (2 * w.1, 2 * w.2)) m m') :
    Unch base Wv (hmem base W8 h m) (hmem base W8 h m') :=
  unch_view hh (by decide) hU fun o _ hx w hw => by
    obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw
    have := hx w0 hw0
    have := hv w0 hw0
    unfold hs; dsimp only; omega

/-- A half's atoms before the products: the leaves' coordinates, then the bias's (zero) and `1`. -/
def E0h (xy : Nat → Nat → Fin p × Fin p) (B h a : Nat) : Fin p :=
  if a < 88 then lv xy B (44 * h + 4 * (a / 8) + a % 4) (a / 4 % 2) else if a = 91 then 1 else 0

open VG.Proof.Fe48.X86_64.P521Half (hO hO_ok) in
/-- A half's atoms. -/
def Eh (xy : Nat → Nat → Fin p × Fin p) (B h : Nat) : Nat → Fin p := envO (E0h xy B h) hO

open VG.Proof.Fe48.X86_64.P521Half (hO hO_ok) in
theorem Eh_low {xy : Nat → Nat → Fin p × Fin p} {B h a : Nat} (ha : a < 92) : Eh xy B h a = E0h xy B h a :=
  envO_low hO 92 _ hO_ok a ha

theorem leafSlot_v (q : Nat) : 32 * (leafSlot q - 32) = leafD q / 2 ∧ 32 ≤ leafSlot q := by
  unfold leafSlot leafD; split <;> omega

open VG.Proof.Fe48.X86_64.P521Half (hK0 hS0) in
open VG.Proof.Fe48.X86_64.P521C6 (hdW_words) in
/-- A half's elements at its start. -/
theorem holds0 {xy : Nat → Nat → Fin p × Fin p} {B h : Nat} {u : State} (hdi : u.gpr .rdi = base)
    (hL : ∀ q < 9, LeafAt xy B base u.mem (leafD q / 2) (4 * q + 44 * h))
    (hc : ∀ j < 44, word u.mem base (P521Half.CS + 8 * j) = BitVec.ofNat 64 (cwN >>> (64 * j))) :
    HoldsW UW 0 11 u hK0 (fun i => evF (Eh xy B h) (hS0.getD i [])) := by
  intro e he
  rw [hK0_len.1] at he
  dsimp only
  by_cases h72 : e < 72
  · obtain ⟨hk, hs⟩ := hK0_leaf e h72
    rw [hk, hs, evF_one, Eh_low (by omega)]
    obtain ⟨hv, hq⟩ := leafSlot_v (e / 8)
    have H := leafHd hdi (q := leafSlot (e / 8)) hq (by rw [hv]; exact hL (e / 8) (by omega)) (l := e % 4)
      (Nat.mod_lt _ (by decide))
    have hd : 4 * (e / 8) + 44 * h + e % 4 = 44 * h + 4 * (e / 8) + e % 4 := by omega
    simp only [E0h, show e < 88 by omega, ↓reduceIte]
    rw [hd] at H
    rcases Nat.mod_two_eq_zero_or_one (e / 4) with hc2 | hc2
    · rw [hc2, show leafSlot (e / 8) + 11 * 0 = leafSlot (e / 8) by omega]
      simpa only [↓reduceIte] using H.1
    · rw [hc2, show leafSlot (e / 8) + 11 * 1 = leafSlot (e / 8) + 11 by omega]
      simpa only [show (1 = 0) = False from by decide, ite_false] using H.2
  · obtain ⟨k, rfl, hk4⟩ : ∃ k, e = 72 + k ∧ k < 4 := ⟨e - 72, by omega, by omega⟩
    rw [(hK0_const k hk4).1, (hK0_const k hk4).2, evF_one, Eh_low (by omega)]
    have ev : E0h xy B h (88 + k) = [0, 0, 0, 1].getD k 0 := by
      unfold E0h
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
    rw [ev]
    exact hdW_words hdi hc (q := 169) (i0 := 0) (by decide) (by decide) hk4 (by decide) (cw_lanes k hk4).1 (cw_lanes k hk4).2

theorem lateK_getD {b e : Nat} (he : e < 8) :
    (lateK b).getD e .zero = ⟨b + 11 * (e / 4), e % 4, 16777216, if e / 4 = 0 then 0 else 16777216⟩ := by
  simp only [lateK, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he, Option.map_some,
    Option.getD_some]

theorem lateS_getD {a e : Nat} (he : e < 8) : (lateS a).getD e [] = [⟨a + e, 1, false⟩] := by
  simp only [lateS, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he, Option.map_some,
    Option.getD_some]

/-- A late leaf's elements: leaf `9 + r`, at slot `b`. -/
theorem holdsLate {xy : Nat → Nat → Fin p × Fin p} {B h r b : Nat} (hr : r < 2) (hb : 32 ≤ b) {u : State}
    (hdi : u.gpr .rdi = base) (hL : LeafAt xy B base u.mem (32 * (b - 32)) (36 + 4 * r + 44 * h)) :
    HoldsW UW 0 11 u (lateK b) (fun e => evF (Eh xy B h) ((lateS (72 + 8 * r)).getD e [])) := by
  intro e he
  have he8 : e < 8 := by simpa only [lateK, List.length_map, List.length_range] using he
  dsimp only
  rw [lateK_getD he8, lateS_getD he8, evF_one, Eh_low (by omega)]
  have H := leafHd hdi (q := b) hb hL (l := e % 4) (Nat.mod_lt _ (by decide))
  simp only [E0h, show 72 + 8 * r + e < 88 by omega, ↓reduceIte]
  rw [show 44 * h + 4 * ((72 + 8 * r + e) / 8) + (72 + 8 * r + e) % 4 = 36 + 4 * r + 44 * h + e % 4 by omega,
    show (72 + 8 * r + e) / 4 % 2 = e / 4 by omega]
  rcases (by omega : e / 4 = 0 ∨ e / 4 = 1) with hc2 | hc2
  · rw [hc2, show b + 11 * 0 = b by omega]
    simpa only [↓reduceIte] using H.1
  · rw [hc2]
    simpa only [show (1 = 0) = False from by decide, ite_false, Nat.mul_one] using H.2

end Mid

end VG.Proof.Fe48.X86_64.P521Comb8
