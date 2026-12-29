module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeLeaf
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Comb8
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Syms

-- separate module: it builds alongside `Halves`, which `P521Comb8Seg` also imports

/-!
# The P-521 comb of eight lanes: its leaves

A leaf of the comb of eight lanes (`P521Comb8.leafCode`) is eight lookups of the signed comb (`HComb.point`, as
`point_okL` says), each stored to its lane: lane `l` holds digit `dg j l` (`j + l % 4` in half 0, `44` more in half
1), limb `i` of its `x` at `64 i + 8 l` and of its `y` 704 bytes on (`LeafAt8`). `leaves_ok8` is the loop over
leaves 1408 bytes apart.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Comb8

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P521 VG.Impl.Fe48.X86_64.P521.HComb
open VG.Impl.Fe48.X86_64.P521Comb8 (storeI storeL nextD leafCode leaves)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64.Wide (eR)
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P521 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.P521.Comb (CR eW)
open VG.Proof.Fe48.X86_64.P521.HComb (point_okL LeafE Far24 HTab.next24 qv_xr HEnt HTab dC dR)
open VG.Proof.Fe48.X86_64.P521Tree (st2_ok word_wr_ne xr_inj off_ofNat)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

/-- Lane `l`'s digit, for a leaf from digit `j`: `j + l % 4` in half 0, `44` more in half 1; past the last lane,
the next leaf's first. -/
def dg (j l : Nat) : Nat := if l < 8 then j + l % 4 + 44 * (l / 4) else j + 4

/-! ## Stores -/

section Store
variable {base : Addr}

/-- Words of a leaf written so far: limb `i` of lane `l`, for `11 l + i < n`. -/
def Part (base : Addr) (W : List (Nat × Nat)) (D : Nat) (F : Nat → Nat → BitVec 64 × BitVec 64) (m m' : Mem)
    (n : Nat) : Prop :=
  Unch base W m m' ∧ ∀ l i, i < 11 → 11 * l + i < n →
    word m' base (D + 64 * i + 8 * l) = (F l i).1 ∧ word m' base (D + 704 + 64 * i + 8 * l) = (F l i).2

theorem unch_wr8 {W : List (Nat × Nat)} {D o : Nat} {m m' : Mem} (hm : (D, 1408) ∈ W)
    (h : Unch base W m m') (v : BitVec 64) (ho1 : D ≤ o) (ho2 : o + 8 ≤ D + 1408) (hb : D + 1408 ≤ 2 ^ 64) :
    Unch base W m (m'.writeW (off base o) v) := fun x hx => by
  have h1 := hx _ hm
  have h2 := writeW_outside m' base v (d := o) (by omega) x
  revert h1 h2; generalize ofs base x = q; intro h1 h2
  rw [h2 (by dsimp only at h1; omega)]
  exact h x hx

theorem part_step {W : List (Nat × Nat)} {D : Nat} {F} {m m' : Mem} {l i : Nat} (hm : (D, 1408) ∈ W)
    (hl : l < 8) (hi : i < 11) (hb : D + 1408 ≤ 2 ^ 64) (hp : Part base W D F m m' (11 * l + i)) :
    Part base W D F m ((m'.writeW (off base (D + 64 * i + 8 * l)) (F l i).1).writeW
      (off base (D + 704 + 64 * i + 8 * l)) (F l i).2) (11 * l + i + 1) := by
  refine ⟨unch_wr8 hm (unch_wr8 hm hp.1 _ (by omega) (by omega) hb) _ (by omega) (by omega) hb, fun l' i' hi' hn => ?_⟩
  by_cases e : 11 * l' + i' = 11 * l + i
  · obtain rfl : l' = l := by omega
    obtain rfl : i' = i := by omega
    refine ⟨?_, word_writeW_self _ _ _ _⟩
    rw [word_wr_ne _ _ _ (by omega) (by omega) (by omega), word_writeW_self]
  · have h' : 11 * l' + i' < 11 * l + i := by omega
    obtain ⟨h1, h2⟩ := hp.2 l' i' hi' h'
    have hl' : l' < 8 := by omega
    rw [word_wr_ne _ _ _ (by omega) (by omega) (by omega), word_wr_ne _ _ _ (by omega) (by omega) (by omega),
      word_wr_ne _ _ _ (by omega) (by omega) (by omega), word_wr_ne _ _ _ (by omega) (by omega) (by omega)]
    exact ⟨h1, h2⟩

theorem storeN_ok (s : State) {W : List (Nat × Nat)} {D l : Nat} {F} {m0 : Mem} (hm : (D, 1408) ∈ W) (hl : l < 8)
    (hr : s.gpr .r15 = off base D) (hb : D + 1408 ≤ 2 ^ 64)
    (hw : ∀ o, D ≤ o → o + 8 ≤ D + 1408 → InRegions s.wr (off base o) 8)
    (hF : ∀ i < 11, qword (s.xmm (xr i)) 0 = (F l i).1 ∧ qword (s.xmm (xr i)) 1 = (F l i).2)
    (hp : Part base W D F m0 s.mem (11 * l)) : ∀ n ≤ 11,
    WP isa (.block ((List.range n).flatMap (storeI l))) s fun t => t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ j, n ≤ j → j < 11 → t.xmm (xr j) = s.xmm (xr j)) ∧ Part base W D F m0 t.mem (11 * l + n) ∧
      Unch base W s.mem t.mem
  | 0, _ => WP.block_nil_iff.2 ⟨rfl, rfl, rfl, fun _ _ _ => rfl, hp, Unch.refl _ _ _⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (storeN_ok s hm hl hr hb hw hF hp n (by omega)) fun t ⟨hg, hrd, hwr, hx, hq, hu⟩ => ?_
    have e1 : t.gpr .r15 + BitVec.ofNat 64 (64 * n + 8 * l) = off base (D + 64 * n + 8 * l) := by
      rw [hg, hr, off_ofNat, Nat.add_assoc]
    have e2 : t.gpr .r15 + BitVec.ofNat 64 (704 + 64 * n + 8 * l) = off base (D + 704 + 64 * n + 8 * l) := by
      rw [hg, hr, off_ofNat]; congr 1; omega
    refine WP.mono (st2_ok t (xr n) _ _ (by rw [e1, hwr]; exact hw _ (by omega) (by omega))
      (by rw [e2, hwr]; exact hw _ (by omega) (by omega))) fun u ⟨ug, urd, uwr, ux, um⟩ => ?_
    refine ⟨ug.trans hg, urd.trans hrd, uwr.trans hwr, fun j hj hj' => ?_, ?_, ?_⟩
    · rw [ux _ (fun h => by have := xr_inj hj' (by omega) h; omega), hx j (by omega) hj']
    · rw [um, e1, e2, hx n (Nat.le_refl _) (by omega), (hF n (by omega)).1, (hF n (by omega)).2]
      exact part_step hm hl (by omega) hb hq
    · rw [um, e1, e2]
      exact unch_wr8 hm (unch_wr8 hm hu _ (by omega) (by omega) hb) _ (by omega) (by omega) hb

theorem nextD_ok (s : State) {j l : Nat} (hl : l < 8) (hj : j + 48 < 2 ^ 64) (hb : s.gpr .rbx = BitVec.ofNat 64 (dg j l)) :
    WP isa (.block (nextD l)) s fun t => (∀ r, r ≠ .rbx → t.gpr r = s.gpr r) ∧
      t.gpr .rbx = BitVec.ofNat 64 (dg j (l + 1)) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.mem = s.mem := by
  unfold nextD
  by_cases h3 : l = 3
  · subst h3
    simp only [↓reduceIte]
    xrun
    refine ⟨fun r hr => by simp [hr], ?_⟩
    rw [hb]; simp only [dg, show (3 : Nat) < 8 by decide, show (4 : Nat) < 8 by decide, ↓reduceIte]
    rw [show (41 : BitVec 32).signExtend 64 = BitVec.ofNat 64 41 by decide, BitVec.ofNat_add_ofNat]
  · by_cases h7 : l = 7
    · subst h7
      simp only [show (7 = 3) = False by decide, ↓reduceIte]
      xrun
      refine ⟨fun r hr => by simp [hr], ?_⟩
      rw [hb]; simp only [dg, show (7 : Nat) < 8 by decide, show ¬ (8 : Nat) < 8 by decide, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have : (43 : BitVec 32).signExtend 64 = BitVec.ofNat 64 43 := by decide
      rw [this, BitVec.toNat_ofNat]
      omega
    · simp only [h3, h7, ↓reduceIte]
      xrun
      refine ⟨fun r hr => by simp [hr], ?_⟩
      rw [hb]
      have e : dg j (l + 1) = dg j l + 1 := by
        simp only [dg, hl, ↓reduceIte]
        by_cases hl1 : l + 1 < 8
        · simp only [hl1, ↓reduceIte]; omega
        · omega
      rw [e, BitVec.ofNat_add (dg j l) 1]; rfl

theorem storeL_ok (s : State) {W : List (Nat × Nat)} {D l j : Nat} {F} {m0 : Mem} (hm : (D, 1408) ∈ W) (hl : l < 8)
    (hj : j + 48 < 2 ^ 64) (hrb : s.gpr .rbx = BitVec.ofNat 64 (dg j l))
    (hr : s.gpr .r15 = off base D) (hb : D + 1408 ≤ 2 ^ 64)
    (hw : ∀ o, D ≤ o → o + 8 ≤ D + 1408 → InRegions s.wr (off base o) 8)
    (hF : ∀ i < 11, qword (s.xmm (xr i)) 0 = (F l i).1 ∧ qword (s.xmm (xr i)) 1 = (F l i).2)
    (hp : Part base W D F m0 s.mem (11 * l)) :
    WP isa (.block (storeL l)) s fun t => (∀ r, r ≠ .rbx → t.gpr r = s.gpr r) ∧
      t.gpr .rbx = BitVec.ofNat 64 (dg j (l + 1)) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ Part base W D F m0 t.mem (11 * (l + 1)) ∧
      Unch base W s.mem t.mem := by
  rw [storeL, WP.block_append_iff]
  refine WP.mono (storeN_ok s hm hl hr hb hw hF hp 11 (Nat.le_refl _)) fun t ⟨hg, hrd, hwr, _, hq, hu⟩ => ?_
  refine WP.mono (nextD_ok t hl hj (by rw [hg]; exact hrb)) fun u ⟨ug, ub, urd, uwr, um⟩ => ?_
  refine ⟨fun r hr => by rw [ug r hr, hg], ub, urd.trans hrd, uwr.trans hwr, ?_, by rw [um]; exact hu⟩
  rw [um, show 11 * (l + 1) = 11 * l + 11 by omega]; exact hq

end Store

/-! ## A leaf -/

section Leaf
variable {base T : Addr}

/-- Where a leaf at `D` may be: past the signed comb's working space, clear of its four entries at `E4`, inside 24
KiB. -/
def LeafOk (D : Nat) : Prop := 3328 ≤ D ∧ D + 1408 ≤ 24576 ∧ (D + 1408 ≤ 7232 ∨ 7808 ≤ D)

theorem leafOk_eW {D : Nat} (h : LeafOk D) : ∀ d, D ≤ d → d + 8 ≤ D + 1408 → ∀ w ∈ eW, d + 8 ≤ w.1 ∨ w.1 + w.2 ≤ d :=
  fun d h1 h2 w hw => by
    obtain ⟨a, b, c⟩ := h
    simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (dsimp only; omega)

theorem Part.congr {W : List (Nat × Nat)} {D : Nat} {F G} {m m' : Mem} {n : Nat} (h : Part base W D F m m' n)
    (e : ∀ l i, i < 11 → 11 * l + i < n → G l i = F l i) : Part base W D G m m' n :=
  ⟨h.1, fun l i hi hn => by rw [e l i hi hn]; exact h.2 l i hi hn⟩

theorem Part.point {D : Nat} {F} {m m' m'' : Mem} {n : Nat} (h : Part base (eW ++ [(D, 1408)]) D F m m' n)
    (hU : Unch base eW m' m'') (hn88 : n ≤ 88) (hD : LeafOk D) :
    Part base (eW ++ [(D, 1408)]) D F m m'' n :=
  ⟨(h.1.trans hU).mono fun w hw => by
    rcases List.mem_append.1 hw with h | h
    · exact h
    · exact List.mem_append_left _ h, fun l i hi hn => by
    obtain ⟨h1, h2⟩ := h.2 l i hi hn
    have hl : l < 8 := by omega
    have hd := leafOk_eW hD
    have := hD.2.1
    rw [hU.word (hd _ (by omega) (by omega)) (by omega), hU.word (hd _ (by omega) (by omega)) (by omega)]
    exact ⟨h1, h2⟩⟩

theorem lane_ok {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {s : State} {m0 : Mem} {F} {D l j : Nat}
    (hc : CR base s) (hI : HEnt base T xy B s) (hS : Scr s base 24576) (hl : l < 8) (hj : j + 4 ≤ 44)
    (hb : s.gpr .rbx = BitVec.ofNat 64 (dg j l)) (hr : s.gpr .r15 = off base D) (hD : LeafOk D)
    (hp : Part base (eW ++ [(D, 1408)]) D F m0 s.mem (11 * l)) :
    WP isa (.seq HComb.point.inline (.block (storeL l))) s fun t => KeepRegs (.rbx :: eR) s t ∧
      t.gpr .rbx = BitVec.ofNat 64 (dg j (l + 1)) ∧ Unch base (eW ++ [(D, 1408)]) s.mem t.mem ∧ ∃ G, (∀ l' < l, G l' = F l') ∧
      LeafE xy B (dg j l) (G l) ∧ Part base (eW ++ [(D, 1408)]) D G m0 t.mem (11 * (l + 1)) := by
  have hm : (D, 1408) ∈ eW ++ [(D, 1408)] := List.mem_append_right _ (List.mem_singleton_self _)
  have hdg : dg j l < 88 := by simp only [dg, hl, ↓reduceIte]; omega
  refine WP.seq (WP.mono (point_okL hc hI hdg hb) fun a ⟨ka, ua, _, X, Y, hXY, hX, hY, ex, ey⟩ => ?_)
  let G : Nat → Nat → BitVec 64 × BitVec 64 := fun l' i => if l' = l then (BitVec.ofNat 64 (lim X i),
    (BitVec.ofNat 64 (lim Y i) ^^^ sg (!hTop B 6 4 (dC (dg j l)) (dR (dg j l)))) - sg (!hTop B 6 4 (dC (dg j l)) (dR (dg j l)))) else F l' i
  have hp' : Part base (eW ++ [(D, 1408)]) D G m0 a.mem (11 * l) :=
    Part.congr (Part.point hp ua (by omega) hD) fun l' i _ hn => by
      have : l' ≠ l := by omega
      simp only [G, this, ↓reduceIte]
  have nr : ∀ r ∈ [Reg.r15, Reg.rbx], r ∉ eR := by decide
  refine WP.mono (storeL_ok a (F := G) (j := j) hm hl (by omega) (by rw [ka.gpr _ (nr _ (by simp))]; exact hb)
    (by rw [ka.gpr _ (nr _ (List.mem_cons_self ..))]; exact hr)
    (by have := hS.nowrap; have := hD.2.1; omega)
    (fun o h1 h2 => by rw [ka.wr]; have := hD.2.1; exact hS.wr.inRegions (hS.contains (by omega) (by decide)))
    (fun i hi => by
      rw [← qv_xr a hi (by decide), ← qv_xr a hi (by decide), (hXY i hi).1, (hXY i hi).2]
      simp only [G, ↓reduceIte, and_self]) hp') fun t ⟨tg, tb, trd, twr, tp, tu⟩ => ?_
  refine ⟨⟨fun r hr => ?_, trd.trans ka.rd, twr.trans ka.wr⟩, tb, ?_,
    G, fun l' hl' => funext fun i => by simp only [G, show l' ≠ l by omega, ↓reduceIte],
    ⟨X, Y, hX, hY, ex, ey, fun i _ => by simp only [G, ↓reduceIte]⟩, tp⟩
  · simp only [List.mem_cons, not_or] at hr
    rw [tg r hr.1, ka.gpr r hr.2]
  · exact (ua.trans tu).mono fun w hw => by
      rcases List.mem_append.1 hw with h | h
      · exact List.mem_append_left _ h
      · exact h

/-- After `n` lanes of a leaf at `D` from digit `j`. -/
structure LaneI (xy : Nat → Nat → Fin p × Fin p) (B j D : Nat) (s : State) (n : Nat) (t : State) : Prop where
  cr : CR base t
  ent : HEnt base T xy B t
  scr : Scr t base 24576
  rbx : t.gpr .rbx = BitVec.ofNat 64 (dg j n)
  keep : KeepRegs (.rbx :: eR) s t
  syms : t.syms = s.syms
  unch : Unch base (eW ++ [(D, 1408)]) s.mem t.mem
  part : ∃ G, (∀ l < n, LeafE xy B (dg j l) (G l)) ∧ Part base (eW ++ [(D, 1408)]) D G s.mem t.mem (11 * n)

theorem lane_step {xy : Nat → Nat → Fin p × Fin p} {B j D n : Nat} {s t : State} (hT : Far24 base T 101376)
    (hn : n < 8) (hj : j + 4 ≤ 44) (hr : s.gpr .r15 = off base D) (hD : LeafOk D)
    (h : LaneI (base := base) (T := T) xy B j D s n t) :
    WP isa (.seq HComb.point.inline (.block (storeL n))) t (LaneI (base := base) (T := T) xy B j D s (n + 1)) := by
  obtain ⟨G, hG, hp⟩ := h.part
  have r15 : t.gpr .r15 = off base D := by rw [h.keep.gpr _ (by decide), hr]
  obtain ⟨d1, d2, d3⟩ := hD
  refine WP.mono_syms (lane_ok h.cr h.ent h.scr hn hj h.rbx r15 ⟨d1, d2, d3⟩ hp)
    fun u ⟨ku, bu, uu, G', e', le', pu⟩ su => ?_
  have hW : ∀ w ∈ eW ++ [(D, 1408)], 2800 ≤ w.1 ∨ w.1 + w.2 ≤ 2560 := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> decide
    · rw [List.mem_singleton.1 hw]; dsimp only; omega
  have hW' : ∀ w ∈ eW ++ [(D, 1408)], w.1 + w.2 ≤ 24576 := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> decide
    · rw [List.mem_singleton.1 hw]; dsimp only; omega
  have hW3 : ∀ w ∈ eW ++ [(D, 1408)], 3024 + 8 * 10 ≤ w.1 ∨ w.1 + w.2 ≤ 3024 := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> decide
    · rw [List.mem_singleton.1 hw]; dsimp only; omega
  have nr : Reg.rdi ∉ Reg.rbx :: eR ∧ Reg.r10 ∉ Reg.rbx :: eR := by decide
  refine ⟨h.cr.next ku nr uu hW, ⟨HTab.next24 h.ent.tab hT ku uu hW' su, ?_⟩, h.scr.of_keepRegs ku nr.1, bu,
    h.keep.trans ku, su.trans h.syms, ?_, G', fun l hl => ?_, ?_⟩
  · rw [uu.wordsVal hW3 (by omega)]; exact h.ent.dg
  · exact (h.unch.trans uu).mono fun w hw => by
      rcases List.mem_append.1 hw with h | h
      · exact h
      · exact h
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · rw [e' l hl]; exact hG l hl
    · exact le'
  · exact pu

theorem point_inl : HComb.point.inlineAll = HComb.point.inline := rfl

theorem lanes_ok {xy : Nat → Nat → Fin p × Fin p} {B j D : Nat} {s : State} (hT : Far24 base T 101376)
    (hj : j + 4 ≤ 44) (hr : s.gpr .r15 = off base D) (hD : LeafOk D) :
    ∀ n l, l + n ≤ 8 → ∀ {t : State}, LaneI (base := base) (T := T) xy B j D s l t →
      WP isa (VG.Impl.Fe48.X86_64.P521Comb8.lanes l n).inlineAll t (LaneI (base := base) (T := T) xy B j D s (l + n))
  | 0, _, _, _, h => WP.block_nil h
  | 1, l, hl, _, h => by
    show WP isa (.seq HComb.point.inlineAll (.block (storeL l))) _ _
    rw [point_inl]; exact lane_step hT (by omega) hj hr hD h
  | n + 2, l, hl, _, h => by
    show WP isa (.seq HComb.point.inlineAll (.seq (.block (storeL l)) (VG.Impl.Fe48.X86_64.P521Comb8.lanes (l + 1) (n + 1)).inlineAll)) _ _
    rw [point_inl]
    refine VG.Proof.Fe48.X86_64.P521.HComb.seq_step (lane_step hT (by omega) hj hr hD h) fun a ha => ?_
    rw [show l + (n + 2) = l + 1 + (n + 1) by omega]
    exact lanes_ok hT hj hr hD (n + 1) (l + 1) (by omega) ha

theorem leaf_ok {xy : Nat → Nat → Fin p × Fin p} {B j D : Nat} {s : State} (hT : Far24 base T 101376)
    (hc : CR base s) (hI : HEnt base T xy B s) (hS : Scr s base 24576) (hj : j + 4 ≤ 44)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hr : s.gpr .r15 = off base D) (hD : LeafOk D) :
    WP isa leafCode.inlineAll s (LaneI (base := base) (T := T) xy B j D s 8) := by
  have h0 : LaneI (base := base) (T := T) xy B j D s 0 s :=
    ⟨hc, hI, hS, by rw [hb]; simp only [dg, show (0 : Nat) < 8 by decide, ↓reduceIte]; rfl, ⟨fun _ _ => rfl, rfl, rfl⟩, rfl,
      Unch.refl _ _ _, fun _ _ => (0, 0), fun _ h => absurd h (Nat.not_lt_zero _), Unch.refl _ _ _,
      fun _ _ _ h => absurd h (by omega)⟩
  exact lanes_ok hT hj hr hD 8 0 (by decide) h0

/-- The leaf at `D` holds the entries of digits `j` to `j + 3` in half 0 and `j + 44` to `j + 47` in half 1. -/
def LeafAt8 (xy : Nat → Nat → Fin p × Fin p) (B : Nat) (base : Addr) (m : Mem) (D j : Nat) : Prop :=
  ∃ G : Nat → Nat → BitVec 64 × BitVec 64, (∀ l < 8, LeafE xy B (dg j l) (G l)) ∧ ∀ l < 8, ∀ i < 11,
    word m base (D + 64 * i + 8 * l) = (G l i).1 ∧ word m base (D + 704 + 64 * i + 8 * l) = (G l i).2

theorem LeafAt8.unch {xy : Nat → Nat → Fin p × Fin p} {B D j : Nat} {m m' : Mem} (h : LeafAt8 xy B base m D j)
    {W : List (Nat × Nat)} (hU : Unch base W m m') (hW : ∀ w ∈ W, D + 1408 ≤ w.1 ∨ w.1 + w.2 ≤ D)
    (hD : D + 1408 ≤ 2 ^ 64) : LeafAt8 xy B base m' D j := by
  obtain ⟨G, hG, hw⟩ := h
  refine ⟨G, hG, fun l hl i hi => ?_⟩
  rw [hU.word (fun w h => by have := hW w h; omega) (by omega),
    hU.word (fun w h => by have := hW w h; omega) (by omega)]
  exact hw l hl i hi

theorem LaneI.leafAt {xy : Nat → Nat → Fin p × Fin p} {B j D : Nat} {s t : State}
    (h : LaneI (base := base) (T := T) xy B j D s 8 t) : LeafAt8 xy B base t.mem D j := by
  obtain ⟨G, hG, hp⟩ := h.part
  exact ⟨G, hG, fun l hl i hi => hp.2 l i hi (by omega)⟩

end Leaf

/-! ## The loop over leaves -/

section Loop
variable {base T : Addr}

theorem leaves_eq : leaves.inlineAll = .loop (.seq leafCode.inlineAll
    (.block [.alu .add .r15 (.imm 1408), .alu .sub .r13 (.imm 1)])) .ne := rfl

theorem adv_ok (s : State) {D n : Nat} (hr : s.gpr .r15 = off base D) (hn : s.gpr .r13 = BitVec.ofNat 64 (n + 1))
    (hn' : n + 1 < 2 ^ 64) :
    WP isa (.block [.alu .add .r15 (.imm 1408), .alu .sub .r13 (.imm 1)]) s fun t =>
      (t.gpr .r15 = off base (D + 1408) ∧ t.gpr .r13 = BitVec.ofNat 64 n ∧ t.zf = some (decide (n = 0)) ∧
        t.mem = s.mem) ∧ KeepRegs [.r15, .r13] s t := by
  refine wpk _ ?_ rfl
  xrun
  refine ⟨by rw [hr]; simp only [off, BitVec.add_assoc, BitVec.ofNat_add]; rfl, ?_, ?_⟩
  · rw [hn, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  · have e : s.gpr .r13 - 1 = BitVec.ofNat 64 n := by
      rw [hn, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
    rw [e]
    by_cases h0 : n = 0
    · subst h0; rfl
    · have : BitVec.ofNat 64 n ≠ 0 := fun h => h0 (by
        have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)
      simp only [h0, decide_false]; exact decide_eq_false this

/-- After `i` of a loop's `N` leaves from `D` and digit `j`. -/
structure LoopI8 (xy : Nat → Nat → Fin p × Fin p) (B j D N : Nat) (s : State) (i : Nat) (t : State) : Prop where
  cr : CR base t
  ent : HEnt base T xy B t
  scr : Scr t base 24576
  rbx : t.gpr .rbx = BitVec.ofNat 64 (j + 4 * i)
  r15 : t.gpr .r15 = off base (D + 1408 * i)
  r13 : t.gpr .r13 = BitVec.ofNat 64 (N - i)
  keep : KeepRegs (.rbx :: .r15 :: .r13 :: eR) s t
  syms : t.syms = s.syms
  unch : Unch base (eW ++ [(D, 1408 * i)]) s.mem t.mem
  leaves : ∀ q < i, LeafAt8 xy B base t.mem (D + 1408 * q) (j + 4 * q)

theorem leaves_ok {xy : Nat → Nat → Fin p × Fin p} {B j D N : Nat} {s : State} (hT : Far24 base T 101376)
    (hN : 0 < N) (hj : j + 4 * N ≤ 44) (hD : ∀ q < N, LeafOk (D + 1408 * q))
    (h0 : LoopI8 (base := base) (T := T) xy B j D N s 0 s) :
    WP isa leaves.inlineAll s (LoopI8 (base := base) (T := T) xy B j D N s N) := by
  rw [leaves_eq]
  refine WP.loop (M := isa) (fun (m : Nat) (u : State) => ∃ i, m = N - i ∧ i < N ∧ LoopI8 (base := base) (T := T) xy B j D N s i u) ?_ N s
    ⟨0, rfl, hN, h0⟩
  rintro m u ⟨i, rfl, hi, hu⟩
  have hDi := hD i hi
  refine WP.seq_iff.2 (WP.mono (leaf_ok hT hu.cr hu.ent hu.scr (by omega) hu.rbx hu.r15 hDi)
    fun a ha => ?_)
  have sa := ha.syms
  have hr15 : a.gpr .r15 = off base (D + 1408 * i) := by rw [ha.keep.gpr _ (by decide), hu.r15]
  have hr13 : a.gpr .r13 = BitVec.ofNat 64 (N - 1 - i + 1) := by
    rw [ha.keep.gpr _ (by decide), hu.r13, show N - i = N - 1 - i + 1 by omega]
  refine WP.mono_syms (adv_ok a hr15 hr13 (by omega)) fun b ⟨⟨b15, b13, bz, bm⟩, kb⟩ sb => ?_
  have ev : isa.eval .ne b = some (!decide (N - 1 - i = 0)) := by
    show b.zf.map (!·) = _
    rw [bz]; rfl
  have Ub : Unch base (eW ++ [(D + 1408 * i, 1408)]) u.mem b.mem := by rw [bm]; exact ha.unch
  have e8 : dg (j + 4 * i) 8 = j + 4 * (i + 1) := by simp only [dg, show ¬ (8 : Nat) < 8 by decide, ↓reduceIte]; omega
  have I' : LoopI8 (base := base) (T := T) xy B j D N s (i + 1) b := by
    refine ⟨?_, ?_, ha.scr.of_keepRegs kb (by decide), ?_, ?_, ?_, ?_, sb.trans (sa.trans hu.syms), ?_, ?_⟩
    · exact ha.cr.next kb (by decide) (W := []) (by rw [bm]; exact Unch.refl _ _ _) (by intro w hw; simp at hw)
    · exact ⟨HTab.next24 ha.ent.tab hT kb (W := []) (by rw [bm]; exact Unch.refl _ _ _) (by intro w hw; simp at hw) sb,
        by rw [bm]; exact ha.ent.dg⟩
    · rw [kb.gpr _ (by decide), ha.rbx, e8]
    · rw [b15, show D + 1408 * (i + 1) = D + 1408 * i + 1408 by omega]
    · rw [b13, show N - (i + 1) = N - 1 - i by omega]
    · refine ⟨fun r hr => ?_, kb.rd.trans (ha.keep.rd.trans hu.keep.rd), kb.wr.trans (ha.keep.wr.trans hu.keep.wr)⟩
      simp only [List.mem_cons, not_or] at hr
      rw [kb.gpr r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.2.1, hr.2.2.1⟩),
        ha.keep.gpr r (by simp only [List.mem_cons, not_or]; exact ⟨hr.1, hr.2.2.2⟩),
        hu.keep.gpr r (by simp only [List.mem_cons, not_or]; exact hr)]
    · refine (hu.unch.trans Ub).cover fun w hw => ?_
      rcases List.mem_append.1 hw with hw | hw
      · rcases List.mem_append.1 hw with hw | hw
        · exact ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩
        · rw [List.mem_singleton.1 hw]
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Nat.le_refl _, by dsimp only; omega⟩
      · rcases List.mem_append.1 hw with hw | hw
        · exact ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩
        · rw [List.mem_singleton.1 hw]
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by dsimp only; omega, by dsimp only; omega⟩
    · intro q hq
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
      · have hDq := hD q (by omega)
        have := hDq.2.1
        refine (hu.leaves q hq).unch Ub (fun w hw => ?_) (by omega)
        rcases List.mem_append.1 hw with hw | hw
        · obtain ⟨a1, a2, a3⟩ := hDq
          simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (dsimp only; omega)
        · rw [List.mem_singleton.1 hw]; dsimp only; omega
      · rw [bm]; exact ha.leafAt
  by_cases e : N - 1 - i = 0
  · left
    have : i + 1 = N := by omega
    rw [ev, e]
    exact ⟨rfl, this ▸ I'⟩
  · right
    rw [ev]
    exact ⟨by simp [e], N - (i + 1), by omega, i + 1, rfl, by omega, I'⟩

end Loop

end VG.Proof.Fe48.X86_64.P521Comb8
