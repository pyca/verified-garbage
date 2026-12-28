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

-- separate module: the eight-lane comb's proof is a chain of modules (`P521Comb8Seg`, `Front`, `Mid`, `Out`, `Run`), so that a change rebuilds only the modules after it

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
open VG.Proof.Fe48.X86_64.P521 (KAt)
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

open VG.Impl.Fe48.X86_64.P521Comb8 (half halfZ zName) in
theorem halfZ_eq {l : List P521C6.Step} (h : (Halves.wideC zName (half l)).isSome = true) :
    Halves.wideC zName (half l) = some (halfZ l) := by
  unfold halfZ
  cases e : Halves.wideC zName (half l) with
  | none => rw [e] at h; exact absurd h (by decide)
  | some z => rfl

open VG.Impl.Fe48.X86_64.P521Comb8 (half zName) in
theorem hz0 : (Halves.wideC zName (half P521Half.stepsH0)).isSome = true := by decide +kernel
open VG.Impl.Fe48.X86_64.P521Comb8 (half zName) in
theorem hz1 : (Halves.wideC zName (half P521Half.stepsH1)).isSome = true := by decide +kernel
open VG.Impl.Fe48.X86_64.P521Comb8 (half zName) in
theorem hz2 : (Halves.wideC zName (half P521Half.stepsH2)).isSome = true := by decide +kernel

/-! ## Between the halves' parts -/

/-- What the middle writes. -/
def miW8 : List (Nat × Nat) := [(2880, 144), (3328, 21248)]

/-- What the middle may change of the registers. -/
def Lm : List Reg := .rbx :: .r15 :: .r10 :: eR ++ L8

/-- The middle's state `t`, from `d`. -/
structure MI (xy : Nat → Nat → Fin p × Fin p) (B : Nat) (d t : State) : Prop where
  s8 : Scr t base 8192
  kat : KAt base 2560 t.mem
  ent : HEnt base T xy B t
  s24 : Scr t base 24576
  keep : KeepRegs Lm d t
  syms : t.syms = d.syms
  unch : Unch base miW8 d.mem t.mem
  kw : ∀ h < 2, ∀ j < 60, word (hmem base W8 h t.mem) base (P521Half.KT + 8 * j) = BitVec.ofNat 64 (kwN >>> (64 * j))

/-- Where the middle may write: apart from the scalar's digits, the signed comb's constants and the halves' products'
constants. -/
def MidW (w : Nat × Nat) : Prop :=
  (2880 ≤ w.1 ∧ w.1 + w.2 ≤ 3024 ∨ 3328 ≤ w.1 ∧ w.1 + w.2 ≤ 24576) ∧ (w.1 + w.2 ≤ 7808 ∨ 8768 ≤ w.1)

instance (w : Nat × Nat) : Decidable (MidW w) := by unfold MidW; infer_instance

theorem MI.mv {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {d t u : State} (hF : Far24 base T 202752)
    (h : MI (base := base) (T := T) xy B d t) {L : List Reg} (k : KeepRegs L t u) (hL : ∀ r ∈ L, r ∈ Lm)
    (hsy : u.syms = t.syms) {W : List (Nat × Nat)} (hU : Unch base W t.mem u.mem) (hW : ∀ w ∈ W, MidW w) :
    MI (base := base) (T := T) xy B d u := by
  have hrdi : Reg.rdi ∉ L := fun hr => absurd (hL _ hr) (by decide)
  have nw := h.s24.nowrap
  refine ⟨h.s8.of_keepRegs k hrdi, h.kat.unch hU (fun w hw => by have := hW w hw; unfold MidW at this; omega),
    ⟨HHTab_mv h.ent.tab, ?_⟩, h.s24.of_keepRegs k hrdi, h.keep.trans (k.mono hL), hsy.trans h.syms,
    (h.unch.trans hU).cover fun w hw => ?_, fun hh hhh j hj => ?_⟩
  · rw [hU.wordsVal (fun w hw => by have := hW w hw; unfold MidW at this; omega) (by omega)]; exact h.ent.dg
  · rcases List.mem_append.1 hw with hw | hw
    · simp only [miW8, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp [miW8]
    · have := hW w hw; unfold MidW at this
      simp only [miW8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      omega
  · rw [hmem_word (W := W8) (by unfold P521Half.KT; omega) (by unfold P521Half.KT W8; omega) (by decide),
      hU.word (fun w hw => by
        have := hW w hw; unfold MidW at this; unfold Halves.hs P521Half.KT; omega) (by unfold Halves.hs P521Half.KT; omega),
      ← hmem_word (W := W8) (by unfold P521Half.KT; omega) (by unfold P521Half.KT W8; omega) (by decide)]
    exact h.kw hh hhh j hj
where
  HHTab_mv (ht : HTab base T xy t) : HTab base T xy u :=
    VG.Proof.Fe48.X86_64.P521.HComb.HTab.mv ht hF k.rd k.wr hU (fun w hw => by
      have := hW w hw; unfold MidW at this; omega) hsy

open VG.Proof.Fe48.X86_64.P521Half (zH TI) in
open VG.Impl.Fe48.X86_64.P521Comb8 (half halfZ zName) in
/-- A part of the halves' code, in the middle. -/
theorem segM {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {l : List P521C6.Step}
    (hz : (Halves.wideC zName (half l)).isSome = true) {K K' : List EntS} {S S' : List (List Tm)}
    (hrun : ∀ h < 2, ∀ {t : State}, TI (Eh xy B h) t K S t →
      WP isa (P521Half.steps P521Half.CS P521Half.mulKLit l).inlineAll t (TI (Eh xy B h) t K' S'))
    {d a : State} (hF : Far24 base T 202752) (hM : MI (base := base) (T := T) xy B d a) (hA : At W8 base a)
    (hK : ∀ h < 2, HoldsW UW 0 11 (hview base W8 h a) K fun i => evF (Eh xy B h) (S.getD i [])) :
    WP isa (halfZ l).inlineAll a fun b => MI (base := base) (T := T) xy B d b ∧
      (∀ h < 2, HoldsW UW 0 11 (hview base W8 h b) K' fun i => evF (Eh xy B h) (S'.getD i [])) ∧
      Unch base (zH.map fun w => (2 * w.1, 2 * w.2)) a.mem b.mem ∧
      (∀ h < 2, Unch base zH (hmem base W8 h a.mem) (hmem base W8 h b.mem)) ∧ b.gpr .rbx = a.gpr .rbx := by
  refine WP.mono (seg_ok (halfZ_eq hz) hrun hA hK hM.kw) fun b ⟨Ab, Fb, Kb, sb, Hb⟩ => ?_
  have U2 : Unch base (zH.map fun w => (2 * w.1, 2 * w.2)) a.mem b.mem :=
    unch_halves (by decide) (by decide) (by decide) (Hb 0 (by decide)).2 (Hb 1 (by decide)).2 Fb.mem
  exact ⟨hM.mv hF Kb (by decide) sb U2 (by decide), fun h hh => (Hb h hh).1, U2, fun h hh => (Hb h hh).2,
    Kb.gpr .rbx (by decide)⟩

theorem lateBlk_ok (s : State) (v : Nat) (i2 : (BitVec.ofNat 32 (2 * v)).signExtend 64 = BitVec.ofNat 64 (2 * v)) :
    WP isa (.block (P521Tree.setR10 P521.Comb.KC ++
      ([.mov .r15 (.reg .rdi), .alu .add .r15 (.imm (BitVec.ofNat 32 (2 * v)))] : List Instr)))
      s fun t => (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 P521.Comb.KC ∧ t.gpr .r15 = s.gpr .rdi + BitVec.ofNat 64 (2 * v) ∧
        t.mem = s.mem) ∧ KeepRegs [.r10, .r15] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 P521.Comb.KC).signExtend 64 = BitVec.ofNat 64 P521.Comb.KC := by decide
  simp only [P521Tree.setR10, List.cons_append, List.nil_append]
  xrun [i1, i2]

/-- A late leaf, at `2 v`, then the masks and pointers reset. -/
theorem lateM {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {d b : State} (hF : Far24 base T 202752)
    (hM : MI (base := base) (T := T) xy B d b) {v j : Nat} (hj : j + 4 ≤ 44) (hb : b.gpr .rbx = BitVec.ofNat 64 j)
    (hv : 8768 ≤ 2 * v ∧ 2 * v + 1408 ≤ 24576)
    (i2 : (BitVec.ofNat 32 (2 * v)).signExtend 64 = BitVec.ofNat 64 (2 * v)) :
    WP isa (.seq (P521Comb8.late v).inlineAll (.block P521Comb8.reset)) b fun f => MI (base := base) (T := T) xy B d f ∧
      At W8 base f ∧ f.gpr .rbx = BitVec.ofNat 64 (j + 4) ∧ LeafAt8 xy B base f.mem (2 * v) j ∧
      Unch base (eW ++ [(2 * v, 1408)]) b.mem f.mem := by
  show WP isa (.seq (.seq (.block _) P521Comb8.leafCode.inlineAll) (.block P521Comb8.reset)) b _
  refine WP.seq (WP.seq (WP.mono_syms (lateBlk_ok b v i2) fun c ⟨⟨c10, c15, cm⟩, kc⟩ sc => ?_))
  have bdi := hM.s8.rdi
  have Cc : CR base c := ⟨hM.s8.of_keepRegs kc (by decide), by rw [cm]; exact hM.kat, by rw [c10, bdi]; rfl⟩
  have Ec : HEnt base T xy B c := ⟨VG.Proof.Fe48.X86_64.P521.HComb.HTab.mv hM.ent.tab hF kc.rd kc.wr (W := [])
    (by rw [cm]; exact Unch.refl _ _ _) (by intro w hw; simp at hw) sc, by rw [cm]; exact hM.ent.dg⟩
  have Mc : MI (base := base) (T := T) xy B d c :=
    hM.mv hF kc (by decide) sc (W := []) (by rw [cm]; exact Unch.refl _ _ _) (by intro w hw; simp at hw)
  refine WP.mono (leaf_ok hF Cc Ec (hM.s24.of_keepRegs kc (by decide)) hj (by rw [kc.gpr .rbx (by decide)]; exact hb)
    (by rw [c15, bdi]) ⟨by omega, by omega, Or.inr (by omega)⟩) fun e he => ?_
  have Me : MI (base := base) (T := T) xy B d e := Mc.mv hF he.keep (by decide) he.syms he.unch (fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> decide
    · rw [List.mem_singleton.1 hw]; unfold MidW; dsimp only; omega)
  refine WP.mono (reset_ok he.scr) fun f ⟨Af, fm, kf, sf⟩ => ?_
  refine ⟨Me.mv hF kf (by decide) sf (W := []) (by rw [fm]; exact Unch.refl _ _ _) (by intro w hw; simp at hw), Af,
    by rw [kf.gpr .rbx (by decide), he.rbx]; simp only [dg, show ¬ 8 < 8 from by decide, ↓reduceIte], ?_, ?_⟩
  · rw [fm]; exact he.leafAt
  · rw [fm, ← cm]; exact he.unch

theorem getD_app_lt' {α : Type} (a b : List α) (d : α) {i : Nat} (hi : i < a.length) :
    (a ++ b).getD i d = a.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_app_ge' {α : Type} (a b : List α) (d : α) {i : Nat} (hi : a.length ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-- Elements before a late leaf and the leaf's, as one list. -/
theorem holds_join {xy : Nat → Nat → Fin p × Fin p} {B h : Nat} {u : State} {K L : List EntS} {S M : List (List Tm)}
    (hl : K.length = S.length) (H1 : HoldsW UW 0 11 u K fun i => evF (Eh xy B h) (S.getD i []))
    (H2 : HoldsW UW 0 11 u L fun i => evF (Eh xy B h) (M.getD i [])) :
    HoldsW UW 0 11 u (K ++ L) fun i => evF (Eh xy B h) ((S ++ M).getD i []) :=
  (H1.mk H2).congr fun i _ => by
    by_cases hi : i < K.length
    · simp only [hi, ↓reduceIte]; rw [getD_app_lt' _ _ _ (by omega)]
    · simp only [hi, ↓reduceIte]; rw [getD_app_ge' _ _ _ (by omega), hl]

theorem leafD_v (q : Nat) (hq : q < 9) : leafD q = 2 * (leafD q / 2) ∧ leafD q / 2 % 32 = 0 ∧ leafD q / 2 + 704 ≤ W8 := by
  unfold leafD W8; split <;> omega

open VG.Proof.Fe48.X86_64.P521Half (hO hO_ok hK0 hS0 hE2 hT2 hK3 hS3 hE4 hT4 hK5 hS5 hK12 hS12 run0 run1 run2) in
open VG.Impl.Fe48.X86_64.P521Comb8 (halfZ late reset) in
/-- The halves' code, with leaves 9 and 10 between its parts. -/
theorem mid8_ok {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {d : State} (hF : Far24 base T 202752)
    (hc : CR base d) (he : HEnt base T xy B d) (hS : Scr d base 24576) (hb : d.gpr .rbx = BitVec.ofNat 64 36)
    (hL : ∀ q < 9, LeafAt8 xy B base d.mem (leafD q) (4 * q))
    (hcw : ∀ h < 2, ∀ j < 44, word (hmem base W8 h d.mem) base (P521Half.CS + 8 * j) = BitVec.ofNat 64 (cwN >>> (64 * j)))
    (hkw : ∀ h < 2, ∀ j < 60, word (hmem base W8 h d.mem) base (P521Half.KT + 8 * j) = BitVec.ofNat 64 (kwN >>> (64 * j))) :
    WP isa (.seq (.block reset) (.seq (halfZ P521Half.stepsH0).inlineAll (.seq (late 5568).inlineAll
      (.seq (.block reset) (.seq (halfZ P521Half.stepsH1).inlineAll (.seq (late 11552).inlineAll
      (.seq (.block reset) (halfZ P521Half.stepsH2).inlineAll))))))) d fun f =>
      MI (base := base) (T := T) xy B d f ∧
      ∀ h < 2, HoldsW UW 0 11 (hview base W8 h f) hK12 fun i => evF (Eh xy B h) (hS12.getD i []) := by
  have hok : ∀ h, ∀ q ∈ hO, Eh xy B h q.1 = evF (Eh xy B h) q.2.1 * evF (Eh xy B h) q.2.2 :=
    fun h => envO_ok hO 92 _ hO_ok
  have M0 : MI (base := base) (T := T) xy B d d :=
    ⟨hc.scr, hc.kok, he, hS, ⟨fun _ _ => rfl, rfl, rfl⟩, rfl, Unch.refl _ _ _, hkw⟩
  refine WP.seq (WP.mono (reset_ok hS) fun a ⟨Aa, am, ka, sa⟩ => ?_)
  have Ma : MI (base := base) (T := T) xy B d a :=
    M0.mv hF ka (by decide) sa (W := []) (by rw [am]; exact Unch.refl _ _ _) (by intro w hw; simp at hw)
  have K0 : ∀ h < 2, HoldsW UW 0 11 (hview base W8 h a) hK0 fun i => evF (Eh xy B h) (hS0.getD i []) :=
    fun h hh => holds0 (base := base) (u := hview base W8 h a) Aa.scr.rdi (fun q hq => by
        obtain ⟨e1, e2, e3⟩ := leafD_v q hq
        have hl : LeafAt8 xy B base a.mem (2 * (leafD q / 2)) (4 * q) := by rw [← e1, am]; exact hL q hq
        exact leafAt_view (base := base) (h := h) hl hh e2 e3)
      (fun j hj => by show word (hmem base W8 h a.mem) _ _ = _; rw [am]; exact hcw h hh j hj)
  refine WP.seq (WP.mono (segM P521Comb8.hz0 (fun h _ t ht => run0 (Eh xy B h) (hok h) ht) hF Ma Aa K0)
    fun b ⟨Mb, Hb, _, _, bbx⟩ => ?_)
  refine P521.HComb.wpAssoc (WP.seq (WP.mono (lateM hF Mb (j := 36) (by decide)
    (by rw [bbx, ka.gpr .rbx (by decide), hb]) (by decide) (by decide)) fun c ⟨Mc, Ac, cbx, Lc, Uc⟩ => ?_))
  have K3 : ∀ h < 2, HoldsW UW 0 11 (hview base W8 h c) hK3 fun i => evF (Eh xy B h) (hS3.getD i []) := fun h hh => by
    obtain ⟨e1, e2, e3⟩ := hK3_eq
    rw [e1, e2]
    refine holds_join e3 (holdsW_unchV (t := hview base W8 h b) (t' := hview base W8 h c) Mb.s8.rdi Mc.s8.rdi (Hb h hh)
      (unch_view2 hh (Wv := [(1440, 96), (3616, 288), (5568, 704)]) (by decide) (Uc.cover (by decide))) hE2_kept) ?_
    have := leafAt_view (base := base) (h := h) Lc hh (by decide) (by decide)
    exact holdsLate (r := 0) (b := 206) (by decide) (by decide) Mc.s8.rdi this
  refine WP.seq (WP.mono (segM P521Comb8.hz1 (fun h _ t ht => run1 (Eh xy B h) (hok h) ht) hF Mc Ac K3)
    fun b1 ⟨Mb1, Hb1, _, _, b1bx⟩ => ?_)
  refine P521.HComb.wpAssoc (WP.seq (WP.mono (lateM hF Mb1 (j := 40) (by decide)
    (by rw [b1bx, cbx]) (by decide) (by decide)) fun c1 ⟨Mc1, Ac1, _, Lc1, Uc1⟩ => ?_))
  have K5 : ∀ h < 2, HoldsW UW 0 11 (hview base W8 h c1) hK5 fun i => evF (Eh xy B h) (hS5.getD i []) := fun h hh => by
    obtain ⟨e1, e2, e3⟩ := hK5_eq
    rw [e1, e2]
    refine holds_join e3 (holdsW_unchV (t := hview base W8 h b1) (t' := hview base W8 h c1) Mb1.s8.rdi Mc1.s8.rdi (Hb1 h hh)
      (unch_view2 hh (Wv := [(1440, 96), (3616, 288), (11552, 704)]) (by decide) (Uc1.cover (by decide))) hE4_kept) ?_
    have := leafAt_view (base := base) (h := h) Lc1 hh (by decide) (by decide)
    exact holdsLate (r := 1) (b := 393) (by decide) (by decide) Mc1.s8.rdi this
  exact WP.mono (segM P521Comb8.hz2 (fun h _ t ht => run2 (Eh xy B h) (hok h) ht) hF Mc1 Ac1 K5)
    fun f ⟨Mf, Hf, _⟩ => ⟨Mf, Hf⟩

end Mid

end VG.Proof.Fe48.X86_64.P521Comb8
