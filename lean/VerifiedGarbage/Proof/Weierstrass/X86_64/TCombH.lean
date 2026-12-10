module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJP
public import VerifiedGarbage.Proof.Weierstrass.JacMul
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Law3
import VerifiedGarbage.Proof.Weierstrass.X86_64.JacDouble
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The comb of every other window on x86-64

`TCombCfg.combH` (`Impl/Weierstrass/X86_64/TCombJ.lean`), from tables for
every other window (`st = 2`): the odd windows' comb (`odd`, the first
`J - 1` tables) sums `O` into `A` (`firstLoopJ_ok`), `w` doublings
(`dblsH_ok`) give `2^w O`, in projective coordinates (`outJQ_ok`), copied
to `sv`; the even windows' comb (`tcombJS_ok`) sums `E` into `A`, and the
complete addition (`rcb3_ok`, `Law.add3`) `E + 2^w O` into `D`, copied to
`A` (`combH_ok`). Each comb's additions never meet equal points (`SNe`, of
both: `HalfOk`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open Spec.Weierstrass

/-! ## The odd windows' comb: the first `J - 1` tables -/

theorem tcombWords_take (n R p i : Nat) (tbl : List (List (Nat × Nat))) :
    tcombWords n R p tbl = tcombWords n R p (tbl.take i) ++ tcombWords n R p (tbl.drop i) := by
  calc tcombWords n R p tbl = tcombWords n R p (tbl.take i ++ tbl.drop i) := by rw [List.take_append_drop]
    _ = _ := by simp only [tcombWords, List.flatMap_append]

theorem TblMem.left {s : State} {T : Addr} {a b : List (BitVec 64)} (h : TblMem s T (a ++ b)) :
    TblMem s T a := by
  obtain ⟨r, hr, hc⟩ := h.rd
  refine ⟨⟨r, hr, ?_⟩, fun i hi => ?_⟩
  · simp only [Region.Contains, List.length_append] at hc ⊢; omega_using [hc]
  · rw [h.val i (by rw [List.length_append]; omega_using [hi]), List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    ← List.getD_eq_getElem?_getD]

/-- What the odd windows' comb reads, from the comb's. -/
theorem TCombFixed.odd {K : TCombCfg} {C : Curve} {base : Addr} {size k : Nat} {s : State} {T : Addr}
    {n R : Nat} {tbl : List (List (Nat × Nat))} (hF : TCombFixed K C base size s k T (tcombWords n R C.p tbl)) :
    TCombFixed K.odd C base size s k T (tcombWords n R C.p (tbl.take (K.J - 1))) := by
  rw [tcombWords_take n R C.p (K.J - 1)] at hF
  exact ⟨hF.b, hF.ro_lt, hF.zero, hF.bits, hF.k_lt, hF.tsym, hF.tbl.left,
    fun i hi => hF.out i (by rw [List.length_append]; omega_using [hi])⟩

/-- The odd windows' comb's constants. -/
theorem TCombValsJ.odd {K : TCombCfg} {C : Curve} {tbl : List (List (Nat × Nat))} (hV : TCombValsJ K C tbl)
    (hJ3 : 3 ≤ K.J) : TCombValsJ K.odd C (tbl.take (K.J - 1)) where
  len := by rw [List.length_take, hV.len]; show min (K.J - 1) K.J = K.J - 1; omega_using []
  lenH j hj := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show j < K.J - 1 from hj),
      ← List.getD_eq_getElem?_getD]
    exact hV.lenH j (by show j < K.J; have : j < K.J - 1 := hj; omega_using [this])
  unit := hV.unit
  one_lt := hV.one_lt
  one := hV.one
  entry j hj m hm := by
    have e : combAt (tbl.take (K.J - 1)) j m = combAt tbl j m := by
      simp only [combAt]
      rw [List.getD_eq_getElem?_getD (l := List.take _ tbl), List.getElem?_take_of_lt (show j < K.J - 1 from hj),
        ← List.getD_eq_getElem?_getD]
    rw [e]
    exact hV.entry j (by show j < K.J; have : j < K.J - 1 := hj; omega_using [this]) m hm
  J2 := by show 2 ≤ K.J - 1; omega_using [hJ3]
  st1 := hV.st1
  st31 := hV.st31
  nbs i hi := by
    have hi' : i < K.J - 1 := hi
    have h := hV.nbs (i + 1) (by omega_using [hi'])
    have h1 := hV.st1
    show K.w * (K.st * i + 1) + K.w ≤ K.nb
    have hwo : K.w * (K.st * (i + 1) + K.wo) + K.w ≥ K.w * (K.st * i + 1) + K.w :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (by rw [Nat.mul_succ]; omega_using [h1])) _
    omega_using [h, hwo]

/-- The odd windows' comb's layout. -/
theorem TCombLay.odd {K : TCombCfg} {size : Nat} (hL : TCombLay K size) (hJ2 : 2 ≤ K.J) :
    TCombLay K.odd size := by
  have hJ := hL.comb.J
  have hb := hL.comb.bits
  rw [TCombCfg.toComb_J] at hJ hb
  have hbw := hL.comb.bits_w
  rw [TCombCfg.toComb_J] at hbw
  dsimp only [TCombCfg.toComb] at hb hbw
  refine ⟨⟨hL.comb.lay, hL.comb.add, hL.comb.ro, hL.comb.nodup, ?_, ?_, hL.comb.bits4, ?_⟩,
    hL.w, hL.kbytes, hL.bits, hL.bits_w, hL.bits_sl, hL.n, hL.exy, hL.tbl, ?_⟩
  · rw [TCombCfg.toComb_J]; show 1 ≤ K.J - 1 ∧ K.J - 1 ≤ 4096; omega_using [hJ, hJ2]
  · rw [TCombCfg.toComb_J]; show K.bits + 4 * (K.J - 1) ≤ size; omega_using [hb]
  · intro w hw
    rw [TCombCfg.toComb_J]
    have := hbw w hw
    show K.bits + 4 * (K.J - 1) ≤ w.1 ∨ w.1 + w.2 ≤ K.bits
    omega_using [this]
  · show K.w * (K.J - 1) ≤ K.nb
    have := hL.nbw
    have : K.w * (K.J - 1) ≤ K.w * K.J := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega_using [this, hL.nbw]

/-! ## The doublings -/

/-- `dblJ` doubles (for `a = -3`). -/
theorem jdblOk_dblJ {C : Curve} (hC : Law C) (ha : AM3 C) : JDblOk C dblJ :=
  ⟨dblJN, dblJN_ok, dblJ_eq, fun e _ hQ hJ => InvJ.dbl' hC ha hQ hJ (dblJN_run e)⟩

private theorem pkTrans {M : Mod} {base : Addr} {W : List Nat} {s t u : State}
    (h1 : ProgKeep M base W s t) (h2 : ProgKeep M base W t u) : ProgKeep M base W s u :=
  ⟨fun r hr => (h2.gpr r hr).trans (h1.gpr r hr), h2.rd.trans h1.rd,
    h2.wr.trans h1.wr, fun x hx ht => (h2.mem x hx ht).trans (h1.mem x hx ht)⟩

/-- A doubling of `[a]G` in `p` into `o`: `[2a]G`, with the slots that it
reads valid in `o`'s stead. -/
theorem dblStepH_ok {M : Mod} {C : Curve} [NeZero C.p] {base : Addr} {size : Nat} {Sl : Nat → Prop}
    (hL : Lay M size Sl) (hm : UnitMod C.p (2 ^ (64 * M.n))) (hC : Law C) (hM3 : AM3 C)
    (hG : onCurve C (G C) = true) {S : RcbSlots} {p o : Pt} (hA : RcbApart S p p o)
    (hSl : ∀ x ∈ rcbW S o ++ rcbR S p p, Sl x) {s : State}
    (hI : Inv M base size C.p Sl (rcbR S p p) (tmv C M.n base s) s) {a : Int}
    (hJ : InvJ C (tmv C M.n base s p.x) (tmv C M.n base s p.y) (tmv C M.n base s p.z) (zmul a (G C))) :
    WP isa (fprogB M (dblJ S p o)).inline s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size C.p Sl (rcbR S o o) (tmv C M.n base s') s' ∧
      InvJ C (tmv C M.n base s' o.x) (tmv C M.n base s' o.y) (tmv C M.n base s' o.z) (zmul (2 * a) (G C)) := by
  refine WP.mono (jacDouble_ok hL hm (jdblOk_dblJ hC hM3) hA hSl hI (fun x hx => hx)
    (hC.onCurve_zmul hG a) hJ) fun s' ⟨k, I, J⟩ => ⟨k, ?_, ?_⟩
  · obtain hsub : ∀ x ∈ rcbR S o o, x ∈ [o.x, o.y, o.z] ++ rcbR S p p := by
      intro x hx
      simp only [rcbR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]
    exact ⟨I.scr, I.mod, fun x hx => I.sl x (hsub x hx), fun x hx => I.lt x (hsub x hx), fun _ _ => rfl⟩
  · obtain e : ∀ x ∈ [o.x, o.y, o.z], tmv C M.n base s' x = runOps (dblJ S p o) (tmv C M.n base s) x :=
      fun x hx => I.val x (List.mem_append_left _ hx)
    rw [e _ (by simp), e _ (by simp), e _ (by simp), show 2 * a = a + a by omega_using [],
      ← hC.add_zmul hG]
    exact J

/-- `i` doublings of `[a]G` in `p`, alternately into `q` and `p`: `[2^i a]G`
in `p` for an even `i`, else in `q`. -/
theorem dblsAlt_ok (K : TCombCfg) {M : Mod} {C : Curve} [NeZero C.p] {base : Addr} {size : Nat}
    {Sl : Nat → Prop} (hL : Lay M size Sl) (hm : UnitMod C.p (2 ^ (64 * M.n))) (hC : Law C) (hM3 : AM3 C)
    (hG : onCurve C (G C) = true) (hSa : Sl K.S.a) (hSb : Sl K.S.b3) :
    ∀ (i : Nat) (p q : Pt) (a : Int) (s : State), RcbApart K.S p p q → RcbApart K.S q q p →
      (∀ x ∈ rcbW K.S p, Sl x) → (∀ x ∈ rcbW K.S q, Sl x) →
      Inv M base size C.p Sl (rcbR K.S p p) (tmv C M.n base s) s →
      InvJ C (tmv C M.n base s p.x) (tmv C M.n base s p.y) (tmv C M.n base s p.z) (zmul a (G C)) →
      WP isa (fprogB M (K.dblsAlt p q i)).inline s fun s' => ProgKeep M base (rcbW K.S p ++ rcbW K.S q) s s' ∧
        Inv M base size C.p Sl (rcbR K.S (if i % 2 = 0 then p else q) (if i % 2 = 0 then p else q))
          (tmv C M.n base s') s' ∧
        InvJ C (tmv C M.n base s' (if i % 2 = 0 then p else q).x) (tmv C M.n base s' (if i % 2 = 0 then p else q).y)
          (tmv C M.n base s' (if i % 2 = 0 then p else q).z) (zmul (2 ^ i * a) (G C))
  | 0, p, q, a, s, _, _, _, _, hI, hJ => by
    exact WP.block_nil ⟨ProgKeep.refl _ _ _ s, hI, by rw [show (2 : Int) ^ 0 * a = a by grind]; exact hJ⟩
  | i + 1, p, q, a, s, hA, hA', hp, hq, hI, hJ => by
    rw [TCombCfg.dblsAlt, fprogB_append_iff]
    obtain hSl : ∀ x ∈ rcbW K.S q ++ rcbR K.S p p, Sl x := by
      intro x hx
      simp only [List.mem_append, rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h | h | h | h | h | h
      · exact hq x h
      · exact h ▸ hSa
      · exact h ▸ hSb
      all_goals exact hp x (by simp [rcbW, h])
    refine WP.mono (dblStepH_ok hL hm hC hM3 hG hA hSl hI hJ) fun s₁ ⟨k₁, I₁, J₁⟩ =>
      WP.mono (dblsAlt_ok K hL hm hC hM3 hG hSa hSb i q p (2 * a) s₁ hA' hA hq hp I₁ J₁) fun s₂ ⟨k₂, I₂, J₂⟩ => ?_
    obtain e : (if (i + 1) % 2 = 0 then p else q) = (if i % 2 = 0 then q else p) := by
      by_cases h : i % 2 = 0
      · simp only [h, show ¬ ((i + 1) % 2 = 0) by omega_using [h], ↓reduceIte]
      · simp only [h, show (i + 1) % 2 = 0 by omega_using [h], ↓reduceIte]
    rw [e, show (2 : Int) ^ (i + 1) * a = 2 ^ i * (2 * a) by rw [Int.pow_succ]; grind]
    exact ⟨pkTrans (k₁.mono fun w h => List.mem_append_right _ h)
      (k₂.mono fun w h => by rcases List.mem_append.mp h with h | h <;> simp [h]), I₂, J₂⟩

/-- The `w` doublings of `[a]G` in `A` (`dblsH`), for an odd `w ≥ 3`: `[2^w a]G` in `A`. -/
theorem dblsH_ok (K : TCombCfg) {M : Mod} {C : Curve} [NeZero C.p] {base : Addr} {size : Nat}
    {Sl : Nat → Prop} (hL : Lay M size Sl) (hm : UnitMod C.p (2 ^ (64 * M.n))) (hC : Law C) (hM3 : AM3 C)
    (hG : onCurve C (G C) = true) (hSa : Sl K.S.a) (hSb : Sl K.S.b3) (hw : K.w % 2 = 1) (hw3 : 3 ≤ K.w)
    {sv : Pt} (hA1 : RcbApart K.S K.A K.A sv) (hA2 : RcbApart K.S sv sv K.D) (hA3 : RcbApart K.S K.D K.D K.A)
    (hA4 : RcbApart K.S K.A K.A K.D) (hSA : ∀ x ∈ rcbW K.S K.A, Sl x) (hSD : ∀ x ∈ rcbW K.S K.D, Sl x)
    (hSv : ∀ x ∈ rcbW K.S sv, Sl x) {s : State} (hI : Inv M base size C.p Sl (rcbR K.S K.A K.A) (tmv C M.n base s) s)
    {a : Int} (hJ : InvJ C (tmv C M.n base s K.A.x) (tmv C M.n base s K.A.y) (tmv C M.n base s K.A.z) (zmul a (G C))) :
    WP isa (fprogB M (K.dblsH sv)).inline s fun s' =>
      ProgKeep M base (rcbW K.S K.A ++ rcbW K.S K.D ++ rcbW K.S sv) s s' ∧
      Inv M base size C.p Sl (rcbR K.S K.A K.A) (tmv C M.n base s') s' ∧
      InvJ C (tmv C M.n base s' K.A.x) (tmv C M.n base s' K.A.y) (tmv C M.n base s' K.A.z)
        (zmul (2 ^ K.w * a) (G C)) := by
  obtain hsl : ∀ {p o : Pt}, (∀ x ∈ rcbW K.S o, Sl x) → (∀ x ∈ rcbW K.S p, Sl x) →
      ∀ x ∈ rcbW K.S o ++ rcbR K.S p p, Sl x := fun ho hp x hx => by
    simp only [List.mem_append, rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h | h | h | h
    · exact ho x h
    · exact h ▸ hSa
    · exact h ▸ hSb
    all_goals exact hp x (by simp [rcbW, h])
  unfold TCombCfg.dblsH
  rw [fprogB_append_iff, fprogB_append_iff]
  refine WP.mono (dblStepH_ok hL hm hC hM3 hG hA1 (hsl hSv hSA) hI hJ) fun s₁ ⟨k₁, I₁, J₁⟩ =>
    WP.mono (dblStepH_ok hL hm hC hM3 hG hA2 (hsl hSD hSv) I₁ J₁) fun s₂ ⟨k₂, I₂, J₂⟩ =>
    WP.mono (dblsAlt_ok K hL hm hC hM3 hG hSa hSb (K.w - 2) K.D K.A _ s₂ hA3 hA4 hSD hSA I₂ J₂)
      fun s₃ ⟨k₃, I₃, J₃⟩ => ?_
  have hodd : (K.w - 2) % 2 = 1 := by omega_using [hw, hw3]
  simp only [hodd, Nat.one_ne_zero, ↓reduceIte] at I₃ J₃
  have e : (2 : Int) ^ (K.w - 2) * (2 * (2 * a)) = 2 ^ K.w * a := by
    obtain ⟨v, hv⟩ : ∃ v, K.w = v + 2 := ⟨K.w - 2, by omega_using [hw3]⟩
    rw [hv, Nat.add_sub_cancel, Int.pow_succ, Int.pow_succ]; grind
  rw [e] at J₃
  exact ⟨pkTrans (pkTrans (k₁.mono fun w h => by simp [h]) (k₂.mono fun w h => by simp [h]))
    (k₃.mono fun w h => by rcases List.mem_append.mp h with h | h <;> simp [h]), I₃, J₃⟩

/-! ## In the comb's modulus for code that runs once (`cold`) -/

/-- `dblsH_ok` for the code that runs once. -/
theorem dblsHC_ok (K : TCombCfg) {C : Curve} [NeZero C.p] {base : Addr} {size : Nat}
    {Sl : Nat → Prop} (hL : Lay K.M size Sl) (hm : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) (hM3 : AM3 C)
    (hG : onCurve C (G C) = true) (hSa : Sl K.S.a) (hSb : Sl K.S.b3) (hw : K.w % 2 = 1) (hw3 : 3 ≤ K.w)
    {sv : Pt} (hA1 : RcbApart K.S K.A K.A sv) (hA2 : RcbApart K.S sv sv K.D) (hA3 : RcbApart K.S K.D K.D K.A)
    (hA4 : RcbApart K.S K.A K.A K.D) (hSA : ∀ x ∈ rcbW K.S K.A, Sl x) (hSD : ∀ x ∈ rcbW K.S K.D, Sl x)
    (hSv : ∀ x ∈ rcbW K.S sv, Sl x) {s : State} (hs : Scr s base size) (hMs : ModOkW K.M size C.p s.mem base)
    (hSlR : ∀ x ∈ rcbR K.S K.A K.A, Sl x) (hlt : ∀ x ∈ rcbR K.S K.A K.A, wordsVal s.mem base x K.M.n < C.p)
    {a : Int} (hJ : InvJ C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z) (zmul a (G C))) :
    WP isa (fprogB K.cold (K.dblsH sv)).inline s fun s' =>
      ProgKeep K.M base (rcbW K.S K.A ++ rcbW K.S K.D ++ rcbW K.S sv) s s' ∧ Scr s' base size ∧
      (∀ x ∈ rcbR K.S K.A K.A, wordsVal s'.mem base x K.M.n < C.p) ∧
      InvJ C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (2 ^ K.w * a) (G C)) := by
  unfold TCombCfg.cold
  split
  · exact WP.mono (dblsH_ok K (M := { K.M with inl := false }) (hL.inl false) hm hC hM3 hG hSa hSb hw hw3
      hA1 hA2 hA3 hA4 hSA hSD hSv ⟨hs, hMs.inl false, hSlR, hlt, fun _ _ => rfl⟩ hJ)
      fun _ ⟨P, I, J⟩ => ⟨P.of_inl, I.scr, I.lt, J⟩
  · rename_i f _
    exact WP.mono (dblsH_ok K (M := coldMod f K.M) ⟨hL.le, hL.apart, hL.mo, hL.tmp⟩ hm hC hM3 hG hSa hSb hw hw3
      hA1 hA2 hA3 hA4 hSA hSD hSv ⟨hs, hMs.coldMod f, hSlR, hlt, fun _ _ => rfl⟩ hJ)
      fun _ ⟨P, I, J⟩ => ⟨⟨P.gpr, P.rd, P.wr, P.mem⟩, I.scr, I.lt, J⟩

/-- `rcb3_ok` for the code that runs once, on the values of the slots. -/
theorem rcb3C_ok (K : TCombCfg) {C : Curve} [NeZero C.p] {base : Addr} {size : Nat}
    {Sl : Nat → Prop} (hL : Lay K.M size Sl) (hm : UnitMod C.p (2 ^ (64 * K.M.n))) {p q o : Pt}
    (hA : RcbApart K.S p q o) (hSl : ∀ x ∈ rcbW K.S o ++ rcbR K.S p q, Sl x) {s : State}
    (hs : Scr s base size) (hMs : ModOkW K.M size C.p s.mem base)
    (hlt : ∀ x ∈ rcbR K.S p q, wordsVal s.mem base x K.M.n < C.p) :
    WP isa (fprogB K.cold (rcb3 K.S p q o)).inline s fun s' =>
      ProgKeep K.M base (rcbW K.S o) s s' ∧ Scr s' base size ∧
      (∀ x ∈ [o.x, o.y, o.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (tmv C K.M.n base s' o.x, tmv C K.M.n base s' o.y, tmv C K.M.n base s' o.z) =
        VG.Proof.Weierstrass.rcbAdd3 (tmv C K.M.n base s K.S.b3) (tmv C K.M.n base s p.x)
          (tmv C K.M.n base s p.y) (tmv C K.M.n base s p.z) (tmv C K.M.n base s q.x)
          (tmv C K.M.n base s q.y) (tmv C K.M.n base s q.z) := by
  obtain hSlR : ∀ x ∈ rcbR K.S p q, Sl x := fun x hx => hSl x (List.mem_append_right _ hx)
  obtain hv : ∀ {M : Mod} {s' : State},
      Inv M base size C.p Sl ([o.x, o.y, o.z] ++ rcbR K.S p q) (runOps (rcb3 K.S p q o) (tmv C K.M.n base s)) s' →
      M.n = K.M.n →
      (∀ x ∈ [o.x, o.y, o.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      ∀ x ∈ [o.x, o.y, o.z], tmv C K.M.n base s' x = runOps (rcb3 K.S p q o) (tmv C K.M.n base s) x :=
    fun I hn => ⟨fun x hx => hn ▸ I.lt x (List.mem_append_left _ hx),
      fun x hx => by have := I.val x (List.mem_append_left _ hx); rw [hn] at this; exact this⟩
  obtain fin : ∀ {s' : State}, (∀ x ∈ [o.x, o.y, o.z], tmv C K.M.n base s' x = runOps (rcb3 K.S p q o) (tmv C K.M.n base s) x) →
      (runOps (rcb3 K.S p q o) (tmv C K.M.n base s) o.x, runOps (rcb3 K.S p q o) (tmv C K.M.n base s) o.y,
        runOps (rcb3 K.S p q o) (tmv C K.M.n base s) o.z) = VG.Proof.Weierstrass.rcbAdd3 (tmv C K.M.n base s K.S.b3) (tmv C K.M.n base s p.x)
          (tmv C K.M.n base s p.y) (tmv C K.M.n base s p.z) (tmv C K.M.n base s q.x)
          (tmv C K.M.n base s q.y) (tmv C K.M.n base s q.z) →
      (tmv C K.M.n base s' o.x, tmv C K.M.n base s' o.y, tmv C K.M.n base s' o.z) =
        VG.Proof.Weierstrass.rcbAdd3 (tmv C K.M.n base s K.S.b3) (tmv C K.M.n base s p.x)
          (tmv C K.M.n base s p.y) (tmv C K.M.n base s p.z) (tmv C K.M.n base s q.x)
          (tmv C K.M.n base s q.y) (tmv C K.M.n base s q.z) := fun he h => by
    rw [he _ (by simp), he _ (by simp), he _ (by simp), h]
  unfold TCombCfg.cold
  split
  · exact WP.mono (rcb3_ok (hL.inl false) hm hA hSl ⟨hs, hMs.inl false, hSlR, hlt, fun _ _ => rfl⟩ (fun x hx => hx))
      fun _ ⟨P, I, v⟩ => ⟨P.of_inl, I.scr, (hv I rfl).1, fin (hv I rfl).2 v⟩
  · rename_i f _
    exact WP.mono (rcb3_ok (M := coldMod f K.M) ⟨hL.le, hL.apart, hL.mo, hL.tmp⟩ hm hA hSl
      ⟨hs, hMs.coldMod f, hSlR, hlt, fun _ _ => rfl⟩ (fun x hx => hx))
      fun _ ⟨P, I, v⟩ => ⟨⟨P.gpr, P.rd, P.wr, P.mem⟩, I.scr, (hv I rfl).1, fin (hv I rfl).2 v⟩

/-! ## The comb of every other window -/

/-- The slots of `sv`, which `combH` writes besides the comb's. -/
def svW (sv : Pt) (n : Nat) : List (Nat × Nat) := [(sv.x, 8 * n), (sv.y, 8 * n), (sv.z, 8 * n)]

/-- Where `combH` keeps the odd windows' sum (`sv`): slots in the working
space apart from the comb's, the modulus, and the table of bits, distinct,
and apart from what the additions and doublings of `A`, `D` and `sv` read
and write. -/
structure HLay (K : TCombCfg) (size : Nat) (sv : Pt) : Prop where
  lay : Lay K.M size fun x => x ∈ combSlots K.toComb ++ [sv.x, sv.y, sv.z]
  out : ∀ x ∈ [sv.x, sv.y, sv.z], x ∉ combSlots K.toComb
  nd : sv.x ≠ sv.y ∧ sv.x ≠ sv.z ∧ sv.y ≠ sv.z
  bits : ∀ x ∈ [sv.x, sv.y, sv.z], K.bits + K.kbytes + 8 * K.zw ≤ x ∨ x + 8 * K.M.n ≤ K.bits
  a1 : RcbApart K.S K.A K.A sv
  a2 : RcbApart K.S sv sv K.D
  a3 : RcbApart K.S K.D K.D K.A
  a4 : RcbApart K.S K.A K.A K.D
  a5 : RcbApart K.S K.A sv K.D

theorem HLay.sv_tcombW {K : TCombCfg} {size : Nat} {sv : Pt} (hH : HLay K size sv) :
    ∀ x ∈ [sv.x, sv.y, sv.z], ∀ w ∈ tcombW K, x + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := by
  intro x hx w hw
  have hxs : x ∈ combSlots K.toComb ++ [sv.x, sv.y, sv.z] := List.mem_append_right _ hx
  simp only [tcombW, combW, List.mem_append, List.mem_map, List.mem_singleton] at hw
  rcases hw with (⟨y, hy, rfl⟩ | rfl) | rfl
  · have hy' := combWs_slots _ y hy
    exact hH.lay.apart x y hxs (List.mem_append_left _ hy') fun h => hH.out x hx (h ▸ hy')
  · exact hH.lay.tmp x hxs
  · have := hH.bits x hx; dsimp only; omega_using [this]

theorem HLay.mo {K : TCombCfg} {size : Nat} {sv : Pt} {m : Nat} {mem : Mem} {base : Addr} (hL : TCombLay K size)
    (hH : HLay K size sv) (hM : ModOkW K.M size m mem base) :
    ∀ w ∈ tcombW K ++ svW sv K.M.n, K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact tcombW_mo hL hM w h
  · simp only [svW, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact (hH.lay.mo sv.x (List.mem_append_right _ (by simp))).symm
    · exact (hH.lay.mo sv.y (List.mem_append_right _ (by simp))).symm
    · exact (hH.lay.mo sv.z (List.mem_append_right _ (by simp))).symm

theorem HLay.size {K : TCombCfg} {size : Nat} {sv : Pt} {C : Curve} {mem : Mem} {base : Addr} (hL : TCombLay K size)
    (hH : HLay K size sv) (hM : ModOkW K.M size C.p mem base) :
    ∀ w ∈ tcombW K ++ svW sv K.M.n, w.1 + w.2 ≤ size := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact tcombW_size hL hM w h
  · simp only [svW, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hH.lay.le sv.x (List.mem_append_right _ (by simp))
    · exact hH.lay.le sv.y (List.mem_append_right _ (by simp))
    · exact hH.lay.le sv.z (List.mem_append_right _ (by simp))

/-- What `combH` keeps from its start `s` to `s'`: what the comb and `sv`
take only changed. -/
structure HAt (K : TCombCfg) (base : Addr) (size : Nat) (T : Addr) (sv : Pt) (s s' : State) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (powClob K.M.n) s s'
  unch : Unch base (tcombW K ++ svW sv K.M.n) s.mem s'.mem
  tsym : s'.syms K.tsym = T

/-- The comb's fixed facts at a later state. -/
theorem HAt.fixed {K : TCombCfg} {C : Curve} {base : Addr} {size k : Nat} {T : Addr} {ws : List (BitVec 64)}
    {sv : Pt} {s s' : State} (hL : TCombLay K size) (hH : HLay K size sv) (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (hF : TCombFixed K C base size s k T ws) (h : HAt K base size T sv s s') :
    TCombFixed K C base size s' k T ws := by
  have hn := hs.nowrap
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s'.mem base x K.M.n = wordsVal s.mem base x K.M.n := fun x hx => by
    have hxs := combRo_slots x hx
    refine h.unch.wordsVal (fun w hw => ?_) (by
      have := hL.comb.lay.le x hxs; dsimp only [TCombCfg.toComb] at this; omega_using [this, hn])
    rcases List.mem_append.mp hw with hw | hw
    · exact tcombW_ro hL hx w hw
    · simp only [svW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;>
      · refine hH.lay.apart x _ (List.mem_append_left _ hxs) (List.mem_append_right _ (by simp)) fun e => ?_
        exact hH.out _ (by simp) (e ▸ hxs)
  have hz := hL.bits
  refine ⟨?_, fun x hx => (hro x hx) ▸ hF.ro_lt x hx, by rw [hro _ (by tcomb_mem)]; exact hF.zero,
    fun t ht => ?_, hF.k_lt, h.tsym, TblMem.of_unch hF.tbl (by rw [h.keep.rd, h.keep.wr]) h.unch
      (hH.size hL hM) hF.out, hF.out⟩
  · show toM _ _ _ = _
    rw [hro _ (by tcomb_mem)]; exact hF.b
  · rw [h.unch.byte (fun w hw => ?_) (by omega_using [hz, ht, hn])]
    · exact hF.bits t ht
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · have := hL.bits_w w hw; omega_using [this, ht]
      · simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega_using [ht]
    · simp only [svW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · have := hH.bits sv.x (by simp); dsimp only; omega_using [this, ht]
      · have := hH.bits sv.y (by simp); dsimp only; omega_using [this, ht]
      · have := hH.bits sv.z (by simp); dsimp only; omega_using [this, ht]

/-- The slots `combH`'s field operations use. -/
theorem hSlots (K : TCombCfg) (sv : Pt) :
    ∀ x ∈ rcbW K.S K.A ++ rcbW K.S K.D ++ rcbW K.S sv ++ [K.S.a, K.S.b3],
      x ∈ combSlots K.toComb ++ [sv.x, sv.y, sv.z] := by
  intro x hx
  simp only [rcbW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((h | h) | h) | h
  · rcases h with h | h | h | h | h | h | h | h | h <;> subst h <;> exact List.mem_append_left _ (by tcomb_mem)
  · rcases h with h | h | h | h | h | h | h | h | h <;> subst h <;> exact List.mem_append_left _ (by tcomb_mem)
  · rcases h with h | h | h | h | h | h | h | h | h <;> subst h
    · exact List.mem_append_left _ (by tcomb_mem)
    · exact List.mem_append_left _ (by tcomb_mem)
    · exact List.mem_append_left _ (by tcomb_mem)
    · exact List.mem_append_left _ (by tcomb_mem)
    · exact List.mem_append_left _ (by tcomb_mem)
    · exact List.mem_append_left _ (by tcomb_mem)
    · exact List.mem_append_right _ (by simp)
    · exact List.mem_append_right _ (by simp)
    · exact List.mem_append_right _ (by simp)
  · rcases h with h | h <;> subst h <;> exact List.mem_append_left _ (by tcomb_mem)

/-- What `combH`'s field operations write is the comb's or `sv`'s. -/
theorem hWrites (K : TCombCfg) (sv : Pt) :
    ∀ w ∈ (rcbW K.S K.A ++ rcbW K.S K.D ++ rcbW K.S sv).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)],
      w ∈ tcombW K ++ svW sv K.M.n := by
  intro w hw
  simp only [rcbW, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  simp only [tcombW, combW, combWs, rcbW, svW, TCombCfg.toComb]
  rcases hw with (((h | h) | h) | h)
  · rcases h with h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · rcases h with h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · rcases h with h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · subst h; simp

/-- After the odd windows' sum `[O]G` in projective coordinates in `A`
(`s₄`): `sv = A`, the even windows' comb into `A`, the complete addition
into `D`, and `A = D`: `[E + O]G` in `A`. -/
theorem combHTail_ok {K : TCombCfg} {C : Curve} {base : Addr} {size k : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hM3 : AM3 C)
    (hG : onCurve C (G C) = true) (hV : TCombValsJ K C tbl) (hpn : C.p < 2 ^ (64 * K.M.n))
    (hb1 : 1 ≤ K.bits) (hN : SNe C K.w K.st K.wo K.J k) {sv : Pt} (hH : HLay K size sv) {s s₄ : State}
    (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixed K C base size s k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (h₄ : HAt K base size T sv s s₄) (hlt₄ : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₄.mem base x K.M.n < C.p)
    {O : Int} (hR₄ : Rep C (tmv C K.M.n base s₄ K.A.x) (tmv C K.M.n base s₄ K.A.y) (tmv C K.M.n base s₄ K.A.z)
      (zmul O (G C))) :
    WP isa (Code.seq (.block (copyPt K.M.n sv K.A)) (.seq K.combJ
      (.seq (fprogB K.cold (rcb3 K.S K.A sv K.D)) (.block (copyPt K.M.n K.A K.D))))).inline s₄ fun s' =>
      KeepRegs (powClob K.M.n) s s' ∧ Unch base (tcombW K ++ svW sv K.M.n) s.mem s'.mem ∧
      ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (spart K.w K.st K.wo k K.J + O) (G C)) := by
  have hn := hs.nowrap
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hSl : ∀ x ∈ [sv.x, sv.y, sv.z, K.A.x, K.A.y, K.A.z],
      x ∈ combSlots K.toComb ++ [sv.x, sv.y, sv.z] := fun x hx =>
    hSlots K sv x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      simp only [rcbW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
                      rcases hx with h | h | h | h | h | h <;> simp only [h, true_or, or_true])
  obtain hrax : ∀ r ∈ [Reg.rax], r ∈ powClob K.M.n := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [powClob, clob]
  -- `sv = A`.
  refine WP.seq (WP.mono_syms (copyPt_ok h₄.scr (o := sv) (a := K.A) (n := K.M.n)
    (fun x hx => hH.lay.le x (hSl x hx))
    (fun x hx y hy hxy => hH.lay.apart x y (hSl x (List.mem_append_left [K.A.x, K.A.y, K.A.z] hx)) (hSl y hy) hxy)
    (fun x hx hA => hH.out x hx (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with h | h | h <;> rw [h] <;> tcomb_mem)) hH.nd) fun s₅ ⟨ex₅, ey₅, ez₅, k₅, O₅⟩ sy₅ => ?_)
  obtain H₅ : HAt K base size T sv s s₅ :=
    ⟨h₄.scr.of_keepRegs k₅ (by decide), h₄.keep.trans (k₅.mono hrax),
      (h₄.unch.trans O₅).mono fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact h
        · exact List.mem_append_right _ h,
      by rw [sy₅]; exact h₄.tsym⟩
  obtain hM₅ := hM.unch H₅.unch (hH.mo hL hM) hn
  -- The even windows.
  refine WP.seq (WP.mono_syms (tcombJS_ok hL hC hM3 hG hV hpn hb1 hN H₅.scr hM₅ (H₅.fixed hL hH hs hM hF))
    fun s₆ ⟨k₆, U₆, M₆, lt₆, R₆⟩ sy₆ => ?_)
  obtain H₆ : HAt K base size T sv s s₆ :=
    ⟨H₅.scr.of_keepRegs k₆ (rdi_not_powClob _), H₅.keep.trans k₆,
      (H₅.unch.trans U₆).mono fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact h
        · exact List.mem_append_left _ h,
      by rw [sy₆]; exact H₅.tsym⟩
  obtain hF₆ := H₆.fixed hL hH hs hM hF
  obtain esv : ∀ x ∈ [sv.x, sv.y, sv.z], wordsVal s₆.mem base x K.M.n = wordsVal s₅.mem base x K.M.n :=
    fun x hx => U₆.wordsVal (hH.sv_tcombW x hx) (by have := hH.lay.le x (List.mem_append_right _ hx); omega_using [this, hn])
  obtain hsvA : ∀ {x y : Nat}, x ∈ [sv.x, sv.y, sv.z] → wordsVal s₅.mem base x K.M.n = wordsVal s₄.mem base y K.M.n →
      wordsVal s₆.mem base x K.M.n = wordsVal s₄.mem base y K.M.n := fun hx h => (esv _ hx).trans h
  obtain e₆x := hsvA (by simp) ex₅
  obtain e₆y := hsvA (by simp) ey₅
  obtain e₆z := hsvA (by simp) ez₅
  -- The complete addition.
  obtain hSl7 : ∀ x ∈ rcbW K.S K.D ++ rcbR K.S K.A sv, x ∈ combSlots K.toComb ++ [sv.x, sv.y, sv.z] :=
    fun x hx => hSlots K sv x (by
      simp only [rcbW, rcbR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h
      · rcases h with h | h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]
      · rcases h with h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true])
  obtain hlt7 : ∀ x ∈ rcbR K.S K.A sv, wordsVal s₆.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h | h | h <;> subst h
    · exact hF₆.ro_lt _ (by tcomb_mem)
    · exact hF₆.ro_lt _ (by tcomb_mem)
    · exact lt₆ _ (by simp)
    · exact lt₆ _ (by simp)
    · exact lt₆ _ (by simp)
    · rw [e₆x]; exact hlt₄ _ (by simp)
    · rw [e₆y]; exact hlt₄ _ (by simp)
    · rw [e₆z]; exact hlt₄ _ (by simp)
  refine WP.seq (WP.mono_syms (rcb3C_ok K hH.lay hV.unit hH.a5 hSl7 H₆.scr M₆ hlt7)
    fun s₇ ⟨P₇, hs₇, lt₇, v₇⟩ _ => ?_)
  -- `A = D`.
  obtain hAD : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x, K.D.y, K.D.z], x ∈ combWs K.toComb := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem
  refine WP.mono (copyPt_ok hs₇ (o := K.A) (a := K.D) (n := K.M.n)
    (fun x hx => hle x (combWs_slots _ x (hAD x hx)))
    (fun x hx y hy hxy => hL.comb.apart₂ (hAD x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h <;> simp [h]))
      (hAD y hy) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₈ ⟨ex₈, ey₈, ez₈, k₈, O₈⟩ => ?_
  obtain U₈ : Unch base (tcombW K ++ svW sv K.M.n) s.mem s₈.mem :=
    ((H₆.unch.trans (ProgKeep.unch P₇)).trans O₈).mono fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · rcases List.mem_append.mp h with h | h
        · exact h
        · exact hWrites K sv w (by
            rcases List.mem_append.mp h with h | h
            · exact List.mem_append_left _ (by
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
                exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ hy)))
            · exact List.mem_append_right _ h)
      · exact hWrites K sv w (List.mem_append_left _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          simp only [rcbW, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false]
          rcases h with h | h | h <;> simp only [h, true_or, or_true]))
  obtain e : ∀ {t u : State} {x y : Nat}, wordsVal t.mem base x K.M.n = wordsVal u.mem base y K.M.n →
      tmv C K.M.n base t x = tmv C K.M.n base u y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
  refine ⟨((H₆.keep.trans ((⟨P₇.gpr, P₇.rd, P₇.wr⟩ : KeepRegs (clob K.M.n) s₆ s₇).mono clob_powClob)).trans
    (k₈.mono hrax)), U₈, hM.unch U₈ (hH.mo hL hM) hn, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex₈]; exact lt₇ _ (by simp)
    · rw [ey₈]; exact lt₇ _ (by simp)
    · rw [ez₈]; exact lt₇ _ (by simp)
  · rw [e ex₈, e ey₈, e ez₈]
    obtain Rsv : Rep C (tmv C K.M.n base s₆ sv.x) (tmv C K.M.n base s₆ sv.y) (tmv C K.M.n base s₆ sv.z)
        (zmul O (G C)) := by rw [e e₆x, e e₆y, e e₆z]; exact hR₄
    rw [hF₆.b] at v₇
    rw [← hC.add_zmul hG]
    exact hC.add3 hM3 (hC.onCurve_zmul hG _) (hC.onCurve_zmul hG _) R₆ Rsv v₇.symm

/-- `combH`: from tables for every other window (`TCombValsJ`, `st` windows
apart), the even windows' sum `E` (`spart … wo … J`) and `2^w` times the odd
ones' `O` (`spart … 1 … (J - 1)`), `[E + 2^w O]G` into `A`, in projective
coordinates, where neither comb's additions meet equal points (`SNe`); only
`powClob`, `tcombW` and `sv` change. -/
theorem combH_ok {K : TCombCfg} {C : Curve} {base : Addr} {size k : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hM3 : AM3 C)
    (hG : onCurve C (G C) = true) (hV : TCombValsJ K C tbl) (hpn : C.p < 2 ^ (64 * K.M.n))
    (hb1 : 1 ≤ K.bits) (hJ3 : 3 ≤ K.J) (hw : K.w % 2 = 1) (hw3 : 3 ≤ K.w)
    (hN : SNe C K.w K.st K.wo K.J k) (hNo : SNe C K.w K.st 1 (K.J - 1) k) {sv : Pt} (hH : HLay K size sv)
    {s : State} (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixed K C base size s k T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) :
    WP isa (K.combH sv).inline s fun s' =>
      KeepRegs (powClob K.M.n) s s' ∧ Unch base (tcombW K ++ svW sv K.M.n) s.mem s'.mem ∧
      ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (spart K.w K.st K.wo k K.J + 2 ^ K.w * spart K.w K.st 1 k (K.J - 1)) (G C)) := by
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hS := hSlots K sv
  unfold TCombCfg.combH
  -- The odd windows.
  refine firstLoopJ_ok (hL.odd (by omega_using [hJ3])) hC hM3 hG (hV.odd hJ3) hpn hb1 hNo hs hM hF.odd
    fun s₂ I₂ => ?_
  obtain H₂ : HAt K base size T sv s s₂ := ⟨I₂.scr, I₂.keep, I₂.unch.mono fun w hw => List.mem_append_left _ hw, I₂.tsym⟩
  obtain hF₂ := H₂.fixed hL hH hs hM hF
  obtain hlt₂ : ∀ x ∈ rcbR K.S K.A K.A, wordsVal s₂.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h | h | h <;> subst h
    · exact hF₂.ro_lt _ (by tcomb_mem)
    · exact hF₂.ro_lt _ (by tcomb_mem)
    all_goals exact I₂.lt _ (by show _ ∈ [K.A.x, K.A.y, K.A.z]; simp)
  -- The doublings.
  refine WP.seq (WP.mono_syms (dblsHC_ok K hH.lay hV.unit hC hM3 hG (hS _ (by simp)) (hS _ (by simp)) hw hw3
    hH.a1 hH.a2 hH.a3 hH.a4 (fun x hx => hS x (by simp [hx])) (fun x hx => hS x (by simp [hx]))
    (fun x hx => hS x (by simp [hx])) I₂.scr I₂.mod
    (fun x hx => hS x (by
      simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [rcbW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hx with h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]))
    hlt₂ I₂.rep) fun s₃ ⟨P₃, hs₃, hlt₃, J₃⟩ sy₃ => ?_)
  obtain H₃ : HAt K base size T sv s s₃ :=
    ⟨hs₃, H₂.keep.trans ((⟨P₃.gpr, P₃.rd, P₃.wr⟩ : KeepRegs (clob K.M.n) s₂ s₃).mono clob_powClob),
      (H₂.unch.trans (ProgKeep.unch P₃)).mono fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact h
        · exact hWrites K sv w h,
      by rw [sy₃]; exact H₂.tsym⟩
  obtain hF₃ := H₃.fixed hL hH hs hM hF
  -- In projective coordinates.
  refine WP.seq (WP.mono_syms (outJQ_ok hL hC hV hpn hs hM (fun w hw => List.mem_append_left _ hw) (hH.mo hL hM)
    hF₃.zero hs₃ H₃.keep H₃.unch (fun x hx => hlt₃ x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false]
      rcases hx with h | h | h <;> simp only [h, true_or, or_true])) J₃)
    fun s₄ ⟨k₄, U₄, _, lt₄, R₄⟩ sy₄ => ?_)
  exact combHTail_ok hL hC hM3 hG hV hpn hb1 hN hH hs hM hF
    ⟨hs.of_keepRegs k₄ (rdi_not_powClob _), k₄, U₄, by rw [sy₄]; exact H₃.tsym⟩ lt₄ R₄

end VG.Proof.Weierstrass.X86_64
