module

public import VerifiedGarbage.Impl.Weierstrass.X86.TCombB
public import VerifiedGarbage.Proof.Weierstrass.X86.TCombH
public import VerifiedGarbage.Proof.Weierstrass.HambSafe
public import VerifiedGarbage.Proof.Weierstrass.JacIP
import VerifiedGarbage.Proof.Weierstrass.X86.TCombDigit
import VerifiedGarbage.Proof.Weierstrass.X86.Loop
import VerifiedGarbage.Proof.Weierstrass.CombFrame
import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Mont.X86.Instr

/-!
# Hamburg's signed comb with incomplete additions, on x86 (32-bit)

`TCombCfg.combB` (`Impl/Weierstrass/X86/TCombB.lean`): each round's combs
from the first up, into two Jacobian accumulators, `A` for every comb but the
top one of its round and `D` for the top combs (`BInv`). Each comb but the
first of each is added in place by the incomplete mixed addition (`jmadd_ok`:
`InvJ.madd`, which `hamb_acc_ne` and `hamb_top_ne` show exact there), both
are doubled in place between rounds (`dblB_ok`), and at the end both go to
homogeneous coordinates in place and the complete addition of `combH` sums
them (`sumB_ok`), so that `combB_ok` ends as `combH_ok` does:
`A = [hHi 0]P`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.TCombB

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass
open VG.Proof.Mont.X86 VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.X86
open VG.Proof.Weierstrass.X86.TCombH
open Spec.Weierstrass

/-! ## Flags and the counter -/

/-- `ZF` for `c = v`, from `esi = c + 2²² i`. -/
theorem hcIs_ok (s : State) {c i v : Nat} (hc : c < 256) (hv : v < 256)
    (g : s.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i)) :
    WP isa (.block (hcIs v)) s fun t => t.zf = some (decide (c = v)) ∧ CKeeps [.eax] s t := by
  crun [hcIs, g]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · rw [RegUpd.zf_arithFlags, hctr_and hc, ofNat_sub_beq (a := c) (b := v) (by omega_arith) (by omega_arith)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_arithFlags, RegUpd.gpr_setReg, hr, ite_false]

/-! ## The formulas in place -/

/-- `p` holds a Jacobian triple of `A`, reduced. -/
def JA (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (p : Pt) (A : Point C) : Prop :=
  (∀ x ∈ [p.x, p.y, p.z], wordsVal s.mem base x K.M.n < C.p) ∧
    InvJ C (tmv C K.M.n base s p.x) (tmv C K.M.n base s p.y) (tmv C K.M.n base s p.z) A

/-- `p`'s numbers are `p'`'s at another state. -/
def SameP (K : TCombCfg) (base : Addr) (t s : State) (p p' : Pt) : Prop :=
  wordsVal t.mem base p.x K.M.n = wordsVal s.mem base p'.x K.M.n ∧
    wordsVal t.mem base p.y K.M.n = wordsVal s.mem base p'.y K.M.n ∧
    wordsVal t.mem base p.z K.M.n = wordsVal s.mem base p'.z K.M.n

theorem JA.congr {K : TCombCfg} {C : Curve} {base : Addr} {s t : State} {p p' : Pt} {A : Point C}
    (e : SameP K base t s p p') (h : JA K C base s p' A) : JA K C base t p A := by
  obtain ⟨ex, ey, ez⟩ := e
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex]; exact h.1 _ (by simp)
    · rw [ey]; exact h.1 _ (by simp)
    · rw [ez]; exact h.1 _ (by simp)
  · show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) A
    rw [ex, ey, ez]; exact h.2

/-- What the in-place formulas read: the point and the entry's `x`, `y`. -/
theorem jmaddIP_reads (S : RcbSlots) (p q : Pt) :
    readsOk (jmaddIP S p q) [p.x, p.y, p.z, q.x, q.y] = true :=
  readsOk_rename (rcbσ S p q p) (ops := jmaddN) (V := [6, 7, 8, 14, 15]) (by decide)

theorem dbl_reads (S : RcbSlots) (p : Pt) : readsOk (dblJMulT S p) [p.x, p.y, p.z] = true :=
  readsOk_rename (rcbσ S p p p) (ops := dblN) (V := [6, 7, 8]) (by decide)

theorem toh_reads (S : RcbSlots) (p : Pt) : readsOk (jtohIP S p) [p.x, p.y, p.z] = true :=
  readsOk_rename (rcbσ S p p p) (ops := tohN) (V := [6, 7, 8]) (by decide)

/-- What the comb writes between two of its states: `combWx`. -/
theorem progW_combWx {K : TCombCfg} {p : Pt} (hpw : ∀ x ∈ rcbW K.S p, x ∈ combWs K.toComb) :
    ∀ w ∈ progW K.M K.wk (rcbW K.S p), w ∈ combWx K := by
  intro w hw
  simp only [progW, combWx, combW, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hw ⊢
  rcases hw with ⟨y, hy, rfl⟩ | h | h | h
  · exact Or.inl (Or.inl ⟨y, hpw y hy, rfl⟩)
  · exact Or.inl (Or.inr (by rw [h]; rfl))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- What code writing the comb's slots `W` writes is the comb's. -/
theorem progW_combWx' {K : TCombCfg} {W : List Nat} (hW : ∀ x ∈ W, x ∈ combWs K.toComb) :
    ∀ w ∈ progW K.M K.wk W, w ∈ combWx K := by
  intro w hw
  simp only [progW, combWx, combW, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hw ⊢
  rcases hw with ⟨y, hy, rfl⟩ | h | h | h
  · exact Or.inl (Or.inl ⟨y, hW y hy, rfl⟩)
  · exact Or.inl (Or.inr (by rw [h]; rfl))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- A field program in place on `p` (with `q` read): it keeps `HPre`, writes
`rcbW S p` only, and leaves in `p` what `runOps` computes, reduced. -/
theorem ip_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc : Nat}
    {tbl : List (List (Nat × Nat))} (hH : HLay K size st nc) (hV : HVals K C P st nc tbl)
    {s₀ s : State} {j : Nat} (hM : ModOkW K.M size C.p s₀.mem base) (I : HPre K base size s₀ j s)
    {p q : Pt} (hpw : ∀ x ∈ rcbW K.S p, x ∈ combWs K.toComb)
    (hq : ∀ x ∈ [q.x, q.y], x ∈ combSlots K.toComb)
    (hlt : ∀ x ∈ [p.x, p.y, p.z, q.x, q.y], wordsVal s.mem base x K.M.n < C.p)
    {ops : List FOp} (hout : ∀ op ∈ ops, op.out ∈ rcbW K.S p)
    (hsl : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, x ∈ rcbW K.S p ∨ x = q.x ∨ x = q.y)
    (hrd : readsOk ops [p.x, p.y, p.z, q.x, q.y] = true) :
    WP isa (fprog K.F ops) s fun t => HPre K base size s₀ j t ∧ ProgKeep K.M base K.wk (rcbW K.S p) s t ∧
      ∀ x ∈ [p.x, p.y, p.z], wordsVal t.mem base x K.M.n < C.p ∧
        tmv C K.M.n base t x = runOps ops (tmv C K.M.n base s) x := by
  have hL := hH.lay
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hpS : ∀ x ∈ rcbW K.S p, x ∈ combSlots K.toComb := fun x hx => combWs_slots _ x (hpw x hx)
  obtain hV₀ : ∀ x ∈ [p.x, p.y, p.z, q.x, q.y], x ∈ combSlots K.toComb := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hpS _ (by simp [rcbW])
    · exact hpS _ (by simp [rcbW])
    · exact hpS _ (by simp [rcbW])
    · exact hq _ (by simp)
    · exact hq _ (by simp)
  obtain I₀ : Inv K.M base size C.p (· ∈ combSlots K.toComb) [p.x, p.y, p.z, q.x, q.y]
      (tmv C K.M.n base s) s (Mont.mulDepth K.F) := ⟨I.scr, I.mod hL hM, hV₀, hlt, fun _ _ => rfl⟩
  refine WP.mono (fprog_ok hL.comb.lay (hL.wkOk hV.fn) hV.unit ops I₀ (fun op hop x hx => by
    rcases hsl op hop x hx with h | rfl | rfl
    · exact hpS x h
    · exact hq _ (by simp)
    · exact hq _ (by simp)) hrd) fun t ⟨k, It⟩ => ?_
  obtain k' : ProgKeep K.M base K.wk (rcbW K.S p) s t := k.mono fun w hw => by
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw
    exact hout op hop
  refine ⟨⟨k'.scr I.scr, by rw [k'.gpr _ esi_not_clob]; exact I.esi,
    I.keep.trans (Keeps.mono ⟨k'.gpr, k'.rd, k'.wr⟩ clob_powClob),
    (I.unch.trans (k'.unch.mono (progW_combWx hpw))).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw <;> exact hw⟩, k', fun x hx => ?_⟩
  obtain hxV : x ∈ validAfter ops [p.x, p.y, p.z, q.x, q.y] := by
    rw [mem_validAfter]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact .inl (by rcases hx with rfl | rfl | rfl <;> simp)
  exact ⟨It.lt x hxV, It.val x hxV⟩

/-! ## The comb's slots -/

section
variable {K : TCombCfg} {size : Nat}

/-- A slot the comb writes keeps its number across code that writes only the
slots `W` (and the temporary area and the functions' working space). -/
theorem keep_of (hL : TCombLay K size) {W : List Nat} (hW : ∀ w ∈ W, w ∈ combWs K.toComb) {base : Addr}
    {m m' : Mem} (h : Unch base (progW K.M K.wk W) m m') {x : Nat} (hx : x ∈ combWs K.toComb)
    (hxW : ∀ w ∈ W, x ≠ w) : wordsVal m' base x K.M.n = wordsVal m base x K.M.n := by
  have hsl := combWs_slots _ x hx
  have h1 : x + 8 * K.M.n ≤ size := hL.comb.lay.le x hsl
  have hsz := hL.sz
  refine h.wordsVal (fun w hw => ?_) (by omega_using [h1, hsz])
  simp only [progW, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ⟨y, hy, rfl⟩ | rfl | rfl | rfl
  · exact hL.comb.apart₂ hx (hW y hy) (hxW y hy)
  · exact hL.comb.lay.tmp x hsl
  · exact .inl (hL.wsl x hsl)
  · exact .inl (by dsimp only [Mont.outW]; omega_using [h1, hsz])

/-- A point's numbers across such code, for a point apart from `W`. -/
theorem sameP_of (hL : TCombLay K size) {W : List Nat} (hW : ∀ w ∈ W, w ∈ combWs K.toComb) {base : Addr}
    {s t : State} (h : Unch base (progW K.M K.wk W) s.mem t.mem) {p : Pt}
    (hp : ∀ x ∈ [p.x, p.y, p.z], x ∈ combWs K.toComb) (hpW : ∀ x ∈ [p.x, p.y, p.z], ∀ w ∈ W, x ≠ w) :
    SameP K base t s p p :=
  ⟨keep_of hL hW h (hp _ (by simp)) (hpW _ (by simp)), keep_of hL hW h (hp _ (by simp)) (hpW _ (by simp)),
    keep_of hL hW h (hp _ (by simp)) (hpW _ (by simp))⟩

/-- The in-place formulas' slots: `RcbApart` with `d` a point they do not read. -/
theorem apart_of (hL : TCombLay K size) {d q p : Pt} (hnd : (rcbW K.S p).Nodup)
    (hpw : ∀ x ∈ rcbW K.S p, x ∈ combWs K.toComb)
    (hd : ∀ x ∈ [d.x, d.y, d.z, q.x, q.y, q.z], x ∉ rcbW K.S p) : RcbApart K.S d q p := by
  refine ⟨hnd, fun x hx => ?_⟩
  simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | hx
  · exact fun h => hL.comb.ro _ (by simp [combRo, TCombCfg.toComb]) (hpw _ h)
  · exact fun h => hL.comb.ro _ (by simp [combRo, TCombCfg.toComb]) (hpw _ h)
  · exact hd x (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hx)

theorem aw_ws : ∀ x ∈ rcbW K.S K.A, x ∈ combWs K.toComb := by
  intro x hx
  simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem

theorem dw_ws : ∀ x ∈ rcbW K.S K.D, x ∈ combWs K.toComb := by
  intro x hx
  simp only [combWs, List.mem_append]
  exact .inr (by simpa only [TCombCfg.toComb] using hx)

theorem apartA (hL : TCombLay K size) : RcbApart K.S K.D K.E K.A := by
  have h := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at h
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at h
  refine apart_of hL ?_ aw_ws ?_
  · simp only [rcbW, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    nd_ne h
  · intro x hx
    simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> nd_ne h

theorem apartAD (hL : TCombLay K size) : RcbApart K.S K.D K.D K.A := by
  have h := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at h
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at h
  refine apart_of hL ?_ aw_ws ?_
  · simp only [rcbW, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    nd_ne h
  · intro x hx
    simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> nd_ne h

theorem apartDA (hL : TCombLay K size) : RcbApart K.S K.A K.A K.D := by
  have h := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at h
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at h
  refine apart_of hL ?_ dw_ws ?_
  · simp only [rcbW, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    nd_ne h
  · intro x hx
    simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> nd_ne h

theorem apartD (hL : TCombLay K size) : RcbApart K.S K.A K.E K.D := by
  have h := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at h
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at h
  refine apart_of hL ?_ dw_ws ?_
  · simp only [rcbW, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    nd_ne h
  · intro x hx
    simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> nd_ne h

end

/-- `o = a`, for two points of the comb's slots: `HPre` kept, and only `o`
written. -/
theorem copyC_ok {K : TCombCfg} {size st nc : Nat} (hH : HLay K size st nc) {base : Addr} {s₀ s : State}
    {j : Nat} (I : HPre K base size s₀ j s) {o a : Pt}
    (ho : ∀ x ∈ [o.x, o.y, o.z], x ∈ combWs K.toComb) (ha : ∀ x ∈ [a.x, a.y, a.z], x ∈ combWs K.toComb)
    (hne : ∀ x ∈ [o.x, o.y, o.z], ∀ y ∈ [a.x, a.y, a.z], x ≠ y) (hoo : o.x ≠ o.y ∧ o.x ≠ o.z ∧ o.y ≠ o.z) :
    WP isa (.block (copyPt K.M.n o a)) s fun t => HPre K base size s₀ j t ∧ SameP K base t s o a ∧
      Unch base (progW K.M K.wk [o.x, o.y, o.z]) s.mem t.mem := by
  have hL := hH.lay
  obtain hle : ∀ x, x ∈ combWs K.toComb → x + 8 * K.M.n ≤ size := fun x hx =>
    hL.comb.lay.le x (combWs_slots _ x hx)
  obtain hw : ∀ x ∈ [o.x, o.y, o.z, a.x, a.y, a.z], x ∈ combWs K.toComb := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ho _ (by simp)
    · exact ho _ (by simp)
    · exact ho _ (by simp)
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · exact ha _ (by simp)
  refine WP.mono (copyPt_ok I.scr (n := K.M.n) (o := o) (a := a) (fun x hx => hle x (hw x hx))
    (fun x hx y hy hxy => hL.comb.apart₂ (hw x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith)) (hw y hy) hxy)
    (fun x hx hx' => hne x hx x hx' rfl) hoo) fun t ⟨ex, ey, ez, kt, Ot⟩ => ⟨⟨I.scr.of_keepRegs kt (by decide),
      by rw [kt.1 _ (by decide)]; exact I.esi,
      I.keep.trans (kt.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob])),
      (I.unch.trans Ot).mono fun w hw' => by
        rcases List.mem_append.mp hw' with hw' | hw'
        · exact hw'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ?_))
          rcases hw' with rfl | rfl | rfl
          · exact ⟨_, ho _ (by simp), rfl⟩
          · exact ⟨_, ho _ (by simp), rfl⟩
          · exact ⟨_, ho _ (by simp), rfl⟩⟩,
    ⟨ex, ey, ez⟩, Ot.mono fun w hw' => by
      simp only [progW, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw' ⊢
      rcases hw' with rfl | rfl | rfl
      · exact .inl ⟨_, .inl rfl, rfl⟩
      · exact .inl ⟨_, .inr (.inl rfl), rfl⟩
      · exact .inl ⟨_, .inr (.inr rfl), rfl⟩⟩

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc : Nat}
  {tbl : List (List (Nat × Nat))}

/-- `p = p + q` in place by the incomplete Jacobian mixed addition, for `p`
neither `O` nor `q`'s point, affine. -/
theorem jmadd_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl) (ha : AM3 C)
    {s₀ s : State} {j : Nat} (hM : ModOkW K.M size C.p s₀.mem base) (I : HPre K base size s₀ j s)
    {d p q : Pt} (hA : RcbApart K.S d q p) (hpw : ∀ x ∈ rcbW K.S p, x ∈ combWs K.toComb)
    (hq : ∀ x ∈ [q.x, q.y], x ∈ combSlots K.toComb) {A E : Point C}
    (hAc : onCurve C A = true) (hEc : onCurve C E = true) (jp : JA K C base s p A)
    (lq : ∀ x ∈ [q.x, q.y], wordsVal s.mem base x K.M.n < C.p)
    (eq : E = .affine (tmv C K.M.n base s q.x) (tmv C K.M.n base s q.y))
    (hA0 : A ≠ .infinity) (hne : A ≠ E) :
    WP isa (fprog K.F (jmaddIP K.S p q)) s fun t => HPre K base size s₀ j t ∧
      ProgKeep K.M base K.wk (rcbW K.S p) s t ∧ JA K C base t p (Spec.Weierstrass.add A E) := by
  refine WP.mono (ip_ok hH hV hM I hpw hq (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact jp.1 _ (by simp)
      · exact jp.1 _ (by simp)
      · exact jp.1 _ (by simp)
      · exact lq _ (by simp)
      · exact lq _ (by simp))
    (jmaddIP_out K.S p q) (jmaddIP_slots K.S p q) (jmaddIP_reads K.S p q))
    fun t ⟨It, kt, vt⟩ => ⟨It, kt, ?_⟩
  obtain r := jmaddIP_runA hA (tmv C K.M.n base s)
  obtain ⟨lx, ex⟩ := vt p.x (by simp)
  obtain ⟨ly, ey⟩ := vt p.y (by simp)
  obtain ⟨lz, ez⟩ := vt p.z (by simp)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact lx
    · exact ly
    · exact lz
  · rw [ex, ey, ez, (Prod.mk.injEq _ _ _ _).mp r |>.1, ((Prod.mk.injEq _ _ _ _).mp
      ((Prod.mk.injEq _ _ _ _).mp r).2).1, ((Prod.mk.injEq _ _ _ _).mp ((Prod.mk.injEq _ _ _ _).mp r).2).2]
    subst eq
    exact InvJ.madd hC ha hAc hEc jp.2 (invJ_z_ne jp.2 hA0) hne

/-- `p = 2 p` in place. -/
theorem dbl_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl) (ha : AM3 C)
    {s₀ s : State} {j : Nat} (hM : ModOkW K.M size C.p s₀.mem base) (I : HPre K base size s₀ j s)
    {d p q : Pt} (hA : RcbApart K.S d q p) (hpw : ∀ x ∈ rcbW K.S p, x ∈ combWs K.toComb)
    (hq : ∀ x ∈ [q.x, q.y], x ∈ combSlots K.toComb) {A : Point C}
    (hAc : onCurve C A = true) (jp : JA K C base s p A)
    (lq : ∀ x ∈ [q.x, q.y], wordsVal s.mem base x K.M.n < C.p) :
    WP isa (fprog K.F (dblJMulT K.S p)) s fun t => HPre K base size s₀ j t ∧
      ProgKeep K.M base K.wk (rcbW K.S p) s t ∧ JA K C base t p (Spec.Weierstrass.add A A) := by
  refine WP.mono (ip_ok hH hV hM I hpw hq (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact jp.1 _ (by simp)
      · exact jp.1 _ (by simp)
      · exact jp.1 _ (by simp)
      · exact lq _ (by simp)
      · exact lq _ (by simp))
    (dbl_out K.S p) (fun op hop x hx => .inl (dbl_slots K.S p op hop x hx))
    (readsOk_mono (dbl_reads K.S p) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith)))
    fun t ⟨It, kt, vt⟩ => ⟨It, kt, ?_⟩
  obtain r := dbl_runA hA (tmv C K.M.n base s)
  obtain ⟨lx, ex⟩ := vt p.x (by simp)
  obtain ⟨ly, ey⟩ := vt p.y (by simp)
  obtain ⟨lz, ez⟩ := vt p.z (by simp)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact lx
    · exact ly
    · exact lz
  · rw [ex, ey, ez]
    exact InvJ.dbl' hC ha hAc jp.2 r

/-- `p` to homogeneous coordinates in place, for `p` not `O`. -/
theorem toh_ok (hH : HLay K size st nc) (hV : HVals K C P st nc tbl)
    {s₀ s : State} {j : Nat} (hM : ModOkW K.M size C.p s₀.mem base) (I : HPre K base size s₀ j s)
    {d p q : Pt} (hA : RcbApart K.S d q p) (hpw : ∀ x ∈ rcbW K.S p, x ∈ combWs K.toComb)
    (hq : ∀ x ∈ [q.x, q.y], x ∈ combSlots K.toComb) {A : Point C}
    (jp : JA K C base s p A) (lq : ∀ x ∈ [q.x, q.y], wordsVal s.mem base x K.M.n < C.p)
    (hA0 : A ≠ .infinity) :
    WP isa (fprog K.F (jtohIP K.S p)) s fun t => HPre K base size s₀ j t ∧
      ProgKeep K.M base K.wk (rcbW K.S p) s t ∧
      (∀ x ∈ [p.x, p.y, p.z], wordsVal t.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base t p.x) (tmv C K.M.n base t p.y) (tmv C K.M.n base t p.z) A := by
  refine WP.mono (ip_ok hH hV hM I hpw hq (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact jp.1 _ (by simp)
      · exact jp.1 _ (by simp)
      · exact jp.1 _ (by simp)
      · exact lq _ (by simp)
      · exact lq _ (by simp))
    (toh_out K.S p) (fun op hop x hx => .inl (toh_slots K.S p op hop x hx))
    (readsOk_mono (toh_reads K.S p) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith)))
    fun t ⟨It, kt, vt⟩ => ⟨It, kt, ?_⟩
  obtain r := toh_runA hA (tmv C K.M.n base s)
  obtain ⟨lx, ex⟩ := vt p.x (by simp)
  obtain ⟨ly, ey⟩ := vt p.y (by simp)
  obtain ⟨lz, ez⟩ := vt p.z (by simp)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact lx
    · exact ly
    · exact lz
  · simp only [Prod.mk.injEq] at r
    rw [ex, ey, ez, r.1, r.2.1, r.2.2]
    exact invJ_rep jp.2 hA0

end

/-! ## A round's combs -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))}

/-- Before comb `c` of round `i` (`esi = c + 2²² i`): `A` holds the one
accumulator `[2 hAccJ (i + 1) + hPre i c]P` (once there is one: from round
`st - 1`'s comb `1`), `D` the tops' `[2 hAccT (i + 1)]P` (below round
`st - 1`), and after round `i`'s top comb `[2 hAccT (i + 1) + hDig (nc - 1) i]P`;
and the tables. -/
def BInv (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size B st nc : Nat) (T : Addr)
    (tbl : List (List (Nat × Nat))) (s₀ : State) (i c : Nat) (s : State) : Prop :=
  HPre K base size s₀ (TCombCfg.hctr c i) s ∧
  TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) ∧
  ((1 ≤ c ∨ i + 1 < st) → JA K C base s K.A
    (zmul (2 * hAccJ B K.w st nc (i + 1) + hPre B K.w st i (min c (nc - 1))) P)) ∧
  ((i + 1 < st ∨ c = nc) → JA K C base s K.D
    (zmul (2 * hAccT B K.w st nc (i + 1) + (if c = nc then hDig B K.w st (nc - 1) i else 0)) P))

theorem a_ws : ∀ x ∈ [K.A.x, K.A.y, K.A.z], x ∈ combWs K.toComb := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> tcomb_mem

theorem d_ws : ∀ x ∈ [K.D.x, K.D.y, K.D.z], x ∈ combWs K.toComb := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> tcomb_mem

theorem e_ws : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ∈ combWs K.toComb := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> tcomb_mem

theorem en_ws : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.neg], x ∈ combWs K.toComb := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> tcomb_mem

/-- The entry, affine, from its representative with `Z = 1`. -/
theorem entry_affine (hC : Law C) {s : State} {E : Point C}
    (pq : Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) E)
    (zq : tmv C K.M.n base s K.E.z = 1) :
    E = .affine (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) := by
  rw [zq] at pq; exact Rep.eq_affine hC pq

/-- The entry's point, as a Jacobian triple (`Z = 1`). -/
theorem entry_ja {s : State} {E : Point C} (lt : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s.mem base x K.M.n < C.p)
    (pq : Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) E)
    (zq : tmv C K.M.n base s K.E.z = 1) : JA K C base s K.E E :=
  ⟨lt, InvJ.of_rep01 pq (.inl zq)⟩

end

/-! ## A comb's step -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))}

/-- `ZF` for `esi = hctr c' i'`, from `esi = hctr c i`. -/
theorem hIs_ok {s : State} {c i c' i' : Nat} (hv : TCombCfg.hctr c i < 2 ^ 32) (hv' : TCombCfg.hctr c' i' < 2 ^ 32)
    (g : s.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i)) {Q : State → Prop}
    (k : ∀ t, Fupd s t → t.zf = some (decide (TCombCfg.hctr c i = TCombCfg.hctr c' i')) → Q t) :
    WP isa (.block (hIs c' i')) s Q :=
  wp_cmpS rfl fun t f z => WP.block_nil (k t f (by rw [z, g, ofNat_sub_beq hv hv']))

/-- `HPre` across flags. -/
theorem hpreFlags {s₀ s t : State} {j : Nat} (I : HPre K base size s₀ j s) (f : Fupd s t) :
    HPre K base size s₀ j t :=
  ⟨I.scr.of_keeps (f.keeps []) (by decide) (by decide), by rw [f.gpr]; exact I.esi, I.keep.trans (f.keeps powClob),
    by rw [f.mem]; exact I.unch⟩

theorem JA.flags {s t : State} {p : Pt} {A : Point C} (h : JA K C base s p A) (f : Fupd s t) :
    JA K C base t p A :=
  h.congr ⟨by rw [f.mem], by rw [f.mem], by rw [f.mem]⟩

/-- The top comb: `D` is the entry in round `st - 1`, and else the entry added
to it in place. -/
theorem topB_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl) (hS : HSafe C nc K.w st)
    (hnc2 : 2 ≤ nc) {s₀ w : State} (hM : ModOkW K.M size C.p s₀.mem base) {i : Nat} (hi : i < st)
    (I : HPre K base size s₀ (TCombCfg.hctr (nc - 1) i) w)
    (le : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal w.mem base x K.M.n < C.p)
    (re : Rep C (tmv C K.M.n base w K.E.x) (tmv C K.M.n base w K.E.y) (tmv C K.M.n base w K.E.z)
      (zmul (hDig B K.w st (nc - 1) i) P))
    (ze : tmv C K.M.n base w K.E.z = 1) {Xa : Point C} (ja : JA K C base w K.A Xa)
    (jd : i + 1 < st → JA K C base w K.D (zmul (2 * hAccT B K.w st nc (i + 1)) P)) :
    WP isa (.seq (.block (hIs (nc - 1) (st - 1))) (.ite .e (.block (copyPt K.M.n K.D K.E))
      (fprog K.F (jmaddIP K.S K.D K.E)))) w fun a => HPre K base size s₀ (TCombCfg.hctr (nc - 1) i) a ∧
        JA K C base a K.A Xa ∧
        JA K C base a K.D (zmul (2 * hAccT B K.w st nc (i + 1) + hDig B K.w st (nc - 1) i) P) := by
  have hL := hH.lay
  have hnc8 := hH.nc8
  have hst10 := hH.st10
  obtain hP := hV.hamb.onP
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  refine WP.seq (hIs_ok (by unfold TCombCfg.hctr; omega_arith) (by unfold TCombCfg.hctr; omega_arith) I.esi
    fun w₂ f₂ z₂ => ?_)
  obtain I₂ := hpreFlags I f₂
  obtain e₂ : ∀ p, SameP K base w₂ w p p := fun _ => ⟨by rw [f₂.mem], by rw [f₂.mem], by rw [f₂.mem]⟩
  obtain le₂ : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal w₂.mem base x K.M.n < C.p := fun x hx => by
    rw [f₂.mem]; exact le x hx
  obtain tm : ∀ x, tmv C K.M.n base w₂ x = tmv C K.M.n base w x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [f₂.mem]
  refine WP.ite _ z₂ (fun h => ?_) (fun h => ?_)
  · -- Round `st - 1`: `D = E`.
    obtain hl : i = st - 1 := by have := of_decide_eq_true h; unfold TCombCfg.hctr at this; omega_arith
    refine WP.mono (copyC_ok hH I₂ d_ws e_ws (fun x hx y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> nd_ne hnd) (by nd_ne hnd))
      fun a ⟨Ia, ea, ua⟩ => ⟨Ia, ?_, ?_⟩
    · refine (ja.congr (e₂ _)).congr (sameP_of hL d_ws ua a_ws fun x hx y hy => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> nd_ne hnd
    · rw [show i + 1 = st by omega_arith, hAccT_top, Int.mul_zero, Int.zero_add]
      refine JA.congr (p' := K.E) ea (entry_ja le₂ ?_ (by rw [tm]; exact ze))
      rw [tm, tm, tm]; exact re
  · -- Below: `D = D + E` in place.
    obtain hi1 : i + 1 < st := by
      have := of_decide_eq_false h; unfold TCombCfg.hctr at this; omega_arith
    obtain ⟨hne, -, hT0⟩ := hamb_top_ne hC hP hV.hamb.dbl hS.nG hS.n0 hS.cop hS.odd (t := K.w) (s := st)
      (nc := nc) hH.st1 (by have := hH.w2; omega_arith)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_arith))) hS.bound) hi B
    refine WP.mono (jmadd_ok hH hC hV hS.am3 hM I₂ (apartD hL) dw_ws (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> tcomb_mem)
      (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) ((jd hi1).congr (e₂ _))
      (fun x hx => le₂ x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith))
      (entry_affine hC (by rw [tm, tm, tm]; exact re) (by rw [tm]; exact ze)) (hT0 hi1) hne)
      fun a ⟨Ia, ka, ja'⟩ => ⟨Ia, ?_, ?_⟩
    · refine (ja.congr (e₂ _)).congr (sameP_of hL dw_ws ka.unch a_ws fun x hx y hy => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        nd_ne hnd
    · rw [← hC.add_zmul hP]; exact ja'

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))}

/-- A comb below the top: `A` is the entry at round `st - 1`'s comb `0`, and
else the entry added to it in place. -/
theorem lowB_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl) (hS : HSafe C nc K.w st)
    (hnc2 : 2 ≤ nc) {s₀ w : State} (hM : ModOkW K.M size C.p s₀.mem base) {i c : Nat} (hi : i < st)
    (hc : c + 1 < nc) (I : HPre K base size s₀ (TCombCfg.hctr c i) w)
    (le : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal w.mem base x K.M.n < C.p)
    (re : Rep C (tmv C K.M.n base w K.E.x) (tmv C K.M.n base w K.E.y) (tmv C K.M.n base w K.E.z)
      (zmul (hDig B K.w st c i) P))
    (ze : tmv C K.M.n base w K.E.z = 1)
    (ja : (1 ≤ c ∨ i + 1 < st) →
      JA K C base w K.A (zmul (2 * hAccJ B K.w st nc (i + 1) + hPre B K.w st i c) P))
    {Xd : Point C} (jd : i + 1 < st → JA K C base w K.D Xd) :
    WP isa (.seq (.block (hIs 0 (st - 1))) (.ite .e (.block (copyPt K.M.n K.A K.E))
      (fprog K.F (jmaddIP K.S K.A K.E)))) w fun a => HPre K base size s₀ (TCombCfg.hctr c i) a ∧
        JA K C base a K.A (zmul (2 * hAccJ B K.w st nc (i + 1) + hPre B K.w st i (c + 1)) P) ∧
        (i + 1 < st → JA K C base a K.D Xd) := by
  have hL := hH.lay
  have hnc8 := hH.nc8
  have hst10 := hH.st10
  obtain hP := hV.hamb.onP
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  refine WP.seq (hIs_ok (by unfold TCombCfg.hctr; omega_arith) (by unfold TCombCfg.hctr; omega_arith) I.esi
    fun w₂ f₂ z₂ => ?_)
  obtain I₂ := hpreFlags I f₂
  obtain e₂ : ∀ p, SameP K base w₂ w p p := fun _ => ⟨by rw [f₂.mem], by rw [f₂.mem], by rw [f₂.mem]⟩
  obtain le₂ : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal w₂.mem base x K.M.n < C.p := fun x hx => by
    rw [f₂.mem]; exact le x hx
  obtain tm : ∀ x, tmv C K.M.n base w₂ x = tmv C K.M.n base w x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [f₂.mem]
  refine WP.ite _ z₂ (fun h => ?_) (fun h => ?_)
  · -- Round `st - 1`'s comb `0`: `A = E`.
    obtain ⟨hc0, hl⟩ : c = 0 ∧ i = st - 1 := by
      have := of_decide_eq_true h; unfold TCombCfg.hctr at this; omega_arith
    subst hc0
    refine WP.mono (copyC_ok hH I₂ a_ws e_ws (fun x hx y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> nd_ne hnd) (by nd_ne hnd))
      fun a ⟨Ia, ea, _⟩ => ⟨Ia, ?_, fun h1 => absurd h1 (by omega_arith)⟩
    rw [show i + 1 = st by omega_arith, hAccJ_top, Int.mul_zero, Int.zero_add,
      show hPre B K.w st i (0 + 1) = hDig B K.w st 0 i by simp [hPre, isum]]
    refine JA.congr (p' := K.E) ea (entry_ja le₂ ?_ (by rw [tm]; exact ze))
    rw [tm, tm, tm]; exact re
  · -- Otherwise: `A = A + E` in place.
    obtain hg : 1 ≤ c ∨ i + 1 < st := by
      have := of_decide_eq_false h; unfold TCombCfg.hctr at this
      by_cases h0 : c = 0
      · exact .inr (by omega_arith)
      · exact .inl (by omega_arith)
    obtain ⟨hne, -, hA0⟩ := hamb_acc_ne (t := K.w) (s := st) (nc := nc) hC hP hV.hamb.dbl hS.nG hS.n0
      hS.cop hS.odd hH.st1 (by have := hH.w2; omega_arith) hnc2 hS.bound hi hc B
    refine WP.mono (jmadd_ok hH hC hV hS.am3 hM I₂ (apartA hL) aw_ws (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> tcomb_mem)
      (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) ((ja hg).congr (e₂ _))
      (fun x hx => le₂ x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith))
      (entry_affine hC (by rw [tm, tm, tm]; exact re) (by rw [tm]; exact ze)) (hA0 hg) hne)
      fun a ⟨Ia, ka, ja'⟩ => ⟨Ia, ?_, fun h1 => ?_⟩
    · rw [hPre_succ, ← Int.add_assoc, ← hC.add_zmul hP]; exact ja'
    · refine ((jd h1).congr (e₂ _)).congr (sameP_of hL aw_ws ka.unch d_ws fun x hx y hy => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        nd_ne hnd

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))}

/-- `esi += 1`, then `ZF` for `c + 1 = J`. -/
theorem incr_ok {s : State} {c i J : Nat} (hc : c < J) (hJ : J < 256) (hi : i < 1024)
    (g : s.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i)) :
    WP isa (.block (([.alu .add .esi (.imm 1)] : List Instr) ++ hcIs J)) s fun t =>
      t.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr (c + 1) i) ∧ t.zf = some (decide (c + 1 = J)) ∧
        CKeeps [.eax, .esi] s t := by
  refine wp_addS rfl fun s₁ u₁ _ => ?_
  obtain g₁ : s₁.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr (c + 1) i) := by
    rw [u₁.gpr, g]
    apply BitVec.eq_of_toNat_eq
    have h1 : (1 : BitVec 32).toNat = 1 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, TCombCfg.hctr, h1]
    omega_arith
  refine WP.mono (hcIs_ok s₁ (by omega_arith) (by omega_arith) g₁) fun t ⟨zt, kt⟩ =>
    ⟨by rw [kt.1 _ (by decide)]; exact g₁, zt, fun r hr => ?_, by rw [kt.2.1, u₁.mem], by rw [kt.2.2.1, u₁.rd],
      by rw [kt.2.2.2, u₁.wr]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rw [kt.1 r (by simp only [List.mem_singleton]; exact hr.1), u₁.other r hr.2]

/-- Comb `c` of round `i`: its entry, then the branch, then the counter. -/
theorem stepB_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : HSafe C nc K.w st) (hnc2 : 2 ≤ nc) {s₀ : State}
    (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hsp : SpOk (K.stepB st nc) (20 + Mont.mulDepth K.F)) {s : State} {i c : Nat} (hi : i < st) (hc : c < nc)
    (I : BInv K C P base size B st nc T tbl s₀ i c s) :
    WP isa (K.stepB st nc) s fun t =>
      BInv K C P base size B st nc T tbl s₀ i (c + 1) t ∧ t.zf = some (decide (c + 1 = nc)) := by
  obtain ⟨Ip, tb, Ia, Id⟩ := I
  have hL := hH.lay
  have hnc8 := hH.nc8
  have hst10 := hH.st10
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hsp₀ : s.gpr .esp = s₀.gpr .esp := Ip.keep.1 _ (by decide)
  have hwr₀ : s.wr = s₀.wr := Ip.keep.2.2
  refine WP.withSp hsp (by rw [hsp₀]; exact hF.sp_lo) ?_
  unfold TCombCfg.stepB
  refine WP.seq (WP.mono (hentry_ok hH hC hV hpn Ip.scr (Ip.mod hL hM) hi hc Ip.esi (Ip.bits hL hH.kJ hF)
    (Ip.zero hL hF) (Ip.tsym hL hF) tb hF.out fun _ => hF.apart4 hsp₀) fun s₃ ⟨E₃, zE₃⟩ => ?_)
  obtain hEW : ∀ w ∈ progW K.M K.wk [K.E.x, K.E.y, K.E.z, K.neg], w ∈ combWx K :=
    progW_combWx' en_ws
  obtain P₃ : HPre K base size s₀ (TCombCfg.hctr c i) s₃ :=
    ⟨E₃.scr, by rw [E₃.keep.1 _ esi_not_clob]; exact Ip.esi, Ip.keep.trans (E₃.keep.mono clob_powClob),
      (Ip.unch.trans (E₃.unch.mono hEW)).mono fun w hw => by
        rcases List.mem_append.mp hw with hw | hw <;> exact hw⟩
  obtain eA₃ : SameP K base s₃ s K.A K.A := sameP_of hL en_ws E₃.unch a_ws fun x hx y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> nd_ne hnd
  obtain eD₃ : SameP K base s₃ s K.D K.D := sameP_of hL en_ws E₃.unch d_ws fun x hx y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> nd_ne hnd
  refine WP.seq (WP.mono (hcIs_ok s₃ (v := nc - 1) (by omega_arith) (by omega_arith) P₃.esi) fun s₄ ⟨z₄, k₄⟩ => ?_)
  obtain P₄ : HPre K base size s₀ (TCombCfg.hctr c i) s₄ :=
    ⟨P₃.scr.of_keeps k₄.keeps (by decide) (by decide), by rw [k₄.1 _ (by decide)]; exact P₃.esi,
      P₃.keep.trans (k₄.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob])),
      by rw [k₄.2.1]; exact P₃.unch⟩
  obtain e₄ : ∀ p, SameP K base s₄ s₃ p p := fun _ => ⟨by rw [k₄.2.1], by rw [k₄.2.1], by rw [k₄.2.1]⟩
  obtain tm₄ : ∀ x, tmv C K.M.n base s₄ x = tmv C K.M.n base s₃ x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [k₄.2.1]
  obtain le₄ : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s₄.mem base x K.M.n < C.p := fun x hx => by
    rw [k₄.2.1]; exact E₃.lt x hx
  obtain re₄ : Rep C (tmv C K.M.n base s₄ K.E.x) (tmv C K.M.n base s₄ K.E.y) (tmv C K.M.n base s₄ K.E.z)
      (zmul (hDig B K.w st c i) P) := by rw [tm₄, tm₄, tm₄]; exact E₃.rep
  obtain ze₄ : tmv C K.M.n base s₄ K.E.z = 1 := by rw [tm₄]; exact zE₃
  obtain branch : WP isa (.ite .e
      (.seq (.block (hIs (nc - 1) (st - 1))) (.ite .e (.block (copyPt K.M.n K.D K.E))
        (fprog K.F (jmaddIP K.S K.D K.E))))
      (.seq (.block (hIs 0 (st - 1))) (.ite .e (.block (copyPt K.M.n K.A K.E))
        (fprog K.F (jmaddIP K.S K.A K.E))))) s₄ fun a =>
      HPre K base size s₀ (TCombCfg.hctr c i) a ∧
      ((1 ≤ c + 1 ∨ i + 1 < st) → JA K C base a K.A
        (zmul (2 * hAccJ B K.w st nc (i + 1) + hPre B K.w st i (min (c + 1) (nc - 1))) P)) ∧
      ((i + 1 < st ∨ c + 1 = nc) → JA K C base a K.D
        (zmul (2 * hAccT B K.w st nc (i + 1) + (if c + 1 = nc then hDig B K.w st (nc - 1) i else 0)) P)) := by
    refine WP.ite _ z₄ (fun h => ?_) (fun h => ?_)
    · obtain ht : c = nc - 1 := of_decide_eq_true h
      subst ht
      obtain ja : JA K C base s₄ K.A
          (zmul (2 * hAccJ B K.w st nc (i + 1) + hPre B K.w st i (min (nc - 1) (nc - 1))) P) :=
        ((Ia (.inl (by omega_arith))).congr eA₃).congr (e₄ _)
      refine WP.mono (topB_ok (B := B) hH hC hV hS hnc2 hM hi P₄ le₄ (by rw [show nc - 1 = nc - 1 from rfl]; exact re₄)
        ze₄ ja fun hi1 => ?_) fun a ⟨Ia', ja', jd'⟩ => ⟨Ia', fun _ => ?_, fun _ => ?_⟩
      · obtain j := Id (.inl hi1)
        rw [ite_eq_right (by omega_arith : ¬ nc - 1 = nc), Int.add_zero] at j
        exact (j.congr eD₃).congr (e₄ _)
      · rw [show min (nc - 1 + 1) (nc - 1) = min (nc - 1) (nc - 1) by omega_arith]; exact ja'
      · rw [ite_eq_left (by omega_arith : nc - 1 + 1 = nc)]; exact jd'
    · obtain ht : c ≠ nc - 1 := of_decide_eq_false h
      refine WP.mono (lowB_ok hH hC hV hS hnc2 hM hi (by omega_arith) P₄ le₄ re₄ ze₄ (fun hg => ?_)
        (Xd := zmul (2 * hAccT B K.w st nc (i + 1) + 0) P) fun hi1 => ?_)
        fun a ⟨Ia', ja', jd'⟩ => ⟨Ia', fun _ => ?_, fun hg => ?_⟩
      · obtain j := Ia hg
        rw [show min c (nc - 1) = c by omega_arith] at j
        exact (j.congr eA₃).congr (e₄ _)
      · obtain j := Id (.inl hi1)
        rw [ite_eq_right (by omega_arith : ¬ c = nc)] at j
        exact (j.congr eD₃).congr (e₄ _)
      · rw [show min (c + 1) (nc - 1) = c + 1 by omega_arith]; exact ja'
      · rw [ite_eq_right (by omega_arith : ¬ c + 1 = nc)]
        exact jd' (hg.resolve_right (by omega_arith))
  refine WP.seq (WP.mono branch fun a ⟨Ia', ja', jd'⟩ => ?_)
  refine WP.mono (incr_ok hc hnc8 (by omega_arith) Ia'.esi) fun t ⟨gt, zt, kt⟩ fr => ⟨⟨?_, ?_, ?_, ?_⟩, zt⟩
  · exact ⟨Ia'.scr.of_keeps kt.keeps (by decide) (by decide), gt,
      Ia'.keep.trans (kt.keeps.mono fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact clob_powClob _ (by simp [clob])
        · exact List.mem_cons_self ..), by rw [kt.2.1]; exact Ia'.unch⟩
  · exact hF.tblAt hwr₀ hsp₀ tb (by rw [kt.2.2.1, kt.2.2.2, Ia'.keep.2.1, Ia'.keep.2.2, Ip.keep.2.1, Ip.keep.2.2]) fr
  · intro g; exact (ja' g).congr ⟨by rw [kt.2.1], by rw [kt.2.1], by rw [kt.2.1]⟩
  · intro g; exact (jd' g).congr ⟨by rw [kt.2.1], by rw [kt.2.1], by rw [kt.2.1]⟩

/-- `stepB_ok`, counted down: comb `nc - j` of round `i`. -/
theorem stepJ_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : HSafe C nc K.w st) (hnc2 : 2 ≤ nc) {s₀ : State}
    (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hsp : SpOk (K.stepB st nc) (20 + Mont.mulDepth K.F)) {i : Nat} (hi : i < st) {j : Nat} {s : State} (h1 : 1 ≤ j) (h2 : j ≤ nc)
    (L : BInv K C P base size B st nc T tbl s₀ i (nc - j) s) :
    WP isa (K.stepB st nc) s fun t =>
      BInv K C P base size B st nc T tbl s₀ i (nc - (j - 1)) t ∧ t.zf = some (decide (j - 1 = 0)) := by
  refine WP.mono (stepB_ok hH hC hV hpn hS hnc2 hM hF hsp (c := nc - j) hi (by omega_arith) L)
    fun t' ⟨I', z'⟩ => ⟨?_, ?_⟩
  · rw [show nc - (j - 1) = nc - j + 1 by omega_arith]; exact I'
  · rw [z']; exact congrArg some (decide_eq_decide.mpr ⟨fun e => by omega_arith, fun e => by omega_arith⟩)

/-- A round's combs from the first up. -/
theorem stepLoopB_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : HSafe C nc K.w st) (hnc2 : 2 ≤ nc) {s₀ : State}
    (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hsp : SpOk (K.stepB st nc) (20 + Mont.mulDepth K.F)) {s : State} {i : Nat} (hi : i < st)
    (I : BInv K C P base size B st nc T tbl s₀ i 0 s) :
    WP isa (.loop (K.stepB st nc) .ne) s fun t => BInv K C P base size B st nc T tbl s₀ i nc t :=
  countLoop_ok (Inv := fun j t => BInv K C P base size B st nc T tbl s₀ i (nc - j) t)
    (n := nc) (fun _ _ h1 h2 L => stepJ_ok hH hC hV hpn hS hnc2 hM hF hsp hi h1 h2 L)
    (fun t L => by rw [Nat.sub_zero] at L; exact L) (by omega_arith) (by rw [Nat.sub_self]; exact I)

end

/-! ## The rounds -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))}

theorem spOk_ofLoop {b : Prog isa} {cc : Cond} {n : Nat} (h : SpOk (.loop b cc) n) : SpOk b n :=
  ⟨NoSp.loop h.1, h.2⟩

theorem spOk_ofIteE {c : Cond} {a b : Prog isa} {n : Nat} (h : SpOk (.ite c a b) n) : SpOk b n :=
  ⟨fun i hi => h.1 i (List.mem_append_right _ hi), Nat.le_trans (Nat.le_max_right _ _) h.2⟩

/-- Before round `k - 1` (`esi = 2²² k`): below round `st - 1`, `A` holds
`[hAccJ k]P` and `D` `[hAccT k]P`; and the tables. -/
def BRounds (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size B st nc : Nat) (T : Addr)
    (tbl : List (List (Nat × Nat))) (s₀ : State) (k : Nat) (s : State) : Prop :=
  HPre K base size s₀ (TCombCfg.hctr 0 k) s ∧
  TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) ∧
  (k < st → JA K C base s K.A (zmul (hAccJ B K.w st nc k) P) ∧ JA K C base s K.D (zmul (hAccT B K.w st nc k) P))

/-- `A = 2 A` and `D = 2 D`, in place. -/
theorem dblB_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl) (ha : AM3 C)
    {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hsp : SpOk K.dblB (20 + Mont.mulDepth K.F)) {s : State} {j : Nat} (I : HPre K base size s₀ j s)
    (tb : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) {X Y : Point C}
    (hX : onCurve C X = true) (hY : onCurve C Y = true) (ja : JA K C base s K.A X) (jd : JA K C base s K.D Y) :
    WP isa K.dblB s fun t => HPre K base size s₀ j t ∧ TblMem t T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) ∧
      JA K C base t K.A (Spec.Weierstrass.add X X) ∧ JA K C base t K.D (Spec.Weierstrass.add Y Y) := by
  have hL := hH.lay
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hsp₀ : s.gpr .esp = s₀.gpr .esp := I.keep.1 _ (by decide)
  have hwr₀ : s.wr = s₀.wr := I.keep.2.2
  refine WP.withSp hsp (by rw [hsp₀]; exact hF.sp_lo) ?_
  unfold TCombCfg.dblB
  obtain dS : ∀ x ∈ [K.D.x, K.D.y], x ∈ combSlots K.toComb := fun x hx =>
    combWs_slots _ x (d_ws x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith))
  obtain aS : ∀ x ∈ [K.A.x, K.A.y], x ∈ combSlots K.toComb := fun x hx =>
    combWs_slots _ x (a_ws x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith))
  refine WP.seq (WP.mono (dbl_ok hH hC hV ha hM I (apartAD hL) aw_ws dS hX ja
    (fun x hx => jd.1 x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith)))
    fun u ⟨Iu, ku, ju⟩ => ?_)
  obtain ed : SameP K base u s K.D K.D := sameP_of hL aw_ws ku.unch d_ws fun x hx y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      nd_ne hnd
  obtain jd' := jd.congr ed
  refine WP.mono (dbl_ok hH hC hV ha hM Iu (apartDA hL) dw_ws aS hY jd'
    (fun x hx => ju.1 x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith)))
    fun t ⟨It, kt, jt⟩ fr => ⟨It, hF.tblAt hwr₀ hsp₀ tb
      (by rw [It.keep.2.1, It.keep.2.2, I.keep.2.1, I.keep.2.2]) fr, ju.congr (sameP_of hL dw_ws kt.unch a_ws
        fun x hx y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            nd_ne hnd), jt⟩

/-- The start of round `k - 1`: the counter, and the doublings below round
`st - 1`. -/
theorem headB_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hS : HSafe C nc K.w st) (hnc2 : 2 ≤ nc) {s₀ : State}
    (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hsp : SpOk (K.headB st) (20 + Mont.mulDepth K.F)) {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ st) {s : State}
    (I : BRounds K C P base size B st nc T tbl s₀ k s) :
    WP isa (K.headB st) s (BInv K C P base size B st nc T tbl s₀ (k - 1) 0) := by
  obtain ⟨Ip, tb, Ia⟩ := I
  have hst10 := hH.st10
  have hnc8 := hH.nc8
  obtain hP := hV.hamb.onP
  unfold TCombCfg.headB
  refine WP.seq (wp_subS rfl fun u uu _ => ?_)
  obtain gu : u.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr 0 (k - 1)) := by
    rw [uu.gpr, Ip.esi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, TCombCfg.hctr]
    omega_arith
  obtain Iu : HPre K base size s₀ (TCombCfg.hctr 0 (k - 1)) u :=
    ⟨Ip.scr.of_keeps uu.keeps (by decide) (by decide), gu,
      Ip.keep.trans (uu.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..),
      by rw [uu.mem]; exact Ip.unch⟩
  obtain tbu := tb.unch (by rw [uu.rd, uu.wr]) (fun _ _ _ _ => by rw [uu.mem])
  obtain eu : ∀ p, SameP K base u s p p := fun _ => ⟨by rw [uu.mem], by rw [uu.mem], by rw [uu.mem]⟩
  refine hIs_ok (by unfold TCombCfg.hctr; omega_arith) (by unfold TCombCfg.hctr; omega_arith) gu
    fun v fv zv => ?_
  obtain Iv := hpreFlags Iu fv
  obtain tbv := tbu.unch (by rw [fv.rd, fv.wr]) (fun _ _ _ _ => by rw [fv.mem])
  obtain ev : ∀ p, SameP K base v s p p := fun p => ⟨by rw [fv.mem]; exact (eu p).1,
    by rw [fv.mem]; exact (eu p).2.1, by rw [fv.mem]; exact (eu p).2.2⟩
  -- The doublings, below round `st - 1`.
  refine WP.ite _ zv (fun h => ?_) (fun h => ?_)
  · obtain hl : k - 1 = st - 1 := by have := of_decide_eq_true h; unfold TCombCfg.hctr at this; omega_arith
    exact WP.block_nil ⟨by rw [show TCombCfg.hctr 0 (k - 1) = TCombCfg.hctr 0 (k - 1) from rfl]; exact Iv, tbv,
      fun g => absurd g (by omega_arith), fun g => absurd g (by omega_arith)⟩
  · obtain hk : k < st := by have := of_decide_eq_false h; unfold TCombCfg.hctr at this; omega_arith
    obtain ⟨ja, jd⟩ := Ia hk
    refine WP.mono (dblB_ok hH hC hV hS.am3 hM hF (spOk_ofIteE hsp.right) Iv tbv
      (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) (ja.congr (ev _)) (jd.congr (ev _)))
      fun w ⟨Iw, tbw, jaw, jdw⟩ => ⟨Iw, tbw, fun _ => ?_, fun _ => ?_⟩
    · rw [Nat.sub_add_cancel h1, Nat.zero_min, show hPre B K.w st (k - 1) 0 = 0 by simp [hPre, isum],
        Int.add_zero, Int.two_mul, ← hC.add_zmul hP]
      exact jaw
    · rw [Nat.sub_add_cancel h1, ite_eq_right (by omega_arith : ¬ 0 = nc), Int.add_zero, Int.two_mul,
        ← hC.add_zmul hP]
      exact jdw

/-- The end of round `k - 1`: the counter, and `ZF` for round `0`. -/
theorem tailB_ok (hH : HLay K size st nc) {s₀ : State} {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ st) {s : State}
    (Ix : BInv K C P base size B st nc T tbl s₀ (k - 1) nc s) :
    WP isa (TCombCfg.tailB nc) s fun t =>
      BRounds K C P base size B st nc T tbl s₀ (k - 1) t ∧ t.zf = some (decide (k - 1 = 0)) := by
  have hst10 := hH.st10
  have hnc8 := hH.nc8
  have hnc1 := hH.nc1
  unfold TCombCfg.tailB
  obtain ⟨Ixp, tbx, jax, jdx⟩ := Ix
  refine wp_subS rfl fun y uy _ => ?_
  obtain gy : y.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr 0 (k - 1)) := by
    rw [uy.gpr, Ixp.esi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, TCombCfg.hctr]
    omega_arith
  refine wp_testCounter (by unfold TCombCfg.hctr; omega_arith) gy fun t ft zt => WP.block_nil ⟨⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩, ?_⟩
  · exact ⟨Ixp.scr.of_keeps (uy.keeps.trans (ft.keeps [.esi])) (by decide) (by decide), by rw [ft.gpr]; exact gy,
      Ixp.keep.trans ((uy.keeps.trans (ft.keeps [.esi])).mono fun r hr => by
        rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..),
      by rw [ft.mem, uy.mem]; exact Ixp.unch⟩
  · exact (tbx.unch (by rw [uy.rd, uy.wr]) (fun _ _ _ _ => by rw [uy.mem])).unch (by rw [ft.rd, ft.wr])
      (fun _ _ _ _ => by rw [ft.mem])
  · obtain j := jax (.inl (by omega_arith))
    rw [show 2 * hAccJ B K.w st nc (k - 1 + 1) + hPre B K.w st (k - 1) (min nc (nc - 1)) =
      hAccJ B K.w st nc (k - 1) by
        rw [hAccJ_step (by omega_arith : k - 1 < st), show min nc (nc - 1) = nc - 1 by omega_arith]
        omega_arith] at j
    exact j.congr ⟨by rw [ft.mem, uy.mem], by rw [ft.mem, uy.mem], by rw [ft.mem, uy.mem]⟩
  · obtain j := jdx (.inr rfl)
    rw [ite_eq_left rfl, show 2 * hAccT B K.w st nc (k - 1 + 1) + hDig B K.w st (nc - 1) (k - 1) =
      hAccT B K.w st nc (k - 1) by rw [hAccT_step (by omega_arith : k - 1 < st)]; omega_arith] at j
    exact j.congr ⟨by rw [ft.mem, uy.mem], by rw [ft.mem, uy.mem], by rw [ft.mem, uy.mem]⟩
  · rw [zt]; exact congrArg some (decide_eq_decide.mpr ⟨fun e => by unfold TCombCfg.hctr at e; omega_arith,
      fun e => by unfold TCombCfg.hctr; omega_arith⟩)


/-- Round `k - 1`: its start, its combs, and its end. -/
theorem roundB_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : HSafe C nc K.w st) (hnc2 : 2 ≤ nc) {s₀ : State}
    (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hsp : SpOk (K.roundB st nc) (20 + Mont.mulDepth K.F)) {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ st) {s : State}
    (I : BRounds K C P base size B st nc T tbl s₀ k s) :
    WP isa (K.roundB st nc) s fun t =>
      BRounds K C P base size B st nc T tbl s₀ (k - 1) t ∧ t.zf = some (decide (k - 1 = 0)) := by
  unfold TCombCfg.roundB
  refine WP.seq (WP.mono (headB_ok hH hC hV hS hnc2 hM hF hsp.left h1 h2 I) fun w Iw => ?_)
  refine WP.seq (WP.mono (stepLoopB_ok hH hC hV hpn hS hnc2 hM hF (spOk_ofLoop hsp.right.left)
    (by omega_arith) Iw) fun x Ix => ?_)
  exact tailB_ok hH h1 h2 Ix

end

/-! ## The sum, and the comb -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))}

/-- `A = A + D`: both to homogeneous coordinates in place, `E = D`, and the
complete addition. -/
theorem sumB_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl) {s₀ : State}
    (hM : ModOkW K.M size C.p s₀.mem base) {ws : List (BitVec 64)}
    (hF : TCombFixed K C base size s₀ B T ws)
    {f : CombForm} (hf : FormOk C f) (hb3 : tmv C K.M.n base s₀ K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    {s : State} {j : Nat} (I : HPre K base size s₀ j s) {a d : Int}
    (ja : JA K C base s K.A (zmul a P)) (jd : JA K C base s K.D (zmul d P))
    (ha0 : zmul a P ≠ .infinity) (hd0 : zmul d P ≠ .infinity) :
    WP isa (K.sumB f) s (HCore K C P base size s₀ (a + d) j) := by
  have hL := hH.lay
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hle : ∀ x, x ∈ combWs K.toComb → x + 8 * K.M.n ≤ size := fun x hx =>
    hL.comb.lay.le x (combWs_slots _ x hx)
  obtain dS : ∀ x ∈ [K.D.x, K.D.y], x ∈ combSlots K.toComb := fun x hx =>
    combWs_slots _ x (d_ws x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith))
  obtain aS : ∀ x ∈ [K.A.x, K.A.y], x ∈ combSlots K.toComb := fun x hx =>
    combWs_slots _ x (a_ws x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith))
  unfold TCombCfg.sumB
  refine WP.seq (WP.mono (toh_ok hH hV hM I (apartAD hL) aw_ws dS ja
    (fun x hx => jd.1 x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith)) ha0)
    fun u ⟨Iu, ku, lu, ru⟩ => ?_)
  obtain ed : SameP K base u s K.D K.D := sameP_of hL aw_ws ku.unch d_ws fun x hx y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      nd_ne hnd
  refine WP.seq (WP.mono (toh_ok hH hV hM Iu (apartDA hL) dw_ws aS (jd.congr ed)
    (fun x hx => lu x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith)) hd0)
    fun v ⟨Iv, kv, lv, rv⟩ => ?_)
  obtain ea : SameP K base v u K.A K.A := sameP_of hL dw_ws kv.unch a_ws fun x hx y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      nd_ne hnd
  obtain Cv : HCore K C P base size s₀ a j v := by
    obtain ⟨ex, ey, ez⟩ := ea
    refine ⟨Iv, fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [ex]; exact lu _ (by simp)
      · rw [ey]; exact lu _ (by simp)
      · rw [ez]; exact lu _ (by simp)
    · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [ex, ey, ez]; exact ru
  refine WP.seq (WP.mono (copyPt_ok Iv.scr (n := K.M.n) (o := K.E) (a := K.D)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> tcomb_mem) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    (by nd_ne hnd)) fun w ⟨ex, ey, ez, kw, Ow⟩ => ?_)
  obtain E : EPost K C P base size d v w := by
    refine ⟨Iv.scr.of_keepRegs kw (by decide), kw.mono fun r hr => by
        rw [List.mem_singleton.mp hr]; simp [clob],
      Ow.mono fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with h | h | h <;> simp [h], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [ex]; exact lv _ (by simp)
      · rw [ey]; exact lv _ (by simp)
      · rw [ez]; exact lv _ (by simp)
    · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [ex, ey, ez]; exact rv
  exact addH_ok hH hC hV hM hF hf hb3 false Cv E (fun h => Bool.noConfusion h)
    (by rw [kw.1 _ (by decide)]; exact Iv.esi)

/-- The rounds' start: `esi = 2²² st`. -/
theorem combBInit_ok {s : State} (hs : Scr s base size (Mont.mulDepth K.F))
    (hF : TCombFixed K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) :
    WP isa (.block [.mov .esi (.imm (BitVec.ofNat 32 (4194304 * st)))]) s
      (BRounds K C P base size B st nc T tbl s st) :=
  wp_movi fun s₁ u₁ => WP.block_nil
    ⟨⟨hs.of_keeps u₁.keeps (by decide) (by decide), by rw [u₁.gpr, TCombCfg.hctr, Nat.zero_add],
      u₁.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..,
      by rw [u₁.mem]; exact Unch.refl _ _ _⟩,
      hF.tbl.unch (by rw [u₁.rd, u₁.wr]) (fun _ _ _ _ => by rw [u₁.mem]), fun g => absurd g (Nat.lt_irrefl _)⟩

/-- Hamburg's signed comb with incomplete additions: `A = [hHi 0]P` from the
`w st nc` bits of `B` at `K.bits`, reduced, with only the registers of
`powClob` and the memory of `combWx` changed: what `combH_ok` shows of
`combH`. -/
theorem combB_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : HSafe C nc K.w st) (hnc2 : 2 ≤ nc) {s : State}
    (hs : Scr s base size (Mont.mulDepth K.F)) (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixed K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {f : CombForm} (hf : FormOk C f) (hb3 : tmv C K.M.n base s K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (hsp : SpOk (K.combB st nc f) (20 + Mont.mulDepth K.F)) :
    WP isa (K.combB st nc f) s fun s' => KeepRegs (powClob) s s' ∧ Unch base (combWx K) s.mem s'.mem ∧
      ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHi B K.w st nc 0) P) := by
  have hL := hH.lay
  have hst1 := hH.st1
  have hst10 := hH.st10
  obtain hP := hV.hamb.onP
  obtain hw1 : 1 ≤ K.w := by have := hH.w2; omega_arith
  unfold TCombCfg.combB
  refine WP.seq (WP.mono (combBInit_ok (P := P) (nc := nc) hs hF) fun s₁ I₀ => ?_)
  refine WP.seq (countLoop_ok (Inv := BRounds K C P base size B st nc T tbl s)
    (fun k t h1 h2 I => roundB_ok hH hC hV hpn hS hnc2 hM hF (spOk_ofLoop hsp.right.left) h1 h2 I)
    (fun t I => ?_) hst1 I₀)
  obtain ⟨It, _, Ia⟩ := I
  obtain ⟨ja, jd⟩ := Ia hst1
  -- Neither accumulator is `O`.
  obtain hA0 : zmul (hAccJ B K.w st nc 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_acc_ne (c := nc - 2) hC hP hV.hamb.dbl hS.nG hS.n0 hS.cop hS.odd hst1 hw1 hnc2
      hS.bound hst1 (by omega_arith) B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_assoc, ← hPre_succ, show nc - 2 + 1 = nc - 1 by omega_arith, Int.add_comm,
      Nat.zero_add, ← hAccJ_step hst1] at e
  obtain hT0 : zmul (hAccT B K.w st nc 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_top_ne (nc := nc) hC hP hV.hamb.dbl hS.nG hS.n0 hS.cop hS.odd hst1 hw1
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_arith))) hS.bound) hst1 B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_comm, Nat.zero_add, ← hAccT_step hst1] at e
  refine WP.mono (sumB_ok hH hC hV hM hF hf hb3 It ja jd hA0 hT0) fun t' Ct => ⟨Ct.keep, Ct.unch,
    Ct.toHPre.mod hL hM, Ct.lt, ?_⟩
  rw [hHi_split (by omega_arith)]
  exact Ct.rep

end

end VG.Proof.Weierstrass.X86.TCombB
