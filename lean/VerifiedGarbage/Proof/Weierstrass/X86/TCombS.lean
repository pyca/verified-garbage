module

public import VerifiedGarbage.Impl.Weierstrass.X86.TCombS
public import VerifiedGarbage.Proof.Weierstrass.X86.TCombB
public import VerifiedGarbage.Proof.Weierstrass.XyzzIP
public import VerifiedGarbage.Proof.Weierstrass.HambShortS
import VerifiedGarbage.Proof.Weierstrass.X86.Loop
import VerifiedGarbage.Proof.Weierstrass.X86.TCombJSelect
import VerifiedGarbage.Proof.Weierstrass.CombFrame
import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Mont.X86.Instr
-- separate module: the comb for any `TCombCfg`, as `TCombH.lean` is, not only the configuration of ECDSA's working space (`Proof/Ecdsa/X86/SComb.lean`)

/-!
# The signed comb with one XYZZ accumulator and a narrower top comb, on x86 (32-bit)

`TCombCfg.combS` (`Impl/Weierstrass/X86/TCombS.lean`): in each of two
rounds, the top comb's entry (by `TCombCfg.hentry` of the top comb's
configuration, `hentryT_ok`), then the `J` full combs' (`hentry_ok`), into
one XYZZ accumulator in `A` and `D.x` (`ZA`): loaded from round `1`'s top
comb, every other entry added in place by the incomplete mixed addition
(`zmadd_ok`, exact where `Proof/Weierstrass/HambShort.lean` shows the sums
distinct), doubled between the rounds (`zdbl_ok`), and at the end in
homogeneous coordinates (`ztoh_ok`), `Y = 1` where `Z = 0` (`outFix_ok`).
`combS_ok` ends with `A = [2 gPart 1 + gPart 0]P`.

`TCombCfg.combSF`, for a top comb as wide as the others: the rounds one loop, each of `J + 1`
combs of `w` teeth, the first entry loaded and every other added (`stepF_ok`, with `FLoop` before
each comb); `combSF_ok` ends with the same point.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.TCombS

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass
open VG.Proof.Mont.X86 VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.X86
open VG.Proof.Weierstrass.X86.TCombH VG.Proof.Weierstrass.X86.TCombB
open Spec.Weierstrass

/-! ## Field programs in place -/

/-- A field program on the comb's slots, writing `W` (of the slots the comb
writes) and reading `V`: it keeps `HPre`, writes `W` only, and leaves in
each slot of `validAfter ops V` what `runOps` computes, reduced. -/
theorem ipW_ok {K : TCombCfg} {C : Curve} {base : Addr} {size : Nat} (hL : TCombLay K size)
    (hunit : UnitMod C.p (2 ^ (64 * K.M.n))) (hp1 : 0 < C.p)
    (hfn : K.F.k = K.M.n ∧ K.F.m = C.p ∧ Mont.FnOk K.F)
    {s₀ s : State} {j : Nat} (hM : ModOkW K.M size C.p s₀.mem base) (I : HPre K base size s₀ j s)
    {W V : List Nat} (hW : ∀ x ∈ W, x ∈ combWs K.toComb) (hV : ∀ x ∈ V, x ∈ combSlots K.toComb)
    (hlt : ∀ x ∈ V, wordsVal s.mem base x K.M.n < C.p)
    {ops : List FOp} (hout : ∀ op ∈ ops, op.out ∈ W)
    (hsl : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, x ∈ W ∨ x ∈ V)
    (hrd : readsOk ops V = true) :
    WP isa (fprog K.F ops) s fun t => HPre K base size s₀ j t ∧ ProgKeep K.M base K.wk W s t ∧
      ∀ x ∈ validAfter ops V, wordsVal t.mem base x K.M.n < C.p ∧
        tmv C K.M.n base t x = runOps ops (tmv C K.M.n base s) x := by
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp1]⟩
  obtain I₀ : Inv K.M base size C.p (· ∈ combSlots K.toComb) V (tmv C K.M.n base s) s (Mont.mulDepth K.F) :=
    ⟨I.scr, I.mod hL hM, hV, hlt, fun _ _ => rfl⟩
  refine WP.mono (fprog_ok hL.comb.lay (hL.wkOk hfn) hunit ops I₀ (fun op hop x hx => by
    rcases hsl op hop x hx with h | h
    · exact combWs_slots _ x (hW x h)
    · exact hV x h) hrd) fun t ⟨k, It⟩ => ?_
  obtain k' : ProgKeep K.M base K.wk W s t := k.mono fun w hw => by
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw
    exact hout op hop
  exact ⟨⟨k'.scr I.scr, by rw [k'.gpr _ esi_not_clob]; exact I.esi,
    I.keep.trans (Keeps.mono ⟨k'.gpr, k'.rd, k'.wr⟩ clob_powClob),
    (I.unch.trans (k'.unch.mono (progW_combWx' hW))).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw <;> exact hw⟩, k', fun x hx => ⟨It.lt x hx, It.val x hx⟩⟩

/-! ## The XYZZ formulas' slots -/

/-- The slots the mixed addition and the doubling write. -/
abbrev zW (S : RcbSlots) (p : Pt) (zzz : Nat) : List Nat :=
  [S.t0, S.t1, S.t2, S.t3, S.t4, S.t5, p.x, p.y, p.z, zzz]

theorem maddZIP_out (S : RcbSlots) (p q : Pt) (zzz : Nat) : ∀ op ∈ maddZIP S p q zzz, op.out ∈ zW S p zzz := by
  intro op hop
  simp only [maddZIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> simp [FOp.out]

theorem maddZIP_slots (S : RcbSlots) (p q : Pt) (zzz : Nat) : ∀ op ∈ maddZIP S p q zzz,
    ∀ x ∈ op.out :: op.ins, x ∈ zW S p zzz ∨ x ∈ [p.x, p.y, p.z, zzz, q.x, q.y] := by
  intro op hop x hx
  simp only [maddZIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp

theorem dblZAIP_out (S : RcbSlots) (p : Pt) (zzz : Nat) : ∀ op ∈ dblZAIP S p zzz, op.out ∈ zW S p zzz := by
  intro op hop
  simp only [dblZAIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> simp [FOp.out]

theorem dblZAIP_slots (S : RcbSlots) (p : Pt) (zzz : Nat) : ∀ op ∈ dblZAIP S p zzz,
    ∀ x ∈ op.out :: op.ins, x ∈ zW S p zzz ∨ x ∈ [p.x, p.y, p.z, zzz, S.a] := by
  intro op hop x hx
  simp only [dblZAIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp

theorem ztohIP_out (p : Pt) (zzz : Nat) : ∀ op ∈ ztohIP p zzz, op.out ∈ [p.x, p.y, p.z] := by
  intro op hop
  simp only [ztohIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;> simp [FOp.out]

theorem ztohIP_slots (p : Pt) (zzz : Nat) : ∀ op ∈ ztohIP p zzz,
    ∀ x ∈ op.out :: op.ins, x ∈ [p.x, p.y, p.z] ∨ x ∈ [p.x, p.y, p.z, zzz] := by
  intro op hop x hx
  simp only [ztohIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp

/-- The slots of the mixed addition, numbered. -/
def σM (S : RcbSlots) (p q : Pt) (zzz : Nat) (i : Nat) : Nat :=
  [S.t0, S.t1, S.t2, S.t3, S.t4, p.x, p.y, p.z, zzz, q.x, q.y].getD i 0

theorem maddZIP_reads (S : RcbSlots) (p q : Pt) (zzz : Nat) :
    readsOk (maddZIP S p q zzz) [p.x, p.y, p.z, zzz, q.x, q.y] = true :=
  readsOk_rename (σM S p q zzz) (ops := maddZIP ⟨11, 11, 0, 1, 2, 3, 4, 11⟩ ⟨5, 6, 7⟩ ⟨9, 10, 11⟩ 8)
    (V := [5, 6, 7, 8, 9, 10]) (by decide)

/-- The slots of the doubling, numbered. -/
def σD (S : RcbSlots) (p : Pt) (zzz : Nat) (i : Nat) : Nat :=
  [S.t0, S.t1, S.t2, S.t3, S.t4, S.t5, S.a, p.x, p.y, p.z, zzz].getD i 0

theorem dblZAIP_reads (S : RcbSlots) (p : Pt) (zzz : Nat) :
    readsOk (dblZAIP S p zzz) [p.x, p.y, p.z, zzz, S.a] = true :=
  readsOk_rename (σD S p zzz) (ops := dblZAIP ⟨6, 11, 0, 1, 2, 3, 4, 5⟩ ⟨7, 8, 9⟩ 10)
    (V := [7, 8, 9, 10, 6]) (by decide)

/-- The slots of the conversion, numbered. -/
def σT (p : Pt) (zzz : Nat) (i : Nat) : Nat := [p.x, p.y, p.z, zzz].getD i 0

theorem ztohIP_reads (p : Pt) (zzz : Nat) : readsOk (ztohIP p zzz) [p.x, p.y, p.z, zzz] = true :=
  readsOk_rename (σT p zzz) (ops := ztohIP ⟨0, 1, 2⟩ 3) (V := [0, 1, 2, 3]) (by decide)

/-! ## The XYZZ accumulator -/

section
variable {K : TCombCfg} {C : Curve} {base : Addr} {size : Nat}

/-- `A` and `D.x` hold XYZZ coordinates `(X, Y, ZZ)` and `ZZZ` of `Q`, reduced. -/
def ZA (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (Q : Point C) : Prop :=
  (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p) ∧
    InvZ C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
      (tmv C K.M.n base s K.D.x) Q

theorem ZA.congr {s t : State} {Q : Point C}
    (e : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n = wordsVal s.mem base x K.M.n)
    (h : ZA K C base s Q) : ZA K C base t Q := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨e0, e1, e2, e3⟩ := e
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [e0]; exact h.1 _ (by simp)
    · rw [e1]; exact h.1 _ (by simp)
    · rw [e2]; exact h.1 _ (by simp)
    · rw [e3]; exact h.1 _ (by simp)
  · show InvZ C (toM _ _ _) (toM _ _ _) (toM _ _ _) (toM _ _ _) Q
    rw [e0, e1, e2, e3]; exact h.2

/-- The slots the XYZZ formulas write are the comb's. -/
theorem zW_ws : ∀ x ∈ zW K.S K.A K.D.x, x ∈ combWs K.toComb := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem

/-- The slots of `A` and `D.x`, distinct from the temporaries and `E`. -/
theorem zNodup (hL : TCombLay K size) :
    [K.S.t0, K.S.t1, K.S.t2, K.S.t3, K.S.t4, K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.D.x].Nodup ∧
    [K.S.t0, K.S.t1, K.S.t2, K.S.t3, K.S.t4, K.S.t5, K.S.a, K.A.x, K.A.y, K.A.z, K.D.x].Nodup ∧
    [K.A.x, K.A.y, K.A.z, K.D.x].Nodup := by
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  have ha : ∀ x ∈ combWs K.toComb, K.S.a ≠ x := fun x hx e =>
    hL.comb.ro K.S.a (by simp [combRo, TCombCfg.toComb]) (e ▸ hx)
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    nd_ne hnd
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨fun e => ha _ (by tcomb_mem) e, fun e => ha _ (by tcomb_mem) e,
      fun e => ha _ (by tcomb_mem) e, fun e => ha _ (by tcomb_mem) e⟩, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, fun e => ha _ (show K.S.t0 ∈ _ by tcomb_mem) e.symm, ?_⟩ <;> nd_ne hnd
    · refine ⟨?_, ?_, ?_, ?_, fun e => ha _ (show K.S.t1 ∈ _ by tcomb_mem) e.symm, ?_⟩ <;> nd_ne hnd
    · refine ⟨?_, ?_, ?_, fun e => ha _ (show K.S.t2 ∈ _ by tcomb_mem) e.symm, ?_⟩ <;> nd_ne hnd
    · refine ⟨?_, ?_, fun e => ha _ (show K.S.t3 ∈ _ by tcomb_mem) e.symm, ?_⟩ <;> nd_ne hnd
    · refine ⟨?_, fun e => ha _ (show K.S.t4 ∈ _ by tcomb_mem) e.symm, ?_⟩ <;> nd_ne hnd
    · refine ⟨fun e => ha _ (show K.S.t5 ∈ _ by tcomb_mem) e.symm, ?_⟩; nd_ne hnd
    · nd_ne hnd
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    nd_ne hnd

/-- `(A, ZZZ) += E` in place by the incomplete mixed addition, for `E` the
affine point its slots hold: when `Q` holds, an accumulator neither `O` nor it
gives their sum. -/
theorem zmadd_ok (hL : TCombLay K size) (hC : Law C) (hunit : UnitMod C.p (2 ^ (64 * K.M.n))) (hp1 : 0 < C.p)
    (hfn : K.F.k = K.M.n ∧ K.F.m = C.p ∧ Mont.FnOk K.F) {s₀ s : State} {j : Nat}
    (hM : ModOkW K.M size C.p s₀.mem base) (I : HPre K base size s₀ j s) {A : Point C} {Q : Prop}
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x, K.E.x, K.E.y], wordsVal s.mem base x K.M.n < C.p)
    (hv : Q → ZA K C base s A ∧ onCurve C A = true ∧
      onCurve C (.affine (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y)) = true ∧
      A ≠ .infinity ∧ A ≠ .affine (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y)) :
    WP isa K.maddS s fun t => HPre K base size s₀ j t ∧ ProgKeep K.M base K.wk (zW K.S K.A K.D.x) s t ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p) ∧
      (Q → ZA K C base t
        (Spec.Weierstrass.add A (.affine (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y)))) := by
  refine WP.mono (ipW_ok hL hunit hp1 hfn hM I zW_ws (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hlt
    (maddZIP_out K.S K.A K.E K.D.x) (maddZIP_slots K.S K.A K.E K.D.x) (maddZIP_reads K.S K.A K.E K.D.x))
    fun t ⟨It, kt, vt⟩ => ?_
  obtain hva : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x],
      x ∈ validAfter (maddZIP K.S K.A K.E K.D.x) [K.A.x, K.A.y, K.A.z, K.D.x, K.E.x, K.E.y] := by
    intro x hx
    rw [mem_validAfter]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact .inl (by rcases hx with rfl | rfl | rfl | rfl <;> simp)
  obtain ⟨l0, e0⟩ := vt _ (hva K.A.x (by simp))
  obtain ⟨l1, e1⟩ := vt _ (hva K.A.y (by simp))
  obtain ⟨l2, e2⟩ := vt _ (hva K.A.z (by simp))
  obtain ⟨l3, e3⟩ := vt _ (hva K.D.x (by simp))
  obtain bnd : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
    · exact l3
  refine ⟨It, kt, bnd, fun hq => ⟨bnd, ?_⟩⟩
  obtain ⟨za, hA, hE, hA0, hne⟩ := hv hq
  have hd := (zNodup hL).1
  have hr := maddZIP_run K.S K.A K.E K.D.x (tmv C K.M.n base s) (by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hd ⊢
    nd_ne hd)
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hr
  obtain ⟨vx, vy, vz, vzz⟩ := hr
  rw [e0, e1, e2, e3, vx, vy, vz, vzz]
  exact InvZ.maddAny hC hA hE za.2 hA0 hne

/-- `(A, ZZZ)` doubled in place, for the curve's `a` in `S.a`. -/
theorem zdbl_ok (hL : TCombLay K size) (hC : Law C) (hunit : UnitMod C.p (2 ^ (64 * K.M.n))) (hp1 : 0 < C.p)
    (hfn : K.F.k = K.M.n ∧ K.F.m = C.p ∧ Mont.FnOk K.F) {s₀ s : State} {j : Nat}
    (hM : ModOkW K.M size C.p s₀.mem base) (I : HPre K base size s₀ j s) {A : Point C} {Q : Prop}
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p)
    (halt : wordsVal s.mem base K.S.a K.M.n < C.p) (ha : tmv C K.M.n base s K.S.a = Fin.ofNat C.p C.a)
    (hv : Q → ZA K C base s A ∧ onCurve C A = true) :
    WP isa (fprog K.F (dblZAIP K.S K.A K.D.x)) s fun t => HPre K base size s₀ j t ∧
      ProgKeep K.M base K.wk (zW K.S K.A K.D.x) s t ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p) ∧
      (Q → ZA K C base t (Spec.Weierstrass.add A A)) := by
  refine WP.mono (ipW_ok hL hunit hp1 hfn hM I zW_ws (V := [K.A.x, K.A.y, K.A.z, K.D.x, K.S.a]) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hlt _ (by simp)
      · exact hlt _ (by simp)
      · exact hlt _ (by simp)
      · exact hlt _ (by simp)
      · exact halt)
    (dblZAIP_out K.S K.A K.D.x) (dblZAIP_slots K.S K.A K.D.x) (dblZAIP_reads K.S K.A K.D.x))
    fun t ⟨It, kt, vt⟩ => ?_
  obtain hva : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x],
      x ∈ validAfter (dblZAIP K.S K.A K.D.x) [K.A.x, K.A.y, K.A.z, K.D.x, K.S.a] := by
    intro x hx
    rw [mem_validAfter]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact .inl (by rcases hx with rfl | rfl | rfl | rfl <;> simp)
  obtain ⟨l0, e0⟩ := vt _ (hva K.A.x (by simp))
  obtain ⟨l1, e1⟩ := vt _ (hva K.A.y (by simp))
  obtain ⟨l2, e2⟩ := vt _ (hva K.A.z (by simp))
  obtain ⟨l3, e3⟩ := vt _ (hva K.D.x (by simp))
  obtain bnd : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
    · exact l3
  refine ⟨It, kt, bnd, fun hq => ⟨bnd, ?_⟩⟩
  obtain ⟨za, hA⟩ := hv hq
  have hd := (zNodup hL).2.1
  have hr := dblZAIP_run K.S K.A K.D.x (tmv C K.M.n base s) hd
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hr
  obtain ⟨vx, vy, vz, vzz⟩ := hr
  rw [e0, e1, e2, e3, vx, vy, vz, vzz, ha]
  exact InvZ.dblAny hC hA za.2

/-- `A` to homogeneous coordinates in place: a triple of the sum, or, for
`O`, a zero `Z`. -/
theorem ztoh_ok (hL : TCombLay K size) (hunit : UnitMod C.p (2 ^ (64 * K.M.n))) (hp1 : 0 < C.p)
    (hfn : K.F.k = K.M.n ∧ K.F.m = C.p ∧ Mont.FnOk K.F) {s₀ s : State} {j : Nat}
    (hM : ModOkW K.M size C.p s₀.mem base) (I : HPre K base size s₀ j s) {A : Point C} {Q : Prop}
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p)
    (hv : Q → ZA K C base s A) :
    WP isa (fprog K.F (ztohIP K.A K.D.x)) s fun t => HPre K base size s₀ j t ∧
      ProgKeep K.M base K.wk [K.A.x, K.A.y, K.A.z] s t ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal t.mem base x K.M.n < C.p) ∧
      (Q → ∃ X Y ZZ ZZZ : Fe C, InvZ C X Y ZZ ZZZ A ∧ tmv C K.M.n base t K.A.x = X * ZZZ ∧
        tmv C K.M.n base t K.A.y = Y * ZZ ∧ tmv C K.M.n base t K.A.z = ZZ * ZZZ) := by
  refine WP.mono (ipW_ok hL hunit hp1 hfn hM I (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> tcomb_mem) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> tcomb_mem) hlt
    (ztohIP_out K.A K.D.x) (ztohIP_slots K.A K.D.x) (ztohIP_reads K.A K.D.x))
    fun t ⟨It, kt, vt⟩ => ?_
  obtain hva : ∀ x ∈ [K.A.x, K.A.y, K.A.z],
      x ∈ validAfter (ztohIP K.A K.D.x) [K.A.x, K.A.y, K.A.z, K.D.x] := by
    intro x hx
    rw [mem_validAfter]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact .inl (by rcases hx with rfl | rfl | rfl <;> simp)
  obtain ⟨l0, e0⟩ := vt _ (hva K.A.x (by simp))
  obtain ⟨l1, e1⟩ := vt _ (hva K.A.y (by simp))
  obtain ⟨l2, e2⟩ := vt _ (hva K.A.z (by simp))
  refine ⟨It, kt, fun x hx => ?_, fun hq => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
  · have hr := ztohIP_run K.A K.D.x (tmv C K.M.n base s) (zNodup hL).2.2
    rw [Prod.mk.injEq, Prod.mk.injEq] at hr
    obtain ⟨vx, vy, vz⟩ := hr
    exact ⟨_, _, _, _, (hv hq).2, by rw [e0, vx], by rw [e1, vy], by rw [e2, vz]⟩

end

/-! ## The tables and the digits -/

theorem TblMem.left {s : State} {T : Addr} {ws ws' : List (BitVec 64)} (h : TblMem s T (ws ++ ws')) :
    TblMem s T ws := by
  obtain ⟨n, ⟨r, hr, hc⟩, v⟩ := h
  rw [List.length_append] at n hc
  refine ⟨by omega_using [n], ⟨r, hr, by unfold Region.Contains at hc ⊢; omega_using [hc]⟩, fun i hi => ?_⟩
  rw [v i (by rw [List.length_append]; omega_using [hi])]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem TblMem.right {s : State} {T : Addr} {ws ws' : List (BitVec 64)} (h : TblMem s T (ws ++ ws')) :
    TblMem s (T + BitVec.ofNat 64 (8 * ws.length)) ws' := by
  obtain ⟨n, ⟨r, hr, hc⟩, v⟩ := h
  rw [List.length_append] at n hc
  have hT : (T + BitVec.ofNat 64 (8 * ws.length)).toNat = T.toNat + 8 * ws.length := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega_using [n]), Nat.mod_eq_of_lt (by omega_using [n])]
  refine ⟨by rw [hT]; omega_using [n], ⟨r, hr, Region.contains_off hc (by omega_using [])⟩,
    fun i hi => ?_⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 8 * ws.length + 8 * i = 8 * (ws.length + i) by
    omega_using [], v _ (by rw [List.length_append]; omega_using [hi])]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- The bytes past the first `o` of a region of `o + L`. -/
theorem region_sub_suffix {T : Addr} {o L : Nat} (ho : o < 2 ^ 64) :
    Region.Sub ⟨T + BitVec.ofNat 64 o, L⟩ ⟨T, o + L⟩ := fun a ha => by
  have hc : (⟨T, o + L⟩ : Region).Contains (T + BitVec.ofNat 64 o) L := by
    simp only [Region.Contains]
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
  have e : a = (T + BitVec.ofNat 64 o) + BitVec.ofNat 64 (a - (T + BitVec.ofNat 64 o)).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [e]
  exact Region.contains_off hc (by simp only [Region.Contains] at ha; omega)

/-- `TblMem.left`'s region, apart from what the table's is apart from. -/
theorem disj_left {T : Addr} {ws ws' : List (BitVec 64)} {r : Region}
    (h : Region.Disjoint ⟨T, 8 * (ws ++ ws').length⟩ r) : Region.Disjoint ⟨T, 8 * ws.length⟩ r :=
  h.sub_left (Region.sub_prefix (by rw [List.length_append]; omega))

/-- `TblMem.right`'s region, apart from what the table's is apart from. -/
theorem disj_right {T : Addr} {ws ws' : List (BitVec 64)} {r : Region} (hn : 8 * ws.length < 2 ^ 64)
    (h : Region.Disjoint ⟨T, 8 * (ws ++ ws').length⟩ r) :
    Region.Disjoint ⟨T + BitVec.ofNat 64 (8 * ws.length), 8 * ws'.length⟩ r :=
  h.sub_left (fun a ha => by
    have := region_sub_suffix (T := T) (L := 8 * ws'.length) hn a ha
    rwa [List.length_append, Nat.mul_add])

theorem out_left {base T : Addr} {size : Nat} {ws ws' : List (BitVec 64)}
    (h : ∀ i < (ws ++ ws').length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) :=
  fun i hi b hb => h i (by rw [List.length_append]; omega_using [hi]) b hb

theorem out_right {base T : Addr} {size : Nat} {ws ws' : List (BitVec 64)}
    (h : ∀ i < (ws ++ ws').length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    ∀ i < ws'.length, ∀ b < 8,
      size ≤ ofs base (T + BitVec.ofNat 64 (8 * ws.length) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) :=
  fun i hi b hb => by
    rw [BitVec.add_assoc T, BitVec.ofNat_add_ofNat, show 8 * ws.length + 8 * i = 8 * (ws.length + i) by
      omega_using []]
    exact h _ (by rw [List.length_append]; omega_using [hi]) b hb

/-- The words of a table of `J + 1` rows: its first `J` rows', then its last's. -/
theorem tcombWords_split {n R p J : Nat} {tbl : List (List (Nat × Nat))} (hl : tbl.length = J + 1) :
    tcombWords n R p tbl = tcombWords n R p (tbl.take J) ++ tcombWords n R p [tbl.getD J []] := by
  conv => lhs; rw [← List.take_append_drop J tbl]
  unfold tcombWords
  rw [List.flatMap_append]
  congr 2
  rw [List.drop_eq_getElem_cons (by omega_using [hl]), List.drop_eq_nil_of_le (by omega_using [hl]),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hl]), Option.getD_some]

/-- A full comb's digit reads bits below `2 w J` only. -/
theorem hDig_mod {B w J c i : Nat} (hc : c < J) (hi : i < 2) :
    hDig (B % 2 ^ (w * 2 * J)) w 2 c i = hDig B w 2 c i := by
  unfold hDig
  refine isum_congr fun j hj => ?_
  have hle : (c * w + j) * 2 + i < w * 2 * J := by
    have e1 : (c * w + j) * 2 + i = c * w * 2 + j * 2 + i := by rw [Nat.add_mul]
    have e2 : w * 2 * J = J * (w * 2) := Nat.mul_comm _ _
    have e3 : (c + 1) * (w * 2) = c * w * 2 + w * 2 := by rw [Nat.succ_mul, Nat.mul_assoc]
    have h2 : (c + 1) * (w * 2) ≤ J * (w * 2) := Nat.mul_le_mul_right _ hc
    omega_using [e1, e2, e3, h2, hj, hi]
  simp only [hEps, Nat.testBit_mod_two_pow, decide_eq_true hle, Bool.true_and]

/-! ## A round's full combs -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size J B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {ws : List (BitVec 64)}

/-- At counter `esi = hctr j i` of round `i`: what the rounds keep since
`s₀`, the tables, and the accumulator: reduced, and, where `Q` holds, `[z]P`. -/
structure SInv (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size : Nat) (T : Addr)
    (ws : List (BitVec 64)) (s₀ : State) (i : Nat) (Q : Prop) (z : Int) (j : Nat) (s : State) : Prop where
  pre : HPre K base size s₀ (TCombCfg.hctr j i) s
  tab : TblMem s T ws
  bnd : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p
  acc : Q → ZA K C base s (zmul z P)

theorem en_apart (hL : TCombLay K size) {x : Nat} (hx : x ∈ [K.A.x, K.A.y, K.A.z, K.D.x]) :
    x ∈ combWs K.toComb ∧ ∀ w ∈ [K.E.x, K.E.y, K.E.z, K.neg], x ≠ w := by
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> refine ⟨by tcomb_mem, fun w hw => ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    rcases hw with rfl | rfl | rfl | rfl <;> nd_ne hnd

/-- Comb `j - 1` of round `i`: `esi -= 1`, its entry added, for a sum `[z]P`
neither `O` nor the entry (where `Q'` holds), and `ZF` for the round's last. -/
theorem stepS_ok (hH : HLay K size 2 J) (hC : Law C) (hV : HVals K C P 2 J (tbl.take J))
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T ws) (hsp : SpOk K.stepS (20 + Mont.mulDepth K.F))
    {i : Nat} (hi : i < 2) {j : Nat} (h1 : 1 ≤ j) (hj : j ≤ J) {z : Int} {Q Q' : Prop} {s : State}
    (I : SInv K C P base size T ws s₀ i Q z j s) (hQ : Q' → Q)
    (hs : Q' → zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (hDig B K.w 2 (j - 1) i) P) :
    WP isa K.stepS s fun t =>
      SInv K C P base size T ws s₀ i Q' (z + hDig B K.w 2 (j - 1) i) (j - 1) t ∧
        t.zf = some (decide (j - 1 = 0)) := by
  have hL := hH.lay
  have hnc8 := hH.nc8
  obtain hP := hV.hamb.onP
  obtain hp1 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hsp₀ : s.gpr .esp = s₀.gpr .esp := I.pre.keep.1 _ (by decide)
  have hwr₀ : s.wr = s₀.wr := I.pre.keep.2.2
  refine WP.withSp hsp (by rw [hsp₀]; exact hF.sp_lo) ?_
  unfold TCombCfg.stepS
  refine WP.seq (wp_decCounter (j := TCombCfg.hctr j i) (by unfold TCombCfg.hctr; omega_arith) I.pre.esi
    fun s₁ e₁ k₁ m₁ => WP.block_nil ?_)
  rw [show TCombCfg.hctr j i - 1 = TCombCfg.hctr (j - 1) i by unfold TCombCfg.hctr; omega_arith] at e₁
  obtain I₁ : HPre K base size s₀ (TCombCfg.hctr (j - 1) i) s₁ :=
    ⟨I.pre.scr.of_keeps k₁ (by decide), e₁, I.pre.keep.trans (k₁.mono fun r hr => by
      rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..), by rw [m₁]; exact I.pre.unch⟩
  obtain tb₁ : TblMem s₁ T ws := I.tab.unch (by rw [k₁.2.1, k₁.2.2]) (fun _ _ _ _ => by rw [m₁])
  rw [hws] at tb₁
  obtain hout := hF.out
  rw [hws] at hout
  refine WP.seq (WP.mono (hentry_ok hH hC hV hpn I₁.scr (I₁.mod hL hM) hi (by omega_arith) e₁
    (I₁.bits hL hH.kJ hF) (I₁.zero hL hF) (I₁.tsym hL hF) (TblMem.left tb₁) (out_left hout)
    fun _ => disj_left (by rw [← hws]; exact hF.apart4 (I₁.keep.1 _ (by decide))))
    fun s₃ ⟨E₃, zE₃⟩ => ?_)
  rw [hH.kbytes, hDig_mod (by omega_arith) hi] at E₃
  obtain P₃ : HPre K base size s₀ (TCombCfg.hctr (j - 1) i) s₃ :=
    ⟨E₃.scr, by rw [E₃.keep.1 _ esi_not_clob]; exact I₁.esi, I₁.keep.trans (E₃.keep.mono clob_powClob),
      (I₁.unch.trans (E₃.unch.mono (progW_combWx' en_ws))).mono fun w hw => by
        rcases List.mem_append.mp hw with hw | hw <;> exact hw⟩
  obtain e₃ : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by
      obtain ⟨hxw, hxn⟩ := en_apart hL hx
      rw [keep_of hL en_ws E₃.unch hxw hxn, m₁]
  obtain hEpt : zmul (hDig B K.w 2 (j - 1) i) P =
      .affine (tmv C K.M.n base s₃ K.E.x) (tmv C K.M.n base s₃ K.E.y) := entry_affine hC E₃.rep zE₃
  refine WP.seq (WP.mono (zmadd_ok hL hC hV.unit hp1 hV.fn hM P₃ (A := zmul z P) (Q := Q') (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [e₃ _ (by simp)]; exact I.bnd _ (by simp)
      · rw [e₃ _ (by simp)]; exact I.bnd _ (by simp)
      · rw [e₃ _ (by simp)]; exact I.bnd _ (by simp)
      · rw [e₃ _ (by simp)]; exact I.bnd _ (by simp)
      · exact E₃.lt _ (by simp)
      · exact E₃.lt _ (by simp))
    (fun hq => ⟨(I.acc (hQ hq)).congr e₃, hC.onCurve_zmul hP _, by rw [← hEpt]; exact hC.onCurve_zmul hP _,
      (hs hq).1, by rw [← hEpt]; exact (hs hq).2⟩)) fun s₄ ⟨P₄, k₄, bnd₄, za₄⟩ => ?_)
  refine WP.mono (hlast_ok s₄ (c := j - 1) (by omega_arith) P₄.esi) fun t ⟨zt, kt⟩ fr => ⟨⟨?_, ?_, ?_, ?_⟩, zt⟩
  · exact ⟨P₄.scr.of_keeps kt.keeps (by decide) (by decide), by rw [kt.1 _ (by decide)]; exact P₄.esi,
      P₄.keep.trans (kt.keeps.mono fun r hr => by
        rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob])), by rw [kt.2.1]; exact P₄.unch⟩
  · exact hF.tblAt hwr₀ hsp₀ I.tab (by rw [kt.2.2.1, kt.2.2.2, P₄.keep.2.1, P₄.keep.2.2, I.pre.keep.2.1,
      I.pre.keep.2.2]) fr
  · intro x hx; rw [kt.2.1]; exact bnd₄ x hx
  · intro hq
    have z4 := za₄ hq
    rw [← hEpt, hC.add_zmul hP] at z4
    exact z4.congr fun x _ => by rw [kt.2.1]

/-- A round's full combs from `J - 1` down. -/
theorem stepLoopS_ok (hH : HLay K size 2 J) (hC : Law C) (hV : HVals K C P 2 J (tbl.take J))
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T ws) (hsp : SpOk K.stepS (20 + Mont.mulDepth K.F))
    {i : Nat} (hi : i < 2) (f : Nat → Int) (hf : ∀ j, 1 ≤ j → j ≤ J → f (j - 1) = f j + hDig B K.w 2 (j - 1) i)
    (Q : Nat → Prop) (hQ : ∀ j, 1 ≤ j → j ≤ J → Q (j - 1) → Q j)
    (hs : ∀ j, 1 ≤ j → j ≤ J → Q (j - 1) → zmul (f j) P ≠ .infinity ∧
      zmul (f j) P ≠ zmul (hDig B K.w 2 (j - 1) i) P)
    {s : State} (I : SInv K C P base size T ws s₀ i (Q J) (f J) J s) :
    WP isa (.loop K.stepS .ne) s fun t => SInv K C P base size T ws s₀ i (Q 0) (f 0) 0 t := by
  have hJ1 := hH.nc1
  refine countLoop_ok (Inv := fun j t => SInv K C P base size T ws s₀ i (Q j) (f j) j t)
    (fun j t h1 h2 It => ?_) (fun t It => It) hJ1 I
  refine WP.mono (stepS_ok hH hC hV hpn hM hws hF hsp hi h1 h2 It (hQ j h1 h2) (hs j h1 h2)) fun t ⟨Jt, zt⟩ => ?_
  rw [hf j h1 h2]; exact ⟨Jt, zt⟩

end

/-! ## A round's top comb -/

theorem hTop_shift0 (B a w' i : Nat) : hTop (B >>> (2 * a + i)) w' 2 0 0 = gTop B a w' i := by
  simp only [hTop, gTop, Nat.testBit_shiftRight]
  congr 1; omega_using []

theorem hIdx_shift0 (B a w' i : Nat) : hIdx (B >>> (2 * a + i)) w' 2 0 0 = gEnt B a w' i := by
  have e : hLow (B >>> (2 * a + i)) w' 2 0 0 = gLow B a w' i := hornerS_congr fun j _ => by
    simp only [hBitN, Nat.testBit_shiftRight]
    congr 2; omega_using []
  simp only [hIdx, gEnt, e, hTop_shift0]

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size J w' B ptrT : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {ws : List (BitVec 64)}

/-- `esi = j'`. -/
theorem movEsi_ok {s₀ s : State} {j : Nat} (j' : Nat) (I : HPre K base size s₀ j s) :
    WP isa (.block [.mov .esi (.imm (BitVec.ofNat 32 j'))]) s fun t =>
      HPre K base size s₀ j' t ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr :=
  wp_movi fun s₁ u₁ => WP.block_nil
    ⟨⟨I.scr.of_keeps u₁.keeps (by decide) (by decide), u₁.gpr,
      I.keep.trans (u₁.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..),
      by rw [u₁.mem]; exact I.unch⟩, u₁.mem, u₁.rd, u₁.wr⟩

/-- Round `i`'s top comb, from any counter: `esi = 0`, its entry (`topK`,
`hentryT_ok`), loaded into the accumulator (`fst`) or added to `[z]P`,
neither `O` nor the entry. -/
theorem topS_ok (hH : HLay K size 2 J) {i : Nat} (hEt : ELay (K.topK J w' i ptrT) size) (hC : Law C)
    (hR : GRows C P (sSpec K.w J w') tbl) (hV : HVals K C P 2 J (tbl.take J)) (hw' : 2 ≤ w')
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T ws)
    (hB : ∀ t < 2 * (K.w * J + w') + 1, s₀.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0)
    (hBw : ∀ w ∈ combWx K, K.bits + (2 * (K.w * J + w') + 1) ≤ w.1 ∨ w.1 + w.2 ≤ K.bits)
    (hBs : K.bits + (2 * (K.w * J + w') + 1) ≤ size)
    (hpT : (s₀.mem.readW (off base ptrT) 32).setWidth 64 =
      T + BitVec.ofNat 64 (8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)).length))
    (hpW : ∀ w ∈ combWx K, ptrT + 4 ≤ w.1 ∨ w.1 + w.2 ≤ ptrT) (hi : i < 2) {fst : Bool}
    (hsp : SpOk (K.topS J w' i ptrT fst) (20 + Mont.mulDepth K.F))
    {s : State} {j₀ : Nat} {z : Int} {Qt : Prop} (I : HPre K base size s₀ j₀ s) (tb : TblMem s T ws)
    (hacc : fst = false → (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p) ∧
      (Qt → ZA K C base s (zmul z P) ∧ zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (gDig B (J * K.w) w' i) P)) :
    WP isa (K.topS J w' i ptrT fst) s fun t =>
      HPre K base size s₀ 0 t ∧ TblMem t T ws ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p) ∧
      (Qt → ZA K C base t (zmul ((if fst then 0 else z) + gDig B (J * K.w) w' i) P)) := by
  have hL := hH.lay
  have hn := I.scr.nowrap
  have hsz := hL.sz
  obtain hP := hR.onP
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hsp₀ : s.gpr .esp = s₀.gpr .esp := I.keep.1 _ (by decide)
  have hwr₀ : s.wr = s₀.wr := I.keep.2.2
  refine WP.withSp hsp (by rw [hsp₀]; exact hF.sp_lo) ?_
  unfold TCombCfg.topS
  refine WP.seq (WP.mono (movEsi_ok (K := K) 0 I) fun s₁ ⟨I₁, m₁, r₁, w₁⟩ => ?_)
  obtain tb₁ : TblMem s₁ T ws := tb.unch (by rw [r₁, w₁]) (fun _ _ _ _ => by rw [m₁])
  rw [hws] at tb₁
  obtain hout := hF.out
  rw [hws] at hout
  have hJl : J < (sSpec K.w J w').length := by rw [sSpec_length]; omega_using []
  obtain hlenT : (tbl.getD J []).length = 2 ^ (w' - 1) := by
    have := hR.lenR J hJl; rwa [sSpec_top] at this
  obtain hle6 : ∀ x, x < 2 * (K.w * J + w') + 1 → K.bits + x < 2 ^ 64 := fun x hx => by
    omega_using [hBs, hsz, hx]
  refine WP.seq (WP.mono (hentryT_ok (P := P) (B := B >>> (2 * (J * K.w) + i)) (st := 2) (nc := 1) (i := 0)
    (c := 0) (tbl := [tbl.getD J []]) (z' := gDig B (J * K.w) w' i) hEt hw' (by show w' * 2 * 1 ≤ 2 * w'; omega_using []) (by decide)
    (by decide) hC rfl (fun c hc => by obtain rfl : c = 0 := (by omega_using [hc]); exact hlenT)
    (fun c hc m hm => by
      obtain rfl : c = 0 := by omega_using [hc]
      have := hR.lt J hJl m (by rw [sSpec_top]; exact hm)
      exact this) hV.unit hV.one_lt hV.one hV.fn hpn I₁.scr
    (show ModOkW K.M size C.p s₁.mem base from I₁.mod hL hM) (by decide) (by decide)
    (by rw [I₁.esi]; rfl) (by simp only [TCombCfg.hctr, TCombCfg.topK, Bool.false_eq_true, ↓reduceIte])
    (fun t ht => by
      change t < 2 * w' at ht
      change s₁.mem (off base (K.bits + 2 * K.w * J + i + t)) = _
      have e : K.bits + 2 * K.w * J + i + t = K.bits + (2 * (J * K.w) + i + t) := by
        rw [Nat.mul_assoc, Nat.mul_comm K.w J]; omega_using []
      have hx : 2 * (J * K.w) + i + t < 2 * (K.w * J + w') + 1 := by
        rw [Nat.mul_comm J K.w]; omega_using [ht, hi]
      rw [e, Nat.testBit_shiftRight, I₁.unch.byte (fun w hw => by have := hBw w hw; omega_arith)
        (hle6 _ hx)]
      exact hB _ hx)
    (show wordsVal s₁.mem base K.zero K.M.n = 0 from I₁.zero hL hF)
    (by
      change (s₁.mem.readW (off base ptrT) 32).setWidth 64 = _
      rw [unch_read32 I₁.unch (by have h4 : ptrT + 4 ≤ size := hEt.ptr_le; omega_using [hn, h4]) hpW]
      exact hpT)
    (TblMem.right tb₁) (out_right hout)
    (by rw [top_entryD hR B i, hTop_shift, hIdx_shift, hTop_shift0, hIdx_shift0]; rfl)
    fun _ => disj_right (by have := tb₁.nowrap; rw [List.length_append] at this; omega)
      (by have := hF.apart4 (I₁.keep.1 _ (by decide)); rw [hws] at this; exact this))
    fun s₃ ⟨E₃, zE₃⟩ => ?_)
  obtain E₃ : EPost K C P base size (gDig B (J * K.w) w' i) s₁ s₃ := ⟨E₃.scr, E₃.keep, E₃.unch, E₃.lt, E₃.rep⟩
  obtain zE₃ : tmv C K.M.n base s₃ K.E.z = 1 := zE₃
  obtain P₃ : HPre K base size s₀ 0 s₃ :=
    ⟨E₃.scr, by rw [E₃.keep.1 _ esi_not_clob]; exact I₁.esi, I₁.keep.trans (E₃.keep.mono clob_powClob),
      (I₁.unch.trans (E₃.unch.mono (progW_combWx' en_ws))).mono fun w hw => by
        rcases List.mem_append.mp hw with hw | hw <;> exact hw⟩
  obtain e₃ : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by
      obtain ⟨hxw, hxn⟩ := en_apart hL hx
      rw [keep_of hL en_ws E₃.unch hxw hxn, m₁]
  obtain hEpt : zmul (gDig B (J * K.w) w' i) P =
      .affine (tmv C K.M.n base s₃ K.E.x) (tmv C K.M.n base s₃ K.E.y) := entry_affine hC E₃.rep zE₃
  obtain fin : ∀ {t : State}, HPre K base size s₀ 0 t →
      Frame (s.wr ++ [below (s.gpr .esp) (20 + Mont.mulDepth K.F)]) s.mem t.mem → TblMem t T ws := fun {t} It fr =>
    hF.tblAt hwr₀ hsp₀ tb (by rw [It.keep.2.1, It.keep.2.2, I.keep.2.1, I.keep.2.2]) fr
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  cases fst with
  | true =>
    simp only [↓reduceIte, Int.zero_add]
    rw [WP.block_append_iff]
    refine WP.mono (copyC_ok hH P₃ a_ws e_ws (fun x hx y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> nd_ne hnd) (by nd_ne hnd))
      fun a ⟨Ia, ea, ua⟩ => ?_
    obtain hDx : K.D.x + 8 * K.M.n ≤ size := hL.comb.lay.le _ (by tcomb_mem)
    refine WP.mono (setConst_ok Ia.scr (n := K.M.n) (o := K.D.x) (x := K.one) hDx
      (Nat.lt_trans hV.one_lt hpn)) fun t ⟨ev, kv, Ov⟩ fr => ?_
    obtain It : HPre K base size s₀ 0 t :=
      ⟨Ia.scr.of_keeps kv (by decide) (by decide), by rw [kv.1 _ (by decide)]; exact Ia.esi,
        Ia.keep.trans (kv.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob])),
        (Ia.unch.trans Ov.unch).mono fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · exact hw
          · rw [List.mem_singleton.mp hw]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, by tcomb_mem, rfl⟩))⟩
    obtain ap : ∀ x ∈ [K.A.x, K.A.y, K.A.z], x + 8 * K.M.n ≤ K.D.x ∨ K.D.x + 8 * K.M.n ≤ x := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
    obtain va : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal t.mem base x K.M.n = wordsVal a.mem base x K.M.n :=
      fun x hx => Ov.unch.wordsVal (fun w hw => by
        rw [List.mem_singleton.mp hw]
        rcases ap x hx with h | h
        · exact .inl h
        · exact .inr h) (by
          have h8 : x + 8 * K.M.n ≤ size := hL.comb.lay.le x (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> tcomb_mem)
          omega_using [h8, hsz])
    obtain ⟨ex, ey, ez⟩ := ea
    obtain vx : wordsVal t.mem base K.A.x K.M.n = wordsVal s₃.mem base K.E.x K.M.n := by
      rw [va _ (by simp), ex]
    obtain vy : wordsVal t.mem base K.A.y K.M.n = wordsVal s₃.mem base K.E.y K.M.n := by
      rw [va _ (by simp), ey]
    obtain vz : wordsVal t.mem base K.A.z K.M.n = wordsVal s₃.mem base K.E.z K.M.n := by
      rw [va _ (by simp), ez]
    obtain bnd : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [vx]; exact E₃.lt _ (by simp)
      · rw [vy]; exact E₃.lt _ (by simp)
      · rw [vz]; exact E₃.lt _ (by simp)
      · rw [ev]; exact hV.one_lt
    refine ⟨It, fin It fr, bnd, fun _ => ⟨bnd, ?_⟩⟩
    have hr := E₃.rep
    rw [zE₃] at hr
    have h1 : tmv C K.M.n base t K.A.z = 1 := by show toM _ _ _ = 1; rw [vz]; exact zE₃
    have h2 : tmv C K.M.n base t K.D.x = 1 := by show toM _ _ _ = 1; rw [ev]; exact hV.one
    have hx' : tmv C K.M.n base t K.A.x = tmv C K.M.n base s₃ K.E.x := by show toM _ _ _ = toM _ _ _; rw [vx]
    have hy' : tmv C K.M.n base t K.A.y = tmv C K.M.n base s₃ K.E.y := by show toM _ _ _ = toM _ _ _; rw [vy]
    rw [h1, h2, hx', hy']
    exact InvZ.of_rep1 hr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hbnd, hq⟩ := hacc rfl
    refine WP.mono (zmadd_ok hL hC hV.unit hp0 hV.fn hM P₃ (A := zmul z P) (Q := Qt) (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [e₃ _ (by simp)]; exact hbnd _ (by simp)
        · rw [e₃ _ (by simp)]; exact hbnd _ (by simp)
        · rw [e₃ _ (by simp)]; exact hbnd _ (by simp)
        · rw [e₃ _ (by simp)]; exact hbnd _ (by simp)
        · exact E₃.lt _ (by simp)
        · exact E₃.lt _ (by simp))
      (fun q => ⟨(hq q).1.congr e₃, hC.onCurve_zmul hP _, by rw [← hEpt]; exact hC.onCurve_zmul hP _,
        (hq q).2.1, by rw [← hEpt]; exact (hq q).2.2⟩)) fun t ⟨It, _, bnd, zt⟩ fr => ?_
    refine ⟨It, fin It fr, bnd, fun q => ?_⟩
    have z4 := zt q
    rw [← hEpt, hC.add_zmul hP] at z4
    exact z4

end

/-! ## A round, and the comb -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size J w' B ptrT : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {ws : List (BitVec 64)}

/-- Round `i`: the top comb, then the full combs from `J - 1` down. -/
theorem roundS_ok (hH : HLay K size 2 J) {i : Nat} (hEt : ELay (K.topK J w' i ptrT) size) (hC : Law C)
    (hR : GRows C P (sSpec K.w J w') tbl) (hV : HVals K C P 2 J (tbl.take J)) (hw' : 2 ≤ w')
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T ws)
    (hB : ∀ t < 2 * (K.w * J + w') + 1, s₀.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0)
    (hBw : ∀ w ∈ combWx K, K.bits + (2 * (K.w * J + w') + 1) ≤ w.1 ∨ w.1 + w.2 ≤ K.bits)
    (hBs : K.bits + (2 * (K.w * J + w') + 1) ≤ size)
    (hpT : (s₀.mem.readW (off base ptrT) 32).setWidth 64 =
      T + BitVec.ofNat 64 (8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)).length))
    (hpW : ∀ w ∈ combWx K, ptrT + 4 ≤ w.1 ∨ w.1 + w.2 ≤ ptrT) (hi : i < 2) {fst : Bool}
    (hsp : SpOk (K.roundS J w' i ptrT fst) (20 + Mont.mulDepth K.F))
    {s : State} {j₀ : Nat} {z : Int} (I : HPre K base size s₀ j₀ s) (tb : TblMem s T ws)
    (hacc : fst = false → (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p) ∧
      ZA K C base s (zmul z P) ∧ zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (gDig B (J * K.w) w' i) P)
    (Q : Nat → Prop) (hQ : ∀ j, 1 ≤ j → j ≤ J → Q (j - 1) → Q j)
    (hs : ∀ j, 1 ≤ j → j ≤ J → Q (j - 1) →
      zmul ((if fst then 0 else z) + gPart B (sTs K.w J w') i j) P ≠ .infinity ∧
      zmul ((if fst then 0 else z) + gPart B (sTs K.w J w') i j) P ≠ zmul (hDig B K.w 2 (j - 1) i) P) :
    WP isa (K.roundS J w' i ptrT fst) s fun t =>
      SInv K C P base size T ws s₀ i (Q 0) ((if fst then 0 else z) + gPart B (sTs K.w J w') i 0) 0 t := by
  have hJ1 := hH.nc1
  have hnc8 := hH.nc8
  unfold TCombCfg.roundS at hsp ⊢
  obtain hsp₁ := hsp.left
  obtain hsp₂ := hsp.right
  refine WP.seq (WP.mono (topS_ok (Qt := True) hH hEt hC hR hV hw' hpn hM hws hF hB hBw hBs hpT hpW hi hsp₁ I tb
    (fun h => ⟨(hacc h).1, fun _ => (hacc h).2⟩)) fun u ⟨Iu, tu, bu, zu⟩ => ?_)
  refine WP.seq (WP.mono (movEsi_ok (TCombCfg.hctr J i) Iu) fun v ⟨Iv, mv, rv, wv⟩ => ?_)
  obtain Jv : SInv K C P base size T ws s₀ i (Q J)
      ((if fst then 0 else z) + gPart B (sTs K.w J w') i J) J v := by
    rw [gPart_topS]
    exact ⟨Iv, tu.unch (by rw [rv, wv]) (fun _ _ _ _ => by rw [mv]), fun x hx => by rw [mv]; exact bu x hx,
      fun _ => (zu trivial).congr fun x _ => by rw [mv]⟩
  exact stepLoopS_ok hH hC hV hpn hM hws hF (spOk_ofLoop hsp₂.right) hi
    (fun j => (if fst then 0 else z) + gPart B (sTs K.w J w') i j)
    (fun j h1 h2 => by simp only [gPart_stepS h1 h2, Int.add_assoc]) Q hQ hs Jv

/-- `[ptrT]` = the top comb's row's address. -/
theorem topPtr_ok {s : State} {size : Nat} {dd : Nat} (hs : Scr s base size dd) {J ptrT : Nat} (hp : K.ptr + 4 ≤ size)
    (hq : ptrT + 4 ≤ size) :
    WP isa (.block (K.topPtr J ptrT)) s fun t =>
      t.mem.readW (off base ptrT) 32 = s.mem.readW (off base K.ptr) 32 + BitVec.ofNat 32 (J * K.tblBytes) ∧
      Keeps [.eax] s t ∧ Outside base ptrT 4 s.mem t.mem := by
  have hn := hs.nowrap
  unfold TCombCfg.topPtr
  refine wp_movS (readSrc_sc hs (d := K.ptr) hp) fun s₁ u₁ _ => ?_
  refine wp_addS (src := .imm _) rfl fun s₂ u₂ _ => ?_
  have k₂ : Keeps [.eax] s s₂ := (u₁.keeps.trans u₂.keeps).mono (by decide)
  have hs₂ := hs.of_keeps k₂ (by decide)
  refine wp_storeS (hs₂.ea (d := ptrT) (by omega_using [hq])) (hs₂.write (d := ptrT) (n := 4) hq)
    fun s₃ m₃ => WP.block_nil ⟨?_, k₂.trans (m₃.keeps _), ?_⟩
  · rw [m₃.mem, Mem.readW_writeW_self32, u₂.gpr, u₁.gpr]
  · rw [m₃.mem, u₂.mem, u₁.mem]; exact writeW32_outside _ _ _ (by omega_using [hq, hn])

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size J w' B ptrT : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {ws : List (BitVec 64)}

/-- `[ptrT]` = the top comb's row's address, and what the rounds read then:
the comb's facts, kept but at `ptrT`. -/
theorem afterPtr_ok (hH : HLay K size 2 J) (hR : GRows C P (sSpec K.w J w') tbl)
    (hV : HVals K C P 2 J (tbl.take J)) {s : State} (hs : Scr s base size (Mont.mulDepth K.F))
    (hM : ModOkW K.M size C.p s.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s (B % 2 ^ K.kbytes) T ws)
    (hB : ∀ t < 2 * (K.w * J + w') + 1, s.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0)
    (hBs : K.bits + (2 * (K.w * J + w') + 1) ≤ ptrT)
    (hpr : ∀ x ∈ K.M.mo :: combRo K.toComb, ptrT + 4 ≤ x ∨ x + 8 * K.M.n ≤ ptrT)
    (hpp : K.ptr + 4 ≤ ptrT) (hq : ptrT + 4 ≤ size) :
    WP isa (.block (K.topPtr J ptrT)) s fun s₁ => Keeps [.eax] s s₁ ∧ Unch base [(ptrT, 4)] s.mem s₁.mem ∧
      Scr s₁ base size (Mont.mulDepth K.F) ∧ TCombFixed K C base size s₁ (B % 2 ^ K.kbytes) T ws ∧
      ModOkW K.M size C.p s₁.mem base ∧
      (∀ t < 2 * (K.w * J + w') + 1, s₁.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0) ∧
      (s₁.mem.readW (off base ptrT) 32).setWidth 64 =
        T + BitVec.ofNat 64 (8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)).length) := by
  have hL := hH.lay
  have hn := hs.nowrap
  have hsz := hL.sz
  have hnn := hL.n
  obtain hsl : ∀ x ∈ combSlots K.toComb, x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  refine WP.mono (topPtr_ok hs (K := K) (J := J) (ptrT := ptrT) (by omega_using [hpp, hq]) hq)
    fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by decide)
  obtain U₁ : Unch base [(ptrT, 4)] s.mem s₁.mem := O₁.unch
  obtain wv₁ : ∀ x, (x + 8 * K.M.n ≤ ptrT ∨ ptrT + 4 ≤ x) → x + 8 * K.M.n ≤ size →
      wordsVal s₁.mem base x K.M.n = wordsVal s.mem base x K.M.n := fun x h1 h2 =>
    U₁.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; dsimp only; omega_using [h1])
      (by omega_using [h2, hsz])
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s₁.mem base x K.M.n = wordsVal s.mem base x K.M.n := fun x hx =>
    wv₁ x (by rcases hpr x (List.mem_cons_of_mem _ hx) with h | h <;> [exact .inr h; exact .inl h])
      (hsl x (combRo_slots x hx))
  obtain hkb : K.kbytes = K.w * 2 * J := hH.kbytes
  obtain hlenF : (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)).length =
      J * (2 ^ (K.w - 1) * (2 * K.M.n)) := tcombWords_length hV.hamb.len hV.hamb.lenH
  obtain hJl : J < (sSpec K.w J w').length := by rw [sSpec_length]; omega_using []
  obtain hlenT : (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []]).length =
      1 * (2 ^ (w' - 1) * (2 * K.M.n)) := tcombWords_length (H := 2 ^ (w' - 1)) rfl fun c hc => by
    obtain rfl : c = 0 := by omega_using [hc]
    have := hR.lenR J hJl; rwa [sSpec_top] at this
  obtain hF₁ : TCombFixed K C base size s₁ (B % 2 ^ K.kbytes) T ws :=
    ⟨by show toM _ _ _ = _; rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.a,
      fun x hx => by rw [hro x hx]; exact hF.ro_lt x hx,
      by rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.zero,
      fun t ht => by
        rw [U₁.byte (fun w hw => by
            rw [List.mem_singleton.mp hw]; dsimp only; rw [hkb] at ht
            have : K.w * 2 * J ≤ 2 * (K.w * J + w') := by
              rw [Nat.mul_assoc, Nat.mul_comm 2 J, ← Nat.mul_assoc]; omega_using []
            omega_using [ht, hBs, this]) (by have := hL.bits; omega_using [this, ht, hsz])]
        exact hF.bits t ht,
      hF.k_lt,
      by rw [unch_read32 U₁ (by have := hL.ptr_le; omega_using [this, hsz]) (fun w hw => by
          rw [List.mem_singleton.mp hw]; dsimp only; omega_using [hpp])]; exact hF.tsym,
      hF.tbl.of_unch (by rw [k₁.2.1, k₁.2.2]) U₁ (fun w hw => by rw [List.mem_singleton.mp hw]; exact hq) hF.out,
      hF.out, by rw [k₁.2.2, k₁.1 _ (by decide)]; exact hF.apart, by rw [k₁.1 _ (by decide)]; exact hF.sp_lo⟩
  obtain hM₁ : ModOkW K.M size C.p s₁.mem base := hM.unch U₁ (fun w hw => by
    rw [List.mem_singleton.mp hw]; dsimp only
    rcases hpr K.M.mo (List.mem_cons_self ..) with h | h
    · exact .inr h
    · exact .inl h) (by omega_using [hn])
  obtain hB₁ : ∀ t < 2 * (K.w * J + w') + 1, s₁.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0 :=
    fun t ht => by
      rw [U₁.byte (fun w hw => by rw [List.mem_singleton.mp hw]; dsimp only; omega_using [ht, hBs])
        (by omega_using [ht, hBs, hq, hsz])]
      exact hB t ht
  obtain hpT : (s₁.mem.readW (off base ptrT) 32).setWidth 64 =
      T + BitVec.ofNat 64 (8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)).length) := by
    have ht := hF.tsym
    have hT : (s.mem.readW (off base K.ptr) 32).toNat = T.toNat := by
      rw [← ht, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
        have := (s.mem.readW (off base K.ptr) 32).isLt; omega_using [this])]
    have hnw := hF.tbl.nowrap
    rw [hws, List.length_append, hlenF, hlenT] at hnw
    have e8 : 8 * (J * (2 ^ (K.w - 1) * (2 * K.M.n))) = J * K.tblBytes := by
      unfold TCombCfg.tblBytes TCombCfg.H
      show 8 * (J * (2 ^ (K.w - 1) * (2 * K.M.n))) = J * (8 * 2 * K.M.n * 2 ^ (K.w - 1))
      ac_rfl
    have hpos : 0 < 2 ^ (w' - 1) * (2 * K.M.n) := Nat.mul_pos (Nat.two_pow_pos _) (by omega_using [hnn.1])
    rw [e₁, hlenF, e8]
    change addr _ _ = _
    rw [addr_eq (by omega_using [hT, hnw, e8, hpos]), ht]
  exact ⟨k₁, U₁, hs₁, hF₁, hM₁, hB₁, hpT⟩

/-- The comb of `TCombCfg.combS` (`J` full combs and the top comb of `w'`
teeth in each of two rounds), from the bits of `B` at `K.bits` and the tables
`tbl` (`J` rows of the full combs and the top comb's) at `T`: `A` holds
`[2 gPart 1 + gPart 0]P` where the last addition is exact, reduced, with only
the registers of `powClob`, the memory of `combWx` and the top comb's row's
address at `ptrT` changed. -/
theorem combS_ok (hH : HLay K size 2 J) (hEt : ∀ i < 2, ELay (K.topK J w' i ptrT) size) (hC : Law C)
    (hR : GRows C P (sSpec K.w J w') tbl) (hV : HVals K C P 2 J (tbl.take J)) (hw' : 2 ≤ w')
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : SSafe C (2 * (K.w * J + w'))) {s : State} (hs : Scr s base size (Mont.mulDepth K.F))
    (hM : ModOkW K.M size C.p s.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s (B % 2 ^ K.kbytes) T ws)
    (hB : ∀ t < 2 * (K.w * J + w') + 1, s.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0)
    (hBw : ∀ w ∈ combWx K, K.bits + (2 * (K.w * J + w') + 1) ≤ w.1 ∨ w.1 + w.2 ≤ K.bits)
    (hBs : K.bits + (2 * (K.w * J + w') + 1) ≤ ptrT)
    (hpW : ∀ w ∈ combWx K, ptrT + 4 ≤ w.1 ∨ w.1 + w.2 ≤ ptrT)
    (hpr : ∀ x ∈ K.M.mo :: combRo K.toComb, ptrT + 4 ≤ x ∨ x + 8 * K.M.n ≤ ptrT)
    (hpp : K.ptr + 4 ≤ ptrT) (hq : ptrT + 4 ≤ size) (hsp : SpOk (K.combS J w' ptrT) (20 + Mont.mulDepth K.F)) :
    WP isa (K.combS J w' ptrT) s fun s' => KeepRegs (powClob) s s' ∧
      Unch base (combWx K ++ [(ptrT, 4)]) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (¬ (C.n : Int) ∣ (2 * gPart B (sTs K.w J w') 1 0 + gPart B (sTs K.w J w') 0 1 - gDig B 0 K.w 0) →
        Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
          (zmul (2 * gPart B (sTs K.w J w') 1 0 + gPart B (sTs K.w J w') 0 0) P)) := by
  have hL := hH.lay
  have hn := hs.nowrap
  have hsz := hL.sz
  have hJ1 := hH.nc1
  have hw := hL.w
  have hnn := hL.n
  obtain hP := hR.onP
  obtain h2P := hR.dbl
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hsl : ∀ x ∈ combSlots K.toComb, x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  unfold TCombCfg.combS at hsp ⊢
  refine WP.seq (WP.mono (afterPtr_ok hH hR hV hs hM hws hF hB hBs hpr hpp hq)
    fun s₁ ⟨k₁, U₁, hs₁, hF₁, hM₁, hB₁, hpT⟩ => ?_)
  -- The rounds' facts.
  obtain hteeth := sTs_teeth (J := J) (w := K.w) (w' := w') hw.1 (by omega_using [hw'])
  obtain hn2 : 2 ^ ((sTs K.w J w').sum + (sTs K.w J w').sum) < 2 * C.n := by
    rw [sTs_sum, show K.w * J + w' + (K.w * J + w') = 2 * (K.w * J + w') by omega_using []]
    exact hS.bound
  obtain hlen : 1 ≤ (sTs K.w J w').length := by rw [sTs_length]; omega_using []
  obtain hBs' : K.bits + (2 * (K.w * J + w') + 1) ≤ size := by omega_using [hBs, hq]
  obtain I₀ : HPre K base size s₁ (s₁.gpr .esi).toNat s₁ :=
    ⟨hs₁, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], Keeps.refl _ _, Unch.refl _ _ _⟩
  -- Round 1.
  obtain hsp1 := hsp.right.left
  refine WP.seq (WP.mono (roundS_ok hH (hEt 1 (by decide)) hC hR hV hw' hpn hM₁ hws hF₁ hB₁ hBw hBs' hpT hpW
    (by decide) (fst := true) (z := 0) hsp1 I₀ hF₁.tbl (fun e => absurd e (by decide)) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun j h1 h2 _ => ?_)) fun s₂ I₂ => ?_)
  · obtain ⟨n1, n2⟩ := gamb_r1 (B := B) hteeth (Nat.le_refl _) hn2 h1 (by rw [sTs_length]; omega_using [h2])
    simp only [↓reduceIte, Int.zero_add]
    refine ⟨zmul_ne_inf_of_ndvd hC hP h2P hS n1, zmul_ne_of_ndvd hC hP h2P hS ?_⟩
    rwa [sTs_start (by omega_using [h2]), sTs_lo (by omega_using [h1, h2]), ← hDig_g] at n2
  simp only [↓reduceIte, Int.zero_add] at I₂
  -- The doubling.
  obtain hroS : ∀ x ∈ combRo K.toComb, wordsVal s₂.mem base x K.M.n = wordsVal s₁.mem base x K.M.n :=
    I₂.pre.ro hL
  obtain ha₂ : tmv C K.M.n base s₂ K.S.a = Fin.ofNat C.p C.a := by
    show toM _ _ _ = _; rw [hroS _ (by simp [combRo, TCombCfg.toComb])]; exact hF₁.a
  obtain hal₂ : wordsVal s₂.mem base K.S.a K.M.n < C.p := by
    rw [hroS _ (by simp [combRo, TCombCfg.toComb])]; exact hF₁.ro_lt _ (by simp [combRo, TCombCfg.toComb])
  obtain hsp₂ := hsp.right.right.left
  obtain hsp₀₂ : s₂.gpr .esp = s₁.gpr .esp := I₂.pre.keep.1 _ (by decide)
  refine WP.seq (WP.withSp hsp₂ (by rw [hsp₀₂]; exact hF₁.sp_lo) (WP.mono (zdbl_ok hL hC hV.unit hp0 hV.fn hM₁
    I₂.pre (A := zmul (gPart B (sTs K.w J w') 1 0) P) (Q := True) I₂.bnd hal₂ ha₂
    (fun _ => ⟨I₂.acc trivial, hC.onCurve_zmul hP _⟩)) fun s₃ ⟨P₃, k₃, bnd₃, za₃⟩ fr => ?_))
  obtain za₃ := za₃ trivial
  rw [hC.add_zmul hP, show gPart B (sTs K.w J w') 1 0 + gPart B (sTs K.w J w') 1 0 =
    2 * gPart B (sTs K.w J w') 1 0 by omega_using []] at za₃
  obtain tb₃ : TblMem s₃ T ws := hF₁.tblAt I₂.pre.keep.2.2 hsp₀₂ I₂.tab (by rw [k₃.rd, k₃.wr]) fr
  -- Round 0.
  obtain r0 := fun j (h1 : 1 ≤ j) (h2 : j ≤ (sTs K.w J w').length) =>
    gamb_r0 (B := B) hteeth hteeth hlen (.inl rfl) hn2 hS.odd h1 h2
  generalize hl : (¬ (C.n : Int) ∣ (2 * gPart B (sTs K.w J w') 1 0 + gPart B (sTs K.w J w') 0 1 -
    gDig B 0 K.w 0)) = lastOk
  obtain hsp3 := hsp.right.right.right.left
  refine WP.seq (WP.mono (roundS_ok hH (hEt 0 (by decide)) hC hR hV hw' hpn hM₁ hws hF₁ hB₁ hBw hBs' hpT hpW
    (by decide) (fst := false) (z := 2 * gPart B (sTs K.w J w') 1 0) hsp3 P₃ tb₃ (fun _ => ⟨bnd₃, za₃, ?_, ?_⟩)
    (fun j => j = 0 → lastOk) (fun j h1 _ _ h0 => absurd h0 (by omega_using [h1])) (fun j h1 h2 hq => ?_))
    fun s₄ I₄ => ?_)
  · obtain ⟨n1, -⟩ := r0 (J + 1) (by omega_using []) (by rw [sTs_length])
    rw [show J + 1 = (sTs K.w J w').length by rw [sTs_length], gPart_top, Int.add_zero] at n1
    exact zmul_ne_inf_of_ndvd hC hP h2P hS n1
  · obtain ⟨-, n2⟩ := r0 (J + 1) (by omega_using []) (by rw [sTs_length])
    obtain n2 := n2 (by omega_using [hJ1])
    rw [Nat.add_sub_cancel, show J + 1 = (sTs K.w J w').length by rw [sTs_length], gPart_top,
      Int.add_zero, sTs_start (Nat.le_refl _), sTs_top] at n2
    exact zmul_ne_of_ndvd hC hP h2P hS n2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨n1, n2⟩ := r0 j h1 (by rw [sTs_length]; omega_using [h2])
    refine ⟨zmul_ne_inf_of_ndvd hC hP h2P hS n1, zmul_ne_of_ndvd hC hP h2P hS ?_⟩
    by_cases hj : 2 ≤ j
    · obtain n2 := n2 hj
      rwa [sTs_start (by omega_using [h2]), sTs_lo (by omega_using [h1, h2]), ← hDig_g] at n2
    · obtain rfl : j = 1 := by omega_using [hj, h1]
      rw [hDig_g, Nat.sub_self, Nat.zero_mul, hl]
      exact hq rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at I₄
  -- Homogeneous coordinates.
  obtain hsp4 := hsp.right.right.right.right.left
  obtain hsp₀₄ : s₄.gpr .esp = s₁.gpr .esp := I₄.pre.keep.1 _ (by decide)
  refine WP.seq (WP.withSp hsp4 (by rw [hsp₀₄]; exact hF₁.sp_lo) (WP.mono (ztoh_ok hL hV.unit hp0 hV.fn hM₁
    I₄.pre I₄.bnd I₄.acc) fun s₅ ⟨P₅, k₅, lt₅, R₅⟩ _ => ?_))
  -- `Y = 1` where `Z = 0`.
  obtain hz₅ : wordsVal s₅.mem base K.zero K.M.n = 0 := by
    rw [P₅.ro hL K.zero (by simp [combRo, TCombCfg.toComb])]; exact hF₁.zero
  obtain ayz : K.A.y + 8 * K.M.n ≤ K.zero ∨ K.zero + 8 * K.M.n ≤ K.A.y := by
    have := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb]) (K.A.y, 8 * K.M.n)
      (by simp [combW, combWs, TCombCfg.toComb])
    dsimp only [TCombCfg.toComb] at this; omega_arith
  refine WP.mono (outFix_ok K P₅.scr hnn.1 (Nat.lt_trans hV.one_lt hpn) (hsl _ (by tcomb_mem))
    (hsl _ (by tcomb_mem)) (hsl _ (by tcomb_mem)) ayz hz₅) fun s₆ ⟨ey₆, k₆, O₆⟩ => ?_
  obtain b64 : ∀ x ∈ combSlots K.toComb, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hsl x hx; omega_using [this, hsz]
  obtain ex₆ : wordsVal s₆.mem base K.A.x K.M.n = wordsVal s₅.mem base K.A.x K.M.n :=
    O₆.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_find hnd)) (b64 _ (by tcomb_mem))
  obtain ez₆ : wordsVal s₆.mem base K.A.z K.M.n = wordsVal s₅.mem base K.A.z K.M.n :=
    O₆.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_find hnd)) (b64 _ (by tcomb_mem))
  obtain hAyW : (K.A.y, 8 * K.M.n) ∈ combWx K := List.mem_append_left _ (by
    simp only [combW, combWs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      TCombCfg.toComb]; simp)
  obtain U₆ : Unch base (combWx K) s₁.mem s₆.mem := (P₅.unch.trans O₆.unch).mono fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact h
    · rw [List.mem_singleton.mp h]; exact hAyW
  obtain U : Unch base (combWx K ++ [(ptrT, 4)]) s.mem s₆.mem := (U₁.trans U₆).mono fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h
  refine ⟨((k₁.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob])).trans
      P₅.keep).trans (k₆.mono fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]), U,
    hM₁.unch U₆ (fun w hw => tcombW_mo hL hM₁ w (List.mem_append_left _ hw)) (by omega_using [hn]),
    fun x hx => ?_, fun hq => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex₆]; exact lt₅ _ (by simp)
    · rw [ey₆]; split
      · exact hV.one_lt
      · exact lt₅ _ (by simp)
    · rw [ez₆]; exact lt₅ _ (by simp)
  · obtain ⟨X, Y, ZZ, ZZZ, hI, vx, vy, vz⟩ := R₅ (fun _ => hq)
    have out := InvZ.out hC hI
    have tx : tmv C K.M.n base s₆ K.A.x = X * ZZZ := by show toM _ _ _ = _; rw [ex₆]; exact vx
    have tz : tmv C K.M.n base s₆ K.A.z = ZZ * ZZZ := by show toM _ _ _ = _; rw [ez₆]; exact vz
    have ty : tmv C K.M.n base s₆ K.A.y = if ZZ * ZZZ = 0 then 1 else Y * ZZ := by
      show toM _ _ _ = _
      rw [ey₆]
      have hz0 : wordsVal s₅.mem base K.A.z K.M.n = 0 ↔ ZZ * ZZZ = 0 := by
        rw [← vz]; exact (toM_eq_zero_iff hV.unit (lt₅ _ (by simp))).symm
      by_cases h : ZZ * ZZZ = 0
      · rw [ite_eq_left (hz0.mpr h), ite_eq_left h]; exact hV.one
      · rw [ite_eq_right (fun e => h (hz0.mp e)), ite_eq_right h]; exact vy
    rw [tx, ty, tz, Int.add_comm (2 * gPart B (sTs K.w J w') 1 0)] at *
    exact out

end

/-! ## Every comb of `w` teeth, the rounds one loop (`TCombCfg.combSF`) -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size nc B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))}

/-- Comb `j - 1` of round `i` (`esi = hctr j i`): its entry loaded into the accumulator if it
is the first (`z = 0`), else added to `[z]P`, neither `O` nor the entry where `Q'` holds; `ZF`
for the round's last comb. -/
theorem stepF_ok (hH : HLay K size 2 nc) (hC : Law C) (hV : HVals K C P 2 nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hsp : SpOk (K.stepF nc) (20 + Mont.mulDepth K.F)) {i : Nat} (hi : i < 2) {j : Nat} (h1 : 1 ≤ j) (hj : j ≤ nc)
    {z : Int} {Q' : Prop} {s : State} (I : HPre K base size s₀ (TCombCfg.hctr j i) s)
    (tb : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (first : TCombCfg.hctr (j - 1) i = TCombCfg.hctr (nc - 1) 1 → z = 0)
    (rest : TCombCfg.hctr (j - 1) i ≠ TCombCfg.hctr (nc - 1) 1 →
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p) ∧
      (Q' → ZA K C base s (zmul z P) ∧ zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (hDig B K.w 2 (j - 1) i) P)) :
    WP isa (K.stepF nc) s fun t =>
      SInv K C P base size T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s₀ i Q'
        (z + hDig B K.w 2 (j - 1) i) (j - 1) t ∧ t.zf = some (decide (j - 1 = 0)) := by
  have hL := hH.lay
  have hnc8 := hH.nc8
  obtain hP := hV.hamb.onP
  obtain hp1 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hsp₀ : s.gpr .esp = s₀.gpr .esp := I.keep.1 _ (by decide)
  have hwr₀ : s.wr = s₀.wr := I.keep.2.2
  refine WP.withSp hsp (by rw [hsp₀]; exact hF.sp_lo) ?_
  unfold TCombCfg.stepF
  refine WP.seq (wp_decCounter (j := TCombCfg.hctr j i) (by unfold TCombCfg.hctr; omega_arith) I.esi
    fun s₁ e₁ k₁ m₁ => WP.block_nil ?_)
  rw [show TCombCfg.hctr j i - 1 = TCombCfg.hctr (j - 1) i by unfold TCombCfg.hctr; omega_arith] at e₁
  obtain I₁ : HPre K base size s₀ (TCombCfg.hctr (j - 1) i) s₁ :=
    ⟨I.scr.of_keeps k₁ (by decide), e₁, I.keep.trans (k₁.mono fun r hr => by
      rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..), by rw [m₁]; exact I.unch⟩
  obtain tb₁ : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    tb.unch (by rw [k₁.2.1, k₁.2.2]) (fun _ _ _ _ => by rw [m₁])
  refine WP.seq (WP.mono (hentry_ok hH hC hV hpn I₁.scr (I₁.mod hL hM) hi (by omega_arith) e₁
    (I₁.bits hL hH.kJ hF) (I₁.zero hL hF) (I₁.tsym hL hF) tb₁ hF.out
    fun _ => hF.apart4 (I₁.keep.1 _ (by decide)))
    fun s₃ ⟨E₃, zE₃⟩ => ?_)
  rw [hH.kbytes, hDig_mod (by omega_arith) hi] at E₃
  obtain he₃ : s₃.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr (j - 1) i) := by rw [E₃.keep.1 _ esi_not_clob, e₁]
  obtain hv32 : TCombCfg.hctr (j - 1) i < 2 ^ 32 := by unfold TCombCfg.hctr; omega_arith
  obtain htop : TCombCfg.hctr (nc - 1) (2 - 1) < 2 ^ 32 := by unfold TCombCfg.hctr; omega_arith
  refine WP.seq (wp_cmpS rfl fun s₄ F₄ z₄ => WP.block_nil ?_)
  rw [he₃, ofNat_sub_beq hv32 htop] at z₄
  obtain E₄ := E₃.flags F₄
  obtain zE₄ : tmv C K.M.n base s₄ K.E.z = 1 := by show toM _ _ _ = 1; rw [F₄.mem]; exact zE₃
  obtain P₄ : HPre K base size s₀ (TCombCfg.hctr (j - 1) i) s₄ :=
    ⟨E₄.scr, by rw [E₄.keep.1 _ esi_not_clob]; exact I₁.esi, I₁.keep.trans (E₄.keep.mono clob_powClob),
      (I₁.unch.trans (E₄.unch.mono (progW_combWx' en_ws))).mono fun w hw => by
        rcases List.mem_append.mp hw with hw | hw <;> exact hw⟩
  obtain m₄ : s₄.mem = s₃.mem := F₄.mem
  obtain e₄ : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s₄.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by
      obtain ⟨hxw, hxn⟩ := en_apart hL hx
      rw [m₄, keep_of hL en_ws E₃.unch hxw hxn, m₁]
  obtain hEpt : zmul (hDig B K.w 2 (j - 1) i) P =
      .affine (tmv C K.M.n base s₄ K.E.x) (tmv C K.M.n base s₄ K.E.y) := entry_affine hC E₄.rep zE₄
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  -- Loaded, or added.
  obtain mid : WP isa (.ite .e (.block (copyPt K.M.n K.A K.E ++ setConst K.M.n K.D.x K.one)) K.maddS) s₄
      fun t => HPre K base size s₀ (TCombCfg.hctr (j - 1) i) t ∧
        (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p) ∧
        (Q' → ZA K C base t (zmul (z + hDig B K.w 2 (j - 1) i) P)) := by
    refine WP.ite _ z₄ (fun h => ?_) (fun h => ?_)
    · rw [first (by simpa using of_decide_eq_true h), Int.zero_add]
      rw [WP.block_append_iff]
      refine WP.mono (copyC_ok hH P₄ a_ws e_ws (fun x hx y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> nd_ne hnd) (by nd_ne hnd))
        fun a ⟨Ia, ea, ua⟩ => ?_
      obtain hDx : K.D.x + 8 * K.M.n ≤ size := hL.comb.lay.le _ (by tcomb_mem)
      refine WP.mono (setConst_ok Ia.scr (n := K.M.n) (o := K.D.x) (x := K.one) hDx
        (Nat.lt_trans hV.one_lt hpn)) fun t ⟨ev, kv, Ov⟩ => ?_
      obtain It : HPre K base size s₀ (TCombCfg.hctr (j - 1) i) t :=
        ⟨Ia.scr.of_keeps kv (by decide) (by decide), by rw [kv.1 _ (by decide)]; exact Ia.esi,
          Ia.keep.trans (kv.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob])),
          (Ia.unch.trans Ov.unch).mono fun w hw => by
            rcases List.mem_append.mp hw with hw | hw
            · exact hw
            · rw [List.mem_singleton.mp hw]
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, by tcomb_mem, rfl⟩))⟩
      obtain ap : ∀ x ∈ [K.A.x, K.A.y, K.A.z], x + 8 * K.M.n ≤ K.D.x ∨ K.D.x + 8 * K.M.n ≤ x := fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
      obtain va : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal t.mem base x K.M.n = wordsVal a.mem base x K.M.n :=
        fun x hx => Ov.unch.wordsVal (fun w hw => by
          rw [List.mem_singleton.mp hw]
          rcases ap x hx with h | h
          · exact .inl h
          · exact .inr h) (by
            have h8 : x + 8 * K.M.n ≤ size := hL.comb.lay.le x (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl <;> tcomb_mem)
            have hsz := hL.sz
            omega_using [h8, hsz])
      obtain ⟨ex, ey, ez⟩ := ea
      obtain vx : wordsVal t.mem base K.A.x K.M.n = wordsVal s₄.mem base K.E.x K.M.n := by
        rw [va _ (by simp), ex]
      obtain vy : wordsVal t.mem base K.A.y K.M.n = wordsVal s₄.mem base K.E.y K.M.n := by
        rw [va _ (by simp), ey]
      obtain vz : wordsVal t.mem base K.A.z K.M.n = wordsVal s₄.mem base K.E.z K.M.n := by
        rw [va _ (by simp), ez]
      obtain bnd : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [vx]; exact E₄.lt _ (by simp)
        · rw [vy]; exact E₄.lt _ (by simp)
        · rw [vz]; exact E₄.lt _ (by simp)
        · rw [ev]; exact hV.one_lt
      refine ⟨It, bnd, fun _ => ⟨bnd, ?_⟩⟩
      have hr := E₄.rep
      rw [zE₄] at hr
      have q1 : tmv C K.M.n base t K.A.z = 1 := by show toM _ _ _ = 1; rw [vz]; exact zE₄
      have q2 : tmv C K.M.n base t K.D.x = 1 := by show toM _ _ _ = 1; rw [ev]; exact hV.one
      have hx' : tmv C K.M.n base t K.A.x = tmv C K.M.n base s₄ K.E.x := by
        show toM _ _ _ = toM _ _ _; rw [vx]
      have hy' : tmv C K.M.n base t K.A.y = tmv C K.M.n base s₄ K.E.y := by
        show toM _ _ _ = toM _ _ _; rw [vy]
      rw [q1, q2, hx', hy']
      exact InvZ.of_rep1 hr
    · obtain ⟨hbnd, hq⟩ := rest (by simpa using of_decide_eq_false h)
      refine WP.mono (zmadd_ok hL hC hV.unit hp1 hV.fn hM P₄ (A := zmul z P) (Q := Q') (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [e₄ _ (by simp)]; exact hbnd _ (by simp)
          · rw [e₄ _ (by simp)]; exact hbnd _ (by simp)
          · rw [e₄ _ (by simp)]; exact hbnd _ (by simp)
          · rw [e₄ _ (by simp)]; exact hbnd _ (by simp)
          · exact E₄.lt _ (by simp)
          · exact E₄.lt _ (by simp))
        (fun q => ⟨(hq q).1.congr e₄, hC.onCurve_zmul hP _, by rw [← hEpt]; exact hC.onCurve_zmul hP _,
          (hq q).2.1, by rw [← hEpt]; exact (hq q).2.2⟩)) fun t ⟨It, _, bnd, zt⟩ => ⟨It, bnd, fun q => ?_⟩
      have z4 := zt q
      rw [← hEpt, hC.add_zmul hP] at z4
      exact z4
  refine WP.seq (WP.mono mid fun s₅ I₅ => ?_)
  refine WP.mono (hlast_ok s₅ (c := j - 1) (by omega_arith) I₅.1.esi) fun t ⟨zt, kt⟩ fr => ⟨⟨?_, ?_, ?_, ?_⟩, zt⟩
  · exact ⟨I₅.1.scr.of_keeps kt.keeps (by decide) (by decide), by rw [kt.1 _ (by decide)]; exact I₅.1.esi,
      I₅.1.keep.trans (kt.keeps.mono fun r hr => by
        rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob])), by rw [kt.2.1]; exact I₅.1.unch⟩
  · exact hF.tblAt hwr₀ hsp₀ tb (by rw [kt.2.2.1, kt.2.2.2, I₅.1.keep.2.1, I₅.1.keep.2.2, I.keep.2.1,
      I.keep.2.2]) fr
  · intro x hx; rw [kt.2.1]; exact I₅.2.1 x hx
  · intro hq
    exact (I₅.2.2 hq).congr fun x _ => by rw [kt.2.1]

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size J B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))}

/-- Every comb of a round of `J + 1` combs of `w` teeth: steps of `gPart`. -/
theorem gPart_stepW {B w J i j : Nat} (h1 : 1 ≤ j) (hj : j ≤ J + 1) :
    gPart B (sTs w J w) i (j - 1) = gPart B (sTs w J w) i j + hDig B w 2 (j - 1) i := by
  have e : (sTs w J w).getD (j - 1) 0 = w := by
    by_cases h : j - 1 < J
    · exact sTs_lo h
    · rw [show j - 1 = J by omega_using [h, h1, hj]]; exact sTs_top w J w
  rw [gPart_step h1 (by rw [sTs_length]; omega_using [hj]), sTs_start (by omega_using [hj]), e, hDig_g,
    Int.add_comm]

/-- Before comb `j - 1` of round `i` of `combSF`: before the first entry (`i = 1`, `j = J + 1`), or
`SInv` with the accumulator `[z₀ + gPart i j]P` where `Q j` holds. -/
def FLoop (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size B J : Nat) (T : Addr)
    (tbl : List (List (Nat × Nat))) (s₀ : State) (i : Nat) (Q : Nat → Prop) (z₀ : Int) (j : Nat) (s : State) :
    Prop :=
  (i = 1 ∧ j = J + 1 ∧ HPre K base size s₀ (TCombCfg.hctr j i) s ∧
      TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) ∨
    ((i = 1 → j ≤ J) ∧ SInv K C P base size T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s₀ i (Q j)
      (z₀ + gPart B (sTs K.w J K.w) i j) j s)

/-- Before a comb of a round of `combSF`, its counter. -/
theorem FLoop.pre {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size B J : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} {s₀ : State} {i : Nat} {Q : Nat → Prop} {z₀ : Int} {j : Nat} {s : State}
    (L : FLoop K C P base size B J T tbl s₀ i Q z₀ j s) : HPre K base size s₀ (TCombCfg.hctr j i) s := by
  rcases L with ⟨-, -, Pt, -⟩ | ⟨-, St⟩
  · exact Pt
  · exact St.pre

theorem hctr_first {c i J : Nat} (hc : c < 256) (hJ : J < 256) (hi : i < 2) :
    TCombCfg.hctr c i = TCombCfg.hctr J 1 ↔ c = J ∧ i = 1 := by
  unfold TCombCfg.hctr; constructor
  · intro h; omega_using [h, hc, hJ, hi]
  · intro ⟨h1, h2⟩; rw [h1, h2]

/-- One comb of a round of `combSF`: `FLoop` at `j` to `FLoop` at `j - 1`, `ZF` for the round's last. -/
theorem floopStep_ok (hH : HLay K size 2 (J + 1)) (hC : Law C) (hV : HVals K C P 2 (J + 1) tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hsp : SpOk (K.stepF (J + 1)) (20 + Mont.mulDepth K.F)) {i : Nat} (hi : i < 2) {Q : Nat → Prop} {z₀ : Int}
    (hz0 : i = 1 → z₀ = 0) (hQ : ∀ j, 1 ≤ j → j ≤ J + 1 → Q (j - 1) → Q j)
    (hs : ∀ j, 1 ≤ j → j ≤ J + 1 → (i = 1 → j ≤ J) → Q (j - 1) →
      zmul (z₀ + gPart B (sTs K.w J K.w) i j) P ≠ .infinity ∧
      zmul (z₀ + gPart B (sTs K.w J K.w) i j) P ≠ zmul (hDig B K.w 2 (j - 1) i) P)
    {j : Nat} {t : State} (h1 : 1 ≤ j) (h2 : j ≤ J + 1) (L : FLoop K C P base size B J T tbl s₀ i Q z₀ j t) :
    WP isa (K.stepF (J + 1)) t fun t' =>
      FLoop K C P base size B J T tbl s₀ i Q z₀ (j - 1) t' ∧ t'.zf = some (decide (j - 1 = 0)) := by
  have hnc8 := hH.nc8
  have hj1 : j - 1 < 256 := by omega_using [h2, hnc8]
  have hJ8 : J < 256 := by omega_using [hnc8]
  have e := gPart_stepW (B := B) (w := K.w) (J := J) (i := i) (j := j) h1 h2
  rcases L with ⟨ei, ej, Pt, tbt⟩ | ⟨hlt, St⟩
  · subst ei; subst ej
    refine WP.mono (stepF_ok hH hC hV hpn hM hF hsp hi h1 h2
      (z := z₀ + gPart B (sTs K.w J K.w) 1 (J + 1)) (Q' := Q (J + 1 - 1)) Pt tbt
      (fun _ => by rw [hz0 rfl, show J + 1 = (sTs K.w J K.w).length by rw [sTs_length], gPart_top]; rfl)
      (fun hne => absurd ((hctr_first hj1 hJ8 hi).mpr ⟨by omega_using [], rfl⟩) hne)) fun t ⟨St', zt⟩ => ?_
    refine ⟨.inr ⟨fun _ => by omega_using [], ?_⟩, zt⟩
    rw [Int.add_assoc, ← e] at St'
    exact St'
  · refine WP.mono (stepF_ok hH hC hV hpn hM hF hsp hi h1 h2
      (z := z₀ + gPart B (sTs K.w J K.w) i j) (Q' := Q (j - 1)) St.pre St.tab
      (fun hf => absurd ((hctr_first hj1 hJ8 hi).mp hf) (fun ⟨a, b⟩ => by
        have := hlt b; omega_using [a, this, h1]))
      (fun _ => ⟨St.bnd, fun q => ⟨St.acc (hQ j h1 h2 q), hs j h1 h2 hlt q⟩⟩)) fun t ⟨St', zt⟩ => ?_
    refine ⟨.inr ⟨fun b => by have := hlt b; omega_using [this], ?_⟩, zt⟩
    rw [Int.add_assoc, ← e] at St'
    exact St'

/-- A round of `combSF`, from `esi = hctr (J + 1) i`: its combs, then after round `1` the
doubling and `esi = hctr (J + 1) 0` (`ZF` clear), after round `0` `ZF` set. -/
theorem roundF_ok (hH : HLay K size 2 (J + 1)) (hC : Law C) (hV : HVals K C P 2 (J + 1) tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hsp : SpOk (K.roundF (J + 1)) (20 + Mont.mulDepth K.F)) {i : Nat} (hi : i < 2) {Q : Nat → Prop} {z₀ : Int} {s : State}
    (I : FLoop K C P base size B J T tbl s₀ i Q z₀ (J + 1) s) (hz0 : i = 1 → z₀ = 0)
    (hQ : ∀ j, 1 ≤ j → j ≤ J + 1 → Q (j - 1) → Q j)
    (hs : ∀ j, 1 ≤ j → j ≤ J + 1 → (i = 1 → j ≤ J) → Q (j - 1) →
      zmul (z₀ + gPart B (sTs K.w J K.w) i j) P ≠ .infinity ∧
      zmul (z₀ + gPart B (sTs K.w J K.w) i j) P ≠ zmul (hDig B K.w 2 (j - 1) i) P) :
    WP isa (K.roundF (J + 1)) s fun t =>
      HPre K base size s₀ (if i = 1 then TCombCfg.hctr (J + 1) 0 else TCombCfg.hctr 0 0) t ∧
      TblMem t T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p) ∧
      (Q 0 → ZA K C base t (zmul (if i = 1 then 2 * gPart B (sTs K.w J K.w) 1 0
        else z₀ + gPart B (sTs K.w J K.w) 0 0) P)) ∧ t.zf = some (decide (i = 0)) := by
  have hL := hH.lay
  have hnc8 := hH.nc8
  obtain hP := hV.hamb.onP
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  unfold TCombCfg.roundF at hsp ⊢
  -- The combs.
  refine WP.seq (WP.mono (countLoop_ok (n := J + 1) (Inv := FLoop K C P base size B J T tbl s₀ i Q z₀)
    (fun j t h1 h2 L => ?_) (fun t It => It) (by omega_using []) I) fun s₆ L₆ => ?_)
  · exact floopStep_ok hH hC hV hpn hM hF (spOk_ofLoop hsp.left) hi hz0 hQ hs h1 h2 L
  obtain St : SInv K C P base size T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) s₀ i (Q 0)
      (z₀ + gPart B (sTs K.w J K.w) i 0) 0 s₆ := by
    rcases L₆ with ⟨-, ej, -⟩ | ⟨-, St⟩
    · exact absurd ej (by omega_using [])
    · exact St
  obtain Q₆ := St.pre
  obtain tb₆ := St.tab
  obtain bnd₆ := St.bnd
  obtain za₆ := St.acc
  -- `ZF` for round `0`.
  refine WP.seq (wp_testCounter (by unfold TCombCfg.hctr; omega_arith) Q₆.esi fun s₇ f₇ z₇ => WP.block_nil ?_)
  obtain Q₇ : HPre K base size s₀ (TCombCfg.hctr 0 i) s₇ :=
    ⟨Q₆.scr.of_keeps (f₇.keeps []) (by decide) (by decide), by rw [f₇.gpr]; exact Q₆.esi,
      Q₆.keep.trans (f₇.keeps _), by rw [f₇.mem]; exact Q₆.unch⟩
  obtain tb₇ := tb₆.unch (by rw [f₇.rd, f₇.wr]) (fun _ _ _ _ => by rw [f₇.mem])
  obtain m₇ : s₇.mem = s₆.mem := f₇.mem
  refine WP.ite _ z₇ (fun h => ?_) (fun h => ?_)
  · obtain rfl : i = 0 := by have := of_decide_eq_true h; unfold TCombCfg.hctr at this; omega_arith
    simp only [show ¬ (0 = 1) from by decide, ↓reduceIte]
    exact WP.block_nil ⟨Q₇, tb₇, fun x hx => by rw [m₇]; exact bnd₆ x hx,
      fun q => (za₆ q).congr fun x _ => by rw [m₇], by rw [z₇, h]; rfl⟩
  · obtain rfl : i = 1 := by have := of_decide_eq_false h; unfold TCombCfg.hctr at this; omega_arith
    simp only [↓reduceIte]
    rw [hz0 rfl, Int.zero_add] at za₆
    -- The doubling.
    obtain hroS : ∀ x ∈ combRo K.toComb, wordsVal s₇.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
      Q₇.ro hL
    obtain ha₇ : tmv C K.M.n base s₇ K.S.a = Fin.ofNat C.p C.a := by
      show toM _ _ _ = _; rw [hroS _ (by simp [combRo, TCombCfg.toComb])]; exact hF.a
    obtain hal₇ : wordsVal s₇.mem base K.S.a K.M.n < C.p := by
      rw [hroS _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    obtain hsp₈ := (spOk_ofIteE hsp.right.right).left
    obtain hsp₀₇ : s₇.gpr .esp = s₀.gpr .esp := Q₇.keep.1 _ (by decide)
    refine WP.seq (WP.withSp hsp₈ (by rw [hsp₀₇]; exact hF.sp_lo) (WP.mono (zdbl_ok hL hC hV.unit hp0 hV.fn
      hM Q₇ (A := zmul (gPart B (sTs K.w J K.w) 1 0) P) (Q := Q 0)
      (fun x hx => by rw [m₇]; exact bnd₆ x hx) hal₇ ha₇
      (fun q => ⟨(za₆ q).congr fun x _ => by rw [m₇], hC.onCurve_zmul hP _⟩)) fun s₈ ⟨P₈, k₈, bnd₈, za₈⟩ fr₈ => ?_))
    obtain tb₈ := hF.tblAt Q₇.keep.2.2 hsp₀₇ tb₇ (by rw [k₈.rd, k₈.wr]) fr₈
    refine WP.mono (nextRound_ok s₈ (i := 1) (by decide) (by decide) hnc8 hH.nc1 P₈.esi)
      fun t ⟨gt, zt, kt⟩ => ⟨⟨P₈.scr.of_keeps kt.keeps (by decide) (by decide), gt,
        P₈.keep.trans (kt.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..),
        by rw [kt.2.1]; exact P₈.unch⟩,
      tb₈.unch (by rw [kt.2.2.1, kt.2.2.2]) (fun _ _ _ _ => by rw [kt.2.1]),
      fun x hx => by rw [kt.2.1]; exact bnd₈ x hx,
      fun q => ?_, by rw [zt]; rfl⟩
    have z8 := za₈ q
    rw [hC.add_zmul hP, show gPart B (sTs K.w J K.w) 1 0 + gPart B (sTs K.w J K.w) 1 0 =
      2 * gPart B (sTs K.w J K.w) 1 0 by omega_using []] at z8
    exact z8.congr fun x _ => by rw [kt.2.1]

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size J B : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))}

/-- Before round `k - 1` of `combSF`, and after the rounds (`k = 0`). -/
def FRounds (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size B J : Nat) (T : Addr)
    (tbl : List (List (Nat × Nat))) (s₀ : State) (lastOk : Prop) : Nat → State → Prop
  | 0, s => HPre K base size s₀ (TCombCfg.hctr 0 0) s ∧ TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p) ∧
      (lastOk → ZA K C base s (zmul (2 * gPart B (sTs K.w J K.w) 1 0 + gPart B (sTs K.w J K.w) 0 0) P))
  | 1, s => FLoop K C P base size B J T tbl s₀ 0 (fun j => j = 0 → lastOk) (2 * gPart B (sTs K.w J K.w) 1 0) (J + 1) s
  | _, s => FLoop K C P base size B J T tbl s₀ 1 (fun _ => True) 0 (J + 1) s

/-- The comb of `TCombCfg.combSF`: `combS_ok`'s, for `J + 1` combs of `w` teeth in each round. -/
theorem combSF_ok (hH : HLay K size 2 (J + 1)) (hC : Law C) (hV : HVals K C P 2 (J + 1) tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : SSafe C (2 * (K.w * J + K.w))) {s : State} (hs : Scr s base size (Mont.mulDepth K.F))
    (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixed K C base size s (B % 2 ^ K.kbytes) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hsp : SpOk (K.combSF (J + 1)) (20 + Mont.mulDepth K.F)) :
    WP isa (K.combSF (J + 1)) s fun s' => KeepRegs (powClob) s s' ∧
      Unch base (combWx K) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (¬ (C.n : Int) ∣ (2 * gPart B (sTs K.w J K.w) 1 0 + gPart B (sTs K.w J K.w) 0 1 - gDig B 0 K.w 0) →
        Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
          (zmul (2 * gPart B (sTs K.w J K.w) 1 0 + gPart B (sTs K.w J K.w) 0 0) P)) := by
  have hL := hH.lay
  have hn := hs.nowrap
  have hsz := hL.sz
  have hw := hL.w
  have hnn := hL.n
  obtain hP := hV.hamb.onP
  obtain h2P := hV.hamb.dbl
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hsl : ∀ x ∈ combSlots K.toComb, x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  unfold TCombCfg.combSF at hsp ⊢
  -- The rounds' facts.
  obtain hteeth := sTs_teeth (J := J) (w := K.w) (w' := K.w) hw.1 hw.1
  obtain hn2 : 2 ^ ((sTs K.w J K.w).sum + (sTs K.w J K.w).sum) < 2 * C.n := by
    rw [sTs_sum, show K.w * J + K.w + (K.w * J + K.w) = 2 * (K.w * J + K.w) by omega_using []]
    exact hS.bound
  obtain hlen : 1 ≤ (sTs K.w J K.w).length := by rw [sTs_length]; omega_using []
  obtain getw : ∀ c, c ≤ J → (sTs K.w J K.w).getD c 0 = K.w := fun c hc => by
    by_cases h : c < J
    · exact sTs_lo h
    · rw [show c = J by omega_using [h, hc]]; exact sTs_top K.w J K.w
  obtain gtop : ∀ i, gPart B (sTs K.w J K.w) i (J + 1) = 0 := fun i => by
    rw [show J + 1 = (sTs K.w J K.w).length by rw [sTs_length]]; exact gPart_top B _ i
  generalize hl : (¬ (C.n : Int) ∣ (2 * gPart B (sTs K.w J K.w) 1 0 + gPart B (sTs K.w J K.w) 0 1 -
    gDig B 0 K.w 0)) = lastOk
  -- `esi = hctr (J + 1) 1`.
  obtain I₀ : HPre K base size s (s.gpr .esi).toNat s :=
    ⟨hs, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], Keeps.refl _ _, Unch.refl _ _ _⟩
  refine WP.seq (WP.mono (movEsi_ok (K := K) (TCombCfg.hctr (J + 1) 1) I₀) fun s₁ ⟨I₁, m₁, r₁, w₁⟩ => ?_)
  -- The rounds.
  refine WP.seq (WP.mono (countLoop_ok (n := 2) (Inv := FRounds K C P base size B J T tbl s lastOk)
    (fun k t h1 h2 It => ?_) (fun t It => It) (by decide)
    (show FLoop K C P base size B J T tbl s 1 (fun _ => True) 0 (J + 1) s₁ from
      .inl ⟨rfl, rfl, I₁, hF.tbl.unch (by rw [r₁, w₁]) (fun _ _ _ _ => by rw [m₁])⟩)) fun s₃ I₃ => ?_)
  · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega_using [h1, h2]
    · -- Round `0`.
      refine WP.mono (roundF_ok hH hC hV hpn hM hF (spOk_ofLoop hsp.right.left) (i := 0)
        (Q := fun j => j = 0 → lastOk) (z₀ := 2 * gPart B (sTs K.w J K.w) 1 0) (by decide) It
        (fun e => absurd e (by decide)) (fun j h1 _ _ h0 => absurd h0 (by omega_using [h1]))
        (fun j h1 h2 _ hq => ?_)) fun u ⟨Iu, tu, bu, zu, fu⟩ => by
          simp only [show ¬ (0 : Nat) = 1 from by decide, ↓reduceIte] at Iu zu
          exact ⟨(show FRounds K C P base size B J T tbl s lastOk 0 u from
            ⟨Iu, tu, bu, fun q => zu fun _ => q⟩), fu⟩
      obtain ⟨n1, n2⟩ := gamb_r0 (B := B) hteeth hteeth hlen (.inl rfl) hn2 hS.odd (j := j) h1
        (by rw [sTs_length]; omega_using [h2])
      refine ⟨zmul_ne_inf_of_ndvd hC hP h2P hS n1, zmul_ne_of_ndvd hC hP h2P hS ?_⟩
      by_cases hj : 2 ≤ j
      · obtain n2 := n2 hj
        rwa [sTs_start (by omega_using [h2]), getw _ (by omega_using [h1, h2]), ← hDig_g] at n2
      · obtain rfl : j = 1 := by omega_using [hj, h1]
        rw [hDig_g, Nat.sub_self, Nat.zero_mul, hl]
        exact hq rfl
    · -- Round `1`.
      refine WP.mono (roundF_ok hH hC hV hpn hM hF (spOk_ofLoop hsp.right.left) (i := 1)
        (Q := fun _ => True) (z₀ := 0) (by decide) It
        (fun _ => rfl) (fun _ _ _ _ => trivial) (fun j h1 h2 hj _ => ?_)) fun u ⟨Iu, tu, bu, zu, fu⟩ => ?_
      · obtain ⟨n1, n2⟩ := gamb_r1 (B := B) hteeth (Nat.le_refl _) hn2 h1
          (by rw [sTs_length]; omega_using [hj rfl])
        rw [Int.zero_add]
        refine ⟨zmul_ne_inf_of_ndvd hC hP h2P hS n1, zmul_ne_of_ndvd hC hP h2P hS ?_⟩
        rwa [sTs_start (by omega_using [h2]), getw _ (by omega_using [h1, h2]), ← hDig_g] at n2
      · simp only [↓reduceIte] at Iu zu
        refine ⟨(show FLoop K C P base size B J T tbl s 0 (fun j => j = 0 → lastOk)
          (2 * gPart B (sTs K.w J K.w) 1 0) (J + 1) u from
          .inr ⟨fun e => absurd e (by decide), ⟨Iu, tu, bu, fun _ => ?_⟩⟩), fu⟩
        rw [gtop, Int.add_zero]; exact zu trivial
  simp only [FRounds] at I₃
  obtain ⟨I₃, tb₃, bnd₃, za₃⟩ := I₃
  -- Homogeneous coordinates.
  obtain hsp4 := hsp.right.right.left
  obtain hsp₀₃ : s₃.gpr .esp = s.gpr .esp := I₃.keep.1 _ (by decide)
  refine WP.seq (WP.withSp hsp4 (by rw [hsp₀₃]; exact hF.sp_lo) (WP.mono (ztoh_ok hL hV.unit hp0 hV.fn hM
    I₃ bnd₃ za₃) fun s₅ ⟨P₅, k₅, lt₅, R₅⟩ _ => ?_))
  -- `Y = 1` where `Z = 0`.
  obtain hz₅ : wordsVal s₅.mem base K.zero K.M.n = 0 := by
    rw [P₅.ro hL K.zero (by simp [combRo, TCombCfg.toComb])]; exact hF.zero
  obtain ayz : K.A.y + 8 * K.M.n ≤ K.zero ∨ K.zero + 8 * K.M.n ≤ K.A.y := by
    have := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb]) (K.A.y, 8 * K.M.n)
      (by simp [combW, combWs, TCombCfg.toComb])
    dsimp only [TCombCfg.toComb] at this; omega_arith
  refine WP.mono (outFix_ok K P₅.scr hnn.1 (Nat.lt_trans hV.one_lt hpn) (hsl _ (by tcomb_mem))
    (hsl _ (by tcomb_mem)) (hsl _ (by tcomb_mem)) ayz hz₅) fun s₆ ⟨ey₆, k₆, O₆⟩ => ?_
  obtain b64 : ∀ x ∈ combSlots K.toComb, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hsl x hx; omega_using [this, hsz]
  obtain ex₆ : wordsVal s₆.mem base K.A.x K.M.n = wordsVal s₅.mem base K.A.x K.M.n :=
    O₆.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_find hnd)) (b64 _ (by tcomb_mem))
  obtain ez₆ : wordsVal s₆.mem base K.A.z K.M.n = wordsVal s₅.mem base K.A.z K.M.n :=
    O₆.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_find hnd)) (b64 _ (by tcomb_mem))
  obtain hAyW : (K.A.y, 8 * K.M.n) ∈ combWx K := List.mem_append_left _ (by
    simp only [combW, combWs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      TCombCfg.toComb]; simp)
  obtain U₆ : Unch base (combWx K) s.mem s₆.mem := (P₅.unch.trans O₆.unch).mono fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact h
    · rw [List.mem_singleton.mp h]; exact hAyW
  refine ⟨P₅.keep.trans (k₆.mono fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]), U₆,
    hM.unch U₆ (fun w hw => tcombW_mo hL hM w (List.mem_append_left _ hw)) (by omega_using [hn]),
    fun x hx => ?_, fun hq => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex₆]; exact lt₅ _ (by simp)
    · rw [ey₆]; split
      · exact hV.one_lt
      · exact lt₅ _ (by simp)
    · rw [ez₆]; exact lt₅ _ (by simp)
  · obtain ⟨X, Y, ZZ, ZZZ, hI, vx, vy, vz⟩ := R₅ hq
    have out := InvZ.out hC hI
    have tx : tmv C K.M.n base s₆ K.A.x = X * ZZZ := by show toM _ _ _ = _; rw [ex₆]; exact vx
    have tz : tmv C K.M.n base s₆ K.A.z = ZZ * ZZZ := by show toM _ _ _ = _; rw [ez₆]; exact vz
    have ty : tmv C K.M.n base s₆ K.A.y = if ZZ * ZZZ = 0 then 1 else Y * ZZ := by
      show toM _ _ _ = _
      rw [ey₆]
      have hz0 : wordsVal s₅.mem base K.A.z K.M.n = 0 ↔ ZZ * ZZZ = 0 := by
        rw [← vz]; exact (toM_eq_zero_iff hV.unit (lt₅ _ (by simp))).symm
      by_cases h : ZZ * ZZZ = 0
      · rw [ite_eq_left (hz0.mpr h), ite_eq_left h]; exact hV.one
      · rw [ite_eq_right (fun e => h (hz0.mp e)), ite_eq_right h]; exact vy
    rw [tx, ty, tz, Int.add_comm (2 * gPart B (sTs K.w J K.w) 1 0)] at *
    exact out

end

end VG.Proof.Weierstrass.X86.TCombS
