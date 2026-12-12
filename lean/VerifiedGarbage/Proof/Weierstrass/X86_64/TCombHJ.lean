module

-- separate module: the signed comb's loop, generic over the curve and the comb (`TCombCfg`), which changes far less
-- often than `vg_<curve>_mul_base`'s proof (`MulBaseH`): kept apart, a change to either rebuilds only it.

public import VerifiedGarbage.Proof.Weierstrass.X86_64.HEntry
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Weierstrass.Xyzz
public import VerifiedGarbage.Proof.Weierstrass.XyzzAny
public import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombHJ
import VerifiedGarbage.Proof.Weierstrass.X86_64.FprogJ
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJDigit
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# Hamburg's signed comb with XYZZ additions on x86-64

`TCombCfg.combHJ` (`Impl/Weierstrass/X86_64/TCombHJ.lean`): the signed comb
of `TCombCfg.combH`, its entries as `hentry_ok` gives them (`E` represents
`[hDig B w s c i]P`, affine), but `A` with `S.t5` XYZZ coordinates (`InvZ`),
each entry added by the mixed addition (`maddZ_ok`, `InvZ.madd`) and each
round but the first starting with a doubling (`dblZ_ok`, `InvZ.dbl`), in
`combHJ` both in place (`maddZPl_ok`, `dblZPl_ok`, by formulas on numbered
slots, `ofNI`). The
mixed addition needs `A` other than `O` and other than the entry: where the
sums before and after it differ modulo the order `n` of `P` from zero and
each other (`zmul_dvd`), which the caller proves for the scalars it cares
about, those where `g` holds (`HSafeZ`). The invariant (`HInvJ`) holds the
point only where `g` does; `combHJ_ok` gives `A = [hHi 0]P` in projective
coordinates there (`outZ_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open VG.Proof.Weierstrass.Window5 (zmul_dvd mul_zero_pt zmul_zero' ne_inf_of_dbl)
open Spec.Weierstrass

variable {C : Curve}

/-- Field operations of a modulus whose products are written out call nothing. -/
theorem fprogB_inline_self {M : Mod} (h₁ : M.fn = none) (h₂ : Mont.callOf M = none) (ops : List FOp) :
    (fprogB M ops).inline = fprogB M ops := by
  have hop : ∀ op, opProg M op = .block (opCode M op) := fun op => by
    cases op <;> simp [opProg, fnCall?, opCall?, h₁, h₂]
  unfold fprogB
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases ops with
    | nil => simp only [List.map, progs, hop]; rfl
    | cons op' ops' =>
      simp only [List.map] at ih ⊢
      simp only [progs, Code.inline, hop] at ih ⊢
      rw [ih]

/-- The XYZZ formulas of `K`, called or not (`xyzzFn`), are their code inlined. -/
theorem xcall_inline (K : TCombCfg) (op : String) (ops : List FOp) :
    (K.xcall op (fprogB K.M ops)).inline = (fprogB K.M ops).inline := by
  unfold TCombCfg.xcall
  split
  · split
    · rename_i h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      exact (fprogB_inline_self h.1 h.2 ops).symm
    · rfl
  · rfl

def dblZAN : List FOp := dblZA ⟨9, 10, 0, 1, 2, 3, 4, 5⟩ ⟨11, 12, 13⟩ ⟨14, 15, 16⟩ ⟨6, 7, 8⟩

theorem dblZAN_ok : NumOk dblZAN := ⟨by decide, by decide, by decide⟩

theorem dblZAN_out5 : 5 ∈ dblZAN.map FOp.out := by decide

theorem dblZA_eq (S : RcbSlots) (p q o : Pt) : dblZA S p q o = ofN dblZAN S p q o := rfl

theorem dblZAN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps dblZAN e 6, runOps dblZAN e 7, runOps dblZAN e 8, runOps dblZAN e 5) =
      dblZFA (e 9) (e 11) (e 12) (e 13) (e 16) := rfl

/-- A formula on numbered slots that also writes slot `5`: `ofN_ok`, with `S.t5`'s value. -/
theorem ofN5_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hm : UnitMod m (2 ^ (64 * M.n))) {N : List FOp} (hN : NumOk N) (h5 : 5 ∈ N.map FOp.out) {S : RcbSlots}
    {p q o : Pt} (hA : RcbApart S p q o) (hSl : ∀ x ∈ rcbW S o ++ rcbR S p q, Sl x) {V : List Nat}
    {E : Nat → Fin m} {s : State} (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p q, x ∈ V) :
    WP isa (fprogB M (ofN N S p q o)).inline s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size m Sl ([o.x, o.y, o.z, S.t5] ++ V) (runOps (ofN N S p q o) E) s' ∧
      (runOps (ofN N S p q o) E o.x, runOps (ofN N S p q o) E o.y, runOps (ofN N S p q o) E o.z,
        runOps (ofN N S p q o) E S.t5) =
        (runOps N (fun y => E (rcbσ S p q o y)) 6, runOps N (fun y => E (rcbσ S p q o y)) 7,
          runOps N (fun y => E (rcbσ S p q o y)) 8, runOps N (fun y => E (rcbσ S p q o y)) 5) := by
  have hR : readsOk (ofN N S p q o) V = true := readsOk_mono (ofN_readsOk hN S p q o) hV
  refine WP.mono (fprogB_ok hL hm _ hI (fun op hop x hx => hSl x (ofN_slots op hop x hx)) hR)
    fun s' ⟨hk, hI'⟩ => ⟨hk.mono fun w hw => ?_, hI'.sub fun x hx => ?_, ?_⟩
  · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw
    exact ofN_out hN op hop
  · rw [mem_validAfter]
    simp only [List.cons_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · exact Or.inr (ofN_out_mem hN (by simp))
    · exact Or.inr (ofN_out_mem hN (by simp))
    · exact Or.inr (ofN_out_mem hN (by simp))
    · refine Or.inr ?_
      obtain ⟨op, hop, h⟩ := List.mem_map.mp h5
      rw [ofN, List.map_map]
      exact List.mem_map.mpr ⟨op, hop, by rw [Function.comp_apply, FOp.out_rename, h]; rfl⟩
    · exact Or.inl hx
  · exact congr (congrArg Prod.mk (ofN_run hN hA E 6)) (congr (congrArg Prod.mk (ofN_run hN hA E 7))
      (congr (congrArg Prod.mk (ofN_run hN hA E 8)) (ofN_run hN hA E 5)))

/-- `o = p + q` by the XYZZ mixed addition, its `ZZZ` in `S.t5`. -/
theorem maddZ_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hm : UnitMod m (2 ^ (64 * M.n))) {S : RcbSlots} {p q o : Pt}
    (hA : RcbApart S p q o) (hSl : ∀ x ∈ rcbW S o ++ rcbR S p q, Sl x) {V : List Nat} {E : Nat → Fin m}
    {s : State} (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p q, x ∈ V) :
    WP isa (fprogB M (maddZ S p q o)).inline s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size m Sl ([o.x, o.y, o.z, S.t5] ++ V) (runOps (maddZ S p q o) E) s' ∧
      (runOps (maddZ S p q o) E o.x, runOps (maddZ S p q o) E o.y, runOps (maddZ S p q o) E o.z,
        runOps (maddZ S p q o) E S.t5) = maddZF (E p.x) (E p.y) (E p.z) (E q.x) (E q.y) (E q.z) := by
  rw [maddZ_eq]
  exact WP.mono (ofN5_ok hL hm maddZN_ok maddZN_out5 hA hSl hI hV) fun s' ⟨k, I, v⟩ =>
    ⟨k, I, v.trans (maddZN_run _)⟩

/-- `o = 2p` by the XYZZ doubling, `p`'s `ZZZ` in `q.z`, the double's in `S.t5`. -/
theorem dblZ_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hm : UnitMod m (2 ^ (64 * M.n))) {S : RcbSlots} {p q o : Pt}
    (hA : RcbApart S p q o) (hSl : ∀ x ∈ rcbW S o ++ rcbR S p q, Sl x) {V : List Nat} {E : Nat → Fin m}
    {s : State} (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p q, x ∈ V) :
    WP isa (fprogB M (dblZ S p q o)).inline s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size m Sl ([o.x, o.y, o.z, S.t5] ++ V) (runOps (dblZ S p q o) E) s' ∧
      (runOps (dblZ S p q o) E o.x, runOps (dblZ S p q o) E o.y, runOps (dblZ S p q o) E o.z,
        runOps (dblZ S p q o) E S.t5) = dblZF (E p.x) (E p.y) (E p.z) (E q.z) := by
  rw [dblZ_eq]
  exact WP.mono (ofN5_ok hL hm dblZN_ok dblZN_out5 hA hSl hI hV) fun s' ⟨k, I, v⟩ =>
    ⟨k, I, v.trans (dblZN_run _)⟩

/-- `o = 2p` by the XYZZ doubling for any `a` (`a` in `S.a`), `p`'s `ZZZ` in `q.z`, the
double's in `S.t5`. -/
theorem dblZA_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hm : UnitMod m (2 ^ (64 * M.n))) {S : RcbSlots} {p q o : Pt}
    (hA : RcbApart S p q o) (hSl : ∀ x ∈ rcbW S o ++ rcbR S p q, Sl x) {V : List Nat} {E : Nat → Fin m}
    {s : State} (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p q, x ∈ V) :
    WP isa (fprogB M (dblZA S p q o)).inline s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size m Sl ([o.x, o.y, o.z, S.t5] ++ V) (runOps (dblZA S p q o) E) s' ∧
      (runOps (dblZA S p q o) E o.x, runOps (dblZA S p q o) E o.y, runOps (dblZA S p q o) E o.z,
        runOps (dblZA S p q o) E S.t5) = dblZFA (E S.a) (E p.x) (E p.y) (E p.z) (E q.z) := by
  rw [dblZA_eq]
  exact WP.mono (ofN5_ok hL hm dblZAN_ok dblZAN_out5 hA hSl hI hV) fun s' ⟨k, I, v⟩ =>
    ⟨k, I, v.trans (dblZAN_run _)⟩

/-! ## The formulas in place

`stepHJI` and `dblHJI` add to and double `A` in place, its `ZZZ` in `S.t5`:
formulas on numbered slots as `ofN`'s, but `6 … 8` both `A`'s input and its
output, `5` both `ZZZ` (read as `q.z`) and the result's, and `q`'s `x` and `y`
at `11` and `12` (`ofNI`). Each formula reads a coordinate of `A` (and `ZZZ`)
before it writes it, so that it computes what it computes into other slots
(`maddZIN_run`, `dblZIN_run`). -/

/-- The slots a formula in place writes. -/
def rcbWI (S : RcbSlots) (p : Pt) : List Nat := [S.t0, S.t1, S.t2, S.t3, S.t4, S.t5, p.x, p.y, p.z]

/-- The slots a formula in place only reads. -/
def rcbRI (S : RcbSlots) (q : Pt) : List Nat := [S.a, S.b3, q.x, q.y]

/-- Slot `i` of a formula in place on numbered slots as a slot of `p` and `q`. -/
def rcbσI (S : RcbSlots) (p q : Pt) (i : Nat) : Nat := (rcbWI S p ++ rcbRI S q).getD i S.a

/-- A formula in place on numbered slots, on the slots of `p` and `q`. -/
def ofNI (N : List FOp) (S : RcbSlots) (p q : Pt) : List FOp := N.map (FOp.rename (rcbσI S p q))

/-- The slots a formula in place writes: no two are the same, and none is one it only reads. -/
structure RcbApartI (S : RcbSlots) (p q : Pt) : Prop where
  nodup : (rcbWI S p).Nodup
  apart : ∀ x ∈ rcbRI S q, x ∉ rcbWI S p

/-- A formula in place on numbered slots writes only the first nine, and reads
`5 … 12` or what it wrote. -/
structure NumOkI (N : List FOp) : Prop where
  out : ∀ op ∈ N, op.out < 9
  reads : readsOk N [5, 6, 7, 8, 9, 10, 11, 12] = true

theorem RcbApartI.inj {S : RcbSlots} {p q : Pt} (h : RcbApartI S p q) {w : Nat} (hw : w < 9)
    (y : Nat) (hy : rcbσI S p q y = rcbσI S p q w) : y = w :=
  getD_append_inj h.nodup h.apart (h.apart _ (List.mem_cons_self ..)) hw y hy

theorem rcbσI_out (S : RcbSlots) (p q : Pt) {i : Nat} (hi : i < 9) : rcbσI S p q i ∈ rcbWI S p := by
  rw [rcbσI, getD_append_left hi]
  exact List.getElem_mem _

theorem rcbσI_mem (S : RcbSlots) (p q : Pt) (i : Nat) : rcbσI S p q i ∈ rcbWI S p ++ rcbRI S q :=
  getD_append_mem (List.mem_cons_self ..) i

/-- A formula in place on numbered slots: what `fprogB` of it keeps and computes. -/
theorem ofNI_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hm : UnitMod m (2 ^ (64 * M.n))) {N : List FOp} (hN : NumOkI N) {S : RcbSlots} {p q : Pt}
    (hA : RcbApartI S p q) (hSl : ∀ x ∈ rcbWI S p ++ rcbRI S q, Sl x) {V : List Nat}
    {E : Nat → Fin m} {s : State} (hI : Inv M base size m Sl V E s)
    (hV : ∀ x ∈ [S.t5, p.x, p.y, p.z, S.a, S.b3, q.x, q.y], x ∈ V) :
    WP isa (fprogB M (ofNI N S p q)).inline s fun s' => ProgKeep M base (rcbWI S p) s s' ∧
      Inv M base size m Sl V (runOps (ofNI N S p q) E) s' ∧
      ∀ i, runOps (ofNI N S p q) E (rcbσI S p q i) = runOps N (fun y => E (rcbσI S p q y)) i := by
  have hR : readsOk (ofNI N S p q) V = true := readsOk_mono (readsOk_rename (rcbσI S p q) hN.reads) hV
  refine WP.mono (fprogB_ok hL hm _ hI (fun op hop x hx => hSl x ?_) hR)
    fun s' ⟨hk, hI'⟩ => ⟨hk.mono fun w hw => ?_, hI'.sub fun x hx => (mem_validAfter _ _).mpr (Or.inl hx),
      fun i => congrFun (runOps_rename (rcbσI S p q) N E fun op hop => hA.inj (hN.out op hop)) i⟩
  · rw [ofNI, List.mem_map] at hop
    obtain ⟨op', _, rfl⟩ := hop
    revert x hx
    cases op' <;> simp only [FOp.rename, FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil,
      or_false] <;> rintro x (rfl | rfl | rfl) <;> exact rcbσI_mem ..
  · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw
    rw [ofNI, List.mem_map] at hop
    obtain ⟨op', h', rfl⟩ := hop
    rw [FOp.out_rename]
    exact rcbσI_out S p q (hN.out op' h')

/-- The mixed addition in place, on numbered slots. -/
def maddZIN : List FOp := maddZ ⟨9, 10, 0, 1, 2, 3, 4, 5⟩ ⟨6, 7, 8⟩ ⟨11, 12, 5⟩ ⟨6, 7, 8⟩

theorem maddZIN_ok : NumOkI maddZIN := ⟨by decide, by decide⟩

theorem maddZI_eq (S : RcbSlots) (p : Pt) (x y : Nat) :
    maddZ S p ⟨x, y, S.t5⟩ p = ofNI maddZIN S p ⟨x, y, S.t5⟩ := rfl

theorem maddZIN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps maddZIN e 6, runOps maddZIN e 7, runOps maddZIN e 8, runOps maddZIN e 5) =
      maddZF (e 6) (e 7) (e 8) (e 11) (e 12) (e 5) := rfl

/-- The doubling for `a = -3` in place, on numbered slots (`q`'s `x` and `y` not read). -/
def dblZIN : List FOp := dblZ ⟨9, 10, 0, 1, 2, 3, 4, 5⟩ ⟨6, 7, 8⟩ ⟨11, 12, 5⟩ ⟨6, 7, 8⟩

theorem dblZIN_ok : NumOkI dblZIN := ⟨by decide, by decide⟩

theorem dblZI_eq (S : RcbSlots) (p : Pt) (x y : Nat) :
    dblZ S p ⟨x, y, S.t5⟩ p = ofNI dblZIN S p ⟨S.a, S.a, S.t5⟩ := rfl

theorem dblZIN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps dblZIN e 6, runOps dblZIN e 7, runOps dblZIN e 8, runOps dblZIN e 5) =
      dblZF (e 6) (e 7) (e 8) (e 5) := rfl

/-- `p = p + q` by the XYZZ mixed addition in place, `p`'s `ZZZ` in `S.t5` (and the sum's). -/
theorem maddZPl_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hm : UnitMod m (2 ^ (64 * M.n))) {S : RcbSlots} {p : Pt} {x y : Nat}
    (hA : RcbApartI S p ⟨x, y, S.t5⟩) (hSl : ∀ z ∈ rcbWI S p ++ rcbRI S ⟨x, y, S.t5⟩, Sl z) {V : List Nat}
    {E : Nat → Fin m} {s : State} (hI : Inv M base size m Sl V E s)
    (hV : ∀ z ∈ [S.t5, p.x, p.y, p.z, S.a, S.b3, x, y], z ∈ V) :
    WP isa (fprogB M (maddZ S p ⟨x, y, S.t5⟩ p)).inline s fun s' => ProgKeep M base (rcbWI S p) s s' ∧
      Inv M base size m Sl V (runOps (maddZ S p ⟨x, y, S.t5⟩ p) E) s' ∧
      (runOps (maddZ S p ⟨x, y, S.t5⟩ p) E p.x, runOps (maddZ S p ⟨x, y, S.t5⟩ p) E p.y,
        runOps (maddZ S p ⟨x, y, S.t5⟩ p) E p.z, runOps (maddZ S p ⟨x, y, S.t5⟩ p) E S.t5) =
        maddZF (E p.x) (E p.y) (E p.z) (E x) (E y) (E S.t5) := by
  rw [maddZI_eq]
  refine WP.mono (ofNI_ok hL hm maddZIN_ok hA hSl hI hV) fun s' ⟨k, I, v⟩ => ⟨k, I, ?_⟩
  exact (congr (congrArg Prod.mk (v 6)) (congr (congrArg Prod.mk (v 7))
    (congr (congrArg Prod.mk (v 8)) (v 5)))).trans (maddZIN_run _)

/-- `p = 2p` by the XYZZ doubling for `a = -3` in place, `p`'s `ZZZ` in `S.t5` (and the double's). -/
theorem dblZPl_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hm : UnitMod m (2 ^ (64 * M.n))) {S : RcbSlots} {p : Pt} {x y : Nat}
    (hA : RcbApartI S p ⟨S.a, S.a, S.t5⟩) (hSl : ∀ z ∈ rcbWI S p ++ rcbRI S ⟨S.a, S.a, S.t5⟩, Sl z)
    {V : List Nat} {E : Nat → Fin m} {s : State} (hI : Inv M base size m Sl V E s)
    (hV : ∀ z ∈ [S.t5, p.x, p.y, p.z, S.a, S.b3, S.a, S.a], z ∈ V) :
    WP isa (fprogB M (dblZ S p ⟨x, y, S.t5⟩ p)).inline s fun s' => ProgKeep M base (rcbWI S p) s s' ∧
      Inv M base size m Sl V (runOps (dblZ S p ⟨x, y, S.t5⟩ p) E) s' ∧
      (runOps (dblZ S p ⟨x, y, S.t5⟩ p) E p.x, runOps (dblZ S p ⟨x, y, S.t5⟩ p) E p.y,
        runOps (dblZ S p ⟨x, y, S.t5⟩ p) E p.z, runOps (dblZ S p ⟨x, y, S.t5⟩ p) E S.t5) =
        dblZF (E p.x) (E p.y) (E p.z) (E S.t5) := by
  rw [dblZI_eq]
  refine WP.mono (ofNI_ok hL hm dblZIN_ok hA hSl hI hV) fun s' ⟨k, I, v⟩ => ⟨k, I, ?_⟩
  exact (congr (congrArg Prod.mk (v 6)) (congr (congrArg Prod.mk (v 7))
    (congr (congrArg Prod.mk (v 8)) (v 5)))).trans (dblZIN_run _)

/-- What the signed comb with XYZZ additions needs of its fixed state:
`TCombFixed` but its `b`, which neither formula reads (so that `S.a`, the
slot `b` is in, may hold `a` for the doubling for any `a`). -/
structure TCombFixedZ (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (s₀ : State) (k : Nat)
    (T : Addr) (ws : List (BitVec 64)) : Prop where
  ro_lt : ∀ x ∈ combRo K.toComb, wordsVal s₀.mem base x K.M.n < C.p
  zero : wordsVal s₀.mem base K.zero K.M.n = 0
  bits : ∀ t < K.kbytes, s₀.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0
  tsym : s₀.syms K.tsym = T
  tbl : TblMem s₀ T ws
  out : ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)

/-- What the doubling's formulas need of the curve: `a = -3` for those of
`dblZ`, or `a` in `S.a` for those for any `a` (`K.dblA`, `dblZA`). -/
def HDblOk (K : TCombCfg) (C : Curve) (base : Addr) (s₀ : State) : Prop :=
  (K.dblA = false → AM3 C) ∧ (K.dblA = true → tmv C K.M.n base s₀ K.S.a = Fin.ofNat C.p C.a)

/-- The signed comb's invariant: `A` and `S.t5` XYZZ coordinates of `[z]P` where `g`
holds, `rbx = j`, and the table of bits (all `w J` bytes) and the tables
where the digits and the selection read them. -/
structure HInvJ (K : TCombCfg) (C : Curve) (base : Addr) (size B : Nat) (T : Addr)
    (ws : List (BitVec 64)) (P : Point C) (s₀ s : State) (g : Prop) (z : Int) (j : Nat) : Prop where
  scr : Scr s base size
  rbx : s.gpr .rbx = BitVec.ofNat 64 j
  keep : KeepRegs (powClob K.M.n) s₀ s
  unch : Unch base (tcombW K) s₀.mem s.mem
  mod : ModOkW K.M size C.p s.mem base
  lt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.S.t5], wordsVal s.mem base x K.M.n < C.p
  rep : g → InvZ C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
    (tmv C K.M.n base s K.S.t5) (zmul z P)
  bits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0
  tbl : TblMem s T ws
  syms : s.syms = s₀.syms

/-- The XYZZ formulas' slots (`ZZZ` read from `S.t5` as `q.z`, written to `neg`) are apart from
what they write. -/
theorem rcbApart_Z {K : TCombCfg} {size : Nat} (hL : TCombLay K size) {q : Pt} (hq : q = K.EZ ∨ q = K.AZ) :
    RcbApart K.SZ K.A q K.D := by
  have hnd := hL.comb.nodup
  have hro := hL.comb.ro
  dsimp only [TCombCfg.toComb] at hnd hro
  simp only [combWs, combRo, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, forall_eq_or_imp, forall_eq] at hnd hro
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [rcbW, TCombCfg.SZ, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    repeat' apply And.intro
    all_goals first
      | trivial
      | nd_find hnd
      | simp only [ne_eq, hnd, not_false_eq_true]
      | exact Ne.symm (by simp only [ne_eq, hnd, not_false_eq_true])
  · rcases hq with rfl | rfl <;>
    simp only [rcbR, rcbW, TCombCfg.SZ, TCombCfg.EZ, TCombCfg.AZ, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hx ⊢ <;>
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (repeat' apply And.intro) <;>
    first
      | nd_find hnd
      | simp only [ne_eq, hnd, not_false_eq_true]
      | simp only [hro, not_false_eq_true]
      | exact Ne.symm (by simp only [ne_eq, hnd, not_false_eq_true])
      | exact Ne.symm (by simp only [ne_eq, hro, not_false_eq_true])

theorem rcbSlZ (K : TCombCfg) {q : Pt} (hq : q = K.EZ ∨ q = K.AZ) :
    ∀ x ∈ rcbW K.SZ K.D ++ rcbR K.SZ K.A q, x ∈ combSlots K.toComb := by
  intro x hx
  rcases hq with rfl | rfl <;>
  simp only [rcbW, rcbR, TCombCfg.SZ, TCombCfg.EZ, TCombCfg.AZ, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx <;>
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tcomb_mem

/-- What the XYZZ formulas into `D` (and `neg`) keep. -/
theorem progKeep_combWZ {K : TCombCfg} {base : Addr} {s s' : State}
    (P : ProgKeep K.M base (rcbW K.SZ K.D) s s') : Unch base (combW K.toComb) s.mem s'.mem :=
  P.unch.mono fun w hw => by
    simp only [combW, List.mem_append, List.mem_map, List.mem_singleton] at hw ⊢
    rcases hw with ⟨y, hy, rfl⟩ | h
    · refine Or.inl ⟨y, ?_, rfl⟩
      simp only [rcbW, TCombCfg.SZ, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tcomb_mem
    · exact Or.inr (by rw [h]; rfl)

/-- A slot apart from the slots `W` written (and the temporary area) keeps its value. -/
theorem wv_keep {K : TCombCfg} {size : Nat} (hL : TCombLay K size) {base : Addr} (hsz : size ≤ 2 ^ 64)
    {W : List (Nat × Nat)} {m m' : Mem} (h : Unch base W m m') {x : Nat} (hx : x ∈ combSlots K.toComb)
    (hW : ∀ w ∈ W, (w.1 ∈ combSlots K.toComb ∧ w.1 ≠ x ∧ w.2 = 8 * K.M.n) ∨ w = (K.M.tmp, 8 * K.M.n)) :
    wordsVal m' base x K.M.n = wordsVal m base x K.M.n :=
  h.wordsVal (fun w hw => by
      rcases hW w hw with ⟨h1, h2, h3⟩ | rfl
      · rw [h3]; exact hL.comb.lay.apart _ _ hx h1 (Ne.symm h2)
      · exact hL.comb.lay.tmp x hx)
    (by have := hL.comb.lay.le x hx; dsimp only [TCombCfg.toComb] at this; omega_using [hsz, this])

/-- What a formula into `D` writes, as `wv_keep` needs it. -/
theorem progW {K : TCombCfg} {S : RcbSlots} {x : Nat} (hS : ∀ y ∈ rcbW S K.D, y ∈ combSlots K.toComb ∧ y ≠ x) :
    ∀ w ∈ (rcbW S K.D).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)],
      (w.1 ∈ combSlots K.toComb ∧ w.1 ≠ x ∧ w.2 = 8 * K.M.n) ∨ w = (K.M.tmp, 8 * K.M.n) := fun w hw => by
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    exact Or.inl ⟨(hS y hy).1, (hS y hy).2, rfl⟩
  · exact Or.inr (List.mem_singleton.mp hw)

/-- `A = D` and `ZZZ = neg` (copies): the invariant from `D` and `neg` XYZZ
coordinates of `[z']P` where `g` holds. -/
theorem copyD_ok {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s s₄ : State} {g : Prop} {z' : Int} {j : Nat} (hL : TCombLay K size)
    (hs₄ : Scr s₄ base size) (hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 j)
    (hk : KeepRegs (powClob K.M.n) s₀ s₄) (hU₀ : Unch base (tcombW K) s₀.mem s.mem)
    (hU : Unch base (combW K.toComb) s.mem s₄.mem) (hM : ModOkW K.M size C.p s.mem base)
    (hDlt : ∀ x ∈ [K.D.x, K.D.y, K.D.z, K.neg], wordsVal s₄.mem base x K.M.n < C.p)
    (hD : g → InvZ C (tmv C K.M.n base s₄ K.D.x) (tmv C K.M.n base s₄ K.D.y) (tmv C K.M.n base s₄ K.D.z)
      (tmv C K.M.n base s₄ K.neg) (zmul z' P))
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hTb : TblMem s T ws) (hts : s₄.syms = s₀.syms) (hrw : s₄.rd = s.rd ∧ s₄.wr = s.wr)
    (hout : ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    WP isa (.block K.copyZ) s₄ fun s' => HInvJ K C base size B T ws P s₀ s' g z' j := by
  have hn := hs₄.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain ap : ∀ {x y : Nat}, x ∈ combSlots K.toComb → y ∈ combSlots K.toComb → x ≠ y →
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := fun hx hy hxy => hL.comb.lay.apart _ _ hx hy hxy
  unfold TCombCfg.copyZ
  rw [WP.block_append_iff]
  refine WP.mono_syms (copyPt_ok hs₄ (n := K.M.n) (o := K.A) (a := K.D) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => ap (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₅ ⟨ex₅, ey₅, ez₅, k₅, O₅⟩ sy₅ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  obtain hneg : wordsVal s₅.mem base K.neg K.M.n = wordsVal s₄.mem base K.neg K.M.n :=
    O₅.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact ap (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd))
      (by have := hle K.neg (by tcomb_mem); omega_using [hn, this])
  obtain hsep : K.S.t5 + 8 * K.M.n ≤ K.neg ∨ K.neg + 8 * K.M.n ≤ K.S.t5 :=
    ap (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
  refine WP.mono_syms (copy_ok K.M.n hs₅ (o := K.S.t5) (a := K.neg) (hle _ (by tcomb_mem)) (hle _ (by tcomb_mem))
    (by omega_using [hsep])) fun s₆ ⟨e₆, k₆, O₆⟩ sy₆ => ?_
  obtain hs₆ := hs₅.of_keepRegs k₆ (by decide)
  obtain hA6 : ∀ x, x ∈ combSlots K.toComb → x ≠ K.S.t5 →
      wordsVal s₆.mem base x K.M.n = wordsVal s₅.mem base x K.M.n := fun x hx hne =>
    O₆.unch.wordsVal (fun w hw => by
      simp only [List.mem_singleton] at hw; subst hw
      exact ap hx (by tcomb_mem) hne)
      (by have := hle x hx; omega_using [hn, this])
  obtain hA₆ : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₆.mem base x K.M.n = wordsVal s₅.mem base x K.M.n := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact hA6 _ (by tcomb_mem) (by nd_ne hnd)
  obtain hb₆ : s₆.gpr .rbx = BitVec.ofNat 64 j := by rw [k₆.gpr _ (by decide), k₅.gpr _ (by decide), hb₄]
  obtain U₆ : Unch base (combW K.toComb) s₄.mem s₆.mem :=
    (O₅.trans O₆.unch).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact combSelW_A_sub (K := K.toComb) w hw
      · simp only [List.mem_singleton] at hw; subst hw
        simp [combW, combWs, rcbW, TCombCfg.toComb]
  obtain U : Unch base (combW K.toComb) s.mem s₆.mem := (hU.trans U₆).mono fun w hw => by
    simp only [List.mem_append] at hw; rcases hw with h | h <;> exact h
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  obtain hmoW := tcombW_mo hL hM
  refine ⟨hs₆, hb₆, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [sy₆, sy₅]; exact hts⟩
  · exact hk.trans ((k₅.trans k₆).mono fun r hr => clob_powClob _ (by
      simp only [List.mem_singleton] at hr; subst hr; simp [clob]))
  · exact (hU₀.trans U).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  · exact hM.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hA₆ _ (by simp), ex₅]; exact hDlt _ (by simp)
    · rw [hA₆ _ (by simp), ey₅]; exact hDlt _ (by simp)
    · rw [hA₆ _ (by simp), ez₅]; exact hDlt _ (by simp)
    · rw [e₆, hneg]; exact hDlt _ (by simp)
  · have e : ∀ {x y : Nat}, wordsVal s₆.mem base x K.M.n = wordsVal s₄.mem base y K.M.n →
        tmv C K.M.n base s₆ x = tmv C K.M.n base s₄ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    rw [e (by rw [hA₆ _ (by simp), ex₅]), e (by rw [hA₆ _ (by simp), ey₅]), e (by rw [hA₆ _ (by simp), ez₅]),
      e (by rw [e₆, hneg])]
    exact hD
  · intro t ht
    rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
    exact hbits t ht
  · exact TblMem.of_unch hTb (by rw [k₆.rd, k₆.wr, k₅.rd, k₅.wr, hrw.1, hrw.2]) U
      (fun w hw => tcombW_size hL hM w (List.mem_append_left _ hw)) hout

/-- The counter tested. -/
theorem HInvJ.test {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s : State} {g : Prop} {z : Int} {j : Nat} (hj64 : j < 2 ^ 64)
    (hI : HInvJ K C base size B T ws P s₀ s g z j) :
    WP isa (.block [.alu .test .rbx (.reg .rbx)]) s fun s' =>
      HInvJ K C base size B T ws P s₀ s' g z j ∧ s'.zf = some (decide (j = 0)) := by
  refine WP.mono_syms (testRbx_ok s hj64 hI.rbx) fun t ⟨z₆, k⟩ sy => ?_
  have m : t.mem = s.mem := k.2.1
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [m]
  refine ⟨⟨hI.scr.of_keeps k (by decide), by rw [k.1 _ (by decide)]; exact hI.rbx,
    hI.keep.trans ((Keeps.regs k).mono fun r hr => absurd hr List.not_mem_nil), by rw [m]; exact hI.unch,
    by rw [m]; exact hI.mod, fun x hx => by rw [m]; exact hI.lt x hx, by rw [e, e, e, e]; exact hI.rep,
    fun q hq => by rw [m]; exact hI.bits q hq, hI.tbl.unch (by rw [k.2.2.1, k.2.2.2]) fun _ _ _ _ => by rw [m],
    by rw [sy]; exact hI.syms⟩, z₆⟩

/-- The invariant with `rbx = v`. -/
theorem HInvJ.movRbx {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s : State} {g : Prop} {z : Int} {j v : Nat} (hv : v < 2 ^ 31)
    (hI : HInvJ K C base size B T ws P s₀ s g z j) :
    WP isa (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 v))]) s fun t => HInvJ K C base size B T ws P s₀ t g z v := by
  refine WP.mono_syms (movRbx_ok s hv) fun t ⟨b, k⟩ sy => ?_
  have m : t.mem = s.mem := k.2.1
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [m]
  exact ⟨hI.scr.of_keeps k (by decide), b, hI.keep.trans ((Keeps.regs k).mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..), by rw [m]; exact hI.unch,
    by rw [m]; exact hI.mod, fun x hx => by rw [m]; exact hI.lt x hx, by rw [e, e, e, e]; exact hI.rep,
    fun q hq => by rw [m]; exact hI.bits q hq, hI.tbl.unch (by rw [k.2.2.1, k.2.2.2]) fun _ _ _ _ => by rw [m],
    by rw [sy]; exact hI.syms⟩

/-- `ZDvd` for the comb's point, in a group of prime order. -/
theorem zDvd_of_hVals {K : TCombCfg} {P : Point C} {nc st : Nat} {tbl : List (List (Nat × Nat))} (hC : Law C)
    (hO : PrimeOrder C) (hV : HVals K C P nc st tbl) : ZDvd C P :=
  fun _ _ e => zmul_dvd hC hO hV.hamb.onP (ne_inf_of_dbl hV.hamb.dbl) e

/-- Comb `j - 1` of round `i`: its entry added to `A` by the mixed addition,
where `g` holds the sum before it neither `O` nor the entry. -/
theorem stepHJ_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {g : Prop} {j : Nat} {z : Int} {s : State} (hj : 1 ≤ j) (hjn : j ≤ nc)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B K.w st (j - 1) i))
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z j) :
    WP isa (K.stepHJ st i).inline s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (z + hDig B K.w st (j - 1) i) (j - 1) ∧ s'.zf = some (decide (j - 1 = 0)) := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hP := hV.hamb.onP
  obtain hP0 := ne_inf_of_dbl hV.hamb.dbl
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hnc64 : nc < 2 ^ 64 := by
    have := hL.comb.J; rw [TCombCfg.toComb_J, hJ] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  show WP isa (.seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigit st i)) (.seq K.selectL (.seq (.block (K.hnegY st i))
    (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))).inline
      (.block (K.copyZ ++ [.alu .test .rbx (.reg .rbx)])))))) s _
  rw [xcall_inline]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (decRbx_ok s hj (by omega_using [hjn, hnc64]) hI.rbx) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hI.scr.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hM₁ : ModOkW K.M size C.p s₁.mem base := by rw [hm₁]; exact hI.mod
  obtain hbits₁ : ∀ q < K.w * K.J, s₁.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hI.bits t ht
  obtain hz : wordsVal s₁.mem base K.zero K.M.n = 0 := by
    rw [hm₁, hI.unch.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hF.zero]
  obtain hT : s₁.syms K.tsym = T := by rw [sy₁, hI.syms]; exact hF.tsym
  obtain hTM : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hI.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentry_ok hL hC hV hpn hs₁ hM₁ hJ hws hi (c := j - 1) (by omega_using [hjn, hj]) b₁ hbits₁ hz
      hT hTM h10)
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => WP.seq (WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_))
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := by
    rw [← hm₁]; exact E₃.unch.mono hEW
  obtain hmoW := tcombW_mo hL hI.mod
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base :=
    hI.mod.unch U₁₃ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by rw [← hm₁]; exact hL.comb.wordsVal_entry hsz E₃.unch x hx
  obtain hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hZx : wordsVal s₃.mem base K.S.t5 K.M.n = wordsVal s.mem base K.S.t5 K.M.n := by
    rw [← hm₁]
    refine wv_keep hL hsz E₃.unch (by tcomb_mem) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inr rfl | exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
  obtain U₃ : Unch base (tcombW K) s₀.mem s₃.mem :=
    (hI.unch.trans U₁₃).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s₃.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => U₃.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain tA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
  obtain tZ : tmv C K.M.n base s₃ K.S.t5 = tmv C K.M.n base s K.S.t5 := by
    show toM _ _ _ = toM _ _ _; rw [hZx]
  obtain hlt₃ : ∀ x ∈ rcbR K.SZ K.A K.EZ, wordsVal s₃.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, TCombCfg.SZ, TCombCfg.EZ, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · exact E₃.lt _ (by simp)
    · exact E₃.lt _ (by simp)
    · rw [hZx]; exact hI.lt _ (by simp)
  obtain hSl := rcbSlZ K (Or.inl rfl)
  obtain I₃ : Inv K.M base size C.p (· ∈ combSlots K.toComb) (rcbR K.SZ K.A K.EZ) (tmv C K.M.n base s₃) s₃ :=
    ⟨E₃.scr, hM₃, fun x hx => hSl x (List.mem_append_right _ hx), hlt₃, fun _ _ => rfl⟩
  refine WP.seq (WP.mono_syms (maddZ_ok hL.comb.lay hV.unit (rcbApart_Z hL (Or.inl rfl)) hSl I₃ (fun _ h => h))
    fun s₄ ⟨P₄, I₄, t₄⟩ sy₄ => ?_)
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  have hs₄ := I₄.scr
  obtain hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 (j - 1) := by
    rw [P₄.gpr _ (rbx_not_clob _), E₃.keep.gpr _ (rbx_not_clob _), b₁]
  obtain U₄ : Unch base (combW K.toComb) s₃.mem s₄.mem := progKeep_combWZ P₄
  obtain hDv : ∀ x ∈ [K.D.x, K.D.y, K.D.z, K.neg], x ∈ [K.D.x, K.D.y, K.D.z, K.SZ.t5] ++ rcbR K.SZ K.A K.EZ :=
    fun _ hx => List.mem_append_left _ hx
  obtain c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
  obtain c₃ : KeepRegs (powClob K.M.n) s₁ s₃ := E₃.keep.mono clob_powClob
  obtain c₄ : KeepRegs (powClob K.M.n) s₃ s₄ :=
    (⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s₃ s₄).mono clob_powClob
  rw [WP.block_append_iff]
  refine WP.mono (copyD_ok (B := B) (T := T) (z' := z + hDig B K.w st (j - 1) i) hL hs₄ hb₄ (hI.keep.trans (c₁.trans (c₃.trans c₄))) hI.unch
      ((U₁₃.trans U₄).mono fun w hw => by simp only [List.mem_append] at hw; rcases hw with h | h <;> exact h)
      hI.mod (fun x hx => I₄.lt x (hDv x hx)) ?_ hI.bits hI.tbl
      (by rw [sy₄, sy₃, sy₂, sy₂', sy₁]; exact hI.syms)
      ⟨by rw [P₄.rd, E₃.keep.rd, k₁.2.2.1], by rw [P₄.wr, E₃.keep.wr, k₁.2.2.2]⟩ hF.out)
    fun s₅ I₅ => I₅.test (by omega_using [hjn, hnc64])
  -- The point.
  intro hg
  obtain ⟨hn0, hne⟩ := hsafe hg
  have hErep := E₃.rep
  rw [E₃.z] at hErep
  obtain hQa := Rep.eq_affine hC hErep
  obtain hD : (tmv C K.M.n base s₄ K.D.x, tmv C K.M.n base s₄ K.D.y, tmv C K.M.n base s₄ K.D.z,
      tmv C K.M.n base s₄ K.neg) =
      maddZF (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y) (tmv C K.M.n base s₃ K.A.z)
        (tmv C K.M.n base s₃ K.E.x) (tmv C K.M.n base s₃ K.E.y) (tmv C K.M.n base s₃ K.S.t5) := by
    refine Eq.trans ?_ t₄
    show (toM _ _ _, toM _ _ _, toM _ _ _, toM _ _ _) = _
    rw [I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)),
      I₄.val _ (hDv _ (by simp))]
    rfl
  obtain hrepA : InvZ C (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y)
      (tmv C K.M.n base s₃ K.A.z) (tmv C K.M.n base s₃ K.S.t5) (zmul z P) := by
    rw [tA _ (by simp), tA _ (by simp), tA _ (by simp), tZ]; exact hI.rep hg
  obtain hQ0 : zmul z P ≠ .infinity := fun e => hn0 (by
    have := hO z 0 (by rw [e, zmul_zero']); simpa using this)
  obtain hne' : zmul z P ≠ zmul (hDig B K.w st (j - 1) i) P := fun e => hne (hO _ _ e)
  obtain hon : onCurve C (zmul (hDig B K.w st (j - 1) i) P) = true := hC.onCurve_zmul hP _
  rw [hQa] at hon hne'
  obtain h := InvZ.maddAny hC (hC.onCurve_zmul hP z) hon hrepA hQ0 hne'
  rw [← hD, ← hQa, hC.add_zmul hP] at h
  exact h

/-- The top comb's fixed facts: its bits (of `B'`, apart from what the comb
writes) and its table (`wst` at the static `Kt.tsym`). -/
structure TopFixedZ (K Kt : TCombCfg) (base : Addr) (size : Nat) (s₀ : State) (B' : Nat)
    (Tt : Addr) (wst : List (BitVec 64)) : Prop where
  bits : ∀ q < Kt.w * Kt.J, s₀.mem (off base (Kt.bits + q)) = if B'.testBit q then 1 else 0
  bits_ap : ∀ q < Kt.w * Kt.J, (∀ w ∈ tcombW K, Kt.bits + q + 1 ≤ w.1 ∨ w.1 + w.2 ≤ Kt.bits + q) ∧
    Kt.bits + q < 2 ^ 64
  tsym : s₀.syms Kt.tsym = Tt
  tbl : TblMem s₀ Tt wst
  out : ∀ i < wst.length, ∀ b < 8, size ≤ ofs base (Tt + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)

/-- The top comb of round `i` (`Kt = K.topCfg st t tsT`, `rbx = 0`): its entry, the digit
`hDig B' t st 0 i` of the rows over `[2^q]P` (`hVt`), added to `A`. -/
theorem stepTop_ok {K : TCombCfg} {base : Addr} {size B B' nc st i t q : Nat} {T Tt : Addr} {P : Point C}
    {tsT : String} {tbl rowT : List (List (Nat × Nat))} (hL : TCombLay K size)
    (hLt : TCombLay (K.topCfg st t tsT) size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hVt : HValsR (K.topCfg st t tsT) C (zmul (2 ^ q) P) 1 st rowT)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hFT : TopFixedZ K (K.topCfg st t tsT) base size s₀ B' Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT))
    (hws : t * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {g : Prop} {j : Nat} {z : Int} {s : State}
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B' t st 0 i * 2 ^ q))
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z j) :
    WP isa (K.stepTop (K.topCfg st t tsT) st i).inline s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (z + hDig B' t st 0 i * 2 ^ q) 0 := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hP := hV.hamb.onP
  obtain hP0 := ne_inf_of_dbl hV.hamb.dbl
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  show WP isa (.seq (.block ([.mov32 .rbx (.imm 0)] ++ (K.topCfg st t tsT).hdigit st i))
    (.seq (K.topCfg st t tsT).selH.inline (.seq (.block ((K.topCfg st t tsT).hnegY st i))
    (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))).inline (.block K.copyZ))))) s _
  rw [xcall_inline, inline_selH]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (movRbx_ok s (v := 0) (by decide)) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hI.scr.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hM₁ : ModOkW K.M size C.p s₁.mem base := by rw [hm₁]; exact hI.mod
  obtain hbits₁ : ∀ q' < (K.topCfg st t tsT).w * (K.topCfg st t tsT).J,
      s₁.mem (off base ((K.topCfg st t tsT).bits + q')) = if B'.testBit q' then 1 else 0 :=
    fun q' hq => by rw [hm₁, hI.unch.byte (hFT.bits_ap q' hq).1 (hFT.bits_ap q' hq).2]; exact hFT.bits q' hq
  obtain hz : wordsVal s₁.mem base K.zero K.M.n = 0 := by
    rw [hm₁, hI.unch.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hF.zero]
  obtain hT : s₁.syms (K.topCfg st t tsT).tsym = Tt := by rw [sy₁, hI.syms]; exact hFT.tsym
  obtain hTM : TblMem s₁ Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT) :=
    (hFT.tbl.of_unch (by rw [hI.keep.rd, hI.keep.wr]) hI.unch (tcombW_size hL hI.mod) hFT.out).unch
      (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentryH_okR hLt hC hVt hpn hs₁ hM₁ (Nat.mul_one st).symm hws hi (c := 0) (by decide) b₁
      hbits₁ hz hT hTM h10)
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => WP.seq (WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_))
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := by
    rw [← hm₁]; exact E₃.unch.mono hEW
  obtain hmoW := tcombW_mo hL hI.mod
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base :=
    hI.mod.unch U₁₃ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by rw [← hm₁]; exact hL.comb.wordsVal_entry hsz E₃.unch x hx
  obtain hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hZx : wordsVal s₃.mem base K.S.t5 K.M.n = wordsVal s.mem base K.S.t5 K.M.n := by
    rw [← hm₁]
    refine wv_keep hL hsz E₃.unch (by tcomb_mem) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inr rfl | exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
  obtain U₃ : Unch base (tcombW K) s₀.mem s₃.mem :=
    (hI.unch.trans U₁₃).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s₃.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => U₃.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain tA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
  obtain tZ : tmv C K.M.n base s₃ K.S.t5 = tmv C K.M.n base s K.S.t5 := by
    show toM _ _ _ = toM _ _ _; rw [hZx]
  obtain hlt₃ : ∀ x ∈ rcbR K.SZ K.A K.EZ, wordsVal s₃.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, TCombCfg.SZ, TCombCfg.EZ, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · exact E₃.lt _ (by simp [TCombCfg.topCfg])
    · exact E₃.lt _ (by simp [TCombCfg.topCfg])
    · rw [hZx]; exact hI.lt _ (by simp)
  obtain hSl := rcbSlZ K (Or.inl rfl)
  obtain I₃ : Inv K.M base size C.p (· ∈ combSlots K.toComb) (rcbR K.SZ K.A K.EZ) (tmv C K.M.n base s₃) s₃ :=
    ⟨E₃.scr, hM₃, fun x hx => hSl x (List.mem_append_right _ hx), hlt₃, fun _ _ => rfl⟩
  refine WP.seq (WP.mono_syms (maddZ_ok hL.comb.lay hV.unit (rcbApart_Z hL (Or.inl rfl)) hSl I₃ (fun _ h => h))
    fun s₄ ⟨P₄, I₄, t₄⟩ sy₄ => ?_)
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  have hs₄ := I₄.scr
  obtain hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 0 := by
    rw [P₄.gpr _ (rbx_not_clob _), E₃.keep.gpr _ (rbx_not_clob _), b₁]
  obtain U₄ : Unch base (combW K.toComb) s₃.mem s₄.mem := progKeep_combWZ P₄
  obtain hDv : ∀ x ∈ [K.D.x, K.D.y, K.D.z, K.neg], x ∈ [K.D.x, K.D.y, K.D.z, K.SZ.t5] ++ rcbR K.SZ K.A K.EZ :=
    fun _ hx => List.mem_append_left _ hx
  obtain c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
  obtain c₃ : KeepRegs (powClob K.M.n) s₁ s₃ := E₃.keep.mono clob_powClob
  obtain c₄ : KeepRegs (powClob K.M.n) s₃ s₄ :=
    (⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s₃ s₄).mono clob_powClob
  refine copyD_ok (B := B) (T := T) (z' := z + hDig B' t st 0 i * 2 ^ q) hL hs₄ hb₄ (hI.keep.trans (c₁.trans (c₃.trans c₄))) hI.unch
      ((U₁₃.trans U₄).mono fun w hw => by simp only [List.mem_append] at hw; rcases hw with h | h <;> exact h)
      hI.mod (fun x hx => I₄.lt x (hDv x hx)) ?_ hI.bits hI.tbl
      (by rw [sy₄, sy₃, sy₂, sy₂', sy₁]; exact hI.syms)
      ⟨by rw [P₄.rd, E₃.keep.rd, k₁.2.2.1], by rw [P₄.wr, E₃.keep.wr, k₁.2.2.2]⟩ hF.out
  -- The point.
  intro hg
  obtain ⟨hn0, hne⟩ := hsafe hg
  have hErep := E₃.rep
  rw [E₃.z] at hErep
  dsimp only [TCombCfg.topCfg] at hErep
  rw [hC.zmul_mul hP] at hErep
  obtain hQa := Rep.eq_affine hC hErep
  obtain hD : (tmv C K.M.n base s₄ K.D.x, tmv C K.M.n base s₄ K.D.y, tmv C K.M.n base s₄ K.D.z,
      tmv C K.M.n base s₄ K.neg) =
      maddZF (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y) (tmv C K.M.n base s₃ K.A.z)
        (tmv C K.M.n base s₃ K.E.x) (tmv C K.M.n base s₃ K.E.y) (tmv C K.M.n base s₃ K.S.t5) := by
    refine Eq.trans ?_ t₄
    show (toM _ _ _, toM _ _ _, toM _ _ _, toM _ _ _) = _
    rw [I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)),
      I₄.val _ (hDv _ (by simp))]
    rfl
  obtain hrepA : InvZ C (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y)
      (tmv C K.M.n base s₃ K.A.z) (tmv C K.M.n base s₃ K.S.t5) (zmul z P) := by
    rw [tA _ (by simp), tA _ (by simp), tA _ (by simp), tZ]; exact hI.rep hg
  obtain hQ0 : zmul z P ≠ .infinity := fun e => hn0 (by
    have := hO z 0 (by rw [e, zmul_zero']); simpa using this)
  obtain hne' : zmul z P ≠ zmul (hDig B' t st 0 i * 2 ^ q) P := fun e => hne (hO _ _ e)
  obtain hon : onCurve C (zmul (hDig B' t st 0 i * 2 ^ q) P) = true := hC.onCurve_zmul hP _
  rw [hQa] at hon hne'
  obtain h := InvZ.maddAny hC (hC.onCurve_zmul hP z) hon hrepA hQ0 hne'
  rw [← hD, ← hQa, hC.add_zmul hP] at h
  exact h


/-- `A = 2 A`, by the XYZZ doubling into `D` (its `ZZZ` into `neg`) and copies. -/
theorem dblHJ_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : HVals K C P nc st tbl) {s₀ : State} (hDb : HDblOk K C base s₀)
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {g : Prop} {j : Nat} {z : Int} {s : State}
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z j) :
    WP isa K.dblHJ.inline s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g (2 * z) j := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hP := hV.hamb.onP
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => hI.unch.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain hlt : ∀ x ∈ rcbR K.SZ K.A K.AZ, wordsVal s.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, TCombCfg.SZ, TCombCfg.AZ, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    all_goals exact hI.lt _ (by simp)
  obtain hSl := rcbSlZ K (Or.inr rfl)
  obtain I : Inv K.M base size C.p (· ∈ combSlots K.toComb) (rcbR K.SZ K.A K.AZ) (tmv C K.M.n base s) s :=
    ⟨hI.scr, hI.mod, fun x hx => hSl x (List.mem_append_right _ hx), hlt, fun _ _ => rfl⟩
  cases hdA : K.dblA
  · show WP isa (.seq (K.xcall "dbl" (fprogB K.M (K.dblZK K.SZ K.A K.AZ K.D))).inline (.block K.copyZ)) s _
    rw [xcall_inline]
    simp only [TCombCfg.dblZK, hdA, Bool.false_eq_true, ↓reduceIte]
    refine WP.seq (WP.mono_syms (dblZ_ok hL.comb.lay hV.unit (rcbApart_Z hL (Or.inr rfl)) hSl I (fun _ h => h))
      fun s₄ ⟨P₄, I₄, t₄⟩ sy₄ => ?_)
    dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
    obtain hDv : ∀ x ∈ [K.D.x, K.D.y, K.D.z, K.neg], x ∈ [K.D.x, K.D.y, K.D.z, K.SZ.t5] ++ rcbR K.SZ K.A K.AZ :=
      fun _ hx => List.mem_append_left _ hx
    refine copyD_ok (B := B) (T := T) hL I₄.scr (by rw [P₄.gpr _ (rbx_not_clob _)]; exact hI.rbx)
      (hI.keep.trans ((⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s s₄).mono clob_powClob)) hI.unch
      (progKeep_combWZ P₄) hI.mod (fun x hx => I₄.lt x (hDv x hx)) (fun hg => ?_) hI.bits hI.tbl
      (by rw [sy₄]; exact hI.syms) ⟨P₄.rd, P₄.wr⟩ hF.out
    obtain hD : (tmv C K.M.n base s₄ K.D.x, tmv C K.M.n base s₄ K.D.y, tmv C K.M.n base s₄ K.D.z,
        tmv C K.M.n base s₄ K.neg) =
        dblZF (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
          (tmv C K.M.n base s K.S.t5) := by
      refine Eq.trans ?_ t₄
      show (toM _ _ _, toM _ _ _, toM _ _ _, toM _ _ _) = _
      rw [I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)),
        I₄.val _ (hDv _ (by simp))]
      rfl
    obtain h := InvZ.dbl hC (hDb.1 hdA) (hC.onCurve_zmul hP z) (hI.rep hg)
    rw [← hD] at h
    rwa [hC.add_zmul hP, ← Int.two_mul] at h
  · obtain hA : tmv C K.M.n base s K.S.a = Fin.ofNat C.p C.a := by
      rw [← hDb.2 hdA]; unfold tmv; rw [hro _ (by simp [combRo, TCombCfg.toComb])]
    show WP isa (.seq (K.xcall "dbl" (fprogB K.M (K.dblZK K.SZ K.A K.AZ K.D))).inline (.block K.copyZ)) s _
    rw [xcall_inline]
    simp only [TCombCfg.dblZK, hdA, ↓reduceIte]
    refine WP.seq (WP.mono_syms (dblZA_ok hL.comb.lay hV.unit (rcbApart_Z hL (Or.inr rfl)) hSl I (fun _ h => h))
      fun s₄ ⟨P₄, I₄, t₄⟩ sy₄ => ?_)
    dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
    obtain hDv : ∀ x ∈ [K.D.x, K.D.y, K.D.z, K.neg], x ∈ [K.D.x, K.D.y, K.D.z, K.SZ.t5] ++ rcbR K.SZ K.A K.AZ :=
      fun _ hx => List.mem_append_left _ hx
    refine copyD_ok (B := B) (T := T) hL I₄.scr (by rw [P₄.gpr _ (rbx_not_clob _)]; exact hI.rbx)
      (hI.keep.trans ((⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s s₄).mono clob_powClob)) hI.unch
      (progKeep_combWZ P₄) hI.mod (fun x hx => I₄.lt x (hDv x hx)) (fun hg => ?_) hI.bits hI.tbl
      (by rw [sy₄]; exact hI.syms) ⟨P₄.rd, P₄.wr⟩ hF.out
    obtain hD : (tmv C K.M.n base s₄ K.D.x, tmv C K.M.n base s₄ K.D.y, tmv C K.M.n base s₄ K.D.z,
        tmv C K.M.n base s₄ K.neg) =
        dblZFA (tmv C K.M.n base s K.S.a) (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
          (tmv C K.M.n base s K.S.t5) := by
      refine Eq.trans ?_ t₄
      show (toM _ _ _, toM _ _ _, toM _ _ _, toM _ _ _) = _
      rw [I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)),
        I₄.val _ (hDv _ (by simp))]
      rfl
    obtain h := InvZ.dblAny hC (hC.onCurve_zmul hP z) (hI.rep hg)
    rw [← hA] at h
    rw [← hD] at h
    rwa [hC.add_zmul hP, ← Int.two_mul] at h

/-- A round's combs from `n` down: their entries added to `A`. -/
theorem roundLoopJ_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {g : Prop} (hsafe : HSafeZ C B K.w st nc g) {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ nc)
    (htop : n < nc ∨ i + 1 < st) {s : State}
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
      (2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i n) n) :
    WP isa (.loop (K.stepHJ st i).inline .ne) s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (2 * hHi B K.w st nc (i + 1) + hRound B K.w st nc i) 0 :=
  countLoop_ok (Inv := fun j s => HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
      (2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i j) j) (n := n)
    (fun j s h1 h2 I => WP.mono (stepHJ_ok hL hC hO hV hpn hF hJ hws hi h10 h1 (Nat.le_trans h2 hnn)
      (fun hg => hsafe hg i hi j h1 (Nat.le_trans h2 hnn) (by omega_using [h2, htop])) I) fun s' ⟨I', z'⟩ => by
        refine ⟨?_, z'⟩
        have e : 2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i j + hDig B K.w st (j - 1) i =
            2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i (j - 1) := by
          rw [hPartT_step h1 (Nat.le_trans h2 hnn)]; omega_using []
        rw [e] at I'; exact I')
    (fun s I => by rw [hPartT_zero] at I; exact I) hn1 hI

/-- The rounds `i - 1` down to `0`, each after a doubling: from `A = [hHi i]P`,
`A = [hHi 0]P` (where `g` holds). -/
theorem roundsHJ_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hDb : HDblOk K C base s₀)
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (h10 : K.M.n ≤ 10) (hnc1 : 1 ≤ nc) (hnc31 : nc < 2 ^ 31)
    {g : Prop} (hsafe : HSafeZ C B K.w st nc g) :
    ∀ i, i < st → ∀ {j : Nat} {s : State},
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g (hHi B K.w st nc i) j →
      WP isa (K.roundsHJ st i).inline s fun s' => ∃ j',
        HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g (hHi B K.w st nc 0) j'
  | 0, _, j, s, hI => WP.block_nil ⟨j, hI⟩
  | i + 1, hi, j, s, hI => by
    obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hi])
    show WP isa (.seq K.dblHJ.inline (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st)))])
      (.seq (.loop (K.stepHJ st i).inline .ne) (K.roundsHJ st i).inline))) s _
    rw [hJd]
    refine WP.seq (WP.mono (dblHJ_ok hL hC hV hDb hF hI) fun s₁ I₁ => ?_)
    refine WP.seq (WP.mono (I₁.movRbx hnc31) fun s₂ I₂ => ?_)
    obtain I₂' : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s₂ g
        (2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i nc) nc := by
      rw [hPartT_top, Int.add_zero]; exact I₂
    refine WP.seq (WP.mono (roundLoopJ_ok hL hC hO hV hpn hF hJ hws (by omega_using [hi]) h10 hsafe
      hnc1 (Nat.le_refl _) (Or.inr hi) I₂') fun s₃ I₃ => ?_)
    rw [show 2 * hHi B K.w st nc (i + 1) + hRound B K.w st nc i = hHi B K.w st nc i by
      rw [hHi_step (r := i) (by omega_using [hi])]; omega_using []] at I₃
    exact roundsHJ_ok hL hC hO hV hpn hDb hF hJ hws h10 hnc1 hnc31 hsafe i (by omega_using [hi]) I₃

/-! ## With a narrower top comb -/

/-- A round's full combs from `n` down, from `x`: their entries added to `A`. -/
theorem roundLoopJT_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {g : Prop} {x : Int} {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ nc)
    (hsafe : g → ∀ j, 1 ≤ j → j ≤ n → ¬ (C.n : Int) ∣ (x + hPartT B K.w st nc i j) ∧
      ¬ (C.n : Int) ∣ (x + hPartT B K.w st nc i j - hDig B K.w st (j - 1) i)) {s : State}
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
      (x + hPartT B K.w st nc i n) n) :
    WP isa (.loop (K.stepHJ st i).inline .ne) s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (x + hRound B K.w st nc i) 0 :=
  countLoop_ok (Inv := fun j s => HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
      (x + hPartT B K.w st nc i j) j) (n := n)
    (fun j s h1 h2 I => WP.mono (stepHJ_ok hL hC hO hV hpn hF hJ hws hi h10 h1 (Nat.le_trans h2 hnn)
      (fun hg => hsafe hg j h1 h2) I) fun s' ⟨I', z'⟩ => by
        refine ⟨?_, z'⟩
        have e : x + hPartT B K.w st nc i j + hDig B K.w st (j - 1) i = x + hPartT B K.w st nc i (j - 1) := by
          rw [hPartT_step h1 (Nat.le_trans h2 hnn)]; omega_using []
        rw [e] at I'; exact I')
    (fun s I => by rw [hPartT_zero] at I; exact I) hn1 hI

/-- The rounds `i - 1` down to `0` with a top comb, each after a doubling: from
`A = [hHiT i]P`, `A = [hHiT 0]P` (where `g` holds). -/
theorem roundsHJT_ok {K : TCombCfg} {base : Addr} {size B B' nc st t q : Nat} {T Tt : Addr} {P : Point C}
    {tsT : String} {tbl rowT : List (List (Nat × Nat))} (hL : TCombLay K size)
    (hLt : TCombLay (K.topCfg st t tsT) size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hVt : HValsR (K.topCfg st t tsT) C (zmul (2 ^ q) P) 1 st rowT)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hDb : HDblOk K C base s₀)
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hFT : TopFixedZ K (K.topCfg st t tsT) base size s₀ B' Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hwt : t * st < 2 ^ 31) (h10 : K.M.n ≤ 10)
    (hnc1 : 1 ≤ nc) (hnc31 : nc < 2 ^ 31) {g : Prop} (hsafe : HSafeT C B B' K.w t st nc q g) :
    ∀ i, i < st → ∀ {j : Nat} {s : State},
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
        (hHiT B B' K.w t st nc q i) j →
      WP isa (K.roundsHJT (K.topCfg st t tsT) st i).inline s fun s' => ∃ j',
        HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
          (hHiT B B' K.w t st nc q 0) j'
  | 0, _, j, s, hI => WP.block_nil ⟨j, hI⟩
  | i + 1, hi, j, s, hI => by
    obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hi])
    show WP isa (.seq K.dblHJ.inline (.seq (K.stepTop (K.topCfg st t tsT) st i).inline
      (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st)))])
      (.seq (.loop (K.stepHJ st i).inline .ne) (K.roundsHJT (K.topCfg st t tsT) st i).inline)))) s _
    rw [hJd]
    refine WP.seq (WP.mono (dblHJ_ok hL hC hV hDb hF hI) fun s₁ I₁ => ?_)
    refine WP.seq (WP.mono (stepTop_ok hL hLt hC hO hV hVt hpn hF hFT hwt (by omega_using [hi]) h10
      (fun hg => (hsafe hg).1 i hi) I₁) fun s₂ I₂ => ?_)
    refine WP.seq (WP.mono (I₂.movRbx hnc31) fun s₃ I₃ => ?_)
    obtain I₃' : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s₃ g
        ((2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i) + hPartT B K.w st nc i nc) nc := by
      rw [hPartT_top, Int.add_zero]; exact I₃
    refine WP.seq (WP.mono (roundLoopJT_ok hL hC hO hV hpn hF hJ hws (by omega_using [hi]) h10
      hnc1 (Nat.le_refl _) (fun hg j h1 h2 => (hsafe hg).2 i (by omega_using [hi]) j h1 h2) I₃') fun s₄ I₄ => ?_)
    rw [show 2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i + hRound B K.w st nc i =
        hHiT B B' K.w t st nc q i by rw [hHiT_step (r := i) (by omega_using [hi])]; omega_using []] at I₄
    exact roundsHJT_ok hL hLt hC hO hV hVt hpn hDb hF hFT hJ hws hwt h10 hnc1 hnc31 hsafe i
      (by omega_using [hi]) I₄

/-- What the comb's loop leaves for `outZ_ok`: `A` and `S.t5` XYZZ coordinates of `Q`
(where `g` holds), and only `powClob` and `tcombW` changed. -/
structure OutZPre (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (s s₂ : State) (g : Prop)
    (Q : Point C) : Prop where
  scr : Scr s₂ base size
  keep : KeepRegs (powClob K.M.n) s s₂
  unch : Unch base (tcombW K) s.mem s₂.mem
  lt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.S.t5], wordsVal s₂.mem base x K.M.n < C.p
  rep : g → InvZ C (tmv C K.M.n base s₂ K.A.x) (tmv C K.M.n base s₂ K.A.y) (tmv C K.M.n base s₂ K.A.z)
    (tmv C K.M.n base s₂ K.S.t5) Q

/-- After the comb in XYZZ coordinates: `A = (X·ZZZ : Y·ZZ : ZZ·ZZZ)` (`outOpsZ`), with
`Y = 1` where `Z = 0` (`outFix`): `Q` in projective coordinates where `g` holds. -/
theorem outZ_ok {K : TCombCfg} {base : Addr} {size : Nat} (hL : TCombLay K size) (hC : Law C)
    (hu : UnitMod C.p (2 ^ (64 * K.M.n))) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) (hpn : C.p < 2 ^ (64 * K.M.n)) {s s₂ : State}
    (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base) (hzero : wordsVal s.mem base K.zero K.M.n = 0)
    {g : Prop} {Q : Point C} (I₂ : OutZPre K C base size s s₂ g Q) :
    WP isa (Code.seq (fprogB K.cold K.outOpsZ).inline (.block K.outFix)) s₂ fun s' =>
      KeepRegs (powClob K.M.n) s s' ∧ Unch base (tcombW K) s.mem s'.mem ∧
      ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z) Q) := by
  have hn := hs.nowrap
  have hnn := hL.n
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hone_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hmoW := tcombW_mo hL hM
  -- The products.
  obtain hSlA : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.S.t5], x ∈ combSlots K.toComb := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> tcomb_mem
  obtain I₂' : Inv K.M base size C.p (· ∈ combSlots K.toComb) [K.A.x, K.A.y, K.A.z, K.S.t5]
      (tmv C K.M.n base s₂) s₂ :=
    ⟨I₂.scr, hM.unch I₂.unch hmoW hn, hSlA, I₂.lt, fun _ _ => rfl⟩
  obtain hS : ∀ op ∈ K.outOpsZ, ∀ x ∈ op.out :: op.ins, x ∈ combSlots K.toComb := by
    intro op hop x hx
    simp only [TCombCfg.outOpsZ, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl <;>
      simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl | rfl <;> tcomb_mem
  obtain hR : readsOk K.outOpsZ [K.A.x, K.A.y, K.A.z, K.S.t5] = true := by
    simp [readsOk, TCombCfg.outOpsZ, FOp.ins, FOp.out]
  have hout : WP isa (fprogB K.cold K.outOpsZ).inline s₂ fun s' =>
      ProgKeep K.M base (K.outOpsZ.map FOp.out) s₂ s' ∧
      Inv K.M base size C.p (· ∈ combSlots K.toComb) (validAfter K.outOpsZ [K.A.x, K.A.y, K.A.z, K.S.t5])
        (runOps K.outOpsZ (tmv C K.M.n base s₂)) s' := by
    unfold TCombCfg.cold
    split
    · exact WP.mono (fprogB_ok (hL.comb.lay.inl false) hu K.outOpsZ (I₂'.inl false) hS hR) fun _ h =>
        ⟨h.1.of_inl, h.2.of_inl⟩
    · rename_i f _
      exact WP.mono (fprogB_ok (M := coldMod f K.M) ⟨hL.comb.lay.le, hL.comb.lay.apart, hL.comb.lay.mo, hL.comb.lay.tmp⟩
        hu K.outOpsZ (I₂'.coldMod f) hS hR) fun _ ⟨P, I⟩ => ⟨⟨P.gpr, P.rd, P.wr, P.mem⟩, I.of_coldMod I₂'.mod⟩
  refine WP.seq (WP.mono hout fun s₃ ⟨P₃, I₃⟩ => ?_)
  obtain hval : ∀ x ∈ [K.A.x, K.A.y, K.A.z], toM C.p (2 ^ (64 * K.M.n)) (wordsVal s₃.mem base x K.M.n) =
      runOps K.outOpsZ (tmv C K.M.n base s₂) x ∧ wordsVal s₃.mem base x K.M.n < C.p := fun x hx => by
    obtain hm : x ∈ validAfter K.outOpsZ [K.A.x, K.A.y, K.A.z, K.S.t5] :=
      (mem_validAfter _ _).mpr (Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
                                           rcases hx with h | h | h <;> simp [h]))
    exact ⟨I₃.val x hm, I₃.lt x hm⟩
  obtain U₃ : Unch base (tcombW K) s₂.mem s₃.mem := P₃.unch.mono fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      simp only [TCombCfg.outOpsZ, FOp.out, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hy
      refine List.mem_append_left _ ?_
      simp only [combW, combWs, rcbW, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false, TCombCfg.toComb]
      rcases hy with rfl | rfl | rfl <;> simp
    · rw [List.mem_singleton.mp h]
      exact List.mem_append_left _ (by simp [combW, TCombCfg.toComb])
  obtain U₂₃ : Unch base (tcombW K) s.mem s₃.mem :=
    I₂.unch.trans U₃ |>.mono fun w hw => by rcases List.mem_append.mp hw with h | h <;> exact h
  -- `Y = 1` where `Z = 0`.
  obtain hz₃ : wordsVal s₃.mem base K.zero K.M.n = 0 := by
    rw [U₂₃.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hzero]
  obtain ayz : K.A.y + 8 * K.M.n ≤ K.zero ∨ K.zero + 8 * K.M.n ≤ K.A.y := by
    have := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb]) (K.A.y, 8 * K.M.n)
      (by simp [combW, combWs, TCombCfg.toComb])
    dsimp only [TCombCfg.toComb] at this; omega_using [this]
  refine WP.mono (outFix_ok K I₃.scr hnn.1 (Nat.lt_trans hone_lt hpn) (hle _ (by tcomb_mem))
    (hle _ (by tcomb_mem)) (hle _ (by tcomb_mem)) ayz hz₃) fun s₄ ⟨ey₄, k₄, O₄⟩ => ?_
  obtain b64 : ∀ x ∈ combSlots K.toComb, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hle x hx; omega_using [this, hn]
  obtain ex₄ : wordsVal s₄.mem base K.A.x K.M.n = wordsVal s₃.mem base K.A.x K.M.n :=
    O₄.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)) (b64 _ (by tcomb_mem))
  obtain ez₄ : wordsVal s₄.mem base K.A.z K.M.n = wordsVal s₃.mem base K.A.z K.M.n :=
    O₄.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)) (b64 _ (by tcomb_mem))
  obtain hAyW : (K.A.y, 8 * K.M.n) ∈ tcombW K := List.mem_append_left _ (by
    simp only [combW, combWs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      TCombCfg.toComb]; simp)
  obtain U₄ : Unch base (tcombW K) s.mem s₄.mem := (U₂₃.trans O₄.unch).mono fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact h
    · rw [List.mem_singleton.mp h]; exact hAyW
  refine ⟨?_, U₄, hM.unch U₄ hmoW hn, fun x hx => ?_, fun hg => ?_⟩
  · exact (I₂.keep.trans ((⟨P₃.gpr, P₃.rd, P₃.wr⟩ : KeepRegs (clob K.M.n) s₂ s₃).mono clob_powClob)).trans
      (k₄.mono fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp [powClob, clob])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex₄]; exact (hval _ (by simp)).2
    · rw [ey₄]; split
      · exact hone_lt
      · exact (hval _ (by simp)).2
    · rw [ez₄]; exact (hval _ (by simp)).2
  · -- The values.
    obtain e : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₃ x = runOps K.outOpsZ (tmv C K.M.n base s₂) x :=
      fun x hx => (hval x hx).1
    obtain hy : tmv C K.M.n base s₄ K.A.y = if tmv C K.M.n base s₃ K.A.z = 0 then 1
        else tmv C K.M.n base s₃ K.A.y := by
      show toM _ _ _ = _
      rw [ey₄]
      by_cases h : wordsVal s₃.mem base K.A.z K.M.n = 0
      · have h' : tmv C K.M.n base s₃ K.A.z = 0 := by show toM _ _ _ = 0; rw [h]; exact toM_zero _ _
        simp only [h, h', ↓reduceIte]; exact hone
      · have h' : tmv C K.M.n base s₃ K.A.z ≠ 0 := fun h0 =>
          h ((toM_eq_zero_iff hu (hval _ (by simp)).2).mp h0)
        simp only [h, h', ↓reduceIte]
    obtain ex : tmv C K.M.n base s₄ K.A.x = tmv C K.M.n base s₃ K.A.x := by
      show toM _ _ _ = toM _ _ _; rw [ex₄]
    obtain ez : tmv C K.M.n base s₄ K.A.z = tmv C K.M.n base s₃ K.A.z := by
      show toM _ _ _ = toM _ _ _; rw [ez₄]
    rw [hy, ex, ez, e _ (by simp), e _ (by simp), e _ (by simp)]
    obtain hxy : K.A.x ≠ K.A.y := by nd_ne hnd
    obtain hxz : K.A.x ≠ K.A.z := by nd_ne hnd
    obtain hyz : K.A.y ≠ K.A.z := by nd_ne hnd
    obtain htx : K.S.t5 ≠ K.A.x := by nd_ne hnd
    obtain hty : K.S.t5 ≠ K.A.y := by nd_ne hnd
    simp only [TCombCfg.outOpsZ, runOps, List.foldl_cons, List.foldl_nil, FOp.run, Fun.update_apply,
      hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, htx, hty, ite_true, ite_false]
    exact InvZ.out hC (I₂.rep hg)

/-! ## The comb's steps in place -/

/-- The slots of the XYZZ formulas in place (`q` the entry `EZ`, or `A`'s `ZZZ` alone
for the doubling): apart from what they write. -/
theorem rcbApartI_Z {K : TCombCfg} {size : Nat} (hL : TCombLay K size) {q : Pt}
    (hq : q = K.EZ ∨ q = ⟨K.S.a, K.S.a, K.S.t5⟩) : RcbApartI K.S K.A q := by
  have hnd := hL.comb.nodup
  have hro := hL.comb.ro
  dsimp only [TCombCfg.toComb] at hnd hro
  simp only [combWs, combRo, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, forall_eq_or_imp, forall_eq] at hnd hro
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [rcbWI, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    repeat' apply And.intro
    all_goals first
      | trivial
      | nd_find hnd
  · rcases hq with rfl | rfl <;>
    simp only [rcbRI, rcbWI, TCombCfg.EZ, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hx ⊢ <;>
    rcases hx with rfl|rfl|rfl|rfl <;>
    (repeat' apply And.intro) <;>
    first
      | nd_find hnd
      | simp only [hro, not_false_eq_true]

theorem rcbSlI (K : TCombCfg) {q : Pt} (hq : q = K.EZ ∨ q = ⟨K.S.a, K.S.a, K.S.t5⟩) :
    ∀ x ∈ rcbWI K.S K.A ++ rcbRI K.S q, x ∈ combSlots K.toComb := by
  intro x hx
  rcases hq with rfl | rfl <;>
  simp only [rcbWI, rcbRI, TCombCfg.EZ, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx <;>
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tcomb_mem

/-- What the XYZZ formulas in place keep. -/
theorem progKeep_combWI {K : TCombCfg} {base : Addr} {s s' : State}
    (P : ProgKeep K.M base (rcbWI K.S K.A) s s') : Unch base (combW K.toComb) s.mem s'.mem :=
  P.unch.mono fun w hw => by
    simp only [combW, List.mem_append, List.mem_map, List.mem_singleton] at hw ⊢
    rcases hw with ⟨y, hy, rfl⟩ | h
    · refine Or.inl ⟨y, ?_, rfl⟩
      simp only [rcbWI, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tcomb_mem
    · exact Or.inr (by rw [h]; rfl)

/-- The invariant after a formula in place: from the state before it (`s`, the
invariant's but for the entry's slots, `Unch` from it) and `A` and `S.t5` XYZZ
coordinates of `[z']P` where `g` holds. -/
theorem HInvJ.of_inPlace {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s s₄ : State} {g : Prop} {z' : Int} {j : Nat} (hL : TCombLay K size)
    (hs₄ : Scr s₄ base size) (hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 j)
    (hk : KeepRegs (powClob K.M.n) s₀ s₄) (hU₀ : Unch base (tcombW K) s₀.mem s.mem)
    (hU : Unch base (combW K.toComb) s.mem s₄.mem) (hM : ModOkW K.M size C.p s.mem base)
    (hAlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.S.t5], wordsVal s₄.mem base x K.M.n < C.p)
    (hA : g → InvZ C (tmv C K.M.n base s₄ K.A.x) (tmv C K.M.n base s₄ K.A.y) (tmv C K.M.n base s₄ K.A.z)
      (tmv C K.M.n base s₄ K.S.t5) (zmul z' P))
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hTb : TblMem s T ws) (hts : s₄.syms = s₀.syms) (hrw : s₄.rd = s.rd ∧ s₄.wr = s.wr)
    (hout : ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    HInvJ K C base size B T ws P s₀ s₄ g z' j := by
  have hn := hs₄.nowrap
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  obtain hmoW := tcombW_mo hL hM
  refine ⟨hs₄, hb₄, hk, ?_, ?_, hAlt, hA, ?_, ?_, hts⟩
  · exact (hU₀.trans hU).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  · exact hM.unch hU (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  · intro t ht
    rw [hU.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
    exact hbits t ht
  · exact TblMem.of_unch hTb (by rw [hrw.1, hrw.2]) hU
      (fun w hw => tcombW_size hL hM w (List.mem_append_left _ hw)) hout

/-- `stepHJ_ok` for the step in place (`stepHJI`). -/
theorem stepHJI_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {g : Prop} {j : Nat} {z : Int} {s : State} (hj : 1 ≤ j) (hjn : j ≤ nc)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B K.w st (j - 1) i))
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z j) :
    WP isa (K.stepHJI st i).inline s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (z + hDig B K.w st (j - 1) i) (j - 1) ∧ s'.zf = some (decide (j - 1 = 0)) := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hP := hV.hamb.onP
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hnc64 : nc < 2 ^ 64 := by
    have := hL.comb.J; rw [TCombCfg.toComb_J, hJ] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  show WP isa (.seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigit st i)) (.seq K.selectL (.seq (.block (K.hnegY st i))
    (.seq (fprogB K.M (maddZ K.S K.A K.EZ K.A)).inline (.block [.alu .test .rbx (.reg .rbx)]))))) s _
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (decRbx_ok s hj (by omega_using [hjn, hnc64]) hI.rbx) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hI.scr.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hM₁ : ModOkW K.M size C.p s₁.mem base := by rw [hm₁]; exact hI.mod
  obtain hbits₁ : ∀ q < K.w * K.J, s₁.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hI.bits t ht
  obtain hz : wordsVal s₁.mem base K.zero K.M.n = 0 := by
    rw [hm₁, hI.unch.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hF.zero]
  obtain hT : s₁.syms K.tsym = T := by rw [sy₁, hI.syms]; exact hF.tsym
  obtain hTM : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hI.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentry_ok hL hC hV hpn hs₁ hM₁ hJ hws hi (c := j - 1) (by omega_using [hjn, hj]) b₁ hbits₁ hz
      hT hTM h10)
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => WP.seq (WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_))
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := by
    rw [← hm₁]; exact E₃.unch.mono hEW
  obtain hmoW := tcombW_mo hL hI.mod
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base :=
    hI.mod.unch U₁₃ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by rw [← hm₁]; exact hL.comb.wordsVal_entry hsz E₃.unch x hx
  obtain hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hZx : wordsVal s₃.mem base K.S.t5 K.M.n = wordsVal s.mem base K.S.t5 K.M.n := by
    rw [← hm₁]
    refine wv_keep hL hsz E₃.unch (by tcomb_mem) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inr rfl | exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
  obtain U₃ : Unch base (tcombW K) s₀.mem s₃.mem :=
    (hI.unch.trans U₁₃).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s₃.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => U₃.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain tA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
  obtain tZ : tmv C K.M.n base s₃ K.S.t5 = tmv C K.M.n base s K.S.t5 := by
    show toM _ _ _ = toM _ _ _; rw [hZx]
  obtain hlt₃ : ∀ x ∈ [K.S.t5, K.A.x, K.A.y, K.A.z, K.S.a, K.S.b3, K.E.x, K.E.y],
      wordsVal s₃.mem base x K.M.n < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hZx]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · exact E₃.lt _ (by simp)
    · exact E₃.lt _ (by simp)
  obtain hSl := rcbSlI K (Or.inl rfl)
  obtain I₃ : Inv K.M base size C.p (· ∈ combSlots K.toComb)
      [K.S.t5, K.A.x, K.A.y, K.A.z, K.S.a, K.S.b3, K.E.x, K.E.y] (tmv C K.M.n base s₃) s₃ :=
    ⟨E₃.scr, hM₃, fun x hx => hSl x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [rcbWI, rcbRI, TCombCfg.EZ, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false]
      rcases hx with h | h | h | h | h | h | h | h <;> simp [h]), hlt₃, fun _ _ => rfl⟩
  refine WP.seq (WP.mono_syms (maddZPl_ok (x := K.E.x) (y := K.E.y) hL.comb.lay hV.unit (rcbApartI_Z hL (Or.inl rfl))
      hSl I₃ (fun _ h => h))
    fun s₄ ⟨P₄, I₄, t₄⟩ sy₄ => ?_)
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  have hs₄ := I₄.scr
  obtain hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 (j - 1) := by
    rw [P₄.gpr _ (rbx_not_clob _), E₃.keep.gpr _ (rbx_not_clob _), b₁]
  obtain U₄ : Unch base (combW K.toComb) s₃.mem s₄.mem := progKeep_combWI P₄
  obtain c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
  obtain c₃ : KeepRegs (powClob K.M.n) s₁ s₃ := E₃.keep.mono clob_powClob
  obtain c₄ : KeepRegs (powClob K.M.n) s₃ s₄ :=
    (⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s₃ s₄).mono clob_powClob
  refine WP.mono (HInvJ.test (by omega_using [hjn, hnc64])
    (HInvJ.of_inPlace (B := B) (T := T) (z' := z + hDig B K.w st (j - 1) i) hL hs₄ hb₄
      (hI.keep.trans (c₁.trans (c₃.trans c₄))) hI.unch
      ((U₁₃.trans U₄).mono fun w hw => by simp only [List.mem_append] at hw; rcases hw with h | h <;> exact h)
      hI.mod (fun x hx => I₄.lt x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h | h | h | h <;> simp [h])) ?_ hI.bits hI.tbl
      (by rw [sy₄, sy₃, sy₂, sy₂', sy₁]; exact hI.syms)
      ⟨by rw [P₄.rd, E₃.keep.rd, k₁.2.2.1], by rw [P₄.wr, E₃.keep.wr, k₁.2.2.2]⟩ hF.out)) fun _ h => h
  -- The point.
  intro hg
  obtain ⟨hn0, hne⟩ := hsafe hg
  have hErep := E₃.rep
  rw [E₃.z] at hErep
  obtain hQa := Rep.eq_affine hC hErep
  obtain hD : (tmv C K.M.n base s₄ K.A.x, tmv C K.M.n base s₄ K.A.y, tmv C K.M.n base s₄ K.A.z,
      tmv C K.M.n base s₄ K.S.t5) =
      maddZF (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y) (tmv C K.M.n base s₃ K.A.z)
        (tmv C K.M.n base s₃ K.E.x) (tmv C K.M.n base s₃ K.E.y) (tmv C K.M.n base s₃ K.S.t5) := by
    refine Eq.trans ?_ t₄
    show (toM _ _ _, toM _ _ _, toM _ _ _, toM _ _ _) = _
    rw [I₄.val _ (by simp), I₄.val _ (by simp), I₄.val _ (by simp), I₄.val _ (by simp)]
  obtain hrepA : InvZ C (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y)
      (tmv C K.M.n base s₃ K.A.z) (tmv C K.M.n base s₃ K.S.t5) (zmul z P) := by
    rw [tA _ (by simp), tA _ (by simp), tA _ (by simp), tZ]; exact hI.rep hg
  obtain hQ0 : zmul z P ≠ .infinity := fun e => hn0 (by
    have := hO z 0 (by rw [e, zmul_zero']); simpa using this)
  obtain hne' : zmul z P ≠ zmul (hDig B K.w st (j - 1) i) P := fun e => hne (hO _ _ e)
  obtain hon : onCurve C (zmul (hDig B K.w st (j - 1) i) P) = true := hC.onCurve_zmul hP _
  rw [hQa] at hon hne'
  obtain h := InvZ.maddAny hC (hC.onCurve_zmul hP z) hon hrepA hQ0 hne'
  rw [← hD, ← hQa, hC.add_zmul hP] at h
  exact h

/-- The counter's word keeps its value where only slots of the comb but `D.x`, and
the temporary area, are written. -/
theorem rnd_keep {K : TCombCfg} {size : Nat} (hL : TCombLay K size) {base : Addr} (hsz : size ≤ 2 ^ 64)
    {W : List (Nat × Nat)} {m m' : Mem} (h : Unch base W m m')
    (hW : ∀ w ∈ W, (w.1 ∈ combSlots K.toComb ∧ w.1 ≠ K.rnd ∧ w.2 = 8 * K.M.n) ∨ w = (K.M.tmp, 8 * K.M.n)) :
    Mont.word m' base K.rnd = Mont.word m base K.rnd := by
  have hn1 := hL.n.1
  have hD : K.rnd ∈ combSlots K.toComb := by unfold TCombCfg.rnd; tcomb_mem
  have hle := hL.comb.lay.le K.rnd hD
  dsimp only [TCombCfg.toComb] at hle
  refine h.word (fun w hw => ?_) (by omega_using [hsz, hle, hn1])
  rcases hW w hw with ⟨h1, h2, h3⟩ | rfl
  · have := hL.comb.lay.apart _ _ hD h1 (Ne.symm h2)
    dsimp only [TCombCfg.toComb] at this
    rw [h3]; omega_using [this, hn1]
  · have := hL.comb.lay.tmp K.rnd hD
    dsimp only [TCombCfg.toComb] at this ⊢
    omega_using [this, hn1]

/-- The doubling in place (`dblHJI` where the curve's `a` is `-3`): `dblHJ_ok`'s
invariant, and the counter at `rnd` kept. -/
theorem dblHJIpl_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : HVals K C P nc st tbl) {s₀ : State} (hDb : HDblOk K C base s₀)
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hdA : K.dblA = false) {g : Prop} {j : Nat} {z : Int} {s : State}
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z j) :
    WP isa K.dblHJI.inline s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g (2 * z) j ∧
      Mont.word s'.mem base K.rnd = Mont.word s.mem base K.rnd := by
  have hn := hI.scr.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hP := hV.hamb.onP
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => hI.unch.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain hlt : ∀ x ∈ [K.S.t5, K.A.x, K.A.y, K.A.z, K.S.a, K.S.b3, K.S.a, K.S.a],
      wordsVal s.mem base x K.M.n < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hI.lt _ (by simp)
    · exact hI.lt _ (by simp)
    · exact hI.lt _ (by simp)
    · exact hI.lt _ (by simp)
    all_goals rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
  obtain hSl := rcbSlI K (Or.inr rfl)
  obtain I : Inv K.M base size C.p (· ∈ combSlots K.toComb)
      [K.S.t5, K.A.x, K.A.y, K.A.z, K.S.a, K.S.b3, K.S.a, K.S.a] (tmv C K.M.n base s) s :=
    ⟨hI.scr, hI.mod, fun x hx => hSl x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [rcbWI, rcbRI, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hx with h | h | h | h | h | h | h | h <;> simp [h]), hlt, fun _ _ => rfl⟩
  show WP isa (if K.dblA then K.dblHJ else fprogB K.M (dblZ K.S K.A K.AZ K.A)).inline s _
  simp only [hdA, Bool.false_eq_true, ↓reduceIte]
  refine WP.mono_syms (dblZPl_ok (x := K.A.x) (y := K.A.y) hL.comb.lay hV.unit (rcbApartI_Z hL (Or.inr rfl)) hSl I
    (fun _ h => h)) fun s₄ ⟨P₄, I₄, t₄⟩ sy₄ => ?_
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hr₄ : Mont.word s₄.mem base K.rnd = Mont.word s.mem base K.rnd :=
    rnd_keep hL (by omega_using [hn]) P₄.unch fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
        refine Or.inl ⟨?_, ?_, rfl⟩
        · simp only [rcbWI, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tcomb_mem
        · simp only [rcbWI, List.mem_cons, List.not_mem_nil, or_false] at hy
          unfold TCombCfg.rnd
          rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> nd_ne hnd
      · exact Or.inr (List.mem_singleton.mp hw)
  refine ⟨HInvJ.of_inPlace (B := B) (T := T) hL I₄.scr (by rw [P₄.gpr _ (rbx_not_clob _)]; exact hI.rbx)
    (hI.keep.trans ((⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s s₄).mono clob_powClob)) hI.unch
    (progKeep_combWI P₄) hI.mod (fun x hx => I₄.lt x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h | h <;> simp [h])) (fun hg => ?_) hI.bits hI.tbl
    (by rw [sy₄]; exact hI.syms) ⟨P₄.rd, P₄.wr⟩ hF.out, hr₄⟩
  obtain hD : (tmv C K.M.n base s₄ K.A.x, tmv C K.M.n base s₄ K.A.y, tmv C K.M.n base s₄ K.A.z,
      tmv C K.M.n base s₄ K.S.t5) =
      dblZF (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
        (tmv C K.M.n base s K.S.t5) := by
    refine Eq.trans ?_ t₄
    show (toM _ _ _, toM _ _ _, toM _ _ _, toM _ _ _) = _
    rw [I₄.val _ (by simp), I₄.val _ (by simp), I₄.val _ (by simp), I₄.val _ (by simp)]
  obtain h := InvZ.dbl hC (hDb.1 hdA) (hC.onCurve_zmul hP z) (hI.rep hg)
  rw [← hD] at h
  rwa [hC.add_zmul hP, ← Int.two_mul] at h

/-- `dblHJ_ok` for the doubling in place where the curve's `a` is `-3` (`dblHJI`). -/
theorem dblHJI_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : HVals K C P nc st tbl) {s₀ : State} (hDb : HDblOk K C base s₀)
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {g : Prop} {j : Nat} {z : Int} {s : State}
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z j) :
    WP isa K.dblHJI.inline s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g (2 * z) j := by
  cases hdA : K.dblA
  · exact WP.mono (dblHJIpl_ok hL hC hV hDb hF hdA hI) fun _ h => h.1
  · show WP isa (if K.dblA then K.dblHJ else fprogB K.M (dblZ K.S K.A K.AZ K.A)).inline s _
    simp only [hdA, ↓reduceIte]
    exact dblHJ_ok hL hC hV hDb hF hI

/-- `roundLoopJ_ok` for the steps in place. -/
theorem roundLoopJI_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {g : Prop} (hsafe : HSafeZ C B K.w st nc g) {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ nc)
    (htop : n < nc ∨ i + 1 < st) {s : State}
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
      (2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i n) n) :
    WP isa (.loop (K.stepHJI st i).inline .ne) s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (2 * hHi B K.w st nc (i + 1) + hRound B K.w st nc i) 0 :=
  countLoop_ok (Inv := fun j s => HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
      (2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i j) j) (n := n)
    (fun j s h1 h2 I => WP.mono (stepHJI_ok hL hC hO hV hpn hF hJ hws hi h10 h1 (Nat.le_trans h2 hnn)
      (fun hg => hsafe hg i hi j h1 (Nat.le_trans h2 hnn) (by omega_using [h2, htop])) I) fun s' ⟨I', z'⟩ => by
        refine ⟨?_, z'⟩
        have e : 2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i j + hDig B K.w st (j - 1) i =
            2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i (j - 1) := by
          rw [hPartT_step h1 (Nat.le_trans h2 hnn)]; omega_using []
        rw [e] at I'; exact I')
    (fun s I => by rw [hPartT_zero] at I; exact I) hn1 hI

/-- `roundsHJ_ok` for the rounds in place (`roundsHJI`). -/
theorem roundsHJI_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hDb : HDblOk K C base s₀)
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (h10 : K.M.n ≤ 10) (hnc1 : 1 ≤ nc) (hnc31 : nc < 2 ^ 31)
    {g : Prop} (hsafe : HSafeZ C B K.w st nc g) :
    ∀ i, i < st → ∀ {j : Nat} {s : State},
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g (hHi B K.w st nc i) j →
      WP isa (K.roundsHJI st i).inline s fun s' => ∃ j',
        HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g (hHi B K.w st nc 0) j'
  | 0, _, j, s, hI => WP.block_nil ⟨j, hI⟩
  | i + 1, hi, j, s, hI => by
    obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hi])
    show WP isa (.seq K.dblHJI.inline (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st)))])
      (.seq (.loop (K.stepHJI st i).inline .ne) (K.roundsHJI st i).inline))) s _
    rw [hJd]
    refine WP.seq (WP.mono (dblHJI_ok hL hC hV hDb hF hI) fun s₁ I₁ => ?_)
    refine WP.seq (WP.mono (I₁.movRbx hnc31) fun s₂ I₂ => ?_)
    obtain I₂' : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s₂ g
        (2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i nc) nc := by
      rw [hPartT_top, Int.add_zero]; exact I₂
    refine WP.seq (WP.mono (roundLoopJI_ok hL hC hO hV hpn hF hJ hws (by omega_using [hi]) h10 hsafe
      hnc1 (Nat.le_refl _) (Or.inr hi) I₂') fun s₃ I₃ => ?_)
    rw [show 2 * hHi B K.w st nc (i + 1) + hRound B K.w st nc i = hHi B K.w st nc i by
      rw [hHi_step (r := i) (by omega_using [hi])]; omega_using []] at I₃
    exact roundsHJI_ok hL hC hO hV hpn hDb hF hJ hws h10 hnc1 hnc31 hsafe i (by omega_using [hi]) I₃

/-! ## The rounds in one loop

Where the doubling is in place, `combHJ` runs every round by one loop
(`roundsLoop`): the counter `r` in `D`'s first word (`rnd`) from `st` down, round
`r - 1`'s digits read from `rcx = w st c + r` at `bits - 1` (`hdigitR_ok`,
`hsignMaskR_ok`: `hdigitTail_ok`, `hsignTail_ok` after the index). -/

theorem hdigitR_eq (K : TCombCfg) (st : Nat) :
    K.hdigitR st = (winIndex (K.w * st) ++ [.alu .add .rcx (.mem (sc K.rnd))]) ++ hdigitTail K st (K.bits - 1) := by
  simp only [TCombCfg.hdigitR, TCombCfg.winIndexR, hdigitTail, List.append_assoc]

theorem hsignMaskR_eq (K : TCombCfg) (st : Nat) :
    K.hsignMaskR st = (winIndex (K.w * st) ++ [.alu .add .rcx (.mem (sc K.rnd))]) ++ hsignTail K st (K.bits - 1) :=
  rfl

/-- `hdigit_ok` for round `i`, from the counter `i + 1` at `rnd`. -/
theorem hdigitR_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 1 ≤ K.w) (hw : K.w < 9) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size) (hb1 : 1 ≤ K.bits) (hrl : K.rnd + 8 ≤ size)
    (hx : s.gpr .rbx = BitVec.ofNat 64 c) (hr : Mont.word s.mem base K.rnd = BitVec.ofNat 64 (i + 1))
    (hbits : ∀ q < N, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hdigitR st)) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧
      t.gpr .r8 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Keeps [.rax, .rcx, .rdx, .r8] s t := by
  have hn := hs.nowrap
  have hc64 : c < 2 ^ 64 := by
    have h1 : 1 ≤ K.w * st := Nat.mul_pos (by omega_arith) (by omega_arith)
    have : c ≤ K.w * st * c := Nat.le_mul_of_pos_left c h1
    omega_arith
  rw [hdigitR_eq, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (winIndex_ok s hws hc64 hx) fun a ⟨a1, ka⟩ => ?_
  have ha := hs.of_keeps ka (by decide)
  refine WP.mono (addRcxMem_ok (r := i + 1) ha hrl a1 (by rw [ka.2.1]; exact hr)) fun b ⟨b1, kb⟩ => ?_
  refine WP.mono (hdigitTail_ok K (ha.of_keeps kb (by decide)) hw1 hw hi hc hN b1 (by omega_arith)
    (fun q hq => by rw [kb.2.1, ka.2.1]; exact hbits q hq)) fun t ⟨t1, t2, kt⟩ => ⟨t1, t2, ?_⟩
  exact ((ka.mono fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h]).trans
    (kb.mono fun r hr => by simp only [List.mem_singleton] at hr; simp [hr])).trans
    (kt.mono fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h])

/-- `hsignMask_ok` for round `i`, from the counter `i + 1` at `rnd`. -/
theorem hsignMaskR_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 1 ≤ K.w) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size) (hb1 : 1 ≤ K.bits) (hrl : K.rnd + 8 ≤ size)
    (hx : s.gpr .rbx = BitVec.ofNat 64 c) (hr : Mont.word s.mem base K.rnd = BitVec.ofNat 64 (i + 1))
    (hbits : ∀ q < N, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hsignMaskR st)) s fun t =>
      t.gpr .rcx = bmask (!hTop B K.w st c i) ∧ Keeps [.rax, .rcx, .rdx] s t := by
  have hn := hs.nowrap
  have hc64 : c < 2 ^ 64 := by
    have h1 : 1 ≤ K.w * st := Nat.mul_pos (by omega_arith) (by omega_arith)
    have : c ≤ K.w * st * c := Nat.le_mul_of_pos_left c h1
    omega_arith
  rw [hsignMaskR_eq, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (winIndex_ok s hws hc64 hx) fun a ⟨a1, ka⟩ => ?_
  have ha := hs.of_keeps ka (by decide)
  refine WP.mono (addRcxMem_ok (r := i + 1) ha hrl a1 (by rw [ka.2.1]; exact hr)) fun b ⟨b1, kb⟩ => ?_
  refine WP.mono (hsignTail_ok K (ha.of_keeps kb (by decide)) hw1 hi hc hN b1 (by omega_arith)
    (fun q hq => by rw [kb.2.1, ka.2.1]; exact hbits q hq)) fun t ⟨t1, kt⟩ => ⟨t1, ?_⟩
  exact (ka.trans (kb.mono fun r hr => by simp only [List.mem_singleton] at hr; simp [hr])).trans
    (kt.mono fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h])

/-- `hentry_ok` for round `i`, from the counter `i + 1` at `rnd`. -/
theorem hentryR_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i c : Nat} {T : Addr}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : c < nc) (hx : s.gpr .rbx = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) (h10 : K.M.n ≤ 10)
    (hb1 : 1 ≤ K.bits) (hr : Mont.word s.mem base K.rnd = BitVec.ofNat 64 (i + 1)) :
    WP isa (.block (K.hdigitR st)) s fun s₁ => WP isa K.selectL s₁ fun s₂ =>
      WP isa (.block (K.hnegYR st)) s₂ (HEntryPost K C base size (zmul (hDig B K.w st c i) P) s) := by
  have hn := hs.nowrap
  have hw := hL.w
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbits' := hL.bits
  obtain hwi : K.w * st * c + K.w * st ≤ K.w * K.J := by
    have := Nat.mul_le_mul_left (K.w * st) (show c + 1 ≤ nc from hc)
    rw [Nat.mul_add_one] at this
    rw [hJ, ← Nat.mul_assoc]; exact this
  have hn1 := hL.n.1
  obtain hrl : K.rnd + 8 ≤ size := by
    have := hL.comb.lay.le K.rnd (by unfold TCombCfg.rnd; tcomb_mem)
    dsimp only [TCombCfg.toComb] at this; omega_using [this, hn1]
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  exact hentrySel_okG hL hC hV.toR hpn hs hM hi hc hx hbits hz hT hTM (SelectOk.at (selectL_ok K h10))
    (hdigitR_ok K hs hw.1 hw.2 hws hi hwi (by omega_using [hzw, hbits']) hb1 hrl hx hr hbits)
    fun ht hxt hbt hU => hsignMaskR_ok K ht hw.1 hws hi hwi (by omega_using [hzw, hbits']) hb1 hrl hxt
      (by
        rw [rnd_keep hL (by omega_using [hn]) hU fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          unfold TCombCfg.rnd
          rcases hw with rfl | rfl | rfl | rfl | rfl
          all_goals first | exact Or.inr rfl | exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩]
        exact hr) hbt

/-- `stepHJI_ok` for the step of the round the counter at `rnd` names (`stepHJR`), which keeps it. -/
theorem stepHJR_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10) (hb1 : 1 ≤ K.bits)
    {g : Prop} {j : Nat} {z : Int} {s : State} (hj : 1 ≤ j) (hjn : j ≤ nc)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B K.w st (j - 1) i))
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z j)
    (hr : Mont.word s.mem base K.rnd = BitVec.ofNat 64 (i + 1)) :
    WP isa (K.stepHJR st).inline s fun s' =>
      (HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (z + hDig B K.w st (j - 1) i) (j - 1) ∧ s'.zf = some (decide (j - 1 = 0))) ∧
      Mont.word s'.mem base K.rnd = BitVec.ofNat 64 (i + 1) := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hP := hV.hamb.onP
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hnc64 : nc < 2 ^ 64 := by
    have := hL.comb.J; rw [TCombCfg.toComb_J, hJ] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  show WP isa (.seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigitR st)) (.seq K.selectL (.seq (.block (K.hnegYR st))
    (.seq (fprogB K.M (maddZ K.S K.A K.EZ K.A)).inline (.block [.alu .test .rbx (.reg .rbx)]))))) s _
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (decRbx_ok s hj (by omega_using [hjn, hnc64]) hI.rbx) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hI.scr.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hM₁ : ModOkW K.M size C.p s₁.mem base := by rw [hm₁]; exact hI.mod
  obtain hbits₁ : ∀ q < K.w * K.J, s₁.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hI.bits t ht
  obtain hz : wordsVal s₁.mem base K.zero K.M.n = 0 := by
    rw [hm₁, hI.unch.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hF.zero]
  obtain hT : s₁.syms K.tsym = T := by rw [sy₁, hI.syms]; exact hF.tsym
  obtain hTM : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hI.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentryR_ok hL hC hV hpn hs₁ hM₁ hJ hws hi (c := j - 1) (by omega_using [hjn, hj]) b₁ hbits₁ hz
      hT hTM h10 hb1 (by rw [hm₁]; exact hr))
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => WP.seq (WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_))
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := by
    rw [← hm₁]; exact E₃.unch.mono hEW
  obtain hmoW := tcombW_mo hL hI.mod
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base :=
    hI.mod.unch U₁₃ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by rw [← hm₁]; exact hL.comb.wordsVal_entry hsz E₃.unch x hx
  obtain hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hr₃ : Mont.word s₃.mem base K.rnd = BitVec.ofNat 64 (i + 1) := by
    rw [rnd_keep hL hsz E₃.unch fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      unfold TCombCfg.rnd
      rcases hw with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact Or.inr rfl | exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩, hm₁]
    exact hr
  obtain hZx : wordsVal s₃.mem base K.S.t5 K.M.n = wordsVal s.mem base K.S.t5 K.M.n := by
    rw [← hm₁]
    refine wv_keep hL hsz E₃.unch (by tcomb_mem) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inr rfl | exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
  obtain U₃ : Unch base (tcombW K) s₀.mem s₃.mem :=
    (hI.unch.trans U₁₃).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s₃.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => U₃.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain tA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
  obtain tZ : tmv C K.M.n base s₃ K.S.t5 = tmv C K.M.n base s K.S.t5 := by
    show toM _ _ _ = toM _ _ _; rw [hZx]
  obtain hlt₃ : ∀ x ∈ [K.S.t5, K.A.x, K.A.y, K.A.z, K.S.a, K.S.b3, K.E.x, K.E.y],
      wordsVal s₃.mem base x K.M.n < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hZx]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · exact E₃.lt _ (by simp)
    · exact E₃.lt _ (by simp)
  obtain hSl := rcbSlI K (Or.inl rfl)
  obtain I₃ : Inv K.M base size C.p (· ∈ combSlots K.toComb)
      [K.S.t5, K.A.x, K.A.y, K.A.z, K.S.a, K.S.b3, K.E.x, K.E.y] (tmv C K.M.n base s₃) s₃ :=
    ⟨E₃.scr, hM₃, fun x hx => hSl x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [rcbWI, rcbRI, TCombCfg.EZ, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false]
      rcases hx with h | h | h | h | h | h | h | h <;> simp [h]), hlt₃, fun _ _ => rfl⟩
  refine WP.seq (WP.mono_syms (maddZPl_ok (x := K.E.x) (y := K.E.y) hL.comb.lay hV.unit (rcbApartI_Z hL (Or.inl rfl))
      hSl I₃ (fun _ h => h))
    fun s₄ ⟨P₄, I₄, t₄⟩ sy₄ => ?_)
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  have hs₄ := I₄.scr
  obtain hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 (j - 1) := by
    rw [P₄.gpr _ (rbx_not_clob _), E₃.keep.gpr _ (rbx_not_clob _), b₁]
  obtain U₄ : Unch base (combW K.toComb) s₃.mem s₄.mem := progKeep_combWI P₄
  obtain hr₄ : Mont.word s₄.mem base K.rnd = BitVec.ofNat 64 (i + 1) := by
    rw [rnd_keep hL hsz P₄.unch fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
        refine Or.inl ⟨?_, ?_, rfl⟩
        · simp only [rcbWI, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tcomb_mem
        · simp only [rcbWI, List.mem_cons, List.not_mem_nil, or_false] at hy
          unfold TCombCfg.rnd
          rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> nd_ne hnd
      · exact Or.inr (List.mem_singleton.mp hw)]
    exact hr₃
  obtain c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
  obtain c₃ : KeepRegs (powClob K.M.n) s₁ s₃ := E₃.keep.mono clob_powClob
  obtain c₄ : KeepRegs (powClob K.M.n) s₃ s₄ :=
    (⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s₃ s₄).mono clob_powClob
  refine WP.mono (WP.and (HInvJ.test (by omega_using [hjn, hnc64])
    (HInvJ.of_inPlace (B := B) (T := T) (z' := z + hDig B K.w st (j - 1) i) hL hs₄ hb₄
      (hI.keep.trans (c₁.trans (c₃.trans c₄))) hI.unch
      ((U₁₃.trans U₄).mono fun w hw => by simp only [List.mem_append] at hw; rcases hw with h | h <;> exact h)
      hI.mod (fun x hx => I₄.lt x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h | h | h | h <;> simp [h])) ?_ hI.bits hI.tbl
      (by rw [sy₄, sy₃, sy₂, sy₂', sy₁]; exact hI.syms)
      ⟨by rw [P₄.rd, E₃.keep.rd, k₁.2.2.1], by rw [P₄.wr, E₃.keep.wr, k₁.2.2.2]⟩ hF.out))
    (testRbx_ok s₄ (by omega_using [hjn, hnc64]) hb₄)) fun t ⟨h, _, k⟩ => ⟨h, by rw [k.2.1]; exact hr₄⟩
  -- The point.
  intro hg
  obtain ⟨hn0, hne⟩ := hsafe hg
  have hErep := E₃.rep
  rw [E₃.z] at hErep
  obtain hQa := Rep.eq_affine hC hErep
  obtain hD : (tmv C K.M.n base s₄ K.A.x, tmv C K.M.n base s₄ K.A.y, tmv C K.M.n base s₄ K.A.z,
      tmv C K.M.n base s₄ K.S.t5) =
      maddZF (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y) (tmv C K.M.n base s₃ K.A.z)
        (tmv C K.M.n base s₃ K.E.x) (tmv C K.M.n base s₃ K.E.y) (tmv C K.M.n base s₃ K.S.t5) := by
    refine Eq.trans ?_ t₄
    show (toM _ _ _, toM _ _ _, toM _ _ _, toM _ _ _) = _
    rw [I₄.val _ (by simp), I₄.val _ (by simp), I₄.val _ (by simp), I₄.val _ (by simp)]
  obtain hrepA : InvZ C (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y)
      (tmv C K.M.n base s₃ K.A.z) (tmv C K.M.n base s₃ K.S.t5) (zmul z P) := by
    rw [tA _ (by simp), tA _ (by simp), tA _ (by simp), tZ]; exact hI.rep hg
  obtain hQ0 : zmul z P ≠ .infinity := fun e => hn0 (by
    have := hO z 0 (by rw [e, zmul_zero']); simpa using this)
  obtain hne' : zmul z P ≠ zmul (hDig B K.w st (j - 1) i) P := fun e => hne (hO _ _ e)
  obtain hon : onCurve C (zmul (hDig B K.w st (j - 1) i) P) = true := hC.onCurve_zmul hP _
  rw [hQa] at hon hne'
  obtain h := InvZ.maddAny hC (hC.onCurve_zmul hP z) hon hrepA hQ0 hne'
  rw [← hD, ← hQa, hC.add_zmul hP] at h
  exact h

/-- `roundLoopJI_ok` for the round the counter at `rnd` names. -/
theorem roundLoopJR_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10) (hb1 : 1 ≤ K.bits)
    {g : Prop} (hsafe : HSafeZ C B K.w st nc g) {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ nc)
    (htop : n < nc ∨ i + 1 < st) {s : State}
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
      (2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i n) n)
    (hr : Mont.word s.mem base K.rnd = BitVec.ofNat 64 (i + 1)) :
    WP isa (.loop (K.stepHJR st).inline .ne) s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (2 * hHi B K.w st nc (i + 1) + hRound B K.w st nc i) 0 ∧
      Mont.word s'.mem base K.rnd = BitVec.ofNat 64 (i + 1) :=
  countLoop_ok (Inv := fun j s => HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
      (2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i j) j ∧
      Mont.word s.mem base K.rnd = BitVec.ofNat 64 (i + 1)) (n := n)
    (fun j s h1 h2 ⟨I, r⟩ => WP.mono (stepHJR_ok hL hC hO hV hpn hF hJ hws hi h10 hb1 h1 (Nat.le_trans h2 hnn)
      (fun hg => hsafe hg i hi j h1 (Nat.le_trans h2 hnn) (by omega_using [h2, htop])) I r)
      fun s' ⟨⟨I', z'⟩, r'⟩ => by
        refine ⟨⟨?_, r'⟩, z'⟩
        have e : 2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i j + hDig B K.w st (j - 1) i =
            2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i (j - 1) := by
          rw [hPartT_step h1 (Nat.le_trans h2 hnn)]; omega_using []
        rw [e] at I'; exact I')
    (fun s ⟨I, r⟩ => by rw [hPartT_zero] at I; exact ⟨I, r⟩) hn1 ⟨hI, hr⟩

/-- `[rnd] = r` (`mov eax, r` and a store). -/
theorem setRnd_ok (K : TCombCfg) {s : State} {base : Addr} {size r : Nat} (hs : Scr s base size)
    (hrl : K.rnd + 8 ≤ size) (hr : r < 2 ^ 31) :
    WP isa (.block [.mov32 .rax (.imm (BitVec.ofNat 32 r)), .store (sc K.rnd) .rax]) s fun t =>
      t.mem = s.mem.writeW (off base K.rnd) (BitVec.ofNat 64 r) ∧ KeepRegs [.rax] s t := by
  apply WP.of_runBlock
  set_option linter.unusedSimpArgs false in
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some, State.setReg32,
    State.store64, ea_sc, RegUpd.gpr_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mem_setReg,
    reduceCtorEq, ite_true, ite_false, hs.rdi, st_sc hs hrl, Option.some.injEq, exists_eq_left']
  refine ⟨by rw [imm32_eq hr], ⟨fun r' hr' => ?_, rfl, rfl⟩⟩
  simp only [List.mem_singleton] at hr'
  simp only [RegUpd.gpr_setReg, hr', ite_false]

/-- `[rnd] -= 1`, through `rax`: `ZF` for the counter's new value zero. -/
theorem decRnd_ok (K : TCombCfg) {s : State} {base : Addr} {size r : Nat} (hs : Scr s base size)
    (hrl : K.rnd + 8 ≤ size) (hr1 : 1 ≤ r) (hr64 : r < 2 ^ 64) (hr : Mont.word s.mem base K.rnd = BitVec.ofNat 64 r) :
    WP isa (.block [.mov .rax (.mem (sc K.rnd)), .alu .sub .rax (.imm 1), .store (sc K.rnd) .rax]) s fun t =>
      t.mem = s.mem.writeW (off base K.rnd) (BitVec.ofNat 64 (r - 1)) ∧ t.zf = some (decide (r - 1 = 0)) ∧
      KeepRegs [.rax] s t := by
  apply WP.of_runBlock
  set_option linter.unusedSimpArgs false in
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.map_some,
    Option.bind_some, State.load64, State.store64, ea_sc, hs.rdi, ld_sc hs hrl, st_sc hs hrl, ite_true,
    RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mem_setReg,
    RegUpd.rd_arithFlags, RegUpd.wr_arithFlags, RegUpd.mem_arithFlags, RegUpd.zf_setReg, RegUpd.zf_arithFlags,
    reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left']
  have e : Mem.readW s.mem (off base K.rnd) 64 = BitVec.ofNat 64 r := hr
  have e1 : (BitVec.ofNat 64 r - (1 : BitVec 32).signExtend 64) = BitVec.ofNat 64 (r - 1) := by
    rw [show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 by decide]
    exact ofNat_sub_one hr1 hr64
  refine ⟨by rw [e, e1], ?_, ⟨fun r' hr' => ?_, rfl, rfl⟩⟩
  · rw [e, e1, ofNat_beq_zero (by omega_using [hr64])]
  · simp only [List.mem_singleton] at hr'
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr', ite_false]

/-- `test` of the counter, through `rax`: `ZF` for it zero. -/
theorem testRnd_ok (K : TCombCfg) {s : State} {base : Addr} {size r : Nat} (hs : Scr s base size)
    (hrl : K.rnd + 8 ≤ size) (hr64 : r < 2 ^ 64) (hr : Mont.word s.mem base K.rnd = BitVec.ofNat 64 r) :
    WP isa (.block [.mov .rax (.mem (sc K.rnd)), .alu .test .rax (.reg .rax)]) s fun t =>
      t.zf = some (decide (r = 0)) ∧ Keeps [.rax] s t := by
  apply WP.of_runBlock
  set_option linter.unusedSimpArgs false in
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.map_some,
    Option.bind_some, State.load64, ea_sc, hs.rdi, ld_sc hs hrl, ite_true,
    RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mem_setReg,
    RegUpd.rd_arithFlags, RegUpd.wr_arithFlags, RegUpd.mem_arithFlags, RegUpd.zf_arithFlags,
    reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left', BitVec.and_self]
  have e : Mem.readW s.mem (off base K.rnd) 64 = BitVec.ofNat 64 r := hr
  refine ⟨by rw [e, ofNat_beq_zero hr64], fun r' hr' => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hr'
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr', ite_false]

/-- The invariant through a write of the counter's slot (and `rax`). -/
theorem HInvJ.writeRnd {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s t : State} {g : Prop} {z : Int} {j : Nat} (hL : TCombLay K size)
    (hI : HInvJ K C base size B T ws P s₀ s g z j) {v : BitVec 64}
    (hm : t.mem = s.mem.writeW (off base K.rnd) v) (hk : KeepRegs [.rax] s t) (hsy : t.syms = s.syms)
    (hout : ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    HInvJ K C base size B T ws P s₀ t g z j := by
  have hn := hI.scr.nowrap
  have hn1 := hL.n.1
  have hD : K.rnd ∈ combSlots K.toComb := by unfold TCombCfg.rnd; tcomb_mem
  have hle := hL.comb.lay.le K.rnd hD
  dsimp only [TCombCfg.toComb] at hle
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  have O : Outside base K.rnd 8 s.mem t.mem := by rw [hm]; exact writeW_outside _ _ _ (by omega_using [hn, hle, hn1])
  have U : Unch base (combW K.toComb) s.mem t.mem := fun x hx => O x (by
    have := hx (K.D.x, 8 * K.M.n) (by simp [combW, combWs, rcbW, TCombCfg.toComb])
    unfold TCombCfg.rnd; dsimp only at this; omega_using [this, hn1])
  have hA : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.S.t5], wordsVal t.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have hsl : x ∈ combSlots K.toComb := by rcases hx with rfl | rfl | rfl | rfl <;> tcomb_mem
    have hne : x ≠ K.rnd := by unfold TCombCfg.rnd; rcases hx with rfl | rfl | rfl | rfl <;> nd_ne hnd
    have := hL.comb.lay.apart _ _ hsl hD hne
    dsimp only [TCombCfg.toComb] at this
    exact O.wordsVal (by omega_using [this, hn1]) (by
      have := hL.comb.lay.le x hsl; dsimp only [TCombCfg.toComb] at this; omega_using [hn, this])
  have e : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.S.t5], tmv C K.M.n base t x = tmv C K.M.n base s x := fun x hx => by
    show toM _ _ _ = toM _ _ _; rw [hA x hx]
  refine HInvJ.of_inPlace hL (hI.scr.of_keepRegs hk (by decide)) (by rw [hk.gpr _ (by decide)]; exact hI.rbx)
    (hI.keep.trans (hk.mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; simp [powClob, clob])) hI.unch U hI.mod
    (fun x hx => by rw [hA x hx]; exact hI.lt x hx) (fun hg => ?_) hI.bits hI.tbl
    (by rw [hsy]; exact hI.syms) ⟨hk.rd, hk.wr⟩ hout
  rw [e _ (by simp), e _ (by simp), e _ (by simp), e _ (by simp)]; exact hI.rep hg


/-- The invariant through code that changes only `rax` and the flags. -/
theorem HInvJ.keepsRax {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s t : State} {g : Prop} {z : Int} {j : Nat} (hL : TCombLay K size)
    (hI : HInvJ K C base size B T ws P s₀ s g z j) (hk : Keeps [.rax] s t) (hsy : t.syms = s.syms)
    (hout : ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    HInvJ K C base size B T ws P s₀ t g z j := by
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [hk.2.1]
  refine HInvJ.of_inPlace hL (hI.scr.of_keeps hk (by decide)) (by rw [hk.1 _ (by decide)]; exact hI.rbx)
    (hI.keep.trans ((Keeps.regs hk).mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; simp [powClob, clob])) hI.unch
    (fun x _ => by rw [hk.2.1]) hI.mod
    (fun x hx => by rw [hk.2.1]; exact hI.lt x hx) (fun hg => ?_) hI.bits hI.tbl
    (by rw [hsy]; exact hI.syms) ⟨hk.2.2.1, hk.2.2.2⟩ hout
  rw [e, e, e, e]; exact hI.rep hg

/-- The rounds in one loop (`roundsLoop`, where the doubling is in place): from the
counter `j` at `rnd` and the sum of the rounds above round `j - 1` and its combs from
`n` up, `A = [hHi 0]P` where `g` holds. -/
theorem roundsLoop_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hDb : HDblOk K C base s₀)
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (h10 : K.M.n ≤ 10) (hnc1 : 1 ≤ nc) (hnc31 : nc < 2 ^ 31)
    (hb1 : 1 ≤ K.bits) (hdA : K.dblA = false) {g : Prop} (hsafe : HSafeZ C B K.w st nc g)
    {n : Nat} {s : State} (hst : st < 2 ^ 64) (hn1 : 1 ≤ n) (hnn : n ≤ nc) (htop : n < nc)
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
      (2 * hHi B K.w st nc st + hPartT B K.w st nc (st - 1) n) n)
    (hr : Mont.word s.mem base K.rnd = BitVec.ofNat 64 st) (hst1 : 1 ≤ st) :
    WP isa (K.roundsLoop st).inline s fun s' => ∃ j',
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g (hHi B K.w st nc 0) j' := by
  have hn1' := hL.n.1
  obtain hrl : K.rnd + 8 ≤ size := by
    have := hL.comb.lay.le K.rnd (by unfold TCombCfg.rnd; tcomb_mem)
    dsimp only [TCombCfg.toComb] at this; omega_using [this, hn1']
  obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hst1])
  show WP isa (.loop (.seq (.loop (K.stepHJR st).inline .ne)
    (.seq (.block [.mov .rax (.mem (sc K.rnd)), .alu .sub .rax (.imm 1), .store (sc K.rnd) .rax])
    (.seq (.ite .ne (.seq K.dblHJI.inline (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st)))])) (.block []))
    (.block [.mov .rax (.mem (sc K.rnd)), .alu .test .rax (.reg .rax)])))) .ne) s _
  rw [hJd]
  refine countLoop_ok (n := st) (Inv := fun j s =>
      (j = 0 ∧ ∃ j', HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
        (hHi B K.w st nc 0) j') ∨
      (1 ≤ j ∧ ∃ n, 1 ≤ n ∧ n ≤ nc ∧ (n < nc ∨ j < st) ∧
        HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
          (2 * hHi B K.w st nc j + hPartT B K.w st nc (j - 1) n) n ∧
        Mont.word s.mem base K.rnd = BitVec.ofNat 64 j))
    ?_ ?_ hst1 (Or.inr ⟨hst1, n, hn1, hnn, Or.inl htop, hI, hr⟩)
  rotate_left
  · intro s h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (by decide)
  intro j s h1 h2 hInv
  rcases hInv with ⟨rfl, _⟩ | ⟨_, n, hn1, hnn, htop, I, r⟩
  · exact absurd h1 (by decide)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega_using [h1]⟩
  rw [Nat.add_sub_cancel] at I ⊢
  refine WP.seq (WP.mono (roundLoopJR_ok hL hC hO hV hpn hF hJ hws (by omega_using [h2]) h10 hb1 hsafe hn1 hnn
    htop I r) fun s₁ ⟨I₁, r₁⟩ => ?_)
  rw [show 2 * hHi B K.w st nc (i + 1) + hRound B K.w st nc i = hHi B K.w st nc i by
    rw [hHi_step (r := i) (by omega_using [h2])]; omega_using []] at I₁
  refine WP.seq (WP.mono_syms (decRnd_ok K I₁.scr hrl (by omega_using []) (by omega_using [h2, hst]) r₁)
    fun s₂ ⟨m₂, z₂, k₂⟩ sy₂ => ?_)
  rw [Nat.add_sub_cancel] at m₂ z₂
  obtain I₂ := HInvJ.writeRnd hL I₁ m₂ k₂ sy₂ hF.out
  obtain r₂ : Mont.word s₂.mem base K.rnd = BitVec.ofNat 64 i := by rw [m₂]; exact word_writeW_self _ _ _ _
  refine WP.seq (WP.ite (!decide (i = 0)) (by show s₂.zf.map (!·) = _; rw [z₂]; rfl) (fun hb => ?_) (fun hb => ?_))
  · obtain hi0 : i ≠ 0 := by simpa using hb
    refine WP.seq (WP.mono (dblHJIpl_ok hL hC hV hDb hF hdA I₂)
      fun s₃ ⟨I₃, r₃⟩ => ?_)
    refine WP.mono_syms (WP.and (I₃.movRbx hnc31) (movRbx_ok s₃ hnc31)) fun s₄ ⟨I₄, _, k₄⟩ sy₄ => ?_
    refine WP.mono_syms (testRnd_ok K I₄.scr hrl (r := i) (by omega_using [h2, hst]) (by rw [k₄.2.1, r₃]; exact r₂))
      fun s₅ ⟨z₅, k₅⟩ sy₅ => ⟨Or.inr ⟨by omega_using [hi0], nc, hnc1, Nat.le_refl _, Or.inr (by omega_using [h2]), ?_,
        by rw [k₅.2.1, k₄.2.1, r₃]; exact r₂⟩, z₅⟩
    rw [hPartT_top, Int.add_zero]
    exact HInvJ.keepsRax hL I₄ k₅ sy₅ hF.out
  · obtain hi0 : i = 0 := by simpa using hb
    refine WP.block_nil (WP.mono_syms (testRnd_ok K I₂.scr hrl (r := i) (by omega_using [h2, hst]) r₂)
      fun s₅ ⟨z₅, k₅⟩ sy₅ => ⟨Or.inl ⟨hi0, 0, ?_⟩, z₅⟩)
    subst hi0
    exact HInvJ.keepsRax hL I₂ k₅ sy₅ hF.out

/-- `[hHi 0]P` into `A`, in projective coordinates where `g` holds, by the
signed comb with XYZZ additions (`combHJ`), from the bits of `B` at
`K.bits` (`w J` of them); only `powClob` and `tcombW` change. -/
theorem combHJ_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hDb : HDblOk K C base s)
    (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixedZ K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hkb : K.kbytes = K.w * K.J) (hws : K.w * st < 2 ^ 31) (h10 : K.M.n ≤ 10)
    (hst : 1 ≤ st) (hnc2 : 2 ≤ nc) (hnc31 : nc < 2 ^ 31) (hb1 : 1 ≤ K.bits) {g : Prop}
    (hsafe : HSafeZ C B K.w st nc g) :
    WP isa (K.combHJ st).inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHi B K.w st nc 0) P)) := by
  have hn := hs.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hst])
  show WP isa (.seq (.block ([.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st - 1)))] ++ K.hdigit st (st - 1)))
    (.seq K.selectL (.seq (.block (K.hnegY st (st - 1) ++ copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z))
    (.seq ((if K.dblA then .seq (.loop (K.stepHJI st (st - 1)) .ne) (K.roundsHJI st (st - 1))
      else .seq (.block [.mov32 .rax (.imm (BitVec.ofNat 32 st)), .store (sc K.rnd) .rax]) (K.roundsLoop st) :
        Prog isa)).inline
    (.seq (fprogB K.cold K.outOpsZ).inline (.block K.outFix)))))) s _
  rw [hJd]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (movRbx_ok s (v := nc - 1) (by omega_using [hnc31])) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hbits₁ : ∀ q < K.w * K.J, s₁.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hF.bits t (by rw [hkb]; exact ht)
  obtain hTM₁ : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hF.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentry_ok hL hC hV hpn hs₁ (by rw [hm₁]; exact hM) hJ hws (i := st - 1) (by omega_using [hst])
      (c := nc - 1) (by omega_using [hnc2]) b₁ hbits₁ (by rw [hm₁]; exact hF.zero) (by rw [sy₁]; exact hF.tsym)
      hTM₁ h10)
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => ?_)
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_
  refine WP.mono_syms (copyPt_ok E₃.scr (n := K.M.n) (o := K.A) (a := K.E) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₄' ⟨ex₄, ey₄, ez₄, k₄', O₄'⟩ sy₄' => ?_
  obtain hs₄' := E₃.scr.of_keepRegs k₄' (by decide)
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  refine WP.mono_syms (copy_ok K.M.n hs₄' (o := K.S.t5) (a := K.E.z) (hle _ (by tcomb_mem)) (hle _ (by tcomb_mem))
    (by have := hL.comb.lay.apart K.S.t5 K.E.z (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
        dsimp only [TCombCfg.toComb] at this; omega_using [this])) fun s₄ ⟨e₅, k₅, O₅⟩ sy₅ => ?_
  obtain hA5 : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.z], wordsVal s₄.mem base x K.M.n = wordsVal s₄'.mem base x K.M.n := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact wv_keep hL hsz O₅.unch (by tcomb_mem) fun w hw => by
        simp only [List.mem_singleton] at hw; subst hw; exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
  obtain ezE : wordsVal s₄'.mem base K.E.z K.M.n = wordsVal s₃.mem base K.E.z K.M.n :=
    wv_keep hL hsz O₄' (by tcomb_mem) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
  obtain k₄ : KeepRegs [.rax] s₃ s₄ := k₄'.trans k₅
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U : Unch base (combW K.toComb) s.mem s₄.mem := by
    rw [← hm₁]
    exact ((E₃.unch.mono hEW).trans (O₄'.mono (combSelW_A_sub (K := K.toComb)))).trans
      (O₅.unch.mono (W' := combW K.toComb) fun w hw => by
        simp only [List.mem_singleton] at hw; subst hw; simp [combW, combWs, rcbW, TCombCfg.toComb]) |>.mono
      fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · rcases List.mem_append.mp h with h | h <;> exact h
        · exact h
  obtain hmoW := tcombW_mo hL hM
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  obtain hs₄ := hs₄'.of_keepRegs k₅ (by decide)
  obtain I₄ : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s s₄ g
      (2 * hHi B K.w st nc (st - 1 + 1) + hPartT B K.w st nc (st - 1) (nc - 1)) (nc - 1) := by
    rw [Nat.sub_add_cancel hst, hHi_top, Int.mul_zero, Int.zero_add,
      hPartT_step (by omega_using [hnc2]) (Nat.le_refl _), hPartT_top, Int.add_zero]
    refine ⟨hs₄, by rw [k₄.gpr _ (by decide), E₃.keep.gpr _ (rbx_not_clob _), b₁], ?_,
      (Unch.mono U fun w hw => List.mem_append_left _ hw), hM.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn,
      fun x hx => ?_, fun _ => ?_, fun t ht => ?_, ?_, by rw [sy₅, sy₄', sy₃, sy₂, sy₂', sy₁]⟩
    · have c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
      exact c₁.trans ((E₃.keep.mono clob_powClob).trans (k₄.mono fun r hr => clob_powClob _ (by
        simp only [List.mem_singleton] at hr; subst hr; simp [clob])))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hA5 _ (by simp), ex₄]; exact E₃.lt _ (by simp)
      · rw [hA5 _ (by simp), ey₄]; exact E₃.lt _ (by simp)
      · rw [hA5 _ (by simp), ez₄]; exact E₃.lt _ (by simp)
      · rw [e₅, ezE]; exact E₃.lt _ (by simp)
    · have e : ∀ {x y : Nat}, wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base y K.M.n →
          tmv C K.M.n base s₄ x = tmv C K.M.n base s₃ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
      rw [e (by rw [hA5 _ (by simp), ex₄]), e (by rw [hA5 _ (by simp), ey₄]), e (by rw [hA5 _ (by simp), ez₄]),
        e (by rw [e₅, ezE]), E₃.z]
      have r := E₃.rep
      rw [E₃.z] at r
      exact InvZ.of_rep1 r
    · rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
      exact hF.bits t (by rw [hkb]; exact ht)
    · exact TblMem.of_unch hF.tbl (by rw [k₄.rd, k₄.wr, E₃.keep.rd, E₃.keep.wr, k₁.2.2.1, k₁.2.2.2]) U
        (fun w hw => tcombW_size hL hM w (List.mem_append_left _ hw)) hF.out
  refine WP.seq ?_
  cases hdA : K.dblA
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hn1 := hL.n.1
    obtain hrl : K.rnd + 8 ≤ size := by
      have := hL.comb.lay.le K.rnd (by unfold TCombCfg.rnd; tcomb_mem)
      dsimp only [TCombCfg.toComb] at this; omega_using [this, hn1]
    obtain hst31 : st < 2 ^ 31 := by
      have : st ≤ K.w * st := Nat.le_mul_of_pos_left st (by have := hL.w.1; omega_using [this])
      omega_using [this, hws]
    show WP isa (.seq (.block [.mov32 .rax (.imm (BitVec.ofNat 32 st)), .store (sc K.rnd) .rax])
      (K.roundsLoop st).inline) s₄ _
    refine WP.seq (WP.mono_syms (setRnd_ok K hs₄ hrl hst31) fun s₅ ⟨m₅, k₅⟩ sy₅ => ?_)
    obtain I₅ := HInvJ.writeRnd hL I₄ m₅ k₅ sy₅ hF.out
    rw [Nat.sub_add_cancel hst] at I₅
    refine WP.mono (roundsLoop_ok hL hC hO hV hpn hDb hF hJ hws h10 (by omega_using [hnc2]) hnc31 hb1 hdA hsafe
      (by omega_using [hst31]) (by omega_using [hnc2]) (by omega_using []) (by omega_using [hnc2]) I₅
      (by rw [m₅]; exact word_writeW_self _ _ _ _) hst) fun s₆ ⟨_, I₆⟩ => ?_
    exact outZ_ok hL hC hV.unit hV.one_lt hV.one hpn hs hM hF.zero ⟨I₆.scr, I₆.keep, I₆.unch, I₆.lt, I₆.rep⟩
  · simp only [↓reduceIte]
    refine WP.seq (WP.mono (roundLoopJI_ok hL hC hO hV hpn hF hJ hws (by omega_using [hst]) h10 hsafe
      (by omega_using [hnc2]) (by omega_using []) (Or.inl (by omega_using [hnc2])) I₄) fun s₅ I₅ => ?_)
    rw [show 2 * hHi B K.w st nc (st - 1 + 1) + hRound B K.w st nc (st - 1) = hHi B K.w st nc (st - 1) by
      rw [hHi_step (r := st - 1) (by omega_using [hst])]; omega_using []] at I₅
    refine WP.mono (roundsHJI_ok hL hC hO hV hpn hDb hF hJ hws h10 (by omega_using [hnc2]) hnc31 hsafe
      (st - 1) (by omega_using [hst]) I₅) fun s₆ ⟨_, I₆⟩ => ?_
    exact outZ_ok hL hC hV.unit hV.one_lt hV.one hpn hs hM hF.zero ⟨I₆.scr, I₆.keep, I₆.unch, I₆.lt, I₆.rep⟩

/-- The signed comb with a top comb (`K.combHJT`, `Kt = K.topCfg st t tsT`): from the bits
of `B` (the full combs') and of `B'` (the top comb's, its rows over `[2^q]P`), `A = [hHiT 0]P`
in projective coordinates where `g` holds. -/
theorem combHJT_ok {K : TCombCfg} {base : Addr} {size B B' nc st t q : Nat} {T Tt : Addr} {P : Point C}
    {tsT : String} {tbl rowT : List (List (Nat × Nat))} (hL : TCombLay K size)
    (hLt : TCombLay (K.topCfg st t tsT) size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hVt : HValsR (K.topCfg st t tsT) C (zmul (2 ^ q) P) 1 st rowT)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hDb : HDblOk K C base s)
    (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixedZ K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hFT : TopFixedZ K (K.topCfg st t tsT) base size s B' Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT))
    (hJ : K.J = st * nc) (hkb : K.kbytes = K.w * K.J) (hws : K.w * st < 2 ^ 31) (hwt : t * st < 2 ^ 31)
    (h10 : K.M.n ≤ 10) (hst : 1 ≤ st) (hnc1 : 1 ≤ nc) (hnc31 : nc < 2 ^ 31) {g : Prop}
    (hsafe : HSafeT C B B' K.w t st nc q g) :
    WP isa (K.combHJT (K.topCfg st t tsT) st).inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHiT B B' K.w t st nc q 0) P)) := by
  have hn := hs.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hst])
  show WP isa (.seq (.block ([.mov32 .rbx (.imm 0)] ++ (K.topCfg st t tsT).hdigit st (st - 1)))
    (.seq (K.topCfg st t tsT).selH.inline (.seq (.block ((K.topCfg st t tsT).hnegY st (st - 1) ++
      copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z ++ [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st)))]))
    (.seq (.loop (K.stepHJ st (st - 1)).inline .ne) (.seq (K.roundsHJT (K.topCfg st t tsT) st (st - 1)).inline
    (.seq (fprogB K.cold K.outOpsZ).inline (.block K.outFix))))))) s _
  rw [hJd, inline_selH]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (movRbx_ok s (v := 0) (by decide)) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hbits₁ : ∀ q' < (K.topCfg st t tsT).w * (K.topCfg st t tsT).J,
      s₁.mem (off base ((K.topCfg st t tsT).bits + q')) = if B'.testBit q' then 1 else 0 :=
    fun q' hq => by rw [hm₁]; exact hFT.bits q' hq
  obtain hTM₁ : TblMem s₁ Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT) :=
    hFT.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentryH_okR hLt hC hVt hpn hs₁ (by rw [hm₁]; exact hM) (Nat.mul_one st).symm hwt
      (i := st - 1) (by omega_using [hst]) (c := 0) (by decide) b₁ hbits₁ (by rw [hm₁]; exact hF.zero)
      (by rw [sy₁]; exact hFT.tsym) hTM₁ h10)
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => ?_)
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_
  dsimp only [TCombCfg.topCfg] at E₃
  refine WP.mono_syms (copyPt_ok E₃.scr (n := K.M.n) (o := K.A) (a := K.E) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₄' ⟨ex₄, ey₄, ez₄, k₄', O₄'⟩ sy₄' => ?_
  obtain hs₄' := E₃.scr.of_keepRegs k₄' (by decide)
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  refine WP.mono_syms (copy_ok K.M.n hs₄' (o := K.S.t5) (a := K.E.z) (hle _ (by tcomb_mem)) (hle _ (by tcomb_mem))
    (by have := hL.comb.lay.apart K.S.t5 K.E.z (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
        dsimp only [TCombCfg.toComb] at this; omega_using [this])) fun s₄ ⟨e₅, k₅, O₅⟩ sy₅ => ?_
  obtain hA5 : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.z], wordsVal s₄.mem base x K.M.n = wordsVal s₄'.mem base x K.M.n := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact wv_keep hL hsz O₅.unch (by tcomb_mem) fun w hw => by
        simp only [List.mem_singleton] at hw; subst hw; exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
  obtain ezE : wordsVal s₄'.mem base K.E.z K.M.n = wordsVal s₃.mem base K.E.z K.M.n :=
    wv_keep hL hsz O₄' (by tcomb_mem) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
  obtain k₄ : KeepRegs [.rax] s₃ s₄ := k₄'.trans k₅
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U : Unch base (combW K.toComb) s.mem s₄.mem := by
    rw [← hm₁]
    exact ((E₃.unch.mono hEW).trans (O₄'.mono (combSelW_A_sub (K := K.toComb)))).trans
      (O₅.unch.mono (W' := combW K.toComb) fun w hw => by
        simp only [List.mem_singleton] at hw; subst hw; simp [combW, combWs, rcbW, TCombCfg.toComb]) |>.mono
      fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · rcases List.mem_append.mp h with h | h <;> exact h
        · exact h
  obtain hmoW := tcombW_mo hL hM
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  obtain hs₄ := hs₄'.of_keepRegs k₅ (by decide)
  obtain I₄ : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s s₄ g
      (2 * hHiT B B' K.w t st nc q (st - 1 + 1) + hTopD B' t st q (st - 1) + hPartT B K.w st nc (st - 1) nc) 0 := by
    rw [Nat.sub_add_cancel hst, hHiT_top, Int.mul_zero, Int.zero_add, hPartT_top, Int.add_zero]
    refine ⟨hs₄, by rw [k₄.gpr _ (by decide), E₃.keep.gpr _ (rbx_not_clob _), b₁], ?_,
      (Unch.mono U fun w hw => List.mem_append_left _ hw), hM.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn,
      fun x hx => ?_, fun _ => ?_, fun t ht => ?_, ?_, by rw [sy₅, sy₄', sy₃, sy₂, sy₂', sy₁]⟩
    · have c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
      exact c₁.trans ((E₃.keep.mono clob_powClob).trans (k₄.mono fun r hr => clob_powClob _ (by
        simp only [List.mem_singleton] at hr; subst hr; simp [clob])))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hA5 _ (by simp), ex₄]; exact E₃.lt _ (by simp)
      · rw [hA5 _ (by simp), ey₄]; exact E₃.lt _ (by simp)
      · rw [hA5 _ (by simp), ez₄]; exact E₃.lt _ (by simp)
      · rw [e₅, ezE]; exact E₃.lt _ (by simp)
    · have e : ∀ {x y : Nat}, wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base y K.M.n →
          tmv C K.M.n base s₄ x = tmv C K.M.n base s₃ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
      rw [e (by rw [hA5 _ (by simp), ex₄]), e (by rw [hA5 _ (by simp), ey₄]), e (by rw [hA5 _ (by simp), ez₄]),
        e (by rw [e₅, ezE]), E₃.z]
      have r := E₃.rep
      rw [E₃.z, hC.zmul_mul hV.hamb.onP] at r
      exact InvZ.of_rep1 r
    · rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
      exact hF.bits t (by rw [hkb]; exact ht)
    · exact TblMem.of_unch hF.tbl (by rw [k₄.rd, k₄.wr, E₃.keep.rd, E₃.keep.wr, k₁.2.2.1, k₁.2.2.2]) U
        (fun w hw => tcombW_size hL hM w (List.mem_append_left _ hw)) hF.out
  refine WP.mono (I₄.movRbx (v := nc) hnc31) fun s₅' I₅' => ?_
  refine WP.seq (WP.mono (roundLoopJT_ok hL hC hO hV hpn hF hJ hws (by omega_using [hst]) h10
    hnc1 (Nat.le_refl _) (fun hg j h1 h2 => (hsafe hg).2 (st - 1) (by omega_using [hst]) j h1 h2) I₅')
    fun s₅ I₅ => ?_)
  rw [show 2 * hHiT B B' K.w t st nc q (st - 1 + 1) + hTopD B' t st q (st - 1) + hRound B K.w st nc (st - 1) =
      hHiT B B' K.w t st nc q (st - 1) by rw [hHiT_step (r := st - 1) (by omega_using [hst])]; omega_using []] at I₅
  refine WP.seq (WP.mono (roundsHJT_ok hL hLt hC hO hV hVt hpn hDb hF hFT hJ hws hwt h10 hnc1 hnc31 hsafe
    (st - 1) (by omega_using [hst]) I₅) fun s₆ ⟨_, I₆⟩ => ?_)
  exact outZ_ok hL hC hV.unit hV.one_lt hV.one hpn hs hM hF.zero ⟨I₆.scr, I₆.keep, I₆.unch, I₆.lt, I₆.rep⟩

end VG.Proof.Weierstrass.X86_64
