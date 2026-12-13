module

-- separate module: the signed comb's loop, generic over the curve and the comb (`TCombCfg`), which changes far less
-- often than `vg_<curve>_mul_base`'s proof (`MulBaseH`): kept apart, a change to either rebuilds only it.

public import VerifiedGarbage.Proof.Weierstrass.X86_64.HEntry
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Weierstrass.Xyzz
public import VerifiedGarbage.Proof.Weierstrass.XyzzAny
public import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
public import VerifiedGarbage.Proof.Weierstrass.HambPlanes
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
slots, `ofNI`). `combHJ`, of two rounds, is one loop over its combs, `rbx = j` for comb
`j - 1 = c + nc r` (`stepHJI_ok`, `combLoopG_ok`, the sum before it `zAtG`): the digit from the
planes of the bits (`hentryPl_ok`, `Proof/Weierstrass/HambPlanes.lean`), the table `j - 1 mod nc`
(`selectLG_ok`, `selectLNG_okAt`), and the doubling after round `1`'s last comb. The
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
open VG.Impl.Weierstrass.X86_64.TCombCfg (modStepI modNc)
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

/-! ## The selection without `selOne` -/

theorem toM_inj {m R : Nat} [NeZero m] (hR : UnitMod m R) {x y : Nat} (hx : x < m) (hy : y < m)
    (h : toM m R x = toM m R y) : x = y := by
  obtain e := congrArg (· * Fin.ofNat m R) h
  simp only [toM] at e
  rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (rinv m R),
    mul_rinv hR, Lean.Grind.Semiring.mul_one, Lean.Grind.Semiring.mul_one] at e
  have := (ofNat_eq_ofNat (m := m)).mp e
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- `modStepI`'s value: `v - nc` unless that is below zero. -/
def modStepN (nc v : Nat) : Nat := if v < nc then v else v - nc

theorem modStepN_le (nc v : Nat) : modStepN nc v ≤ v := by unfold modStepN; split <;> omega_arith

/-- `k` steps of `modStepN`. -/
def modStepsN (nc : Nat) : Nat → Nat → Nat
  | 0, v => v
  | k + 1, v => modStepsN nc k (modStepN nc v)

/-- `s - 1` steps of `modStepN` from `g < s nc` give `g mod nc`. -/
theorem iter_modStepN (nc : Nat) : ∀ k g, g < (k + 1) * nc → modStepsN nc k g = g % nc
  | 0, g, h => by rw [modStepsN, Nat.mod_eq_of_lt (by omega_arith)]
  | k + 1, g, h => by
    rw [modStepsN]
    unfold modStepN
    split
    · exact iter_modStepN nc k g (by rw [Nat.succ_mul]; omega_arith)
    · rw [iter_modStepN nc k (g - nc) (by rw [Nat.succ_mul] at h; omega_arith)]
      exact (Nat.mod_eq_sub_mod (by omega_arith)).symm

/-- `rax = rax - nc` unless that borrows (`modStepI`). -/
theorem modStepI_ok (s : State) {v nc : Nat} (ha : s.gpr .rax = BitVec.ofNat 64 v) (hv : v < 2 ^ 64)
    (hnc : nc < 2 ^ 31) :
    WP isa (.block (modStepI nc)) s fun t => t.gpr .rax = BitVec.ofNat 64 (modStepN nc v) ∧
      Keeps [.rax, .rcx] s t ∧ t.xmm = s.xmm ∧ t.syms = s.syms := by
  have hc : ((BitVec.ofNat 64 v).toNat < (BitVec.ofNat 64 nc).toNat) = (v < nc) := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega_arith)]
  apply WP.of_runBlock
  by_cases hlt : v < nc
  · simp only [modStepI, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, execCmov, eval,
      simm32_eq hnc, ha, hc, hlt, decide_true, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.cf_arithFlags,
      RegUpd.cf_setReg, Option.map_some, Option.bind_some, ite_true, ite_false, reduceCtorEq,
      Option.some.injEq, exists_eq_left']
    refine ⟨by rw [modStepN, ite_eq_left_of_eq_true _ _ (eq_true hlt)], ⟨fun r hr => ?_, rfl, rfl, rfl⟩, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]
  · simp only [modStepI, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, execCmov, eval,
      simm32_eq hnc, ha, hc, hlt, decide_false, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.cf_arithFlags,
      RegUpd.cf_setReg, Option.map_some, Option.bind_some, ite_true, ite_false, reduceCtorEq,
      Option.some.injEq, exists_eq_left', Bool.false_eq_true]
    refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl⟩, rfl, rfl⟩
    · rw [modStepN, ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
        Nat.mod_eq_of_lt (show nc < 2 ^ 64 by omega_arith)]
      omega_arith
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

theorem modStepsI_ok {nc : Nat} (hnc : nc < 2 ^ 31) : ∀ k (s : State) {v : Nat},
    s.gpr .rax = BitVec.ofNat 64 v → v < 2 ^ 64 →
    WP isa (.block (List.replicate k (modStepI nc)).flatten) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (modStepsN nc k v) ∧ Keeps [.rax, .rcx] s t ∧ t.xmm = s.xmm ∧ t.syms = s.syms
  | 0, s, v, ha, _ => WP.block_nil ⟨ha, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | k + 1, s, v, ha, hv => by
    rw [List.replicate_succ, List.flatten_cons, WP.block_append_iff]
    refine WP.mono (modStepI_ok s ha hv hnc) fun s₁ ⟨a₁, k₁, x₁, y₁⟩ => ?_
    refine WP.mono (modStepsI_ok hnc k s₁ a₁ (Nat.lt_of_le_of_lt (modStepN_le nc v) hv)) fun t ⟨a, k', x, y⟩ => ?_
    exact ⟨by rw [a, modStepsN], k₁.trans k', by rw [x, x₁], by rw [y, y₁]⟩

/-- The first step of `modNc`: `rax = rax - nc` unless that borrows, restoring `rbx = rax`. -/
theorem modStep0_ok (s : State) {v nc : Nat} (ha : s.gpr .rax = BitVec.ofNat 64 v)
    (hb : s.gpr .rbx = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) (hnc : nc < 2 ^ 31) :
    WP isa (.block [.alu .sub .rax (.imm (BitVec.ofNat 32 nc)), .cmov .b .rax (.reg .rbx)]) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (modStepN nc v) ∧ Keeps [.rax] s t ∧ t.xmm = s.xmm ∧ t.syms = s.syms := by
  have hc : ((BitVec.ofNat 64 v).toNat < (BitVec.ofNat 64 nc).toNat) = (v < nc) := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega_arith)]
  apply WP.of_runBlock
  by_cases hlt : v < nc
  · simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, execCmov, eval,
      simm32_eq hnc, ha, hb, hc, hlt, decide_true, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.cf_arithFlags,
      RegUpd.cf_setReg, Option.map_some, Option.bind_some, ite_true, ite_false, reduceCtorEq,
      Option.some.injEq, exists_eq_left']
    refine ⟨by rw [modStepN, ite_eq_left_of_eq_true _ _ (eq_true hlt)], ⟨fun r hr => ?_, rfl, rfl, rfl⟩, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]
  · simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, execCmov, eval,
      simm32_eq hnc, ha, hb, hc, hlt, decide_false, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.cf_arithFlags,
      RegUpd.cf_setReg, Option.map_some, Option.bind_some, ite_true, ite_false, reduceCtorEq,
      Option.some.injEq, exists_eq_left', Bool.false_eq_true]
    refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl⟩, rfl, rfl⟩
    · rw [modStepN, ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
        Nat.mod_eq_of_lt (show nc < 2 ^ 64 by omega_arith)]
      omega_arith
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

/-- `rax = rbx mod nc` for `rbx < s nc` (`modNc`). -/
theorem modNc_ok (s : State) {g st nc : Nat} (hb : s.gpr .rbx = BitVec.ofNat 64 g) (hg : g < st * nc)
    (hst : 1 ≤ st) (hnc : nc < 2 ^ 31) (hg64 : g < 2 ^ 64) :
    WP isa (.block (modNc st nc)) s fun t => t.gpr .rax = BitVec.ofNat 64 (g % nc) ∧
      Keeps [.rax, .rcx] s t ∧ t.xmm = s.xmm ∧ t.syms = s.syms := by
  rw [modNc, show ∀ l : List Instr, (Instr.mov .rax (.reg .rbx) :: l) = [.mov .rax (.reg .rbx)] ++ l from
    fun _ => rfl, WP.block_append_iff]
  refine WP.mono (show WP isa (.block [.mov .rax (.reg .rbx)]) s (fun t => t.gpr .rax = BitVec.ofNat 64 g ∧
      Keeps [.rax] s t ∧ t.xmm = s.xmm ∧ t.syms = s.syms) by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, Option.map_some, RegUpd.gpr_setReg,
      ite_true, hb, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, ⟨fun r hr => ?_, rfl, rfl, rfl⟩, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, hr, ite_false]) fun s₁ ⟨a₁, k₁, x₁, y₁⟩ => ?_
  have hb₁ : s₁.gpr .rbx = BitVec.ofNat 64 g := by rw [k₁.1 _ (by decide), hb]
  by_cases h1 : st ≤ 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    refine WP.block_nil ⟨?_, k₁.mono (by decide), x₁, y₁⟩
    rw [a₁, Nat.mod_eq_of_lt (by rw [show st = 1 by omega_arith, Nat.one_mul] at hg; exact hg)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), WP.block_append_iff]
    refine WP.mono (modStep0_ok s₁ a₁ hb₁ hg64 hnc) fun s₂ ⟨a₂, k₂, x₂, y₂⟩ => ?_
    refine WP.mono (modStepsI_ok hnc (st - 2) s₂ a₂ (Nat.lt_of_le_of_lt (modStepN_le nc g) hg64))
      fun t ⟨a, k', x, y⟩ => ?_
    refine ⟨?_, ((k₁.trans k₂).mono (by decide)).trans k', by rw [x, x₂, x₁], by rw [y, y₂, y₁]⟩
    rw [a, show modStepsN nc (st - 2) (modStepN nc g) = modStepsN nc (st - 2 + 1) g from rfl,
      iter_modStepN nc (st - 2 + 1) g (by rw [show st - 2 + 1 + 1 = st by omega_arith]; exact hg)]

/-- `rdx` = table `rbx mod nc`'s address (`selSetupG`). -/
theorem selSetupG_ok (K : TCombCfg) (s : State) {g st nc : Nat} {T : Addr} (hb : s.gpr .rbx = BitVec.ofNat 64 g)
    (hg : g < st * nc) (hst : 1 ≤ st) (hnc : nc < 2 ^ 31) (hg64 : g < 2 ^ 64) (hT : s.syms K.tsym = T)
    (htb : K.tblBytes < 2 ^ 31) :
    WP isa (.block (K.selSetupG st nc)) s fun t => t.gpr .rdx = T + BitVec.ofNat 64 (g % nc * K.tblBytes) ∧
      Keeps [.rax, .rcx, .rdx] s t ∧ t.xmm = s.xmm ∧ t.syms = s.syms := by
  rw [TCombCfg.selSetupG, WP.block_append_iff]
  refine WP.mono (modNc_ok s hb hg hst hnc hg64) fun s₁ ⟨a₁, k₁, x₁, y₁⟩ => ?_
  have hT₁ : s₁.syms K.tsym = T := by rw [y₁, hT]
  subst hT
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, readSrc32,
    execAlu, execMul, State.setReg32, imm32_eq htb, a₁, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
    RegUpd.gpr_setFlags, Option.map_some, Option.bind_some, ite_true, ite_false, reduceCtorEq,
    Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, x₁, y₁⟩
  · congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show K.tblBytes < 2 ^ 64 by omega_arith), Nat.mod_mul_mod]
  · refine (k₁.mono (by decide)).trans ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2,
      ite_false]

/-- `selectLG` does what `select` does, from `rbx = g` for table `g mod nc`. -/
theorem selectLG_ok (K : TCombCfg) (h10 : K.M.n ≤ 10) {st nc : Nat} (hst : 1 ≤ st) (hnc : nc < 2 ^ 31)
    {mem : Mem} {base : Addr} {size g a : Nat} {T : Addr} (hg : g < st * nc) (hg64 : g < 2 ^ 64) :
    SelectOkAtX K (K.selectLG st nc) mem base size g (g % nc) a T := by
  intro s _ hs hn hH htb hexy hy hz hxz hone hb h8 ha hT hreg
  have hnw := hs.nowrap
  have htbe : K.tblBytes = 16 * K.M.n * K.H := rfl
  obtain hH1 : 1 ≤ K.H := Nat.one_le_two_pow
  rw [TCombCfg.selectLG]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (selSetupG_ok K s hb hg hst hnc hg64 hT htb) fun s₁ ⟨x₁, k₁, _, _⟩ => ?_
  have h8₁ : s₁.gpr .r8 = BitVec.ofNat 64 a := by rw [k₁.1 _ (by decide), h8]
  have hr : ∀ e < K.H, ∀ c < K.M.n, InRegions (s₁.rd ++ s₁.wr)
      (T + BitVec.ofNat 64 (g % nc * K.tblBytes) + BitVec.ofNat 64 (16 * K.M.n * e + 16 * c)) 16 := by
    intro e he c hc
    rw [k₁.2.2.1, k₁.2.2.2]
    refine VG.CallLay.inRegions_sub hreg ?_ (by omega_arith)
    have := Nat.mul_le_mul_left (16 * K.M.n) (show e + 1 ≤ K.H by omega_arith)
    rw [Nat.mul_succ] at this; omega_arith
  refine WP.mono (selInitL_ok K s₁ h10 (by omega_arith) h8₁ hH) fun s₂ ⟨x13, x12, x11, ac, rc, k₂⟩ => ?_
  refine WP.seq (countLoop_ok (Inv := SelInvL K (T + BitVec.ofNat 64 (g % nc * K.tblBytes)) a s₁) (n := K.H)
    (Q := fun s₃ => WP isa _ s₃ _)
    (fun i s' h1 h2 I => selBodyL_ok K h10 (by omega_arith) hH (by omega_arith) hr i s' h1 I)
    (fun s₃ I => ?_) hH1 ⟨Nat.le_refl _, ?_, rc, x13, x12, ?_, fun c hc => ?_, k₂.mono (by simp) (fun _ h => h)⟩)
  · have hs₁ := hs.of_keeps k₁ (by decide)
    have K₃ : KeepRegs [.rcx, .rdx] s₁ s₃ := ⟨I.keep.gpr, I.keep.rd, I.keep.wr⟩
    have hs₃ := hs₁.of_keepRegs K₃ (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (storeAcc_ok (o := K.E.x) K.M.n s₃ hs₃ (by omega_arith)) fun s₄ ⟨a₄, O₄, g₄, r₄, w₄, _⟩ => ?_
    have K₄ : KeepRegs [.rcx, .rdx] s₁ s₄ :=
      ⟨fun r hr => by rw [g₄, I.keep.gpr r hr], by rw [r₄, I.keep.rd], by rw [w₄, I.keep.wr]⟩
    have hs₄ := hs₁.of_keepRegs K₄ (by decide)
    have h8₄ : s₄.gpr .r8 = BitVec.ofNat 64 a := by rw [K₄.gpr _ (by decide), h8₁]
    have a₄' : ∀ c < K.M.n, s₄.mem.readW (off base (K.E.x + 16 * c)) 128 =
        accVal s.mem (T + BitVec.ofNat 64 (g % nc * K.tblBytes)) (16 * K.M.n) (16 * ·) a K.H c := fun c hc => by
      rw [a₄ c hc, I.acc c hc, k₁.2.1, Nat.sub_zero]
    rw [I.keep.mem, k₁.2.1] at O₄
    refine WP.mono (selFinish_ok K hs₄ hexy hy hz hxz hone h8₄ ha hH a₄') fun t P => ⟨P.x, P.y, P.z, ?_, ?_⟩
    · exact ((Keeps.regs k₁).trans (K₄.mono (by decide))).trans P.keep
    · have U₂ : Unch base [(K.E.x, 8 * K.M.n), (K.E.x + 8 * K.M.n, 8 * K.M.n)] s.mem s₄.mem :=
        Unch.split (by rw [show 2 * (8 * K.M.n) = 16 * K.M.n by omega_arith]; exact O₄.unch)
      rw [← hexy] at U₂
      exact (U₂.trans P.unch).mono fun w hw => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with h | h | h | h | h <;> simp [h]
  · rw [k₂.gpr _ (by decide), x₁, Nat.sub_self, Nat.mul_zero]; simp
  · rw [x11, Nat.sub_self]
  · rw [ac c hc, Nat.sub_self, accVal, ite_eq_right_of_eq_false _ _ (eq_false (by omega_arith))]

/-- `selectLNG` does what `select` does, for a magnitude from one and the memory `mem`, whose
`E.z` holds one, from `rbx = g` for table `g mod nc`. -/
theorem selectLNG_okAt (K : TCombCfg) (h10 : K.M.n ≤ 10) {st nc : Nat} (hst : 1 ≤ st) (hnc : nc < 2 ^ 31)
    {mem : Mem} {base : Addr} {size g a : Nat} {T : Addr} (hg : g < st * nc) (hg64 : g < 2 ^ 64)
    (hz1 : wordsVal mem base K.E.z K.M.n = K.one) (ha1 : 1 ≤ a) :
    SelectOkAtX K (K.selectLNG st nc) mem base size g (g % nc) a T := by
  intro s hm hs hn hH htb hexy hy hz hxz hone hb h8 ha hT hreg
  have hnw := hs.nowrap
  have htbe : K.tblBytes = 16 * K.M.n * K.H := rfl
  obtain hH1 : 1 ≤ K.H := Nat.one_le_two_pow
  rw [TCombCfg.selectLNG]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (selSetupG_ok K s hb hg hst hnc hg64 hT htb) fun s₁ ⟨x₁, k₁, _, _⟩ => ?_
  have h8₁ : s₁.gpr .r8 = BitVec.ofNat 64 a := by rw [k₁.1 _ (by decide), h8]
  have hr : ∀ e < K.H, ∀ c < K.M.n, InRegions (s₁.rd ++ s₁.wr)
      (T + BitVec.ofNat 64 (g % nc * K.tblBytes) + BitVec.ofNat 64 (16 * K.M.n * e + 16 * c)) 16 := by
    intro e he c hc
    rw [k₁.2.2.1, k₁.2.2.2]
    refine VG.CallLay.inRegions_sub hreg ?_ (by omega_arith)
    have := Nat.mul_le_mul_left (16 * K.M.n) (show e + 1 ≤ K.H by omega_arith)
    rw [Nat.mul_succ] at this; omega_arith
  refine WP.mono (selInitL_ok K s₁ h10 (by omega_arith) h8₁ hH) fun s₂ ⟨x13, x12, x11, ac, rc, k₂⟩ => ?_
  refine WP.seq (countLoop_ok (Inv := SelInvL K (T + BitVec.ofNat 64 (g % nc * K.tblBytes)) a s₁) (n := K.H)
    (Q := fun s₃ => WP isa _ s₃ _)
    (fun i s' h1 h2 I => selBodyL_ok K h10 (by omega_arith) hH (by omega_arith) hr i s' h1 I)
    (fun s₃ I => ?_) hH1 ⟨Nat.le_refl _, ?_, rc, x13, x12, ?_, fun c hc => ?_, k₂.mono (by simp) (fun _ h => h)⟩)
  · have hs₁ := hs.of_keeps k₁ (by decide)
    have K₃ : KeepRegs [.rcx, .rdx] s₁ s₃ := ⟨I.keep.gpr, I.keep.rd, I.keep.wr⟩
    have hs₃ := hs₁.of_keepRegs K₃ (by decide)
    refine WP.mono (storeAcc_ok (o := K.E.x) K.M.n s₃ hs₃ (by omega_arith)) fun s₄ ⟨a₄, O₄, g₄, r₄, w₄, _⟩ => ?_
    have K₄ : KeepRegs [.rcx, .rdx] s₁ s₄ :=
      ⟨fun r hr => by rw [g₄, I.keep.gpr r hr], by rw [r₄, I.keep.rd], by rw [w₄, I.keep.wr]⟩
    have a₄' : ∀ c < K.M.n, s₄.mem.readW (off base (K.E.x + 16 * c)) 128 =
        accVal s.mem (T + BitVec.ofNat 64 (g % nc * K.tblBytes)) (16 * K.M.n) (16 * ·) a K.H c := fun c hc => by
      rw [a₄ c hc, I.acc c hc, k₁.2.1, Nat.sub_zero]
    rw [I.keep.mem, k₁.2.1] at O₄
    have W := accVal_word a₄'
    refine ⟨?_, ?_, ?_, ((Keeps.regs k₁).trans (K₄.mono (by decide))).mono (by decide), ?_⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha1)]
      exact wordsVal_congr₂ _ _ _ fun i hi => by
        rw [W i (by omega_arith), ite_eq_left_of_eq_true _ _ (eq_true ⟨ha1, ha⟩)]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha1)]
      exact wordsVal_congr₂ _ _ _ fun i hi => by
        rw [hexy, show K.E.x + 8 * K.M.n + 8 * i = K.E.x + 8 * (K.M.n + i) by omega_arith, W _ (by omega_arith),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨ha1, ha⟩),
          show 16 * K.M.n * (a - 1) + 8 * (K.M.n + i) = 16 * K.M.n * (a - 1) + 8 * K.M.n + 8 * i by omega_arith]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha1), O₄.wordsVal (by omega_arith) (by omega_arith), hm]
      exact hz1
    · have U₂ : Unch base [(K.E.x, 8 * K.M.n), (K.E.x + 8 * K.M.n, 8 * K.M.n)] s.mem s₄.mem :=
        Unch.split (by rw [show 2 * (8 * K.M.n) = 16 * K.M.n by omega_arith]; exact O₄.unch)
      rw [← hexy] at U₂
      exact U₂.mono fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with h | h <;> simp [h]
  · rw [k₂.gpr _ (by decide), x₁, Nat.sub_self, Nat.mul_zero]; simp
  · rw [x11, Nat.sub_self]
  · rw [ac c hc, Nat.sub_self, accVal, ite_eq_right_of_eq_false _ _ (eq_false (by omega_arith))]

theorem inline_selHJ (K : TCombCfg) (st nc : Nat) : (K.selHJ st nc).inline = K.selHJ st nc := by
  unfold TCombCfg.selHJ TCombCfg.selectLG TCombCfg.selectLNG
  split <;> rfl

/-- `dblHJ_ok` for the doubling in place where the curve's `a` is `-3` (`dblHJI`). -/
theorem dblHJI_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : HVals K C P nc st tbl) {s₀ : State} (hDb : HDblOk K C base s₀)
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {g : Prop} {j : Nat} {z : Int} {s : State}
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z j)
    (hz1 : K.dblA = false → wordsVal s.mem base K.E.z K.M.n = K.one) :
    WP isa K.dblHJI.inline s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g (2 * z) j ∧
      (K.dblA = false → wordsVal s'.mem base K.E.z K.M.n = K.one) := by
  cases hdA : K.dblA
  · have hn := hI.scr.nowrap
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
    obtain hEz₄ : wordsVal s₄.mem base K.E.z K.M.n = K.one := by
      rw [wv_keep hL (by omega_using [hn]) P₄.unch (by tcomb_mem) fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
          refine Or.inl ⟨?_, ?_, rfl⟩
          · simp only [rcbWI, List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tcomb_mem
          · simp only [rcbWI, List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> nd_ne hnd
        · exact Or.inr (List.mem_singleton.mp hw)]
      exact hz1 hdA
    refine ⟨HInvJ.of_inPlace (B := B) (T := T) hL I₄.scr (by rw [P₄.gpr _ (rbx_not_clob _)]; exact hI.rbx)
      (hI.keep.trans ((⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s s₄).mono clob_powClob)) hI.unch
      (progKeep_combWI P₄) hI.mod (fun x hx => I₄.lt x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h | h | h | h <;> simp [h])) (fun hg => ?_) hI.bits hI.tbl
      (by rw [sy₄]; exact hI.syms) ⟨P₄.rd, P₄.wr⟩ hF.out, fun _ => hEz₄⟩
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
  · show WP isa (if K.dblA then K.dblHJ else fprogB K.M (dblZ K.S K.A K.AZ K.A)).inline s _
    simp only [hdA, ↓reduceIte]
    exact WP.mono (dblHJ_ok hL hC hV hDb hF hI) fun _ h => ⟨h, fun h' => absurd h' (by decide)⟩

/-- The invariant across code that changes only registers it lets change (`powClob`, not
`rdi` or `rbx`), and no memory. -/
theorem HInvJ.keeps {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s t : State} {g : Prop} {z : Int} {j : Nat} {l : List Reg}
    (hI : HInvJ K C base size B T ws P s₀ s g z j) (k : Keeps l s t) (sy : t.syms = s.syms)
    (hl : ∀ r ∈ l, r ∈ powClob K.M.n) (hd : .rdi ∉ l) (hb : .rbx ∉ l) :
    HInvJ K C base size B T ws P s₀ t g z j := by
  have m : t.mem = s.mem := k.2.1
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [m]
  exact ⟨hI.scr.of_keeps k hd, by rw [k.1 _ hb]; exact hI.rbx,
    hI.keep.trans ((Keeps.regs k).mono hl), by rw [m]; exact hI.unch,
    by rw [m]; exact hI.mod, fun x hx => by rw [m]; exact hI.lt x hx, by rw [e, e, e, e]; exact hI.rep,
    fun q hq => by rw [m]; exact hI.bits q hq, hI.tbl.unch (by rw [k.2.2.1, k.2.2.2]) fun _ _ _ _ => by rw [m],
    by rw [sy]; exact hI.syms⟩

/-- The entry of comb `x = c + nc r` (`rbx = x`) of round `r < s`, from the planes of the bits of `B`
(`hdigit 1 0`, `hnegY 1 0`) and table `c` (`sel`): `E` represents `[hDig B w s c r]P`. -/
theorem hentryPl_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hV : HValsR K C P nc st tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base)
    (hJ : K.J = st * nc) {x : Nat} (hx2 : x < st * nc) (hx : s.gpr .rbx = BitVec.ofNat 64 x)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if (planes B st (K.w * nc)).testBit q then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) {sel : Prog isa}
    (hsel : SelectOkAtX K sel s.mem base size x (x % nc) (hIdx B K.w st (x % nc) (x / nc) + 1) T) :
    WP isa (.block (K.hdigit 1 0)) s fun s₁ => WP isa sel s₁ fun s₂ =>
      WP isa (.block (K.hnegY 1 0)) s₂ (HEntryPost K C base size (zmul (hDig B K.w st (x % nc) (x / nc)) P) s) := by
  obtain hnc0 : 0 < nc := Nat.pos_of_ne_zero fun h => by subst h; simp at hx2
  obtain hcn : x % nc < nc := Nat.mod_lt _ hnc0
  obtain hr2 : x / nc < st := (Nat.div_lt_iff_lt_mul hnc0).mpr hx2
  obtain hxcr : x = x % nc + nc * (x / nc) := (Nat.mod_add_div _ _).symm
  have hw := hL.w
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbits' := hL.bits
  obtain hwi : K.w * 1 * x + K.w * 1 ≤ K.w * K.J := by
    have := Nat.mul_le_mul_left K.w (show x + 1 ≤ st * nc by omega_arith)
    rw [hJ, Nat.mul_one, ← Nat.mul_succ]; exact this
  obtain eI : hIdx (planes B st (K.w * nc)) K.w 1 x 0 = hIdx B K.w st (x % nc) (x / nc) := by
    conv => lhs; rw [hxcr]
    exact hIdx_planes (by omega_using [hw]) hcn hr2
  obtain eT : hTop (planes B st (K.w * nc)) K.w 1 x 0 = hTop B K.w st (x % nc) (x / nc) := by
    conv => lhs; rw [hxcr]
    exact hTop_planes (by omega_using [hw]) hcn hr2
  obtain hdig := hdigit_ok K hs (B := planes B st (K.w * nc)) (st := 1) (i := 0) (c := x) (N := K.w * K.J)
    hw.1 hw.2 (by omega_using [hw]) (by decide) hwi (by omega_using [hzw, hbits']) hx hbits
  rw [eI] at hdig
  exact hentrySel_okG (B := B) hL hC hV hpn hs hM hr2 hcn hx hbits hz hT hTM hsel hdig fun ht hxt hbt _ _ => by
    have h := hsignMask_ok K ht (B := planes B st (K.w * nc)) (st := 1) (i := 0) (c := x) (N := K.w * K.J)
      hw.1 (by omega_using [hw]) (by decide) hwi (by omega_using [hzw, hbits']) hxt hbt
    rw [eT] at h; exact h

/-- The comb part of `stepHJI`: comb `j - 1 = c + nc r` of round `r` (`rbx = j`), from the planes of
the bits of `B`, its entry added to `A` in place. -/
theorem stepTailG_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hst : 1 ≤ st) (hnc31 : st * nc < 2 ^ 31) (h10 : K.M.n ≤ 10)
    {g : Prop} {j : Nat} {z : Int} {s : State} (hj : 1 ≤ j) (hjn : j ≤ st * nc)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B K.w st ((j - 1) % nc) ((j - 1) / nc)))
    (hI : HInvJ K C base size (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z j)
    (hz1 : K.dblA = false → wordsVal s.mem base K.E.z K.M.n = K.one) {rest : Prog isa} {Q : State → Prop}
    (hk : ∀ s', HInvJ K C base size (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (z + hDig B K.w st ((j - 1) % nc) ((j - 1) / nc)) (j - 1) →
      wordsVal s'.mem base K.E.z K.M.n = K.one → WP isa rest s' Q) :
    WP isa (.seq (.block (([.alu .sub .rbx (.imm 1)] : List Instr) ++ K.hdigit 1 0)) (.seq (K.selHJ st nc).inline
        (.seq (.block (K.hnegY 1 0)) (.seq (fprogB K.M (maddZ K.S K.A K.EZ K.A)).inline rest)))) s Q := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hP := hV.hamb.onP
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hnc64 : st * nc < 2 ^ 64 := by omega_arith
  obtain hnc31' : nc < 2 ^ 31 := by
    have := Nat.mul_le_mul_right nc hst; rw [Nat.one_mul] at this; omega_arith
  rw [inline_selHJ]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (decRbx_ok s hj (by omega_using [hjn, hnc31]) hI.rbx) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hI.scr.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hM₁ : ModOkW K.M size C.p s₁.mem base := by rw [hm₁]; exact hI.mod
  obtain hbits₁ : ∀ q < K.w * K.J, s₁.mem (off base (K.bits + q)) = if (planes B st (K.w * nc)).testBit q then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hI.bits t ht
  obtain hz : wordsVal s₁.mem base K.zero K.M.n = 0 := by
    rw [hm₁, hI.unch.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hF.zero]
  obtain hT : s₁.syms K.tsym = T := by rw [sy₁, hI.syms]; exact hF.tsym
  obtain hTM : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hI.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  obtain hj1 : j - 1 < st * nc := by omega_arith
  obtain hent : WP isa (.block (K.hdigit 1 0)) s₁ fun s₁' => WP isa (K.selHJ st nc) s₁' fun s₂ =>
      WP isa (.block (K.hnegY 1 0)) s₂
        (HEntryPost K C base size (zmul (hDig B K.w st ((j - 1) % nc) ((j - 1) / nc)) P) s₁) := by
    unfold TCombCfg.selHJ
    cases hdA : K.dblA
    · exact hentryPl_ok hL hC hV.toR hpn hs₁ hM₁ hJ hj1 b₁ hbits₁ hz hT hTM
        (selectLNG_okAt K h10 hst hnc31' hj1 (by omega_arith) (by rw [hm₁]; exact hz1 hdA) (by omega_using []))
    · exact hentryPl_ok hL hC hV.toR hpn hs₁ hM₁ hJ hj1 b₁ hbits₁ hz hT hTM (selectLG_ok K h10 hst hnc31' hj1 (by omega_arith))
  refine WP.mono_syms hent
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => WP.seq (WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_))
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := by
    rw [← hm₁]; exact E₃.unch.mono hEW
  obtain hmoW := tcombW_mo hL hI.mod
  obtain hEz₃ : wordsVal s₃.mem base K.E.z K.M.n = K.one :=
    toM_inj hV.unit (E₃.lt _ (by simp)) hV.one_lt (E₃.z.trans hV.one.symm)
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
  obtain hEz₄ : wordsVal s₄.mem base K.E.z K.M.n = K.one := by
    rw [wv_keep hL hsz P₄.unch (by tcomb_mem) fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
        refine Or.inl ⟨?_, ?_, rfl⟩
        · simp only [rcbWI, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tcomb_mem
        · simp only [rcbWI, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> nd_ne hnd
      · exact Or.inr (List.mem_singleton.mp hw)]
    exact hEz₃
  obtain hrep₄ : g → InvZ C (tmv C K.M.n base s₄ K.A.x) (tmv C K.M.n base s₄ K.A.y) (tmv C K.M.n base s₄ K.A.z)
      (tmv C K.M.n base s₄ K.S.t5) (zmul (z + hDig B K.w st ((j - 1) % nc) ((j - 1) / nc)) P) := by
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
    obtain hne' : zmul z P ≠ zmul (hDig B K.w st ((j - 1) % nc) ((j - 1) / nc)) P := fun e => hne (hO _ _ e)
    obtain hon : onCurve C (zmul (hDig B K.w st ((j - 1) % nc) ((j - 1) / nc)) P) = true := hC.onCurve_zmul hP _
    rw [hQa] at hon hne'
    obtain h := InvZ.maddAny hC (hC.onCurve_zmul hP z) hon hrepA hQ0 hne'
    rw [← hD, ← hQa, hC.add_zmul hP] at h
    exact h
  obtain I₄ : HInvJ K C base size (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s₄ g
      (z + hDig B K.w st ((j - 1) % nc) ((j - 1) / nc)) (j - 1) :=
    HInvJ.of_inPlace (T := T) hL hs₄ hb₄
      (hI.keep.trans (c₁.trans (c₃.trans c₄))) hI.unch
      ((U₁₃.trans U₄).mono fun w hw => by simp only [List.mem_append] at hw; rcases hw with h | h <;> exact h)
      hI.mod (fun x hx => I₄.lt x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h | h | h | h <;> simp [h])) hrep₄ hI.bits hI.tbl
      (by rw [sy₄, sy₃, sy₂, sy₂', sy₁]; exact hI.syms)
      ⟨by rw [P₄.rd, E₃.keep.rd, k₁.2.2.1], by rw [P₄.wr, E₃.keep.wr, k₁.2.2.2]⟩ hF.out
  exact hk _ I₄ hEz₄

/-- `ZF` for `rax = v`. -/
theorem testRax_ok (s : State) {v : Nat} (hv : v < 2 ^ 64) (ha : s.gpr .rax = BitVec.ofNat 64 v) :
    WP isa (.block [.alu .test .rax (.reg .rax)]) s fun s' => s'.zf = some (decide (v = 0)) ∧ Keeps [] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
    Option.some.injEq, exists_eq_left', RegUpd.zf_arithFlags, ha, BitVec.and_self, ofNat_beq_zero hv]
  exact ⟨trivial, fun r _ => rfl, rfl, rfl, rfl⟩

/-- Comb `j - 1 = c + nc r` of round `r` (`stepHJI`, `rbx = j`), from the planes of the bits of `B`:
its entry added in place (`stepTailG_ok`), then `A` doubled where `j - 1` is comb `0` of a round but
round `0` (`(j - 1) mod nc = 0`, `j ≠ 1`). -/
theorem stepHJI_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hDb : HDblOk K C base s₀)
    (hF : TCombFixedZ K C base size s₀ (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hst : 1 ≤ st) (hnc31 : st * nc < 2 ^ 31) (h10 : K.M.n ≤ 10)
    {g : Prop} {j : Nat} {z : Int} {s : State} (hj : 1 ≤ j) (hjn : j < st * nc)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B K.w st ((j - 1) % nc) ((j - 1) / nc)))
    (hI : HInvJ K C base size (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z j)
    (hz1 : K.dblA = false → wordsVal s.mem base K.E.z K.M.n = K.one) :
    WP isa (K.stepHJI st nc).inline s fun s' =>
      (HInvJ K C base size (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (if (j - 1) % nc = 0 ∧ j - 1 ≠ 0 then 2 * (z + hDig B K.w st ((j - 1) % nc) ((j - 1) / nc))
          else z + hDig B K.w st ((j - 1) % nc) ((j - 1) / nc)) (j - 1) ∧
        s'.zf = some (decide (j - 1 = 0))) ∧
      (K.dblA = false → wordsVal s'.mem base K.E.z K.M.n = K.one) := by
  show WP isa (.seq (.block (([.alu .sub .rbx (.imm 1)] : List Instr) ++ K.hdigit 1 0))
    (.seq (K.selHJ st nc).inline (.seq (.block (K.hnegY 1 0)) (.seq (fprogB K.M (maddZ K.S K.A K.EZ K.A)).inline
    (.seq (.block (modNc st nc ++ [.alu .test .rax (.reg .rax)]))
    (.ite .ne (.block [.alu .test .rbx (.reg .rbx)])
      (.seq (.block [.alu .test .rbx (.reg .rbx)])
        (.ite .e (.block []) (.seq K.dblHJI.inline (.block [.alu .test .rbx (.reg .rbx)])))))))))) s _
  obtain hnc31' : nc < 2 ^ 31 := by
    have := Nat.mul_le_mul_right nc hst; rw [Nat.one_mul] at this; omega_arith
  obtain hnc0 : 0 < nc := Nat.pos_of_ne_zero fun h => by subst h; simp at hjn
  refine stepTailG_ok hL hC hO hV hpn hF hJ hst hnc31 h10 hj (by omega_arith) hsafe hI hz1 fun s₁ I₁ ez₁ => ?_
  obtain fin : ∀ {t : State} {z' : Int},
      HInvJ K C base size (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ t g z' (j - 1) →
      (K.dblA = false → wordsVal t.mem base K.E.z K.M.n = K.one) →
      WP isa (.block [.alu .test .rbx (.reg .rbx)]) t fun t' =>
        (HInvJ K C base size (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ t' g z' (j - 1) ∧
          t'.zf = some (decide (j - 1 = 0))) ∧ (K.dblA = false → wordsVal t'.mem base K.E.z K.M.n = K.one) :=
    fun It ez => WP.mono (WP.and (HInvJ.test (by omega_using [hjn, hnc31]) It)
      (testRbx_ok _ (by omega_using [hjn, hnc31]) It.rbx)) fun t ⟨h, _, k⟩ => ⟨h, fun h' => by rw [k.2.1]; exact ez h'⟩
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (modNc_ok s₁ I₁.rbx (by omega_arith) hst hnc31' (by omega_arith))
    fun s₂ ⟨a₂, k₂, _, y₂⟩ sy₂ => ?_
  obtain I₂ := I₁.keeps k₂ y₂ (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp [powClob, clob])
    (by decide) (by decide)
  obtain ez₂ : wordsVal s₂.mem base K.E.z K.M.n = K.one := by rw [k₂.2.1]; exact ez₁
  refine WP.mono_syms (testRax_ok s₂ (Nat.lt_of_lt_of_le (Nat.mod_lt _ hnc0) (by omega_arith)) a₂)
    fun s₃ ⟨z₃, k₃⟩ sy₃ => ?_
  obtain I₃ := I₂.keeps k₃ sy₃ (fun _ h => absurd h List.not_mem_nil) (by decide) (by decide)
  obtain ez₃ : wordsVal s₃.mem base K.E.z K.M.n = K.one := by rw [k₃.2.1]; exact ez₂
  refine WP.ite (!decide ((j - 1) % nc = 0)) (by show s₃.zf.map (!·) = _; rw [z₃]; rfl) (fun hb => ?_) (fun hb => ?_)
  · have hne : ¬ (j - 1) % nc = 0 := by simpa using hb
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.1)]
    exact fin I₃ fun _ => ez₃
  · have heq : (j - 1) % nc = 0 := by simpa using hb
    refine WP.seq (WP.mono_syms (testRbx_ok s₃ (by omega_using [hjn, hnc31]) I₃.rbx) fun s₄ ⟨z₄, k₄⟩ sy₄ => ?_)
    obtain I₄ := I₃.keeps k₄ sy₄ (fun _ h => absurd h List.not_mem_nil) (by decide) (by decide)
    obtain ez₄ : wordsVal s₄.mem base K.E.z K.M.n = K.one := by rw [k₄.2.1]; exact ez₃
    refine WP.ite (decide (j - 1 = 0)) z₄ (fun hb' => ?_) (fun hb' => ?_)
    · have h0 : j - 1 = 0 := by simpa using hb'
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => h.2 h0)]
      exact WP.block_nil ⟨⟨I₄, by rw [z₄]⟩, fun _ => ez₄⟩
    · have h0 : ¬ j - 1 = 0 := by simpa using hb'
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨heq, h0⟩)]
      exact WP.seq (WP.mono (dblHJI_ok hL hC hV hDb hF I₄ fun _ => ez₄) fun s₅ ⟨I₅, ez₅⟩ => fin I₅ ez₅)

/-- The sum before comb `j - 1` of the comb counted by `j = c + nc r + 1`, before any doubling at
`j`: round `r`'s combs from `c` on (`r = j / nc`, `c = j mod nc`), after the rounds above it. -/
def zAtG (B w st nc j : Nat) : Int := 2 * hHi B w st nc (j / nc + 1) + hPartT B w st nc (j / nc) (j % nc)

/-- Where comb `j - 1` is for `j = nc q + c`: comb `c - 1` of round `q` for `c ≠ 0`, else comb
`nc - 1` of round `q - 1`. -/
theorem pred_divmod {nc q c : Nat} (hc : c < nc) (h1 : 1 ≤ nc * q + c) :
    ((nc * q + c - 1) % nc, (nc * q + c - 1) / nc) = if c = 0 then (nc - 1, q - 1) else (c - 1, q) := by
  have hnc : 0 < nc := by omega_arith
  by_cases h : c = 0
  · subst h
    cases q with
    | zero => simp at h1
    | succ r =>
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
        show nc * (r + 1) + 0 - 1 = nc - 1 + nc * r by rw [Nat.mul_succ]; omega_arith,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega_arith), Nat.add_mul_div_left _ _ hnc,
        Nat.div_eq_of_lt (by omega_arith), Nat.zero_add, Nat.add_sub_cancel]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), show nc * q + c - 1 = c - 1 + nc * q by omega_arith,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega_arith), Nat.add_mul_div_left _ _ hnc,
      Nat.div_eq_of_lt (by omega_arith), Nat.zero_add]

/-- A step of the loop: the sum doubled where round `j / nc`'s is done (`j mod nc = 0`), then comb
`j - 1`'s digit added. -/
theorem zAtG_step {B w st nc j : Nat} (h1 : 1 ≤ j) (hjn : j < st * nc) :
    (if j % nc = 0 then 2 * zAtG B w st nc j else zAtG B w st nc j) +
      hDig B w st ((j - 1) % nc) ((j - 1) / nc) = zAtG B w st nc (j - 1) := by
  have hnc : 0 < nc := Nat.pos_of_ne_zero fun h => by subst h; simp at hjn
  unfold zAtG
  have hjqc : nc * (j / nc) + j % nc = j := Nat.div_add_mod j nc
  have hc : j % nc < nc := Nat.mod_lt _ hnc
  have hq : j / nc < st := (Nat.div_lt_iff_lt_mul hnc).mpr hjn
  have hp := pred_divmod hc (show 1 ≤ nc * (j / nc) + j % nc by omega_arith)
  rw [hjqc] at hp
  generalize j / nc = q at hjqc hq hp ⊢
  generalize j % nc = c at hjqc hc hp ⊢
  by_cases h : c = 0
  · subst h
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hp
    obtain ⟨hm, hd⟩ := Prod.mk.inj hp
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hm, hd]
    cases q with
    | zero => omega_arith
    | succ r =>
      rw [Nat.add_sub_cancel, hPartT_zero, hPartT_step (j := nc) (by omega_arith) (Nat.le_refl _), hPartT_top,
        hHi_step (r := r + 1) hq]
      omega_using []
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at hp
    obtain ⟨hm, hd⟩ := Prod.mk.inj hp
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), hm, hd, hPartT_step (j := c) (by omega_arith) (by omega_arith)]
    omega_using []

/-- The safety of every addition of the loop (`HSafeZ`): before comb `j - 1`'s addition, after any
doubling at `j`, the sum is neither `O` nor the entry. -/
theorem zAtG_safe {C : Curve} {B w st nc : Nat} {g : Prop} (hsafe : HSafeZ C B w st nc g) (hg : g) {j : Nat}
    (h1 : 1 ≤ j) (hjn : j < st * nc) :
    ¬ (C.n : Int) ∣ (if j % nc = 0 then 2 * zAtG B w st nc j else zAtG B w st nc j) ∧
    ¬ (C.n : Int) ∣ ((if j % nc = 0 then 2 * zAtG B w st nc j else zAtG B w st nc j) -
      hDig B w st ((j - 1) % nc) ((j - 1) / nc)) := by
  have hnc : 0 < nc := Nat.pos_of_ne_zero fun h => by subst h; simp at hjn
  unfold zAtG
  have hjqc : nc * (j / nc) + j % nc = j := Nat.div_add_mod j nc
  have hc : j % nc < nc := Nat.mod_lt _ hnc
  have hq : j / nc < st := (Nat.div_lt_iff_lt_mul hnc).mpr hjn
  have hp := pred_divmod hc (show 1 ≤ nc * (j / nc) + j % nc by omega_arith)
  rw [hjqc] at hp
  generalize j / nc = q at hjqc hq hp ⊢
  generalize j % nc = c at hjqc hc hp ⊢
  by_cases h : c = 0
  · subst h
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hp
    obtain ⟨hm, hd⟩ := Prod.mk.inj hp
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hm, hd]
    cases q with
    | zero => omega_arith
    | succ r =>
      have e : 2 * (2 * hHi B w st nc (r + 1 + 1) + hPartT B w st nc (r + 1) 0) =
          2 * hHi B w st nc (r + 1) + hPartT B w st nc r nc := by
        rw [hPartT_zero, hPartT_top, hHi_step (r := r + 1) hq]; omega_using []
      rw [e, Nat.add_sub_cancel]
      exact hsafe hg r (by omega_arith) nc (by omega_arith) (Nat.le_refl _) (Or.inr hq)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at hp
    obtain ⟨hm, hd⟩ := Prod.mk.inj hp
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), hm, hd]
    exact hsafe hg q hq c (by omega_arith) (by omega_arith) (Or.inl hc)

/-- `zAtG` with the doubling at `j` done, as the loop holds it before comb `j - 1` (`stepHJI`
doubles after comb `0` of a round, not before the next round's first). -/
def zAtT (B w st nc j : Nat) : Int := if j % nc = 0 ∧ j ≠ 0 then 2 * zAtG B w st nc j else zAtG B w st nc j

theorem zAtT_pos {B w st nc j : Nat} (h1 : 1 ≤ j) :
    zAtT B w st nc j = if j % nc = 0 then 2 * zAtG B w st nc j else zAtG B w st nc j := by
  unfold zAtT
  by_cases h : j % nc = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h, by omega_arith⟩), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h h'.1), ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem zAtT_pred {B w st nc j : Nat} :
    zAtT B w st nc (j - 1) = if (j - 1) % nc = 0 ∧ j - 1 ≠ 0 then 2 * zAtG B w st nc (j - 1)
      else zAtG B w st nc (j - 1) := rfl

/-- `[hHi 0]P` into `A` where `g` holds: the loop over the combs of all rounds (`stepHJI`), from
`rbx = j` and the sum `zAtG j`. -/
theorem combLoopG_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hDb : HDblOk K C base s₀)
    (hF : TCombFixedZ K C base size s₀ (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hst : 1 ≤ st) (hnc31 : st * nc < 2 ^ 31) (h10 : K.M.n ≤ 10)
    {g : Prop} (hsafe : HSafeZ C B K.w st nc g) {j : Nat} {s : State} (hj1 : 1 ≤ j) (hjn : j < st * nc)
    (hI : HInvJ K C base size (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
      (zAtT B K.w st nc j) j)
    (hz1 : K.dblA = false → wordsVal s.mem base K.E.z K.M.n = K.one) :
    WP isa (.loop (K.stepHJI st nc).inline .ne) s fun s' =>
      HInvJ K C base size (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (hHi B K.w st nc 0) 0 :=
  countLoop_ok (Inv := fun j s =>
      HInvJ K C base size (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
        (zAtT B K.w st nc j) j ∧ (K.dblA = false → wordsVal s.mem base K.E.z K.M.n = K.one)) (n := j)
    (fun j s h1 h2 ⟨I, ez⟩ => WP.mono (stepHJI_ok hL hC hO hV hpn hDb hF hJ hst hnc31 h10 h1 (by omega_arith)
      (fun hg => by rw [zAtT_pos h1]; exact zAtG_safe hsafe hg h1 (by omega_arith)) I ez)
      fun s' ⟨⟨I', z'⟩, ez'⟩ => by
        rw [zAtT_pos h1, zAtG_step h1 (by omega_arith), ← zAtT_pred] at I'
        exact ⟨⟨I', ez'⟩, z'⟩)
    (fun s ⟨I, _⟩ => by
      have e : zAtT B K.w st nc 0 = hHi B K.w st nc 0 := by
        unfold zAtT zAtG
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => h.2 rfl)]
        rw [Nat.zero_div, Nat.zero_mod, Nat.zero_add, hPartT_zero, hHi_step (r := 0) (by omega_arith), Nat.zero_add]
        omega_using []
      rw [e] at I; exact I) hj1 ⟨hI, hz1⟩

/-- `[hHi 0]P` into `A`, in projective coordinates where `g` holds, by the
signed comb with XYZZ additions (`combHJ`), from the bits of `B` at
`K.bits` (`w J` of them); only `powClob` and `tcombW` change. -/
theorem combHJ_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hDb : HDblOk K C base s)
    (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixedZ K C base size s (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hkb : K.kbytes = K.w * K.J) (h10 : K.M.n ≤ 10)
    (hst : 1 ≤ st) (hnc2 : 2 ≤ nc) (hJ31 : st * nc < 2 ^ 31) {g : Prop} (hsafe : HSafeZ C B K.w st nc g) :
    WP isa (K.combHJ st).inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHi B K.w st nc 0) P)) := by
  obtain hnc31 : nc < 2 ^ 31 := by
    have := Nat.mul_le_mul_right nc hst; rw [Nat.one_mul] at this; omega_arith
  obtain hsn : 2 ≤ st * nc := by
    have := Nat.mul_le_mul_right nc hst; rw [Nat.one_mul] at this; omega_arith
  have hn := hs.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_arith)
  obtain hJ1 : K.J - 1 = st * nc - 1 := by rw [hJ]
  show WP isa (.seq (.block ([.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J - 1)))] ++ K.hdigit 1 0))
    (.seq (K.selectLG st (K.J / st)) (.seq (.block (K.hnegY 1 0 ++ copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z))
    (.seq (.loop (K.stepHJI st (K.J / st)).inline .ne)
    (.seq (fprogB K.cold K.outOpsZ).inline (.block K.outFix)))))) s _
  rw [hJd, hJ1]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (movRbx_ok s (v := st * nc - 1) (by omega_using [hJ31])) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hbits₁ : ∀ q < K.w * K.J, s₁.mem (off base (K.bits + q)) =
      if (planes B st (K.w * nc)).testBit q then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hF.bits t (by rw [hkb]; exact ht)
  obtain hTM₁ : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hF.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentryPl_ok hL hC hV.toR hpn hs₁ (by rw [hm₁]; exact hM) hJ (x := st * nc - 1)
      (by omega_using [hsn]) b₁ hbits₁ (by rw [hm₁]; exact hF.zero) (by rw [sy₁]; exact hF.tsym) hTM₁
      (selectLG_ok K h10 hst hnc31 (by omega_using [hsn]) (by omega_using [hJ31])))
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
  have hp := pred_divmod (nc := nc) (q := st) (c := 0) (by omega_arith) (by rw [Nat.mul_comm]; omega_arith)
  rw [Nat.add_zero, Nat.mul_comm nc st, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hp
  obtain ⟨hm, hd⟩ := Prod.mk.inj hp
  obtain ez : zAtT B K.w st nc (st * nc - 1) =
      hDig B K.w st ((st * nc - 1) % nc) ((st * nc - 1) / nc) := by
    unfold zAtT zAtG
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => by rw [hm] at h; omega_arith)]
    rw [hm, hd, Nat.sub_add_cancel hst, hHi_top, hPartT_step (j := nc) (by omega_arith) (Nat.le_refl _), hPartT_top]
    omega_using []
  obtain I₄ : HInvJ K C base size (planes B st (K.w * nc)) T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s s₄ g
      (zAtT B K.w st nc (st * nc - 1)) (st * nc - 1) := by
    rw [ez]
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
  obtain hEz₄ : wordsVal s₄.mem base K.E.z K.M.n = K.one := by
    rw [hA5 _ (by simp), ezE]
    exact toM_inj hV.unit (E₃.lt _ (by simp)) hV.one_lt (E₃.z.trans hV.one.symm)
  refine WP.seq (WP.mono (combLoopG_ok hL hC hO hV hpn hDb hF hJ hst hJ31 h10 hsafe (j := st * nc - 1)
    (by omega_using [hsn]) (by omega_using [hsn]) I₄ fun _ => hEz₄) fun s₆ I₆ => ?_)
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
