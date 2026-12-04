module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Joint
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Comb
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd

-- separate module: the comb for any working space, proved without the code of ECDSA

/-!
# P-521 on x86-64 with AVX512_IFMA: `[k]G` by the comb
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521.Comb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P521 VG.Impl.Fe48.X86_64.P521.Comb
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521 VG.Proof.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

section
/-- The accumulator's elements `[ZZ, ZZZ, Y, X]`, `R` and `P`, and an entry. -/
def cK : List Ent := [⟨147, 0, 1⟩, ⟨147, 1, 1⟩, ⟨147, 2, 2⟩, ⟨147, 3, 4⟩, ⟨158, 2, 3⟩, ⟨158, 3, 5⟩, ⟨136, 0, 1⟩, ⟨136, 1, 1⟩]

def t1 (i : Nat) : List Tm := [⟨i, 1, false⟩]
def a1O : List Out := [⟨0, 0, t1 0⟩, ⟨0, 1, t1 1⟩, ⟨0, 2, t1 4⟩, ⟨0, 3, t1 5⟩, ⟨11, 0, t1 6⟩, ⟨11, 1, t1 7⟩, ⟨11, 2, t1 4⟩, ⟨11, 3, t1 5⟩,
  ⟨147, 0, t1 0⟩, ⟨147, 1, t1 1⟩, ⟨147, 2, t1 2⟩, ⟨147, 3, t1 3⟩, ⟨158, 2, t1 4⟩, ⟨158, 3, t1 5⟩]
def a2O : List Out := [⟨0, 0, t1 0⟩, ⟨0, 1, t1 4⟩, ⟨0, 2, t1 7⟩, ⟨0, 3, t1 9⟩, ⟨11, 0, t1 3⟩, ⟨11, 1, t1 3⟩, ⟨11, 2, t1 3⟩, ⟨11, 3, t1 3⟩,
  ⟨136, 0, t1 0⟩, ⟨136, 1, t1 1⟩, ⟨136, 2, t1 2⟩, ⟨147, 0, t1 4⟩, ⟨147, 1, t1 5⟩, ⟨147, 2, t1 6⟩, ⟨147, 3, t1 7⟩, ⟨158, 2, t1 8⟩]
def a3O : List Out := [⟨0, 0, t1 8⟩, ⟨0, 1, t1 5⟩, ⟨0, 2, t1 11⟩, ⟨0, 3, t1 9⟩, ⟨11, 0, t1 3⟩, ⟨11, 1, t1 3⟩, ⟨11, 2, [⟨2, 3, false⟩, ⟨3, 1, false⟩, ⟨6, 1, true⟩]⟩, ⟨11, 3, t1 3⟩,
  ⟨169, 0, t1 0⟩, ⟨169, 1, t1 1⟩, ⟨169, 2, [⟨6, 1, false⟩, ⟨2, 2, true⟩, ⟨3, 1, true⟩]⟩, ⟨136, 0, t1 4⟩, ⟨136, 1, t1 5⟩, ⟨147, 0, t1 7⟩, ⟨147, 1, t1 8⟩, ⟨147, 2, t1 9⟩, ⟨147, 3, t1 10⟩]
def a4O (k : Bool) : List Out := (if k then [⟨147, 0, t1 9⟩, ⟨147, 1, t1 10⟩, ⟨147, 2, t1 11⟩, ⟨147, 3, t1 12⟩, ⟨158, 2, [⟨8, 1, false⟩, ⟨11, 1, true⟩]⟩, ⟨158, 3, [⟨7, 1, false⟩, ⟨12, 1, true⟩]⟩]
  else [⟨147, 0, t1 5⟩, ⟨147, 1, t1 0⟩, ⟨147, 2, [⟨2, 1, false⟩, ⟨3, 1, true⟩]⟩, ⟨147, 3, t1 6⟩, ⟨158, 2, [⟨1, 1, false⟩, ⟨2, 1, true⟩, ⟨3, 1, false⟩]⟩, ⟨158, 3, [⟨4, 1, false⟩, ⟨6, 1, true⟩]⟩]) ++
  [⟨136, 0, t1 7⟩, ⟨136, 1, t1 8⟩]

def maB : List Blk := [.lin a1O madd1, .mul, .lin a2O madd2, .mul, .lin a3O madd3, .mul]
def mK : List Ent := one4 ++ [⟨169, 0, 1⟩, ⟨169, 1, 1⟩, ⟨169, 2, 4⟩, ⟨136, 0, 1⟩, ⟨136, 1, 1⟩, ⟨147, 0, 1⟩, ⟨147, 1, 1⟩, ⟨147, 2, 2⟩, ⟨147, 3, 4⟩]
theorem ma_run : Run par0 11 4736 cK maB mK := by decide +kernel

/-- The constants with the mask that keeps the accumulator. -/
def kPar (k : Bool) : Par := { par0 with cst := kwLit ++ List.replicate 4 (if k then 2 ^ 64 - 1 else 0) }
theorem a4_chk0 : linChk (kPar false) 11 mK (a4O false) madd4 = some () := by decide +kernel
theorem a4_chk1 : linChk (kPar true) 11 mK (a4O true) madd4 = some () := by decide +kernel
theorem a4_le (k : Bool) : LeK (outK mK (a4O k)) cK := by cases k <;> decide +kernel
end

section
/-- A point in Jacobian coordinates. -/
structure J3 (m : Nat) where
  X : Fin m
  Y : Fin m
  Z : Fin m

section
variable {m : Nat} [NeZero m]

/-- `A` and the point for which `R` and `P` are. -/
def J3.next (A : J3 m) (R P : Fin m) : J3 m :=
  let X := R * R - P * P * P - 2 * (A.X * (P * P))
  ⟨X, R * (A.X * (P * P) - X) - A.Y * (P * P * P), A.Z * P⟩

/-- The elements for an accumulator. -/
def cX (A : J3 m) (R P x y : Fin m) (i : Nat) : Fin m :=
  match i with
  | 0 => A.Z * A.Z
  | 1 => A.Z * A.Z * A.Z
  | 2 => A.Y
  | 3 => A.X
  | 4 => R
  | 5 => P
  | 6 => x
  | _ => y

/-- The elements after an addition. -/
theorem maX (A : J3 m) (R P x y : Fin m) (k : Bool) (B : J3 m) (hB : B = if k then A else A.next R P) : ∃ x' y', ∀ i < 8,
    outX (seqX (cX A R P x y) maB) (a4O k) i = cX B (B.Z * B.Z * B.Z * y - B.Y) (B.Z * B.Z * x - B.X) x' y' i := by
  refine ⟨A.Z * A.Z * x, A.Z * A.Z * A.Z * y, fun i hi => ?_⟩
  subst hB
  obtain ⟨X, Y, Z⟩ := A
  have key : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  cases k <;> rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [maB, seqX, Blk.val, outX, a1O, a2O, a3O, a4O, t1, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, cX, J3.next, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      Bool.false_eq_true, List.cons_append, List.nil_append,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia
end
end

section
theorem J3.next_eq {m : Nat} [NeZero m] (A : J3 m) (x y : Fin m) :
    let B := A.next (A.Z * A.Z * A.Z * y - A.Y) (A.Z * A.Z * x - A.X); (B.X, B.Y, B.Z) = maddJF A.X A.Y A.Z x y := by
  obtain ⟨X, Y, Z⟩ := A
  simp only [J3.next, maddJF, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind -lia

theorem kPar_par0 {s : State} {k : Bool} (hc : Ctx (kPar k) s) : Ctx par0 s :=
  have hl : (kPar k).cst.length = 34 := by cases k <;> decide
  ⟨hc.win, hc.small, hc.rd, hc.sep, fun d hd => hc.crd d (by have hd : d + 32 ≤ 8 * 30 := hd
                                                             omega),
    fun d hd => hc.csep d (by have hd : d + 32 ≤ 8 * 30 := hd
                              omega), fun i hi => by
      have hi : i < 30 := hi
      refine (hc.cst i (by omega)).trans (congrArg _ ?_)
      show (kwLit ++ _).getD i 0 = kwLit.getD i 0
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi], hc.cb⟩

theorem a4_ok {s : State} {k : Bool} (hc : Ctx (kPar k) s) {x y : Nat → Fin p} (hH : Holds 0 11 s mK x)
    (hy : ∀ i < 8, outX x (a4O k) i = y i) : WP isa (.block madd4) s fun t => Vs par0 s t ∧ Holds 0 11 t cK y := by
  have hl : linChk (kPar k) 11 mK (a4O k) madd4 = some () := by
    cases k
    · exact a4_chk0
    · exact a4_chk1
  refine WP.mono (lin_ok (P := kPar k) (Nat.zero_lt_succ 31) hc hH hl) fun t ⟨⟨_, r⟩, h⟩ => ?_
  have v := r.vs hc.small
  exact ⟨⟨v.eq, v.mem⟩, holds_le h (a4_le k) hy⟩

/-- An addition of the point for which `R` and `P` are, or none; and the next one's `R` and `P`. -/
theorem madd_ok {s : State} {k : Bool} (hc : Ctx (kPar k) s) {A : J3 p} {R P x y : Fin p} (hH : Holds 0 11 s cK (cX A R P x y))
    {B : J3 p} (hB : B = if k then A else A.next R P) :
    WP isa madd.inline s fun t => Vs par0 s t ∧ ∃ x' y', Holds 0 11 t cK (cX B (B.Z * B.Z * B.Z * y - B.Y) (B.Z * B.Z * x - B.X) x' y') := by
  have e0 : madd.inline = .seq (.block madd1) (.seq (.block (car2I ++ mulI)) (.seq (.block madd2) (.seq (.block (car2I ++ mulI))
    (.seq (.block madd3) (.seq (.block (car2I ++ mulI)) (.block madd4)))))) := rfl
  obtain ⟨x', y', hx⟩ := maX A R P x y k B hB
  have h1 := run_ok pts.fld0 (by decide) ma_run (kPar_par0 hc) hH (fun _ _ => rfl)
  rw [e0]
  have h2 : WP isa (seqC carI car2I sqrI mulI maB) s fun t => WP isa (.block madd4) t fun u =>
      Vs par0 s u ∧ ∃ x' y', Holds 0 11 u cK (cX B (B.Z * B.Z * B.Z * y - B.Y) (B.Z * B.Z * x - B.X) x' y') :=
    WP.mono h1 fun t ⟨v, _, ht⟩ => WP.mono (a4_ok (hc.vs (by cases k <;> decide) ⟨v.eq, v.mem⟩) ht hx) fun u ⟨v', hu⟩ => ⟨v.trans v', x', y', hu⟩
  exact WP.seq (WP.mono (WP.seq_iff.1 h2) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h =>
    WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq (WP.mono (WP.seq_iff.1 h) fun _ h => WP.seq h)))))
end

section
/-! ## The selection -/

/-- `vpternlogd` by `0xD8`: each bit of `a`, or of `b` where `c` has one. -/
theorem ternlogD8 (a b : BitVec 128) (c : Bool) : ternlog a b (if c then BitVec.allOnes 128 else 0) 0xD8 = if c then b else a := by
  simp only [ternlog, List.range, List.range.loop, List.foldl, show (0xD8 : BitVec 8).getLsbD 0 = false from rfl,
    show (0xD8 : BitVec 8).getLsbD 1 = false from rfl, show (0xD8 : BitVec 8).getLsbD 2 = false from rfl,
    show (0xD8 : BitVec 8).getLsbD 3 = true from rfl, show (0xD8 : BitVec 8).getLsbD 4 = true from rfl,
    show (0xD8 : BitVec 8).getLsbD 5 = false from rfl, show (0xD8 : BitVec 8).getLsbD 6 = true from rfl,
    show (0xD8 : BitVec 8).getLsbD 7 = true from rfl, Nat.testBit, Nat.reduceShiftRight, Nat.reduceAnd,
    Nat.reduceBNe, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  cases c
  all_goals
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, Bool.false_eq_true, ↓reduceIte,
      show (0 : BitVec 128).getLsbD j = false from BitVec.getLsbD_zero, hj, decide_true, Bool.true_and]
    generalize a.getLsbD j = x; generalize b.getLsbD j = y
    revert x y; decide

/-- What code keeps that writes only the vector registers from `a` up to `b`. -/
structure VO (a b : Nat) (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  z : ∀ r < 16, r < a ∨ b ≤ r → ∀ j < 4, t.zlane (xr r) j = s.zlane (xr r) j

theorem VO.trans {a b : Nat} {s t u : State} (h : VO a b s t) (h' : VO a b t u) : VO a b s u :=
  ⟨h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr, fun r hr hb j hj => (h'.z r hr hb j hj).trans (h.z r hr hb j hj)⟩
theorem VO.mono {a b a' b' : Nat} {s t : State} (h : VO a b s t) (ha : a' ≤ a) (hb : b ≤ b') : VO a' b' s t :=
  ⟨h.gpr, h.mem, h.rd, h.wr, fun r hr hb j hj => h.z r hr (by omega) j hj⟩

theorem xr_inj {i j : Nat} (hi : i < 16) (hj : j < 16) (h : i ≠ j) : xr i ≠ xr j := by
  have : ∀ i < 16, ∀ j < 16, i ≠ j → xr i ≠ xr j := by decide
  exact this i hi j hj h

/-- Registers `m` up are all of the bits of `e`. -/
def Msk (m l e : Nat) (s : State) : Prop := ∀ i < l, ∀ j < 4, s.zlane (xr (m + i)) j = if e.testBit i then BitVec.allOnes 128 else 0

/-- `zmm r` is the 64 bytes at `A`. -/
def IsZ (s : State) (r : Nat) (A : Addr) : Prop := ∀ j < 4, s.zlane (xr r) j = (s.mem.readW A 512).extractLsb' (128 * j) 128

theorem load_ok {s : State} {r : Nat} (hr : r < 16) {m : MemOp} (h : InRegions (s.rd ++ s.wr) (s.ea m) 64) {Q : State → Prop}
    (k : ∀ t, VO r (r + 1) s t → IsZ t r (s.ea m) → Q t) : WP isa (.block [.vmovdqu32Load (xr r) m]) s Q := by
  have e0 : exec (.vmovdqu32Load (xr r) m) s = some (s.setZ (xr r) ((s.mem.readW (s.ea m) 512).extractLsb' 0 128) ((s.mem.readW (s.ea m) 512).extractLsb' 128 128)
      ((s.mem.readW (s.ea m) 512).extractLsb' 256 128) ((s.mem.readW (s.ea m) 512).extractLsb' 384 128)) := by
    simp only [exec, State.load512, h, ite_true, Option.map_some]
  refine WP.block_cons_iff.2 ⟨_, e0, WP.block_nil (k _ ⟨rfl, rfl, rfl, rfl, fun r' hr' hb j hj => ?_⟩ fun j hj => ?_)⟩
  · rw [State.zlane_setZ _ _ _ _ _ _ _ hj, ite_eq_right (xr_inj hr' hr (by omega))]
  · rw [State.zlane_setZ _ _ _ _ _ _ _ hj, ite_eq_left rfl]
    exact pick4_lanes (fun j => BitVec.extractLsb' (128 * j) 128 (s.mem.readW (s.ea m) 512)) hj

theorem tree_ok (len m : Nat) {e : Nat} {A : Addr} : ∀ (l o r : Nat), r + l < m → m + l ≤ 16 → ∀ {s : State}, s.gpr .rdx = A → Msk m l e s →
    (∀ i < 2 ^ l, InRegions (s.rd ++ s.wr) (A + BitVec.ofNat 64 (o + i * len)) 64) →
    WP isa (.block (tree len m l o r)) s fun t => VO r (r + l + 1) s t ∧ IsZ t r (A + BitVec.ofNat 64 (o + e % 2 ^ l * len))
  | 0, o, r, hr, hm, s, hd, _, hA => by
    have h0 := hA 0 (by decide)
    have ea : s.ea (at_ .rdx o) = A + BitVec.ofNat 64 o := by rw [Fe48.X86_64.P521.ea_at, hd]
    rw [Nat.zero_mul, Nat.add_zero, ← ea] at h0
    refine load_ok (by omega) h0 fun t v z => ⟨v, ?_⟩
    rw [Nat.pow_zero, Nat.mod_one, Nat.zero_mul, Nat.add_zero, ← ea]; exact z
  | l + 1, o, r, hr, hm, s, hd, hM, hA => by
    have hp : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by omega
    simp only [tree, List.append_assoc]
    rw [WP.block_append_iff]
    have ha : ∀ i < 2 ^ l, InRegions (s.rd ++ s.wr) (A + BitVec.ofNat 64 (o + i * len)) 64 := fun i hi => hA i (by omega)
    have hb : ∀ i < 2 ^ l, InRegions (s.rd ++ s.wr) (A + BitVec.ofNat 64 (o + 2 ^ l * len + i * len)) 64 := fun i hi => by
      have := hA (2 ^ l + i) (by omega)
      rwa [Nat.add_mul, ← Nat.add_assoc] at this
    refine WP.mono (tree_ok len m (e := e) (A := A) l o r (by omega) (by omega) hd (fun i hi => hM i (by omega)) ha) fun a ⟨va, za⟩ => ?_
    have hM' : Msk m l e a := fun i hi j hj => by rw [va.z _ (by omega) (by omega) j hj]; exact hM i (by omega) j hj
    rw [WP.block_append_iff]
    refine WP.mono (tree_ok len m (e := e) (A := A) l (o + 2 ^ l * len) (r + 1) (by omega) (by omega) (by rw [va.gpr]; exact hd) hM'
      (by rw [va.rd, va.wr]; exact hb)) fun b ⟨vb, zb⟩ => ?_
    have vab := (va.mono (Nat.le_refl _) (by omega)).trans (vb.mono (a' := r) (b' := r + (l + 1) + 1) (by omega) (by omega))
    refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ⟨vab.trans ⟨rfl, rfl, rfl, rfl, fun r' hr' hb j hj => ?_⟩, fun j hj => ?_⟩⟩
    · show (State.setZ _ _ _ _ _ _).zlane _ _ = _
      rw [State.zlane_setZ _ _ _ _ _ _ _ hj, ite_eq_right (xr_inj hr' (by omega) (by omega))]
    · show (State.setZ _ _ _ _ _ _).zlane _ _ = _
      rw [State.zlane_setZ _ _ _ _ _ _ _ hj, ite_eq_left rfl,
        pick4_lanes (fun j => ternlog (b.zlane (xr r) j) (b.zlane (xr (r + 1)) j) (b.zlane (xr (m + l)) j) 0xD8) hj]
      have hc : b.zlane (xr (m + l)) j = if e.testBit l then BitVec.allOnes 128 else 0 := by
        rw [vab.z _ (by omega) (by omega) j hj]; exact hM l (by omega) j hj
      show ternlog (b.zlane (xr r) j) (b.zlane (xr (r + 1)) j) (b.zlane (xr (m + l)) j) 0xD8 = _
      rw [hc, ternlogD8, vb.z r (by omega) (by omega) j hj, za j hj, zb j hj]
      show _ = (b.mem.readW _ 512).extractLsb' _ _
      rw [vb.mem]
      have he : e % 2 ^ (l + 1) = e % 2 ^ l + if e.testBit l then 2 ^ l else 0 := by
        rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
        have := Nat.mod_two_eq_zero_or_one (e / 2 ^ l)
        rcases this with h | h <;> simp [h]
      rw [he]
      split
      · rw [Nat.add_mul, Nat.add_assoc o, Nat.add_comm (2 ^ l * len)]
      · rfl
end

section
/-- What `select` takes for entry `e`: its low six bits are `e`'s. -/
def Ix (x : BitVec 64) (e : Nat) : Prop := ∀ b < 6, (0 : BitVec 64) - x <<< (63 - b) >>> 63 = if e.testBit b then BitVec.allOnes 64 else 0

theorem maskG_ok {s : State} {e b : Nat} (hb : b < 6) (h8 : Ix (s.gpr .r8) e) :
    WP isa (.block [.mov .rax (.reg .r8), .shift .shl .rax (63 - b), .shift .shr .rax 63, .alu32 .xor .rcx (.reg .rcx), .alu .sub .rcx (.reg .rax)]) s fun t =>
      (t.gpr .rcx = (if e.testBit b then BitVec.allOnes 64 else 0) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx] s t := by
  rw [← h8 b hb]
  refine wpk _ ?_ rfl
  have b1 : 1 ≤ 63 - b := by omega
  have b2 : 63 - b ≤ 63 := by omega
  generalize 63 - b = c at b1 b2 ⊢
  xrun [b1, b2]
  rfl

theorem vmask_ok {s : State} {i : Nat} {c : Bool} (hi : i < 16) (hc : s.gpr .rcx = if c then BitVec.allOnes 64 else 0) :
    WP isa (.block [.vop (.vmovq (xr i) .rcx), .zop (.vpbroadcastq (xr i) (xr i))]) s fun t => VO i (i + 1) s t ∧
      ∀ j < 4, t.zlane (xr i) j = if c then BitVec.allOnes 128 else 0 := by
  refine WP.block_cons_iff.2 ⟨s.setV .l128 (xr i) ((0 : BitVec 64) ++ s.gpr .rcx) 0, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ⟨⟨rfl, rfl, rfl, rfl, fun r hr hb j hj => ?_⟩, fun j hj => ?_⟩⟩⟩
  · show ((ZOp.vpbroadcastq _ _).exec _).zlane _ _ = _
    rw [zlane_vpbroadcastq _ _ _ _ hj, ite_eq_right (xr_inj hr hi (by omega)), State.zlane_setV128 _ _ _ _ _ hj, ite_eq_right (xr_inj hr hi (by omega))]
  · show ((ZOp.vpbroadcastq _ _).exec _).zlane _ _ = _
    rw [zlane_vpbroadcastq _ _ _ _ hj, ite_eq_left rfl]
    have e : (s.setV .l128 (xr i) ((0 : BitVec 64) ++ s.gpr .rcx) 0).xmm (xr i) = (0 : BitVec 64) ++ s.gpr .rcx := by
      show (if xr i = xr i then _ else _) = _
      rw [ite_eq_left rfl]
    rw [e, hc]
    cases c <;> decide

/-- Registers, as `VO`, and the general-purpose ones `rs`. -/
structure VK (rs : List Reg) (a b : Nat) (s t : State) : Prop where
  keep : KeepRegs rs s t
  mem : t.mem = s.mem
  z : ∀ r < 16, r < a ∨ b ≤ r → ∀ j < 4, t.zlane (xr r) j = s.zlane (xr r) j

theorem zvk {c : Prog isa} (hc : scalCode c = true) {s : State} {Q : State → Prop} (h : WP isa c s Q) :
    WP isa c s fun t => Q t ∧ ∀ r j, t.zlane r j = s.zlane r j := by
  exact WP.mono (WP.zvecKeep hc h) fun t ⟨q, x, y, z⟩ => ⟨q, fun r j => by simp only [State.zlane, State.lane, x, y, z]⟩

theorem mask_ok {s : State} {e b : Nat} (hb : b < 6) (h8 : Ix (s.gpr .r8) e) :
    WP isa (.block (mask b)) s fun t => VK [.rax, .rcx] (10 + b) (10 + b + 1) s t ∧ ∀ j < 4, t.zlane (xr (10 + b)) j = if e.testBit b then BitVec.allOnes 128 else 0 := by
  show WP isa (.block ([.mov .rax (.reg .r8), .shift .shl .rax (63 - b), .shift .shr .rax 63, .alu32 .xor .rcx (.reg .rcx), .alu .sub .rcx (.reg .rax)] ++
    [.vop (.vmovq (xr (10 + b)) .rcx), .zop (.vpbroadcastq (xr (10 + b)) (xr (10 + b)))])) s _
  rw [WP.block_append_iff]
  refine WP.mono (zvk rfl (maskG_ok hb h8)) fun t ⟨⟨⟨tc, tm⟩, kt⟩, zt⟩ => ?_
  refine WP.mono (vmask_ok (i := 10 + b) (by omega) tc) fun u ⟨v, zu⟩ => ⟨⟨kt.trans ⟨fun _ _ => by rw [v.gpr], v.rd, v.wr⟩, v.mem.trans tm, fun r hr hb j hj => ?_⟩, zu⟩
  rw [v.z r hr hb j hj, zt]

theorem masks_ok {s : State} {e : Nat} (h8 : Ix (s.gpr .r8) e) : ∀ n ≤ 6,
    WP isa (.block ((List.range n).flatMap mask)) s fun t => VK [.rax, .rcx] 10 16 s t ∧ Msk 10 n e t
  | 0, _ => WP.block_nil ⟨⟨⟨fun _ _ => rfl, rfl, rfl⟩, rfl, fun _ _ _ _ _ => rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (masks_ok h8 n (by omega)) fun t ⟨vt, mt⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.mono (mask_ok (e := e) (b := n) (by omega) (by rw [vt.keep.gpr _ (by decide)]; exact h8)) fun u ⟨vu, zu⟩ =>
      ⟨⟨vt.keep.trans vu.keep, vu.mem.trans vt.mem, fun r hr hb j hj => (vu.z r hr (by omega) j hj).trans (vt.z r hr hb j hj)⟩, fun i hi j hj => ?_⟩
    by_cases h : i = n
    · subst h; exact zu j hj
    · rw [vu.z (10 + i) (by omega) (by omega) j hj]; exact mt i (by omega) j hj
end

section
variable {base : Addr}

theorem zmm_ext {s : State} {r : XReg} {v : BitVec 512} (h : ∀ j < 4, s.zlane r j = v.extractLsb' (128 * j) 128) : s.zmm r = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e : (s.zmm r).getLsbD i = (s.zlane r (i / 128)).getLsbD (i % 128) := by
    rw [State.zmm, State.ymm, BitVec.getLsbD_append, BitVec.getLsbD_append, State.zlane]
    rcases (by omega : i / 128 = 0 ∨ i / 128 = 1 ∨ i / 128 = 2 ∨ i / 128 = 3) with q | q | q | q <;> rw [q]
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by decide)]
      show _ = (s.xmm r).getLsbD _
      congr 1; omega
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by decide)]
      show _ = (s.ymmHi r).getLsbD _
      exact congrArg _ (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by decide), BitVec.getLsbD_extractLsb', decide_eq_true (show i % 128 < 128 by omega), Bool.true_and]
      exact congrArg _ (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by decide), BitVec.getLsbD_extractLsb', decide_eq_true (show i % 128 < 128 by omega), Bool.true_and]
      exact congrArg _ (by omega)
  rw [e, h _ (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (show i % 128 < 128 by omega), Bool.true_and, Nat.div_add_mod]

theorem stz_ok {s : State} (hs : Scr s base 8192) {A : Addr} {d : Nat} (hd : d + 64 ≤ 8192) {m : MemOp} (em : s.ea m = base + BitVec.ofNat 64 d) (h : IsZ s 0 A) :
    WP isa (.block [.vmovdqu32Store m .xmm0]) s fun t => (KeepRegs [] s t ∧ Unch base [(d, 64)] s.mem t.mem ∧ ∀ r j, t.zlane r j = s.zlane r j) ∧
      ∀ k < 8, word t.mem base (d + 8 * k) = s.mem.readW (A + BitVec.ofNat 64 (8 * k)) 64 := by
  have r2 : InRegions s.wr (base + BitVec.ofNat 64 d) 64 := in_wr hs hd (by decide)
  have e0 : exec (.vmovdqu32Store m .xmm0) s = some (s.setMem (s.mem.writeW (base + BitVec.ofNat 64 d) (s.mem.readW A 512))) := by
    show s.store512 (s.ea m) (s.zmm (xr 0)) = _
    rw [zmm_ext h, em, State.store512_eq, ite_eq_left r2]
  refine WP.block_cons_iff.2 ⟨_, e0, WP.block_nil ⟨⟨⟨fun _ _ => rfl, rfl, rfl⟩, fun y hy => ?_, fun _ _ => rfl⟩, fun k hk => ?_⟩⟩
  · have h1 := hy (d, 64) (List.mem_singleton.2 rfl)
    refine writeW_byte_off _ _ _ _ ?_
    simp only [Offset.sub_add_eq, Offset.toNat_sub_ofNat, Nat.reduceDiv]
    have := (y - base).isLt
    simp only [VG.Proof.Mont.ofs] at h1
    omega
  · have r1 := readW_writeW_inside s.mem (base + BitVec.ofNat 64 d) (s.mem.readW A 512) (k := 8 * k) (n := 8) (by omega) (by decide)
    have r2 := readW_extract s.mem A (w := 512) (k := 8 * k) (n := 8) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at r1
    exact r1.trans r2

/-- The `n` bytes at `T` are none of the working space's. -/
def Far (base T : Addr) (n : Nat) : Prop := ∀ i < n, 8192 ≤ VG.Proof.Mont.ofs base (T + BitVec.ofNat 64 i)

theorem Far.word {T : Addr} {n : Nat} (h : Far base T n) {m m' : Mem} {W : List (Nat × Nat)} (hU : Unch base W m m') (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    {d : Nat} (hd : d + 8 ≤ n) : m'.readW (T + BitVec.ofNat 64 d) 64 = m.readW (T + BitVec.ofNat 64 d) 64 := by
  refine Mem.readW_congr fun b hb => ?_
  rw [Offset.add_add]
  exact hU _ fun w hw => Or.inr (by have := hW w hw; have := h (d + b) (by omega); omega)

theorem Msk.keep {a b m l e : Nat} {s t : State} (h : Msk m l e s) (hz : ∀ r < 16, r < a ∨ b ≤ r → ∀ j < 4, t.zlane (xr r) j = s.zlane (xr r) j)
    (hb : b ≤ m ∨ m + l ≤ a) (hl : m + l ≤ 16) : Msk m l e t := fun i hi j hj => by
  rw [hz (m + i) (by omega) (by omega) j hj]; exact h i hi j hj

theorem Msk.hi {m a l e : Nat} {s : State} (h : Msk m (a + l) e s) : Msk (m + a) l (e / 2 ^ a) s := fun i hi j hj => by
  rw [Nat.add_assoc, h (a + i) (by omega) j hj, Nat.testBit_div_two_pow, Nat.add_comm i]

theorem Msk.lo {m a l e : Nat} {s : State} (h : Msk m l e s) (ha : a ≤ l) : Msk m a e s := fun i hi j hj => h i (by omega) j hj

/-- A tree's value into the working space. -/
theorem treeSt_ok {s : State} (hs : Scr s base 8192) {len m l o d e : Nat} {A : Addr} {M : MemOp} (hl : l < m) (hm : m + l ≤ 16) (hd : d + 64 ≤ 8192)
    (em : s.ea M = base + BitVec.ofNat 64 d) (hA : s.gpr .rdx = A) (hM : Msk m l e s)
    (hr : ∀ i < 2 ^ l, InRegions (s.rd ++ s.wr) (A + BitVec.ofNat 64 (o + i * len)) 64) :
    WP isa (.block (tree len m l o 0 ++ ([.vmovdqu32Store M .xmm0] : List Instr))) s fun t => (KeepRegs [] s t ∧ Unch base [(d, 64)] s.mem t.mem ∧
      ∀ r < 16, l < r → ∀ j < 4, t.zlane (xr r) j = s.zlane (xr r) j) ∧
      ∀ k < 8, word t.mem base (d + 8 * k) = s.mem.readW (A + BitVec.ofNat 64 (o + e % 2 ^ l * len + 8 * k)) 64 := by
  rw [WP.block_append_iff]
  refine WP.mono (tree_ok len m l o 0 (by omega) hm hA hM hr) fun t ⟨v, z⟩ => ?_
  have kt : KeepRegs [] s t := ⟨fun _ _ => by rw [v.gpr], v.rd, v.wr⟩
  refine WP.mono (stz_ok (hs.of_keepRegs kt (by decide)) (d := d) hd (m := M) (by rw [← em]; unfold State.ea; rw [v.gpr]) z) fun u ⟨⟨ku, uu, zu⟩, w⟩ =>
    ⟨⟨kt.trans ku, by rw [← v.mem]; exact uu, fun r hr hl j hj => (zu _ _).trans (v.z r hr (by omega) j hj)⟩, fun k hk => ?_⟩
  rw [w k hk, v.mem, Offset.add_add]
end

section
variable {base : Addr}

theorem sub_in {L : List Region} {T : Addr} {n o k : Nat} (h : InRegions L T n) (ho : o + k ≤ n) : InRegions L (T + BitVec.ofNat 64 o) k :=
  let ⟨r, hr, c⟩ := h; ⟨r, hr, Region.contains_off c ho⟩

/-- The first columns' entries of the four that the high bits choose. -/
structure SI (base T : Addr) (e : Nat) (s : State) (j : Nat) (t : State) : Prop where
  keep : KeepRegs [.rax, .rcx, .rdx, .r11] s t
  unch : Unch base [(5952, 576)] s.mem t.mem
  rdx : t.gpr .rdx = T + BitVec.ofNat 64 (64 * (9 - j))
  r11 : t.gpr .r11 = base + BitVec.ofNat 64 (5952 + 64 * (9 - j))
  rcx : t.gpr .rcx = BitVec.ofNat 64 j
  msk : Msk 10 6 e t
  val : ∀ i < 8 * (9 - j), word t.mem base (5952 + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (e / 4 * 576 + 8 * i)) 64

theorem sel1_ok {s : State} (hs : Scr s base 8192) {T : Addr} {e j : Nat} (he : e < 64) (hr : InRegions (s.rd ++ s.wr) T 9216) (hT : Far base T 9216)
    (h1 : 1 ≤ j) (hj : j ≤ 9) {t : State} (I : SI base T e s j t) :
    WP isa (.block (tree 576 12 4 0 0 ++ ([.vmovdqu32Store (at_ .r11 0) .xmm0, .alu .add .rdx (.imm 64), .alu .add .r11 (.imm 64), .alu .sub .rcx (.imm 1)] : List Instr))) t
      fun u => SI base T e s (j - 1) u ∧ u.zf = some (decide (j - 1 = 0)) := by
  have ht := hs.of_keepRegs I.keep (by decide)
  rw [show tree 576 12 4 0 0 ++ ([.vmovdqu32Store (at_ .r11 0) .xmm0, .alu .add .rdx (.imm 64), .alu .add .r11 (.imm 64), .alu .sub .rcx (.imm 1)] : List Instr) =
    (tree 576 12 4 0 0 ++ ([.vmovdqu32Store (at_ .r11 0) .xmm0] : List Instr)) ++ [.alu .add .rdx (.imm 64), .alu .add .r11 (.imm 64), .alu .sub .rcx (.imm 1)] by
      rw [List.append_assoc]; rfl, WP.block_append_iff]
  refine WP.mono (treeSt_ok ht (d := 5952 + 64 * (9 - j)) (e := e / 4) (A := T + BitVec.ofNat 64 (64 * (9 - j))) (by decide) (by decide) (by omega)
    (by rw [ea_at, I.r11, BitVec.add_assoc, BitVec.add_zero]) I.rdx (I.msk.hi (a := 2)) fun i hi => ?_) fun u ⟨⟨ku, uu, zu⟩, w⟩ => ?_
  · rw [Offset.add_add]
    refine sub_in ?_ (n := 9216) (by omega)
    rw [I.keep.rd, I.keep.wr]; exact hr
  have h2 : WP isa (.block [.alu .add .rdx (.imm 64), .alu .add .r11 (.imm 64), .alu .sub .rcx (.imm 1)]) u fun v =>
      (v.gpr .rdx = u.gpr .rdx + BitVec.ofNat 64 64 ∧ v.gpr .r11 = u.gpr .r11 + BitVec.ofNat 64 64 ∧ v.gpr .rcx = BitVec.ofNat 64 (j - 1) ∧
        v.zf = some (decide (j - 1 = 0)) ∧ v.mem = u.mem) ∧ KeepRegs [.rdx, .r11, .rcx] u v := by
    refine wpk _ ?_ rfl
    have e8 : u.gpr .rcx = BitVec.ofNat 64 j := by rw [ku.gpr _ (by decide)]; exact I.rcx
    have i1 : (64 : BitVec 32).signExtend 64 = BitVec.ofNat 64 64 := by decide
    have i3 : (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 := by decide
    have i4 : BitVec.ofNat 64 j - BitVec.ofNat 64 1 = BitVec.ofNat 64 (j - 1) ∧ (BitVec.ofNat 64 (j - 1) == 0) = decide (j - 1 = 0) := by
      have : ∀ j < 10, 1 ≤ j → BitVec.ofNat 64 j - BitVec.ofNat 64 1 = BitVec.ofNat 64 (j - 1) ∧ (BitVec.ofNat 64 (j - 1) == 0) = decide (j - 1 = 0) := by decide
      exact this j (by omega) h1
    xrun [e8, i1, i3, i4.1, i4.2]
  refine WP.mono (zvk rfl h2) fun v ⟨⟨⟨vd, v11, vc, vz, vm⟩, kv⟩, zv⟩ => ⟨⟨(I.keep.trans (ku.mono (by decide))).trans (kv.mono (by decide)), ?_, ?_, ?_, vc, ?_, fun i hi => ?_⟩, vz⟩
  · rw [vm]; exact (I.unch.trans uu).cover fun w hw => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨_, List.mem_singleton.2 rfl, by omega, by omega⟩
      · exact ⟨_, List.mem_singleton.2 rfl, by dsimp only; omega, by dsimp only; omega⟩
  · rw [vd, ku.gpr _ (by decide), I.rdx, Offset.add_add]; congr 2; omega
  · rw [v11, ku.gpr _ (by decide), I.r11, Offset.add_add]; congr 2; omega
  · exact I.msk.keep (a := 0) (b := 5) (fun r hr hb i hi => (zv _ _).trans (zu r hr (by omega) i hi)) (by decide) (by decide)
  · rw [vm]
    by_cases h : i < 8 * (9 - j)
    · rw [uu.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by have := hs.nowrap; omega)]
      exact I.val i h
    · have := w (i - 8 * (9 - j)) (by omega)
      rw [show 5952 + 64 * (9 - j) + 8 * (i - 8 * (9 - j)) = 5952 + 8 * i by omega, Offset.add_add, hT.word I.unch (by simp) (by omega)] at this
      rw [this]; congr 3; omega

/-- A column of the entry that the low bits choose. -/
theorem sel2_ok {s : State} (hs : Scr s base 8192) {e c : Nat} (hc : c ≤ 80) (hd : s.gpr .rdx = base + BitVec.ofNat 64 5952) (hM : Msk 10 6 e s) :
    WP isa (.block (tree 144 10 2 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr))) s fun t => (KeepRegs [] s t ∧ Unch base [(5632 + c, 64)] s.mem t.mem ∧ Msk 10 6 e t) ∧
      ∀ k < 8, word t.mem base (5632 + c + 8 * k) = word s.mem base (5952 + (e % 4 * 144 + c + 8 * k)) :=
  WP.mono (treeSt_ok hs (d := 5632 + c) (e := e) (A := base + BitVec.ofNat 64 5952) (by decide) (by decide) (by omega)
    (by rw [ea_sc, hs.rdi]; rfl) hd (hM.lo (a := 2) (by decide)) fun i hi => by rw [Offset.add_add]; exact in_rd hs (by omega) (by decide)) fun t ⟨⟨k, u, z⟩, w⟩ =>
    ⟨⟨k, u, hM.keep (a := 0) (b := 3) (fun r hr hb i hi => z r hr (by omega) i hi) (by decide) (by decide)⟩, fun k hk => by
      rw [w k hk, Offset.add_add]
      show _ = s.mem.readW (base + BitVec.ofNat 64 _) 64
      congr 3; omega⟩

theorem select_ok {s : State} (hs : Scr s base 8192) {T : Addr} {e : Nat} (he : e < 64) (h8 : Ix (s.gpr .r8) e) (hd : s.gpr .rdx = T)
    (hr : InRegions (s.rd ++ s.wr) T 9216) (hT : Far base T 9216) :
    WP isa select s fun t => KeepRegs [.rax, .rcx, .rdx, .r11] s t ∧ Unch base [(5632, 144), (5952, 576)] s.mem t.mem ∧
      ∀ i < 18, word t.mem base (5632 + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (144 * e + 8 * i)) 64 := by
  unfold select
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (masks_ok h8 6 (by decide)) fun a ⟨va, ma⟩ => ?_
  have h0 : WP isa (.block [.mov .r11 (.reg .rdi), .alu .add .r11 (.imm (BitVec.ofNat 32 E4)), .mov32 .rcx (.imm 9)]) a fun b =>
      (b.gpr .r11 = a.gpr .rdi + BitVec.ofNat 64 5952 ∧ b.gpr .rcx = BitVec.ofNat 64 9 ∧ b.mem = a.mem) ∧ KeepRegs [.r11, .rcx] a b := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 E4).signExtend 64 = BitVec.ofNat 64 5952 := by decide
    xrun [i1]
  refine WP.mono (zvk rfl h0) fun b ⟨⟨⟨b11, bc, bm⟩, kb⟩, zb⟩ => ?_
  have kab := (va.keep.mono (rs' := [.rax, .rcx, .rdx, .r11]) (by decide)).trans (kb.mono (by decide))
  refine WP.seq (WP.mono (countLoop_ok (n := 9) (Inv := SI base T e s) (Q := SI base T e s 0) (fun j t h1 hj I => sel1_ok hs he hr hT h1 hj I) (fun t h => h) (by decide)
    ⟨kab, by rw [bm, va.mem]; exact Unch.refl _ _ _, by rw [kb.gpr _ (by decide), va.keep.gpr _ (by decide), hd, Nat.sub_self, Nat.mul_zero, BitVec.add_zero],
      by rw [b11, va.keep.gpr _ (by decide), hs.rdi], bc,
      ma.keep (a := 0) (b := 0) (fun r _ _ i _ => zb _ _) (by decide) (by decide), fun i hi => absurd hi (Nat.not_lt_zero i)⟩) fun t I => ?_)
  have ht := hs.of_keepRegs I.keep (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E4))]) t fun u =>
      (u.gpr .rdx = t.gpr .rdi + BitVec.ofNat 64 5952 ∧ u.mem = t.mem) ∧ KeepRegs [.rdx] t u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 E4).signExtend 64 = BitVec.ofNat 64 5952 := by decide
    xrun [i1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zvk rfl h3) fun u ⟨⟨⟨ud, um⟩, ku⟩, zu⟩ => ?_
  have hu := ht.of_keepRegs ku (by decide)
  have mu : Msk 10 6 e u := I.msk.keep (a := 0) (b := 0) (fun r _ _ i _ => zu _ _) (by decide) (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel2_ok hu (c := 0) (by decide) (by rw [ud, ht.rdi]) mu) fun v ⟨⟨kv, uv, mv⟩, wv⟩ => ?_
  have hv := hu.of_keepRegs kv (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel2_ok hv (c := 64) (by decide) (by rw [kv.gpr _ (by decide), ud, ht.rdi]) mv) fun w ⟨⟨kw, uw, mw⟩, ww⟩ => ?_
  have hw := hv.of_keepRegs kw (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel2_ok hw (c := 80) (by decide) (by rw [kw.gpr _ (by decide), kv.gpr _ (by decide), ud, ht.rdi]) mw) fun x ⟨⟨kx, ux, _⟩, wx⟩ => ?_
  refine WP.mono (vz_ok x) fun y ⟨ym, ky⟩ => ?_
  have nw := hs.nowrap
  refine ⟨((((I.keep.trans (ku.mono (by decide))).trans (kv.mono (by decide))).trans (kw.mono (by decide))).trans (kx.mono (by decide))).trans (ky.mono (by decide)), ?_, fun i hi => ?_⟩
  · rw [ym]
    refine ((((um ▸ I.unch).trans uv).trans uw).trans ux).cover fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ((rfl | rfl) | rfl) | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), by decide, by decide⟩
    all_goals exact ⟨_, List.mem_cons_self, by decide, by decide⟩
  · have key (i : Nat) (hi : i < 18) : word u.mem base (5952 + (e % 4 * 144 + 8 * i)) = s.mem.readW (T + BitVec.ofNat 64 (144 * e + 8 * i)) 64 := by
      rw [um, show e % 4 * 144 + 8 * i = 8 * (e % 4 * 18 + i) by omega, I.val _ (by omega)]
      congr 3; omega
    have kv (m : Nat) (hm : m < 72) : word v.mem base (5952 + 8 * m) = word u.mem base (5952 + 8 * m) :=
      uv.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
    have kw (m : Nat) (hm : m < 72) : word w.mem base (5952 + 8 * m) = word v.mem base (5952 + 8 * m) :=
      uw.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
    rw [ym, ← key i hi, show e % 4 * 144 + 8 * i = 8 * (e % 4 * 18 + i) by omega]
    by_cases h : 10 ≤ i
    · have := wx (i - 10) (by omega)
      rw [show 5632 + 80 + 8 * (i - 10) = 5632 + 8 * i by omega, show e % 4 * 144 + 80 + 8 * (i - 10) = 8 * (e % 4 * 18 + i) by omega] at this
      rw [this, kw _ (by omega), kv _ (by omega)]
    · rw [ux.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
      by_cases h8 : 8 ≤ i
      · have := ww (i - 8) (by omega)
        rw [show 5632 + 64 + 8 * (i - 8) = 5632 + 8 * i by omega, show e % 4 * 144 + 64 + 8 * (i - 8) = 8 * (e % 4 * 18 + i) by omega] at this
        rw [this, kv _ (by omega)]
      · rw [uw.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
        have := wv i (by omega)
        rw [Nat.add_zero, Nat.add_zero, show e % 4 * 144 + 8 * i = 8 * (e % 4 * 18 + i) by omega] at this
        exact this
end

section
variable {base : Addr}

/-- Booth's digit `j` and its sign, from the bits of `2 k` from `7 j` on. -/
def dbits (k j : Nat) : Nat := 2 * k / 2 ^ (7 * j) % 256

theorem dbits_car (k j : Nat) : bcar 7 k (j + 1) = dbits k j / 128 ∧ combWin 7 k j = dbits k j / 2 ∧ bcar 7 k j = dbits k j % 2 := by
  have h1 : combWin 7 k j = dbits k j / 2 := by
    unfold dbits combWin
    rw [show 256 = 2 * 2 ^ 7 from rfl, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ (7 * j)), ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨?_, h1, ?_⟩
  · rw [bcar_succ (by decide), h1, Nat.div_div_eq_div_mul]
  · unfold dbits bcar
    rw [Nat.mod_mod_of_dvd _ (by decide)]
    cases j with
    | zero => simp
    | succ j =>
      rw [ite_eq_right (by omega), show 7 * (j + 1) = 7 * (j + 1) - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm (2 ^ _), ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by decide), Nat.add_sub_cancel]

theorem dbits_mag (k j : Nat) : bmag 7 k j = if 128 ≤ dbits k j then (256 - dbits k j) / 2 else (dbits k j + 1) / 2 := by
  obtain ⟨h1, h2, h3⟩ := dbits_car k j
  have : dbits k j < 256 := Nat.mod_lt _ (by decide)
  rw [bmag_eq (by decide), h1, h2, h3]
  split <;> split <;> omega

theorem dA_num (k j : Nat) : 2 ^ 64 * k / 2 ^ (8 * ((7 * j + 63) / 8)) % 2 ^ 64 / 2 ^ ((7 * j + 63) % 8) % 2 ^ 8 = dbits k j := by
  have h4 : 2 ^ 64 = 2 ^ ((7 * j + 63) % 8) * 2 ^ (64 - (7 * j + 63) % 8) := by rw [← Nat.pow_add]; congr 1; omega
  have h5 : 2 ^ (8 * ((7 * j + 63) / 8)) * 2 ^ ((7 * j + 63) % 8) = 2 ^ 63 * 2 ^ (7 * j) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have h6 : 2 ^ 64 * k = 2 ^ 63 * (2 * k) := by rw [← Nat.mul_assoc]
  have h7 (N : Nat) : N / 2 ^ (8 * ((7 * j + 63) / 8)) % 2 ^ 64 / 2 ^ ((7 * j + 63) % 8) % 2 ^ 8 = N / (2 ^ 63 * 2 ^ (7 * j)) % 2 ^ 8 := by
    rw [h4, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.div_div_eq_div_mul, h5]
  rw [h7, h6, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos 63)]; rfl

theorem dA_ok {s : State} (hs : Scr s base 8192) {j k : Nat} (hj : j < 75) (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hN : wordsVal s.mem base 5824 10 = 2 ^ 64 * k) :
    WP isa (.block [.mov .rcx (.reg .rbx), .shift .shl .rcx 3, .alu .sub .rcx (.reg .rbx), .alu .add .rcx (.imm 63), .mov .rdx (.reg .rcx), .shift .shr .rdx 3,
      .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx KD)), .alu .and .rcx (.imm 7), .shiftCl .shr .rax, .alu .and .rax (.imm 255)]) s fun t =>
      (t.gpr .rax = BitVec.ofNat 64 (dbits k j) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  have r := in_rd hs (d := 5824 + (7 * j + 63) / 8) (n := 8) (by omega) (by decide)
  have u := uword (m := s.mem) (base := base) (d := 5824) (b := (7 * j + 63) / 8) (n := 10) (by omega)
  rw [hN] at u
  have e1 : ∀ j < 75, BitVec.ofNat 64 j <<< 3 - BitVec.ofNat 64 j + 63 = BitVec.ofNat 64 (7 * j + 63) := by decide
  have e1' := e1 j hj
  have e3 : ∀ j < 75, (BitVec.ofNat 64 (7 * j + 63)) >>> 3 = BitVec.ofNat 64 ((7 * j + 63) / 8) ∧ BitVec.ofNat 64 (7 * j + 63) &&& 7 = BitVec.ofNat 64 ((7 * j + 63) % 8) := by decide
  obtain ⟨e3', e2'⟩ := e3 j hj
  have e3 : ∀ (a : BitVec 64), a + base + BitVec.ofNat 64 5824 = base + (a + BitVec.ofNat 64 5824) := fun a => by rw [BitVec.add_comm a, BitVec.add_assoc]
  have e4 : BitVec.ofNat 64 ((7 * j + 63) / 8) + BitVec.ofNat 64 5824 = BitVec.ofNat 64 (5824 + (7 * j + 63) / 8) := by rw [← BitVec.ofNat_add, Nat.add_comm]
  have hv : word s.mem base (5824 + (7 * j + 63) / 8) >>> ((7 * j + 63) % 8) &&& 255 = BitVec.ofNat 64 (dbits k j) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, u, Nat.shiftRight_eq_div_pow, show (255 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat, dA_num, Nat.mod_eq_of_lt (by have : dbits k j < 256 := Nat.mod_lt _ (by decide)
                                                       omega)]
  refine wpk _ ?_ rfl
  have k0 : KD = 5824 := rfl
  have e5 : BitVec.signExtend 64 (63 : BitVec 32) = 63 := by decide
  have e6 : BitVec.signExtend 64 (7 : BitVec 32) = 7 := by decide
  have e7 : BitVec.signExtend 64 (255 : BitVec 32) = 255 := by decide
  xrun [ea_at, hs.rdi, hb, k0, e1', e3, e4, r, execShiftCl, e5, e6, e7, e2', e3']
  rw [← hv, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt (a := (7 * j + 63) % 8) (by omega)]
  rfl

theorem dB_ok {s : State} {v : Nat} (hv : v < 256) (ha : s.gpr .rax = BitVec.ofNat 64 v) :
    WP isa (.block [.mov .rdx (.reg .rax), .shift .shr .rdx 7, .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.reg .rdx), .alu .xor .rax (.reg .r9), .alu .and .rax (.imm 255), .alu .add .rax (.imm 1), .shift .shr .rax 1]) s
      fun t => (t.gpr .rax = BitVec.ofNat 64 (if 128 ≤ v then (256 - v) / 2 else (v + 1) / 2) ∧ t.gpr .r9 = sg (decide (128 ≤ v)) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rdx, .r9] s t := by
  refine wpk _ ?_ rfl
  have e1 : ∀ v < 256, BitVec.setWidth 64 (0 : BitVec 32) - BitVec.ofNat 64 v >>> 7 = sg (decide (128 ≤ v)) ∧ (((BitVec.ofNat 64 v ^^^ sg (decide (128 ≤ v))) &&& 255) + 1) >>> 1 = BitVec.ofNat 64 (if 128 ≤ v then (256 - v) / 2 else (v + 1) / 2) := by decide +kernel
  obtain ⟨e2, e3⟩ := e1 v hv
  have e6 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
  have e7 : BitVec.signExtend 64 (255 : BitVec 32) = 255 := by decide
  xrun [ha, e2, e3, e6, e7]

theorem digit_eq : Comb.digit = ([.mov .rcx (.reg .rbx), .shift .shl .rcx 3, .alu .sub .rcx (.reg .rbx), .alu .add .rcx (.imm 63), .mov .rdx (.reg .rcx), .shift .shr .rdx 3,
      .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx KD)), .alu .and .rcx (.imm 7), .shiftCl .shr .rax, .alu .and .rax (.imm 255)] : List Instr) ++
    ([.mov .rdx (.reg .rax), .shift .shr .rdx 7, .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.reg .rdx), .alu .xor .rax (.reg .r9), .alu .and .rax (.imm 255), .alu .add .rax (.imm 1), .shift .shr .rax 1] : List Instr) := rfl

/-- The digit's magnitude and its sign. -/
theorem digit_ok {s : State} (hs : Scr s base 8192) {j k : Nat} (hj : j < 75) (hb : s.gpr .rbx = BitVec.ofNat 64 j) (hN : wordsVal s.mem base 5824 10 = 2 ^ 64 * k) :
    WP isa (.block Comb.digit) s fun t => (t.gpr .rax = BitVec.ofNat 64 (bmag 7 k j) ∧ t.gpr .r9 = sg (decide (bcar 7 k (j + 1) = 1)) ∧ t.mem = s.mem) ∧
      KeepRegs [.rax, .rcx, .rdx, .r9] s t := by
  have hv : dbits k j < 256 := Nat.mod_lt _ (by decide)
  rw [digit_eq, WP.block_append_iff]
  refine WP.mono (dA_ok hs hj hb hN) fun a ⟨⟨a1, am⟩, ka⟩ => ?_
  refine WP.mono (dB_ok hv a1) fun t ⟨⟨t1, t9, tm⟩, kt⟩ => ⟨⟨by rw [t1, dbits_mag], ?_, tm.trans am⟩, (ka.mono (by decide)).trans (kt.mono (by decide))⟩
  have e : decide (128 ≤ dbits k j) = decide (bcar 7 k (j + 1) = 1) := decide_eq_decide.2 (by rw [(dbits_car k j).1]; omega)
  rw [t9, e]

theorem ix_mag {m : Nat} (hm : m ≤ 64) : Ix (BitVec.ofNat 64 m - 1) (if m = 0 then 63 else m - 1) := by
  have : ∀ m < 65, ∀ b < 6, (0 : BitVec 64) - (BitVec.ofNat 64 m - 1) <<< (63 - b) >>> 63 = if (if m = 0 then 63 else m - 1).testBit b then BitVec.allOnes 64 else 0 := by decide +kernel
  exact this m (by omega)

/-- The entry's number, and the mask of a digit that is zero. -/
theorem entry_ok {s : State} {m : Nat} (hm : m ≤ 64) (ha : s.gpr .rax = BitVec.ofNat 64 m) :
    WP isa (.block entry) s fun t => (Ix (t.gpr .r8) (if m = 0 then 63 else m - 1) ∧ t.gpr .r12 = sg (decide (m = 0)) ∧ t.mem = s.mem) ∧ KeepRegs [.r8, .r12] s t := by
  refine wpk _ (WP.mono (Q := fun t : State => t.gpr .r8 = BitVec.ofNat 64 m - 1 ∧ t.gpr .r12 = sg (decide (m = 0)) ∧ t.mem = s.mem) ?_ fun t ⟨h8, h12, tm⟩ => ⟨h8 ▸ ix_mag hm, h12, tm⟩) rfl
  have e6 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
  unfold entry
  xrun [ha, e6]
  have e : ∀ m < 65, 0#64 - BitVec.setWidth 64 (BitVec.ofBool (decide ((BitVec.ofNat 64 m).toNat < BitVec.toNat (1 : BitVec 64)))) = sg (decide (m = 0)) := by decide +kernel
  exact e m (by omega)

/-- The digit's table. -/
theorem table_ok {s : State} {j : Nat} (hj : j < 75) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block table) s fun t => (t.gpr .rdx = s.syms "VG_P521_COMB" + BitVec.ofNat 64 (9216 * j) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold table
  xrun [hb]
  have e : (BitVec.ofNat 64 j).toNat * (BitVec.setWidth 64 (9216 : BitVec 32)).toNat = 9216 * j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]; rfl
  rw [e]
  rfl
end

section
variable {base T : Addr}

theorem words_eq {m m' : Mem} {B B' : Addr} : ∀ (n a b : Nat), (∀ i < n, word m B (a + 8 * i) = word m' B' (b + 8 * i)) → wordsVal m B a n = wordsVal m' B' b n
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
    simp only [wordsVal]
    rw [words_eq n (a + 8) (b + 8) fun i hi => by have := h (i + 1) (by omega)
                                                  rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_right_comm a, Nat.add_right_comm b] at this; exact this,
      show word m B a = word m' B' b from h 0 (by omega)]

/-- The tables: entry `e` of table `j` is `xy j e`. -/
structure Tab (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (s : State) : Prop where
  sym : s.syms "VG_P521_COMB" = T
  rd : InRegions (s.rd ++ s.wr) T 691200
  far : Far base T 691200
  val : ∀ j < 75, ∀ e < 64, (wordsVal s.mem T (9216 * j + 144 * e) 9 < p ∧ wordsVal s.mem T (9216 * j + 144 * e + 72) 9 < p) ∧
    xy j e = (toM p (2 ^ (64 * 9)) (wordsVal s.mem T (9216 * j + 144 * e) 9), toM p (2 ^ (64 * 9)) (wordsVal s.mem T (9216 * j + 144 * e + 72) 9))

theorem Tab.word {xy : Nat → Nat → Fin p × Fin p} {s : State} (h : Tab base T xy s) {m : Mem} {W : List (Nat × Nat)} (hU : Unch base W s.mem m) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    {a n : Nat} (ha : a + 8 * n ≤ 691200) : wordsVal m T a n = wordsVal s.mem T a n :=
  words_eq n a a fun _ _ => h.far.word hU hW (by omega)

theorem Tab.next {xy : Nat → Nat → Fin p × Fin p} {s t : State} (h : Tab base T xy s) {rs : List Reg} (k : KeepRegs rs s t) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    (hs : t.syms = s.syms) : Tab base T xy t :=
  ⟨by rw [hs]; exact h.sym, by rw [k.rd, k.wr]; exact h.rd, h.far, fun j hj e he => by
    rw [h.word hU hW (by omega), h.word hU hW (by omega)]; exact h.val j hj e he⟩

/-- The accumulator's elements. -/
def cS : List Ent := [⟨147, 0, 1⟩, ⟨147, 1, 1⟩, ⟨147, 2, 2⟩, ⟨147, 3, 4⟩, ⟨158, 2, 3⟩, ⟨158, 3, 5⟩]

def svO : List Out := ((List.range 6).map fun i => ⟨(cS.getD i .zero).b, (cS.getD i .zero).k, t1 (4 + i)⟩) ++ [⟨136, 0, t1 0⟩, ⟨136, 1, t1 1⟩]
theorem sv_chk : linChk par0 11 (one4 ++ cS) svO ((List.range 11).map fun i => sts 11 SLOTS Impl.Fe48.X86_64.SE i i) = some () := by decide +kernel
theorem sv_le : LeK (outK (one4 ++ cS) svO) cK := by decide +kernel

/-- What the loop writes. -/
def cW : List (Nat × Nat) := [(3328, 1952), (5632, 144), (5952, 576)]

/-- What the loop's code keeps. -/
structure CK (base : Addr) (rs : List Reg) (s t : State) : Prop where
  keep : KeepRegs rs s t
  unch : Unch base cW s.mem t.mem

theorem CK.trans {rs : List Reg} {s t u : State} (h : CK base rs s t) (h' : CK base rs t u) : CK base rs s u :=
  ⟨h.keep.trans h'.keep, (h.unch.trans h'.unch).mono (by simp)⟩

theorem CK.mono {rs rs' : List Reg} {s t : State} (h : CK base rs s t) (hr : ∀ r ∈ rs, r ∈ rs') : CK base rs' s t := ⟨h.keep.mono hr, h.unch⟩

theorem CK.regs {rs : List Reg} {s t : State} (k : KeepRegs rs s t) (hm : t.mem = s.mem) : CK base rs s t := ⟨k, by rw [hm]; exact Unch.refl _ _ _⟩

theorem CK.vs {rs : List Reg} {s t : State} (hdi : s.gpr .rdi = base) (v : Vs par0 s t) : CK base rs s t :=
  ⟨⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩, by have := v.mem; rw [hdi] at this; exact this.cover (by decide)⟩

/-- What the blocks need. -/
structure CR (base : Addr) (s : State) : Prop where
  scr : Scr s base 8192
  kok : KAt base 5312 s.mem
  r10 : s.gpr .r10 = base + BitVec.ofNat 64 5312

theorem CR.ck {rs : List Reg} {s t : State} (h : CR base s) (k : CK base rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) : CR base t :=
  ⟨h.scr.of_keepRegs k.keep hr.1, h.kok.unch k.unch (by decide) (by decide), (k.keep.gpr _ hr.2).trans h.r10⟩

theorem CR.ctx {s : State} (h : CR base s) : Ctx par0 s := ctxG_ok h.scr h.r10 (cst := kwLit) (by decide) h.kok

theorem cS_un {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, 5280 ≤ w.1) {x : Nat → Fin p} (h : Holds 0 11 s cS x) : Holds 0 11 t cS x :=
  holds_un 3328 5280 hs ht hU (fun w hw => Or.inl (hW w hw)) (by decide) h

theorem save_ok {s : State} (hc : CR base s) {b : Bool} (h9 : s.gpr .r9 = sg b) {x y : Fin p} (hE : EntR x y s) {A : J3 p} {R P : Fin p} {x₀ y₀ : Fin p}
    (hA : Holds 0 11 s cS (cX A R P x₀ y₀)) : WP isa (.block saveE) s fun t => CK base [] s t ∧ Holds 0 11 t cK (cX A R P x (sgn b y)) := by
  unfold saveE
  rw [WP.block_append_iff]
  refine WP.mono (sign_ok h9 hE) fun a ⟨⟨ag, am, ar, aw⟩, Ea⟩ => ?_
  have la : CK base [] s a := .regs ⟨fun r _ => by rw [ag], ar, aw⟩ am
  have ra := hc.ck la (by decide)
  have Aa : Holds 0 11 a cS (cX A R P x₀ y₀) := cS_un hc.scr.rdi ra.scr.rdi (W := []) (by rw [am]; exact Unch.refl _ _ _) (by simp) hA
  refine WP.mono (lin_ok (P := par0) (Nat.zero_lt_succ 31) ra.ctx (holds_app Ea Aa) sv_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
  refine ⟨la.trans (.vs ra.scr.rdi (r.vs ra.ctx.small)), holds_le ht sv_le fun i hi => ?_⟩
  have hi : i < 8 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact one_term _ _

/-- The entry that digit `j` selects, if any. -/
def ei (k j : Nat) : Nat := if bmag 7 k j = 0 then 63 else bmag 7 k j - 1

theorem ei_lt (k j : Nat) : ei k j < 64 := by
  have : bmag 7 k j ≤ 64 := bmag_le (by decide) k j
  unfold ei; split <;> omega

/-- What `point` has done when it stores the entry. -/
structure PG (base : Addr) (xy : Nat → Nat → Fin p × Fin p) (k j : Nat) (s g : State) : Prop where
  ck : CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s g
  unch : Unch base [(5632, 144), (5952, 576)] s.mem g.mem
  r9 : g.gpr .r9 = sg (decide (bcar 7 k (j + 1) = 1))
  r12 : g.gpr .r12 = sg (decide (bmag 7 k j = 0))
  ent : EntR (xy j (ei k j)).1 (xy j (ei k j)).2 g

theorem pointG_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 75) (hb : s.gpr .rbx = BitVec.ofNat 64 j)
    (hN : wordsVal s.mem base 5824 10 = 2 ^ 64 * k) {Q : State → Prop} (hQ : ∀ g, PG base xy k j s g → WP isa (.block saveE) g Q) :
    WP isa Impl.Fe48.X86_64.P521.Comb.point s Q := by
  have hs := hc.scr
  have nw := hs.nowrap
  have he := ei_lt k j
  unfold Impl.Fe48.X86_64.P521.Comb.point
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms (digit_ok hs hj hb hN) fun a ⟨⟨a1, a9, am⟩, ka⟩ sa => ?_
  refine WP.mono_syms (entry_ok (bmag_le (by decide) k j) a1) fun b ⟨⟨b8, b12, bm⟩, kb⟩ sb => ?_
  refine WP.mono (table_ok hj (by rw [kb.gpr _ (by decide), ka.gpr _ (by decide), hb])) fun c ⟨⟨cd, cm⟩, kc⟩ => ?_
  have k0 : KeepRegs [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s c := ((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))
  have m0 : c.mem = s.mem := cm.trans (bm.trans am)
  have hc' := hs.of_keepRegs k0 (by decide)
  refine WP.seq (WP.mono (select_ok hc' he (by rw [kc.gpr _ (by decide)]; exact b8) cd (sub_in (by rw [k0.rd, k0.wr]; rw [sb, sa, hT.sym]; exact hT.rd) (by omega))
    fun i hi => by rw [sb, sa, hT.sym, Offset.add_add]; exact hT.far _ (by omega)) fun d ⟨kd, ud, wd⟩ => ?_)
  rw [sb, sa, hT.sym, m0] at wd
  have hd := hc'.of_keepRegs kd (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))]) d fun u =>
      (u.gpr .rdx = d.gpr .rdi + BitVec.ofNat 64 5632 ∧ u.mem = d.mem) ∧ KeepRegs [.rdx] d u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 EN).signExtend 64 = BitVec.ofNat 64 5632 := by decide
    xrun [i1]
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono h3 fun f ⟨⟨fd, fm⟩, kf⟩ => ?_
  have k1 : CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s f :=
    ⟨(k0.trans (kd.mono (by decide))).trans (kf.mono (by decide)), by rw [fm, ← m0]; exact ud.mono (by decide)⟩
  have hf := hc.ck k1 (by decide)
  have fd' : f.gpr .rdx = base + BitVec.ofNat 64 5632 := by rw [fd, hd.rdi]
  have wd' : ∀ i < 18, word f.mem (f.gpr .rdx) (8 * i) = word s.mem T (9216 * j + 144 * ei k j + 8 * i) := fun i hi => by
    have := wd i hi
    rw [← fm, Offset.add_add, ← Nat.add_assoc] at this
    rw [fd', Mont.word, off, Offset.add_add]
    exact this
  have wv (o : Nat) (ho : o = 0 ∨ o = 9) : wordsVal f.mem (f.gpr .rdx) (8 * o) 9 = wordsVal s.mem T (9216 * j + 144 * ei k j + 8 * o) 9 :=
    words_eq 9 _ _ fun i hi => by
      have := wd' (o + i) (by omega)
      rwa [Nat.mul_add, ← Nat.add_assoc] at this
  have tv := hT.val j hj _ he
  rw [WP.block_append_iff]
  have w0 : wordsVal f.mem (f.gpr .rdx) 0 9 = _ := wv 0 (Or.inl rfl)
  have w1 : wordsVal f.mem (f.gpr .rdx) 72 9 = _ := wv 9 (Or.inr rfl)
  refine WP.mono (gEnt_ok (by decide) hf.scr hf.r10 hf.kok (by rw [w0]; exact Nat.lt_trans tv.1.1 p_lt) (by rw [w1]; exact Nat.lt_trans tv.1.2 p_lt) fun o ho => by
    rw [fd', Offset.add_add]; exact in_rd hf.scr (by omega) (by decide)) fun g ⟨⟨gg, gm, gr, gw⟩, He⟩ => ?_
  rw [w0, w1] at He
  have lg : CK base [] f g := .regs ⟨fun r _ => by rw [gg], gr, gw⟩ gm
  have hg := hf.ck lg (by decide)
  have k9 : g.gpr .r9 = sg (decide (bcar 7 k (j + 1) = 1)) := by
    rw [gg, kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide)]; exact a9
  refine hQ g ⟨k1.trans (lg.mono (by simp)), by rw [gm, fm, ← m0]; exact ud, k9, ?_, ?_⟩
  · rw [gg, kf.gpr _ (by decide), kd.gpr _ (by decide), kc.gpr _ (by decide)]; exact b12
  · rw [tv.2]; exact He

theorem point_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 75) (hb : s.gpr .rbx = BitVec.ofNat 64 j)
    (hN : wordsVal s.mem base 5824 10 = 2 ^ 64 * k) {A : J3 p} {R P x₀ y₀ : Fin p} (hA : Holds 0 11 s cS (cX A R P x₀ y₀)) :
    WP isa Impl.Fe48.X86_64.P521.Comb.point s fun t => CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s t ∧ t.gpr .r12 = sg (decide (bmag 7 k j = 0)) ∧
      Holds 0 11 t cK (cX A R P (xy j (ei k j)).1 (sgn (decide (bcar 7 k (j + 1) = 1)) (xy j (ei k j)).2)) :=
  pointG_ok hc hT hj hb hN fun _ h => by
    have hg := hc.ck h.ck (by decide)
    exact WP.mono (save_ok hg h.r9 h.ent (cS_un hc.scr.rdi hg.scr.rdi h.unch (by decide) hA)) fun t ⟨lt, Ht⟩ =>
      ⟨h.ck.trans (lt.mono (by simp)), (lt.keep.gpr _ (by decide)).trans h.r12, Ht⟩

/-- The entry's elements. -/
def eK : List Ent := [⟨136, 0, 1⟩, ⟨136, 1, 1⟩, ⟨136, 2, 1⟩]
def s0O : List Out := [⟨136, 0, t1 0⟩, ⟨136, 1, t1 1⟩, ⟨136, 2, t1 2⟩]
theorem s0_chk : linChk par0 11 one4 s0O ((List.range 11).map fun i => sts 11 SLOTS Impl.Fe48.X86_64.SE i i) = some () := by decide +kernel
theorem s0_le : LeK (outK one4 s0O) eK := by decide +kernel

theorem point0_ok {xy : Nat → Nat → Fin p × Fin p} {s : State} (hc : CR base s) (hT : Tab base T xy s) {j k : Nat} (hj : j < 75) (hb : s.gpr .rbx = BitVec.ofNat 64 j)
    (hN : wordsVal s.mem base 5824 10 = 2 ^ 64 * k) :
    WP isa Impl.Fe48.X86_64.P521.Comb.point s fun t => CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s t ∧
      Holds 0 11 t eK (eX (xy j (ei k j)).1 (sgn (decide (bcar 7 k (j + 1) = 1)) (xy j (ei k j)).2)) :=
  pointG_ok hc hT hj hb hN fun g h => by
    have hg := hc.ck h.ck (by decide)
    unfold saveE
    rw [WP.block_append_iff]
    refine WP.mono (sign_ok h.r9 h.ent) fun a ⟨⟨ag, am, ar, aw⟩, Ea⟩ => ?_
    have la : CK base [] g a := .regs ⟨fun r _ => by rw [ag], ar, aw⟩ am
    have ra := hg.ck la (by decide)
    refine WP.mono (lin_ok (P := par0) (Nat.zero_lt_succ 31) ra.ctx Ea s0_chk) fun t ⟨⟨_, r⟩, ht⟩ => ?_
    refine ⟨(h.ck.trans (la.mono (by simp))).trans ((CK.vs (rs := []) ra.scr.rdi (r.vs ra.ctx.small)).mono (by simp)), holds_le ht s0_le fun i hi => ?_⟩
    have hi : i < 3 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> exact one_term _ _
end

section
section
variable {C : Curve}

/-- A partial sum of an odd number's digits is odd. -/
theorem bpart_odd {k j : Nat} (hk : k % 2 = 1) (hj : 1 ≤ j) : bpart 7 k j % 2 = 1 := by
  have h2 : 2 ^ (7 * j) = 2 * 2 ^ (7 * j - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  unfold bpart
  have h3 : k % 2 ^ (7 * j) % 2 = 1 := by rw [h2, Nat.mod_mul_right_mod, hk]
  have h4 : 2 ^ (7 * j) * bcar 7 k j = 2 * (2 ^ (7 * j - 1) * bcar 7 k j) := by rw [h2, Nat.mul_assoc]
  rw [h4]
  omega

/-- None of them is the point at infinity. -/
theorem bpart_ne (hC : Law C) (hG : onCurve C (G C) = true) {kmax : Nat} (hB : BoothOk C 7 75 kmax) {t : Nat} (ht : 518 ≤ t) (hn : 2 ^ t ≤ C.n) {k j : Nat} (hk : k % 2 = 1) (hj : 1 ≤ j) (hj' : j < 75) :
    zmul (bpart 7 k j) (G C) ≠ .infinity := fun h => by
  have e : zmul (0 : Int) (G C) = .infinity := by simp [zmul, Spec.Weierstrass.mul]
  have hd := hC.zmul_dvd hG hB.n hB.n0 hB.cop (h.trans e.symm)
  have ha := bpart_abs_le (w := 7) (by decide) k hj
  have ho := bpart_odd hk hj
  have hp : 2 ^ (7 * j - 1) < 2 ^ t := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Int.sub_zero] at hd
  have : bpart 7 k j = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast]; exact Nat.lt_of_le_of_lt ha (Nat.lt_of_lt_of_le hp hn))
  rw [this] at ho
  exact absurd ho (by decide)

/-- The entry of a digit, with its sign, is the digit's multiple. -/
theorem ent_rep {x y : Fe C} {k j : Nat} (h : Rep C x y 1 (combPtW C 7 j (bmag 7 k j))) :
    Rep C x (sgn (decide (bcar 7 k (j + 1) = 1)) y) 1 (bentry C 7 k j) := by
  unfold bentry sgn
  by_cases h1 : bcar 7 k (j + 1) = 1
  · rw [ite_eq_left h1, decide_eq_true h1, ite_eq_left rfl]; exact h.negY
  · rw [ite_eq_right h1, decide_eq_false h1, ite_eq_right (by decide)]; exact h

theorem rep1 (hC : Law C) {x y : Fe C} {Q : Point C} (h : Rep C x y 1 Q) : Q = .affine x y := by
  cases Q with
  | infinity => exact absurd h.2.2 hC.one_ne_zero
  | affine a b => obtain ⟨_, h1, h2⟩ := h
                  rw [h1, h2, Lean.Grind.Semiring.mul_one, Lean.Grind.Semiring.mul_one]

/-- The accumulator and its `R` and `P` are of the sum up to digit `j`. -/
def Sum (C : Curve) (k j : Nat) (z : Bool) (A : J3 C.p) (R P : Fe C) : Prop :=
  let B := if z then A else A.next R P; InvJ C B.X B.Y B.Z (zmul (bpart 7 k j) (G C))

theorem sum_next (hC : Law C) (ha : AM3 C) (hG : onCurve C (G C) = true) {kmax : Nat} (hB : BoothOk C 7 75 kmax) {t : Nat} (ht : 518 ≤ t) (hn : 2 ^ t ≤ C.n) {k j : Nat} (hk : k % 2 = 1) (hkm : k < kmax)
    (hj : 1 ≤ j) (hj' : j < 75) {B : J3 C.p} (h : InvJ C B.X B.Y B.Z (zmul (bpart 7 k j) (G C))) {x y : Fe C} (he : bmag 7 k j ≠ 0 → Rep C x y 1 (bentry C 7 k j)) :
    Sum C k (j + 1) (decide (bmag 7 k j = 0)) B (B.Z * B.Z * B.Z * y - B.Y) (B.Z * B.Z * x - B.X) := by
  unfold Sum
  by_cases h0 : bmag 7 k j = 0
  · rw [decide_eq_true h0, ite_eq_left rfl, bpart_succ, show bdig 7 k j = 0 from Int.natAbs_eq_zero.1 h0, Int.zero_mul, Int.add_zero]; exact h
  · rw [decide_eq_false h0, ite_eq_right (by decide), X86_64.bpart_succ_pt hC hG (by decide), rep1 hC (he h0)]
    have e := J3.next_eq B x y
    have ne : zmul (bpart 7 k j) (G C) ≠ bentry C 7 k j := by
      rw [bentry_eq (by decide)]; exact booth_ne hC hG hB.n hB.n0 hB.cop hB.safe (by decide) hB.J2 hB.kmax hkm hj hj' h0
    have on : onCurve C (bentry C 7 k j) = true := by rw [bentry_eq (by decide)]; exact hC.onCurve_zmul hG _
    rw [rep1 hC (he h0)] at ne on
    have := InvJ.madd hC ha (hC.onCurve_zmul hG _) on h (fun hz => bpart_ne hC hG hB ht hn hk hj hj' (InvJ.eq_infinity (hz ▸ h))) ne
    rw [← e] at this
    exact this
end
end

section
variable {base T : Addr}

theorem put_ok {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 5312) : ∀ n ≤ 4,
    WP isa (.block ((List.range n).map fun i => .store (at_ .r10 (240 + 8 * i)) .r12)) s fun t => KeepRegs [] s t ∧ Unch base [(5552, 32)] s.mem t.mem ∧
      ∀ i < n, Mont.word t.mem base (5552 + 8 * i) = s.gpr .r12
  | 0, _ => WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (put_ok hs h10 n (by omega)) fun t ⟨kt, ut, wt⟩ => ?_
    have ht := hs.of_keepRegs kt (by decide)
    have e : t.ea (at_ .r10 (240 + 8 * n)) = base + BitVec.ofNat 64 (5552 + 8 * n) := by rw [Fe48.X86_64.ea_at, kt.gpr _ (by decide), h10, Offset.add_add]; congr 2; omega
    have r := in_wr ht (d := 5552 + 8 * n) (n := 8) (by omega) (by decide)
    have U : Outside base (5552 + 8 * n) 8 t.mem (t.mem.writeW (base + BitVec.ofNat 64 (5552 + 8 * n)) (t.gpr .r12)) := writeW_outside _ _ _ (by omega)
    have e0 : exec (.store (at_ .r10 (240 + 8 * n)) .r12) t = some { t with mem := t.mem.writeW (base + BitVec.ofNat 64 (5552 + 8 * n)) (t.gpr .r12) } := by
      simp only [exec, State.store64, e, r, ite_true]
    refine WP.block_cons_iff.2 ⟨_, e0, WP.block_nil ⟨kt.trans ⟨fun _ _ => rfl, rfl, rfl⟩, (ut.trans U.unch).cover (by simp; omega), fun i hi => ?_⟩⟩
    by_cases h : i = n
    · subst h
      exact (word_writeW_self _ _ _ _).trans (kt.gpr _ (by decide))
    · exact (U.word (by omega) (by omega)).trans (wt i (by omega))

/-- The mask that keeps the accumulator. -/
def Mk (base : Addr) (z : Bool) (m : Mem) : Prop := ∀ i < 4, Mont.word m base (5552 + 8 * i) = sg z

theorem Mk.ctx {s : State} (hc : CR base s) {z : Bool} (h : Mk base z s.mem) : Ctx (kPar z) s :=
  ctxG_ok hc.scr hc.r10 (cst := kwLit ++ List.replicate 4 (if z then 2 ^ 64 - 1 else 0)) (by cases z <;> decide) fun i hi => by
    have hi : i < 34 := by cases z <;> exact hi
    by_cases h3 : i < 30
    · rw [hc.kok i h3]
      exact congrArg _ (by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h3])
    · have e := h (i - 30) (by omega)
      rw [show 5552 + 8 * (i - 30) = 5312 + 8 * i by omega] at e
      rw [e]
      clear e h
      rcases (by omega : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33) with rfl | rfl | rfl | rfl <;> cases z <;> decide

/-- What the loop writes. -/
def lpW : List (Nat × Nat) := (5552, 32) :: cW

def lpR : List Reg := [.rax, .rcx, .rdx, .rbx, .r8, .r9, .r11, .r12]

/-- The loop's invariant before digit `i + 1`, for a scalar that is valid if `V`. -/
structure LI (V : Prop) (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (k : Nat) (s : State) (i : Nat) (t : State) : Prop where
  rdy : CR base t
  tab : Tab base T xy t
  rbx : t.gpr .rbx = BitVec.ofNat 64 i
  dg : wordsVal t.mem base 5824 10 = 2 ^ 64 * k
  keep : KeepRegs lpR s t
  unch : Unch base lpW s.mem t.mem
  acc : ∃ (z : Bool) (A : J3 p) (R P x y : Fin p), Holds 0 11 t cK (cX A R P x y) ∧ (i < 75 → t.gpr .r12 = sg z ∧ (V → Sum Cv k (i + 1) z A R P)) ∧
    (i = 75 → V → InvJ Cv A.X A.Y A.Z (zmul (bpart 7 k 75) (G Cv)))
end

section
/-- What the sums need of the curve, the tables and the scalar. -/
structure Hyp (xy : Nat → Nat → Fin p × Fin p) (k : Nat) : Prop where
  law : Law Cv
  am3 : AM3 Cv
  gen : onCurve Cv (G Cv) = true
  booth : BoothOk Cv 7 75 (2 ^ 521)
  ord : ∃ t, 518 ≤ t ∧ 2 ^ t ≤ Cv.n
  odd : k % 2 = 1
  lt : k < 2 ^ 521
  rep : ∀ j < 75, ∀ e < 64, Rep Cv (xy j e).1 (xy j e).2 1 (combPtW Cv 7 j (e + 1))

variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p} {k : Nat}

theorem Hyp.ent (h : Hyp xy k) {j : Nat} (hj : j < 75) (h0 : bmag 7 k j ≠ 0) :
    Rep Cv (xy j (ei k j)).1 (sgn (decide (bcar 7 k (j + 1) = 1)) (xy j (ei k j)).2) 1 (bentry Cv 7 k j) := by
  have := h.rep j hj (ei k j) (ei_lt k j)
  rw [show ei k j + 1 = bmag 7 k j by unfold ei; rw [ite_eq_right h0]; omega] at this
  exact ent_rep this

theorem cK_un {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, 5280 ≤ w.1) {x : Nat → Fin p} (h : Holds 0 11 s cK x) : Holds 0 11 t cK x :=
  holds_un 3328 5280 hs ht hU (fun w hw => Or.inl (hW w hw)) (by decide) h

theorem cK_cS {t : State} {A : J3 p} {R P x y : Fin p} (h : Holds 0 11 t cK (cX A R P x y)) : Holds 0 11 t cS (cX A R P x y) :=
  holds_le h (by decide) fun i _ => rfl

/-- The next digit's entry, if there is one. -/
theorem next_ok {s : State} (hc : CR base s) (hT : Tab base T xy s) {i : Nat} (hi : i + 1 ≤ 75) (hb : s.gpr .rbx = BitVec.ofNat 64 (i + 1))
    (hz : s.zf = some (decide (i + 1 = 75))) (hN : wordsVal s.mem base 5824 10 = 2 ^ 64 * k) {A : J3 p} {R P x₀ y₀ : Fin p} (hA : Holds 0 11 s cK (cX A R P x₀ y₀)) :
    WP isa (.ite .e (.block []) Impl.Fe48.X86_64.P521.Comb.point) s fun t => CK base [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12] s t ∧
      ∃ x y, Holds 0 11 t cK (cX A R P x y) ∧ (i + 1 < 75 → t.gpr .r12 = sg (decide (bmag 7 k (i + 1) = 0)) ∧
        x = (xy (i + 1) (ei k (i + 1))).1 ∧ y = sgn (decide (bcar 7 k (i + 1 + 1) = 1)) (xy (i + 1) (ei k (i + 1))).2) := by
  refine WP.ite (decide (i + 1 = 75)) hz (fun h => ?_) fun h => ?_
  · exact WP.block_nil ⟨.regs ⟨fun _ _ => rfl, rfl, rfl⟩ rfl, _, _, hA, fun h' => absurd (of_decide_eq_true h) (by omega)⟩
  · have h := of_decide_eq_false h
    exact WP.mono (point_ok hc hT (by omega) hb hN (cK_cS hA)) fun t ⟨kt, t12, Ht⟩ => ⟨kt, _, _, Ht, fun _ => ⟨t12, rfl, rfl⟩⟩

theorem cmp_ok (s : State) {i : Nat} (hi : i ≤ 75) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .cmp .rbx (.imm 75)]) s fun t => (t.zf = some (decide (i = 75)) ∧ t.gpr .rbx = BitVec.ofNat 64 i ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e6 : BitVec.signExtend 64 (75 : BitVec 32) = BitVec.ofNat 64 75 := by decide
  have e : ∀ i < 76, (BitVec.ofNat 64 i - BitVec.ofNat 64 75 == 0) = decide (i = 75) := by decide
  xrun [hb, e6, e i (by omega)]

theorem step_ok {V : Prop} (H : V → Hyp xy k) {s t : State} {i : Nat} (hi : i < 75) (I : LI V base T xy k s i t) :
    WP isa Impl.Fe48.X86_64.P521.Comb.step.inline t fun u => LI V base T xy k s (i + 1) u ∧ u.zf = some (decide (i + 1 = 75)) := by
  have e0 : Impl.Fe48.X86_64.P521.Comb.step.inline = .seq (.block (putKeep ++ ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 75)] : List Instr)))
    (.seq (.ite .e (.block []) Impl.Fe48.X86_64.P521.Comb.point) (.seq madd.inline (.block [.alu .cmp .rbx (.imm 75)]))) := rfl
  obtain ⟨z, A, R, P, x, y, HA, hz, _⟩ := I.acc
  obtain ⟨h12, hS⟩ := hz hi
  have hs := I.rdy.scr
  have nw := hs.nowrap
  refine WP.of_syms ?_
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (put_ok hs I.rdy.r10 4 (Nat.le_refl _)) fun a ⟨ka, ua, wa⟩ sa => ?_
  refine WP.mono_syms (incCmpRbx_ok a (j := i) (J := 75) hi (by decide) (by rw [ka.gpr _ (by decide)]; exact I.rbx)) fun b ⟨bb, bz, kb'⟩ sb => ?_
  have bm : b.mem = a.mem := kb'.2.1
  have kb : KeepRegs [.rbx] a b := ⟨kb'.1, kb'.2.2.1, kb'.2.2.2⟩
  have kab : KeepRegs [.rbx] t b := (ka.mono (by decide)).trans kb
  have ub : Unch base [(5552, 32)] t.mem b.mem := by rw [bm]; exact ua
  have hb : CR base b := ⟨hs.of_keepRegs kab (by decide), I.rdy.kok.unch ub (by decide) (by decide), (kab.gpr _ (by decide)).trans I.rdy.r10⟩
  have Tb := I.tab.next kab ub (by decide) (sb.trans sa)
  have mb : Mk base z b.mem := fun i hi => by rw [bm, wa i hi, h12]
  have db : wordsVal b.mem base 5824 10 = 2 ^ 64 * k := by rw [ub.wordsVal (by decide) (by omega)]; exact I.dg
  have Hb := cK_un hs.rdi hb.scr.rdi ub (by decide) HA
  refine WP.seq (WP.mono_syms (next_ok hb Tb hi bb bz db Hb) fun c ⟨kc, x', y', Hc, hc⟩ sc => ?_)
  have rc := hb.ck kc (by decide)
  have mc : Mk base z c.mem := fun i hi => by rw [kc.unch.word (by simp [cW]; omega) (by omega)]; exact mb i hi
  refine WP.seq (WP.mono_syms (madd_ok (mc.ctx rc) Hc rfl) fun d ⟨vd, x'', y'', Hd⟩ sd => ?_)
  have kd : CK base [] c d := .vs rc.scr.rdi vd
  have rd := rc.ck kd (by decide)
  have kbd := kc.trans (kd.mono (by simp))
  have db' : d.gpr .rbx = BitVec.ofNat 64 (i + 1) := by rw [kbd.keep.gpr _ (by decide)]; exact bb
  refine WP.mono_syms (cmp_ok d hi db') fun e ⟨⟨ez, eb, em⟩, ke⟩ se sy => ?_
  have kbe : CK base lpR b e := (kbd.mono (by decide)).trans (.regs (ke.mono (by decide)) em)
  have re := hb.ck kbe (by decide)
  refine ⟨⟨re, Tb.next kbe.keep kbe.unch (by decide) (se.trans (sd.trans sc)), eb, ?_, (I.keep.trans (kab.mono (by decide))).trans kbe.keep, ?_, decide (bmag 7 k (i + 1) = 0), _, _, _, x'', y'',
    cK_un rd.scr.rdi re.scr.rdi (W := []) (by rw [em]; exact Unch.refl _ _ _) (by simp) Hd, fun h => ?_, fun h => ?_⟩, ez⟩
  · rw [kbe.unch.wordsVal (by decide) (by omega)]; exact db
  · exact ((I.unch.trans ub).trans kbe.unch).mono (by decide)
  · obtain ⟨c12, hx, hy⟩ := hc h
    refine ⟨by rw [ke.gpr _ (by decide), kd.keep.gpr _ (by decide)]; exact c12, fun v => ?_⟩
    have H := H v
    obtain ⟨t, ht, hn⟩ := H.ord
    exact sum_next H.law H.am3 H.gen H.booth ht hn H.odd H.lt (by omega) h (hS v) fun h0 => by rw [hx, hy]; exact H.ent h h0
  · rw [← h]; exact hS
end

section
variable {base T : Addr}

def seK : List Ent := [⟨136, 0, 1⟩, ⟨136, 1, 1⟩, ⟨136, 3, 1⟩]
def seX (x y : Fin p) (i : Nat) : Fin p := match i with | 0 => x | 1 => y | _ => 1
def seO : List Out := [⟨147, 0, t1 2⟩, ⟨147, 1, t1 2⟩, ⟨147, 2, t1 1⟩, ⟨147, 3, t1 0⟩, ⟨158, 2, t1 1⟩, ⟨158, 3, t1 0⟩, ⟨136, 0, t1 0⟩, ⟨136, 1, t1 1⟩]
theorem se_chk : linChk par0 11 seK seO (limbs 11 [] fun i => [ldc i SE i, prm i i 3 3 1 0, stc SA i i, stc SB i i]) = some () := by decide +kernel
theorem se_le : LeK (outK seK seO) cK := by decide +kernel

theorem ones_ok (s : State) : WP isa (.block [.alu32 .xor .r12 (.reg .r12), .alu .sub .r12 (.imm 1)]) s fun t =>
    (t.gpr .r12 = sg true ∧ t.mem = s.mem) ∧ KeepRegs [.r12] s t := by
  refine wpk _ ?_ rfl
  xrun []

theorem set_ok {s : State} (hc : CR base s) {x y : Fin p} (hE : Holds 0 11 s eK (eX x y)) :
    WP isa (.block Impl.Fe48.X86_64.P521.Comb.set) s fun t => CK base [.rax, .r12] s t ∧ t.gpr .r12 = sg true ∧ Holds 0 11 t cK (cX ⟨x, y, 1⟩ y x x y) := by
  have hn := hc.scr.nowrap
  unfold Impl.Fe48.X86_64.P521.Comb.set
  rw [List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  have hx : WP isa (.block [.alu32 .xor .rax (.reg .rax)]) s fun t => (t.gpr .rax = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rax] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hx fun a ⟨⟨ax, am⟩, ka⟩ => ?_
  have sa := hc.scr.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (zl_ok sa ax 10 (by decide)) fun b ⟨zb, Ub, kb⟩ => ?_
  have sb := sa.of_keepRegs kb (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (one_ok sb) fun c ⟨⟨c3, Uc⟩, kc⟩ => ?_
  have sc' := sb.of_keepRegs kc (by decide)
  have U : Unch base ((3352, 8) :: (List.range 10).map fun i => (3352 + 32 * (i + 1), 8)) s.mem c.mem := by
    rw [← am]; exact (Ub.trans Uc).mono (by decide)
  have hW : ∀ w ∈ ((3352, 8) :: (List.range 10).map fun i => (3352 + 32 * (i + 1), 8)), w.1 % 32 = 24 ∧ w.2 = 8 ∧ 3328 ≤ w.1 ∧ w.1 + w.2 ≤ 3680 := by decide
  have kl (l : Nat) (hl : l < 3) {z : Fin p} (h' : Hd 0 11 s ⟨136, l, 1⟩ z) : Hd 0 11 c ⟨136, l, 1⟩ z :=
    hd_unch hc.scr.rdi sc'.rdi U ⟨(by decide : 32 ≤ 136), (by decide : 136 + 11 ≤ 2 ^ 20), (by dsimp only; omega)⟩ (fun w hw j hj => by
      have := hW w hw; dsimp only; omega) h'
  have Hc : Holds 0 11 c seK (seX x y) := by
    intro i hi
    have hi : i < 3 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact kl 0 (by decide) (hE 0 (by decide))
    · exact kl 1 (by decide) (hE 1 (by decide))
    · exact (ment_hd sc'.rdi (by decide)).2 (ment_one c3 fun i hi => by rw [Uc.word (by simp; omega) (by omega)]; exact zb i hi)
  have lc : CK base [.rax, .r12] s c := ⟨((ka.trans (kb.mono (by simp))).trans kc).mono (by decide), U.cover fun w hw => ⟨_, List.mem_cons_self, by
    have := hW w hw; dsimp only; omega⟩⟩
  have rc := hc.ck lc (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (P := par0) (Nat.zero_lt_succ 31) rc.ctx Hc se_chk) fun f ⟨⟨_, r⟩, hf⟩ => ?_
  have lf : CK base [] c f := .vs rc.scr.rdi (r.vs rc.ctx.small)
  refine WP.mono (ones_ok f) fun t ⟨⟨t12, tm⟩, kt⟩ => ⟨(lc.trans (lf.mono (by simp))).trans (.regs (kt.mono (by decide)) tm), t12, ?_⟩
  have rf := rc.ck lf (by decide)
  refine cK_un rf.scr.rdi ((kt.gpr _ (by decide)).trans rf.scr.rdi) (W := []) (by rw [tm]; exact Unch.refl _ _ _) (by simp) (holds_le hf se_le fun i hi => ?_)
  have hi : i < 8 := hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine (one_term _ _).trans ?_ <;> simp [cX, seX, Fin.one_mul]
end

section
section
variable {C : Curve}

/-- An even multiple of the generator, by an odd one's reflection. -/
theorem mul_neg_n (hC : Law C) (hG : onCurve C (G C) = true) (hn : mul C.n (G C) = .infinity) {k : Nat} (hk : k < C.n) : negPt (mul (C.n - k) (G C)) = mul k (G C) := by
  obtain ⟨A, _, f, hf⟩ := hC.group
  have h0 : mul 0 (G C) = .infinity := by rw [Spec.Weierstrass.mul]; simp
  have hinf : f .infinity = 0 := by
    have := hf.mul hG 0
    rwa [h0, Int.natCast_zero, Lean.Grind.IntModule.zero_zsmul] at this
  have hng : (C.n : Int) • f (G C) = 0 := by rw [← hf.mul hG, hn, hinf]
  have e : ((C.n - k : Nat) : Int) • f (G C) + (k : Int) • f (G C) = 0 := by
    rw [← Lean.Grind.IntModule.add_zsmul, ← hng]; congr 1; omega
  apply hf.inj (onCurve_negPt (hC.onCurve_mul hG _)) (hC.onCurve_mul hG _)
  rw [hf.neg (hC.onCurve_mul hG _), hf.mul hG, hf.mul hG]
  grind

/-- The projective coordinates, all times twice a square. -/
theorem out_rep (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {X Y Z x y z : Fe C} {Q : Point C} (h : InvJ C X Y Z Q) (hQ : Q ≠ .infinity)
    (hx : x = 2 * (X * (Z * Z * Z))) (hy : y = 2 * (Y * (Z * Z))) (hz : z = 2 * (Z * Z * (Z * Z * Z))) : Rep C x y z Q := by
  have hZ : Z ≠ 0 := fun h0 => hQ ((h.z_zero_iff hC).1 h0)
  subst hx hy hz
  exact Rep.of_cross hC (h.rep_of_ne hZ) (hC.mul_ne_zero h2 (hC.mul_ne_zero (hC.mul_ne_zero hZ hZ) (hC.mul_ne_zero (hC.mul_ne_zero hZ hZ) hZ)))
    (by grind -lia) (by grind -lia)
end
end

section
variable {base T : Addr}

/-- The odd scalar for `k`. -/
def Od (k k' : Nat) : Prop := k' = if k % 2 = 1 then k else Spec.P521.curve.n - k

theorem Od.odd {k k' : Nat} (h : Od k k') (hk : 0 < k ∧ k < Spec.P521.curve.n) : k' % 2 = 1 ∧ k' < Spec.P521.curve.n := by
  have hn : Spec.P521.curve.n % 2 = 1 := by decide
  unfold Od at h
  split at h <;> omega

/-- What the set-up writes. -/
def iW : List (Nat × Nat) := [(1704, 72), (5312, 272), (5824, 80)]

theorem zero_ok {s : State} (hs : Scr s base 8192) : WP isa (.block [.alu32 .xor .rax (.reg .rax), .store (sc KD) .rax]) s fun t =>
    (Mont.word t.mem base 5824 = 0 ∧ Unch base [(5824, 8)] s.mem t.mem) ∧ KeepRegs [.rax] s t := by
  have hn := hs.nowrap
  have e (t : State) : t.ea (sc KD) = t.gpr .rdi + BitVec.ofNat 64 5824 := ea_sc t _
  have w := in_wr hs (d := 5824) (n := 8) (by decide) (by decide)
  have hdi := hs.rdi
  refine wpk _ ?_ rfl
  xrun [e, hdi, w]
  exact ⟨word_writeW_self .., (writeW_outside s.mem base _ (by omega)).unch⟩

theorem ptr_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)]) s fun t =>
    (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 5312 ∧ t.gpr .rbx = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.r10, .rbx] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 KC).signExtend 64 = BitVec.ofNat 64 5312 := by decide
  xrun [i1]

theorem init_ok {s : State} (hs : Scr s base 8192) : WP isa (.block Impl.Fe48.X86_64.P521.Comb.init) s fun t => CR base t ∧ t.gpr .rbx = 0 ∧
    KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t ∧ Unch base iW s.mem t.mem ∧
    ∃ k', wordsVal t.mem base 5824 10 = 2 ^ 64 * k' ∧ (0 < wordsVal s.mem base 2296 9 → wordsVal s.mem base 2296 9 < Spec.P521.curve.n → Od (wordsVal s.mem base 2296 9) k') := by
  have hn := hs.nowrap
  unfold Impl.Fe48.X86_64.P521.Comb.init
  rw [List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (zero_ok hs) fun a ⟨⟨az, Ua⟩, ka⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok 9 ha (o := 5832) (a := 2296) (by decide) (by decide) (by decide)) fun b ⟨bv, kb, Ob⟩ => ?_
  have hb := ha.of_keepRegs kb (by decide)
  rw [Ua.wordsVal (by decide) (by omega)] at bv
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.Weierstrass.X86_64.oddScalar_ok hb (n := 9) (nv := Spec.P521.curve.n) (k := 5832) (t := 1704) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) fun c ⟨⟨tv, ht, he, cv⟩, kc, Uc⟩ => ?_
  have hc := hb.of_keepRegs kc (by decide)
  rw [bv] at he cv
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hc (n := 34) (o := 5312) (x := knum) (by decide) (by decide +kernel)) fun d ⟨dv, kd, Od'⟩ => ?_
  have hd := hc.of_keepRegs kd (by decide)
  have Ud := Od'.unch
  refine WP.mono (ptr_ok d) fun e ⟨⟨e10, eb, em⟩, ke⟩ => ?_
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s e := (((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))).trans ((kd.mono (by decide)).trans (ke.mono (by decide)))
  refine ⟨⟨hs.of_keepRegs K (by decide), by rw [em]; exact kat_of dv, by rw [e10, hd.rdi]⟩, eb, K, ?_, if wordsVal s.mem base 2296 9 % 2 = 1 then wordsVal s.mem base 2296 9 else tv, ?_, fun h0 h1 => ?_⟩
  · rw [em]; exact ((Ua.trans Ob.unch).trans (Uc.trans Ud)).cover (by decide)
  · have z : Mont.word e.mem base 5824 = 0 := by rw [em, Ud.word (by decide) (by omega), Uc.word (by decide) (by omega), Ob.unch.word (by decide) (by omega)]; exact az
    rw [wordsVal, z, em, Ud.wordsVal (by decide) (by omega), cv]
    exact Nat.zero_add _
  · unfold Od
    split
    · rfl
    · rcases he with he | he <;> omega
end

section
variable {base T : Addr}

def ouO : List Out := [⟨0, 0, t1 3⟩, ⟨0, 1, t1 2⟩, ⟨0, 2, t1 0⟩, ⟨0, 3, t1 0⟩, ⟨11, 0, t1 1⟩, ⟨11, 1, t1 0⟩, ⟨11, 2, t1 1⟩, ⟨11, 3, t1 1⟩]
def ouB : List Blk := [.lin ouO Impl.Fe48.X86_64.P521.Comb.out, .mul]
theorem ou_run : Run par0 11 4736 cK ouB one4 := by decide +kernel

theorem ouX {m : Nat} [NeZero m] (A : J3 m) (R P x y : Fin m) : seqX (cX A R P x y) ouB 0 = A.X * (A.Z * A.Z * A.Z) ∧
    seqX (cX A R P x y) ouB 1 = A.Y * (A.Z * A.Z) ∧ seqX (cX A R P x y) ouB 2 = A.Z * A.Z * (A.Z * A.Z * A.Z) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [ouB, seqX, Blk.val, outX, ouO, t1, evF, ml4, cX, fin1, Fin.one_mul]

/-- What the conversion writes. -/
def oW : List (Nat × Nat) := [(1072, 288), (1992, 144), (2224, 72), (3328, 1952)]

theorem conv_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hc : CR base s) (hM : ModOkW M 8192 p s.mem base) {A : J3 p} {R P x y : Fin p} (hA : Holds 0 11 s cK (cX A R P x y)) :
    WP isa (.seq (.block Impl.Fe48.X86_64.P521.Comb.out) (.seq (.block (car2I ++ mulI)) (toW M).inline)) s fun t => Fr base oW s t ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      tm base t.mem 1072 = 2 * (A.X * (A.Z * A.Z * A.Z)) ∧ tm base t.mem 1144 = 2 * (A.Y * (A.Z * A.Z)) ∧ tm base t.mem 1216 = 2 * (A.Z * A.Z * (A.Z * A.Z * A.Z)) := by
  obtain ⟨o0, o1, o2⟩ := ouX A R P x y
  have h1 : WP isa (seqC carI car2I sqrI mulI ouB) s _ := run_ok pts.fld0 (by decide) ou_run hc.ctx hA (fun _ _ => rfl)
  refine WP.seq (WP.mono (WP.seq_iff.1 h1) fun a ha => WP.seq (WP.mono ha fun b ⟨vb, _, Hb⟩ => ?_))
  have lb : CK base [] s b := .vs hc.scr.rdi vb
  have rb := hc.ck lb (by decide)
  have Fb : Fr base oW s b := (Fr.refl hc.scr).next (rs := []) lb.keep (by decide) (by have := vb.mem; rw [hc.scr.rdi] at this; exact this) (W' := [(3328, 1952)]) (by simp [oW])
  refine WP.mono (toW_ok h rb.scr (hM.unch Fb.unch (by rw [h.n, h.mo]; decide) hc.scr.nowrap) (rb.ctx.lo (lo := 3680) (by decide)) (by decide) Hb) fun t ⟨Ft, Mt, lt, x0, x1, x2⟩ => ?_
  exact ⟨Fb.fr Ft (by decide), Mt, lt, by rw [x0, o0], by rw [x1, o1], by rw [x2, o2]⟩
end

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p}

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(1072, 288), (1704, 72), (1992, 144), (2224, 72), (3328, 1952), (5312, 272), (5632, 144), (5824, 80), (5952, 576)]

theorem z_sub {m : Nat} [NeZero m] (a : Fin m) : 0 - a = -a := by grind

/-- The sign of `Y`. -/
theorem sign_ok' {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hz : wordsVal s.mem base 280 9 = 0)
    (hy : wordsVal s.mem base 1144 9 < p) :
    WP isa (.block (Impl.Mont.X86_64.sub M S1 280 RY ++ comb.parity KS ++ Impl.Weierstrass.X86_64.sel 9 RY RY S1)) s fun t => Fr base [(1144, 72), (1704, 72), (4024, 72)] s t ∧
      wordsVal t.mem base 1144 9 < p ∧ tm base t.mem 1144 = if wordsVal s.mem base 2296 9 % 2 = 1 then tm base s.mem 1144 else - tm base s.mem 1144 := by
  have hn := hs.nowrap
  have h9 := h.n
  have hp : 0 < p := Nat.zero_lt_of_lt hy
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (sub_ok hs hM (o := 1704) (a := 280) (b := 1144) (by rw [h9]; decide) (by rw [h9]; decide) (by rw [h9]; decide) (by rw [h9, h.tmp]; decide) (by rw [h9, h.tmp]; decide)
    (by rw [h9, h.tmp]; decide) (by rw [h9, h.mo]; decide) (by rw [h9, hz]; exact hp) (by rw [h9]; exact hy)) fun a ⟨ka, va⟩ => ?_
  rw [h9, hz] at va
  have Ua : Unch base [(1704, 72), (4024, 72)] s.mem a.mem := fun x hx => ka.mem x (by rw [h9]; exact hx (1704, 72) (by simp)) (by rw [h9, h.tmp]; exact hx (4024, 72) (by simp))
  have Ka : KeepRegs (clob 9) s a := ⟨fun r hr => ka.gpr r (by rw [h9]; exact hr), ka.rd, ka.wr⟩
  have ha := hs.of_keepRegs Ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (parityMask_ok ha (x := 2296) (by decide)) fun b ⟨bx, kb⟩ => ?_
  have hb := ha.of_keeps kb (by decide)
  have bm : b.mem = a.mem := kb.2.1
  rw [Ua.word (by decide) (by omega)] at bx
  rw [show decide ((Mont.word s.mem base 2296).toNat % 2 = 0) = decide (wordsVal s.mem base 2296 9 % 2 = 0) by rw [← wordsVal_mod_two _ _ _ 9 (by decide)]] at bx
  refine WP.mono (VG.Proof.Weierstrass.X86_64.sel_ok (decide (wordsVal s.mem base 2296 9 % 2 = 0)) 9 hb bx (o := 1144) (a := 1144) (b := 1704) (by decide) (by decide) (by decide) (by decide) (by decide)) fun t ⟨tv, kt, Ot⟩ => ?_
  rw [bm, va, Ua.wordsVal (d := 1144) (by decide) (by omega)] at tv
  refine ⟨((((Fr.refl hs).next (Ka.mono (by decide)) (rs := invClob 9 |>.erase .rdi) (by decide) Ua (by simp)).regs (Keeps.regs kb) (by decide) bm).next kt (by decide) Ot.unch (by simp)), ?_, ?_⟩
  · rw [tv]; split
    · exact Nat.mod_lt _ hp
    · exact hy
  · unfold tm
    rw [tv]
    by_cases h1 : wordsVal s.mem base 2296 9 % 2 = 1
    · rw [decide_eq_false (by omega), ite_eq_left h1]; rfl
    · rw [decide_eq_true (by omega), ite_eq_right h1]
      show toM p _ ((0 + p - _) % p) = _
      rw [toM_sub (by omega), toM_zero]
      exact z_sub _

theorem top {t k J : Nat} (hJ : 1 ≤ J) (ht : t ≤ 7 * J - 1) (h : k < 2 ^ t) : bpart 7 k J = k :=
  bpart_top hJ (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right Nat.two_pos ht))

theorem n_lt : Cv.n < 2 ^ 521 := by decide +kernel

/-- What the loop starts with, and then ends with. -/
structure St (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (k k' i : Nat) (s t : State) : Prop where
  od : 0 < k → k < Cv.n → Od k k'
  inv : ∃ a, KeepRegs (powClob 9) s a ∧ Unch base iW s.mem a.mem ∧ LI (0 < k ∧ k < Cv.n) base T xy k' a i t

theorem start_ok {s : State} (hs : Scr s base 8192) (hT : Tab base T xy s) (H : ∀ k', k' % 2 = 1 → k' < 2 ^ 521 → Hyp xy k') {k : Nat} (hk : wordsVal s.mem base 2296 9 = k)
    {c : Prog isa} {Q : State → Prop} (hQ : ∀ k' t, St base T xy k k' 0 s t → WP isa c t Q) :
    WP isa (.seq (.block Impl.Fe48.X86_64.P521.Comb.init) (.seq Impl.Fe48.X86_64.P521.Comb.point (.seq (.block Impl.Fe48.X86_64.P521.Comb.set) c))) s Q := by
  have nw := hs.nowrap
  refine WP.seq (WP.mono_syms (init_ok hs) fun a ⟨ra, ab, ka, Ua, k', dk, hk'⟩ sa => ?_)
  rw [hk] at hk'
  have Ta := hT.next ka Ua (by decide) sa
  refine WP.seq (WP.mono_syms (point0_ok ra Ta (j := 0) (by decide) ab dk) fun b ⟨kb, Hb⟩ sb => ?_)
  have rb := ra.ck kb (by decide)
  refine WP.seq (WP.mono_syms (set_ok rb Hb) fun c ⟨kc, c12, Hc⟩ sc => ?_)
  have rc := rb.ck kc (by decide)
  have kac : CK base lpR a c := (kb.mono (by decide)).trans (kc.mono (by decide))
  refine hQ k' c ⟨hk', a, ka.mono (by decide), Ua, rc, Ta.next kac.keep kac.unch (by decide) (sc.trans sb), by rw [kc.keep.gpr _ (by decide), kb.keep.gpr _ (by decide)]; exact ab,
    (kac.unch.wordsVal (by decide) (by omega)).trans dk, kac.keep, kac.unch.mono (by decide), true, _, _, _, _, _, Hc, fun _ => ⟨c12, fun v => ?_⟩, fun h => absurd h (by decide)⟩
  have V := (hk' v.1 v.2).odd v
  have Hv := H k' V.1 (Nat.lt_trans V.2 n_lt)
  have b0 : bmag 7 k' 0 ≠ 0 := fun h0 => by
    have h1 := bpart_odd (j := 1) Hv.odd (Nat.le_refl 1)
    rw [bpart_succ, bpart_zero, show bdig 7 k' 0 = 0 from Int.natAbs_eq_zero.1 h0] at h1
    exact absurd h1 (by decide)
  show InvJ Cv _ _ _ (zmul (bpart 7 k' (0 + 1)) (G Cv))
  rw [VG.Proof.Weierstrass.X86_64.bpart_succ_pt Hv.law Hv.gen (by decide), bpart_zero, show zmul (0 : Int) (G Cv) = .infinity by simp [zmul, Spec.Weierstrass.mul], infinity_add']
  have e := Hv.ent (j := 0) (by decide) b0
  rw [rep1 Hv.law e]
  exact InvJ.affine Hv.law _ _

theorem loop_ok (H : ∀ k', k' % 2 = 1 → k' < 2 ^ 521 → Hyp xy k') {k k' : Nat} {s t : State} (h : St base T xy k k' 0 s t) :
    WP isa (.loop Impl.Fe48.X86_64.P521.Comb.step.inline .ne) t fun u => St base T xy k k' 75 s u := by
  obtain ⟨a, ka, Ua, I⟩ := h.inv
  have HV (v : 0 < k ∧ k < Cv.n) : Hyp xy k' := by
    have V := (h.od v.1 v.2).odd v
    exact H k' V.1 (Nat.lt_trans V.2 n_lt)
  exact WP.mono (countLoop_ok (Q := fun t => LI (0 < k ∧ k < Cv.n) base T xy k' a 75 t) (Inv := fun r t => LI (0 < k ∧ k < Cv.n) base T xy k' a (75 - r) t) (n := 75)
    (fun r t h1 h2 hi => WP.mono (step_ok HV (by omega) hi) fun u ⟨hu, zu⟩ => ⟨by rw [show 75 - (r - 1) = 75 - r + 1 by omega]; exact hu, by
      rw [zu]; exact congrArg some (decide_eq_decide.2 (by omega))⟩) (fun _ h => h) (by decide) I) fun u hu => ⟨h.od, a, ka, Ua, hu⟩

theorem res_rep (H : ∀ k', k' % 2 = 1 → k' < 2 ^ 521 → Hyp xy k') (h2 : (2 : Fe Cv) ≠ 0) {k k' : Nat} (hO : 0 < k → k < Cv.n → Od k k') {A : J3 p}
    (hA : 0 < k ∧ k < Cv.n → InvJ Cv A.X A.Y A.Z (zmul (bpart 7 k' 75) (G Cv))) {x y z y' : Fin p}
    (hx : x = 2 * (A.X * (A.Z * A.Z * A.Z))) (hy : y = 2 * (A.Y * (A.Z * A.Z))) (hz : z = 2 * (A.Z * A.Z * (A.Z * A.Z * A.Z))) (hy' : y' = if k % 2 = 1 then y else -y)
    (h0 : 0 < k) (h1 : k < Cv.n) : Rep Cv x y' z (mul k (G Cv)) := by
  have hO := hO h0 h1
  have V := hO.odd ⟨h0, h1⟩
  have Hv := H k' V.1 (Nat.lt_trans V.2 n_lt)
  have J := hA ⟨h0, h1⟩
  rw [top (by decide) (by decide) Hv.lt, zmul_natCast] at J
  have hne : mul k' (G Cv) ≠ .infinity := fun hi => by
    have e : zmul (0 : Int) (G Cv) = .infinity := by simp [zmul, Spec.Weierstrass.mul]
    have hd := Hv.law.zmul_dvd Hv.gen Hv.booth.n Hv.booth.n0 Hv.booth.cop (((zmul_natCast k' _).trans hi).trans e.symm)
    rw [Int.sub_zero] at hd
    have := Nat.le_of_dvd (by have := V.1; omega) (Int.natCast_dvd_natCast.1 hd)
    exact absurd V.2 (Nat.not_lt.2 this)
  have r := out_rep Hv.law h2 J hne hx hy hz
  unfold Od at hO
  by_cases ho : k % 2 = 1
  · rw [ite_eq_left ho] at hO hy'
    rw [hy', ← hO]; exact r
  · rw [ite_eq_right ho] at hO hy'
    rw [hy', ← mul_neg_n Hv.law Hv.gen Hv.booth.n h1, show Cv.n - k = k' from hO.symm]
    exact r.negY

theorem comb_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hz : wordsVal s.mem base 280 9 = 0)
    (hT : Tab base T xy s) (H : ∀ k', k' % 2 = 1 → k' < 2 ^ 521 → Hyp xy k') (h2 : (2 : Fe Cv) ≠ 0) {k : Nat} (hk : wordsVal s.mem base 2296 9 = k) :
    WP isa (comb M).inline s fun t => KeepRegs (powClob 9) s t ∧ Unch base fW s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      (0 < k → k < Cv.n → Rep Cv (tm base t.mem 1072) (tm base t.mem 1144) (tm base t.mem 1216) (mul k (G Cv))) := by
  have e0 : (comb M).inline = .seq (.block Impl.Fe48.X86_64.P521.Comb.init) (.seq Impl.Fe48.X86_64.P521.Comb.point (.seq (.block Impl.Fe48.X86_64.P521.Comb.set)
    (.seq (.loop Impl.Fe48.X86_64.P521.Comb.step.inline .ne) (.seq (.block Impl.Fe48.X86_64.P521.Comb.out) (.seq (.block (car2I ++ mulI)) (.seq (toW M).inline
      (.block (Impl.Mont.X86_64.sub M S1 280 RY ++ comb.parity KS ++ Impl.Weierstrass.X86_64.sel 9 RY RY S1)))))))) := rfl
  have nw := hs.nowrap
  rw [e0]
  refine start_ok hs hT H hk fun k' c Sc => WP.seq (WP.mono (loop_ok H Sc) fun d Sd => ?_)
  obtain ⟨a, ka, Ua, Id⟩ := Sd.inv
  obtain ⟨z, A, R, P, x, y, HA, _, hA⟩ := Id.acc
  have hA := hA rfl
  have Uad : Unch base fW s.mem d.mem := (Ua.trans Id.unch).cover (by decide)
  have kad : KeepRegs (powClob 9) s d := ka.trans (Id.keep.mono (by decide))
  have v (o : Nat) (ho : o = 280 ∨ o = 2296) : wordsVal d.mem base o 9 = wordsVal s.mem base o 9 := Uad.wordsVal (by rcases ho with rfl | rfl <;> decide) (by omega)
  refine WP.seq (WP.mono (WP.seq_iff.1 (conv_ok h Id.rdy (hM.unch Uad (by rw [h.n, h.mo]; decide) nw) HA)) fun _ h' => WP.seq (WP.mono (WP.seq_iff.1 h') fun _ h' => WP.seq (WP.mono h'
    fun e ⟨Fe, Me, le, ex, ey, ez⟩ => ?_)))
  have w (o : Nat) (ho : o = 280 ∨ o = 2296) : wordsVal e.mem base o 9 = wordsVal s.mem base o 9 := (Fe.val (by rcases ho with rfl | rfl <;> decide) (by omega)).trans (v o ho)
  refine WP.mono (sign_ok' h Fe.scr Me ((w 280 (by simp)).trans hz) (le _ (by simp))) fun t ⟨Ft, lt, ty⟩ => ?_
  rw [w 2296 (by simp), hk] at ty
  have Ut : Unch base fW s.mem t.mem := ((Uad.trans Fe.unch).trans Ft.unch).cover (by decide)
  have tv (o : Nat) (ho : o = 1072 ∨ o = 1216) : wordsVal t.mem base o 9 = wordsVal e.mem base o 9 := Ft.val (by rcases ho with rfl | rfl <;> decide) (by omega)
  have te (o : Nat) (ho : o = 1072 ∨ o = 1216) : tm base t.mem o = tm base e.mem o := by unfold tm; rw [tv o ho]
  refine ⟨kad.trans ((Fe.keep.trans Ft.keep).mono (by decide)), Ut, hM.unch Ut (by rw [h.n, h.mo]; decide) nw, ?_,
    res_rep H h2 Sd.od hA ((te _ (by simp)).trans ex) ey ((te _ (by simp)).trans ez) ty⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨by rw [tv _ (by simp)]; exact le _ (by simp), lt, by rw [tv _ (by simp)]; exact le _ (by simp)⟩
end

end VG.Proof.Fe48.X86_64.P521.Comb
