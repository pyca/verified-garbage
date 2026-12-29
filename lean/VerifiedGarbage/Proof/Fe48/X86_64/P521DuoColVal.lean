module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521DuoCol
public import VerifiedGarbage.Proof.Fe48.X86_64.P521DuoVal
public import VerifiedGarbage.Proof.Weierstrass.Step5r4
import Mathlib.Tactic.Ring
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

-- separate module: the kernel's checks of the columns' programs, which build alongside `P521DuoRun`

/-!
# P-521 on x86-64 with AVX512_IFMA: the comb's columns, two products at a time: the values

What the programs of `P521Duo.chainCode` do to the state's field elements (`cin_ok`, `col_ok`), by `Duo.runChk`'s
equations, which the kernel checks (`cin_chk`, `col_chk`); and that a column's equations are those of the step `R ← 2 R +
T` (`Step5r4.Prods`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Duo

open VG.Impl.Fe48.X86_64.Duo VG.Impl.Fe48.X86_64.P521Duo
open VG.Proof.Fe48.X86_64.Duo
open VG.Spec.P521 (p)

/-! ## The planes -/

/-- An element of `f`'s rows `b` to `b + 10`, in their quadword `j`, limb by limb. -/
def pv (f : Nat → Nat → BitVec 64) (b j : Nat) : Fin p :=
  fe W (fun x => (f (x / 8) (x % 8)).toNat) ⟨8 * b, 0, 0, j + 2⟩

/-- A limb's bound: `a` for the limbs of 47 bits, and `b` for those of 48. -/
def bndL (a b l : Nat) : Nat := nth 0 [b, a, b, a, a, b, a, a, b, a, a] l

/-- The element's limbs are below their bounds, and its value is `x`. -/
structure IsP (f : Nat → Nat → BitVec 64) (b j a c : Nat) (x : Fin p) : Prop where
  bd : ∀ l < 11, (f (b + l) j).toNat ≤ bndL a c l
  val : pv f b j = x

/-- The bounds of a table's entries' `x` and `n`. -/
def XA : Nat := 140737505132544
def XC : Nat := 281474993487872
def NA : Nat := 1125899906842624
def NC : Nat := 2251799813685248

/-- The bounds of the rows of a column's step: none of its own, and those of quadwords 0 and 1 of the planes. -/
def planeB : List (List (Option (Nat × Nat))) :=
  bds 14 [] ++ (List.range 11).map (fun l => [some (0, bndL XA XC l), some (0, bndL XA XC l)]) ++
    (List.range 11).map fun l => [some (0, bndL NA NC l), some (0, bndL NA NC l)]

/-! ## The state -/

def lCU : Loc := ⟨0, 0, bnd 281474959917056 562949936627712, bnd 562949970264064 1125899923685376⟩
def lCX : Loc := ⟨0, 1, bnd 0 0, bnd 140737505148928 281474993504256⟩
def lCe : Loc := ⟨3, 0, bnd 0 0, bnd 140737505148928 281474993504256⟩
def lCz : Loc := ⟨3, 1, bnd 0 0, bnd 140737505148928 281474993504256⟩
def lCK : Loc := ⟨6, 1, bnd 0 0, bnd 422212481892352 844424946958336⟩
def lCu : Loc := ⟨9, 1, bnd 0 0, bnd 281474993520640 562949970231296⟩

/-- The bounds of the state's registers. -/
def colLs : List Loc := [lCU, lCX, lCe, lCz, lCK, lCu]

/-- The state in `zmm0` to `zmm11`. -/
structure CInv (f : Nat → Nat → BitVec 64) (U X e z K u : Fin p) : Prop where
  hU : Is f lCU U
  hX : Is f lCX X
  he : Is f lCe e
  hz : Is f lCz z
  hK : Is f lCK K
  hu : Is f lCu u

/-! ## The programs -/

/-- Where the entry's elements become atoms. -/
def cinCut : Nat := 0x37bbfe00

/-- What the elements of the entry are, in terms of those before. -/
def cinEqs : List (El × List ETm) :=
  [(⟨2840, 2592, 3368, 0⟩, [.num false 1]), (⟨2840, 2592, 3368, 1⟩, [.num false 1]),
   (⟨3632, 3128, 5696, 1⟩, [.num false 2]), (⟨5592, 4008, 4536, 0⟩, [.el false ⟨524336, 524344, 524352, 1⟩]),
   (⟨4800, 5328, 4272, 0⟩, [.el false ⟨524288, 524296, 524304, 0⟩]),
   (⟨4800, 5328, 4272, 1⟩, [.el false ⟨524288, 524296, 524304, 0⟩]),
   (⟨7680, 6920, 6416, 0⟩, [.el false ⟨5592, 4008, 4536, 0⟩]),
   (⟨7680, 6920, 6416, 1⟩, [.el false ⟨4800, 5328, 4272, 1⟩]),
   (⟨6728, 6224, 7512, 0⟩, [.el false ⟨524312, 524320, 524328, 0⟩]),
   (⟨6728, 6224, 7512, 1⟩, [.el false ⟨524312, 524320, 524328, 0⟩])]

/-- What the entry leaves. -/
def cinOuts : List QOut :=
  outs false lCU ⟨7680, 6920, 6416, 0⟩ ++
  outs false lCX ⟨7680, 6920, 6416, 1⟩ ++
  outs false lCe ⟨2840, 2592, 3368, 0⟩ ++
  outs false lCz ⟨2840, 2592, 3368, 1⟩ ++
  outs false lCK ⟨3632, 3128, 5696, 1⟩ ++
  outs false lCu ⟨6728, 6224, 7512, 1⟩

theorem cin_ok1 : (cuts cinCut cIn).all diOk = true ∧ (cuts cinCut cIn).length ≤ 2046 := by decide +kernel

theorem cin_chk : runChk lowP lowS p duoConsts W (bds 32 []) (bds 9 [lR 0 0, lR 3 0, lR 6 1]) (cuts cinCut cIn) cinEqs cinOuts = true := by lit_decide

/-- Where the elements of a column's step become atoms. -/
def colCut : Nat := 0x1878f80f0000000000000000000000010a001e90000000000000000000000008005bc58d950000000000000000000000000208c12980000000000000000000000000008aac8a2200000000000000000000000000248270c69c00000000000000000000000000204088820000000000000000000000002265341246c4dd1b000000000000000000000000001051c3c00a040c0000000000000000000000000001a

/-- What the elements of a column's step are, in terms of those before. -/
def colEqs : List (El × List ETm) :=
  [(⟨1128, 608, 1392, 0⟩, [.el false ⟨24, 32, 40, 0⟩]), (⟨1128, 608, 1392, 1⟩, [.el false ⟨24, 32, 40, 0⟩]),
   (⟨32728, 30816, 30664, 0⟩, [.mul false ⟨1128, 608, 1392, 0⟩ ⟨524488, 0, 0, 2⟩, .all true 2]),
   (⟨32728, 30816, 30664, 1⟩, [.mul false ⟨1128, 608, 1392, 1⟩ ⟨524488, 0, 0, 3⟩]),
   (⟨38592, 35056, 34552, 0⟩, [.el false ⟨32728, 30816, 30664, 0⟩, .all false 2]),
   (⟨38592, 35056, 34552, 1⟩, [.el false ⟨32728, 30816, 30664, 1⟩]),
   (⟨38296, 37992, 37800, 0⟩, [.el false ⟨0, 8, 16, 1⟩]),
   (⟨40336, 40168, 39776, 0⟩, [.el false ⟨0, 8, 16, 0⟩, .el true ⟨38296, 37992, 37800, 0⟩]),
   (⟨40336, 40168, 39776, 1⟩, [.el false ⟨48, 56, 64, 1⟩]),
   (⟨43512, 41424, 41944, 0⟩, [.el false ⟨0, 8, 16, 0⟩, .el true ⟨38296, 37992, 37800, 0⟩]),
   (⟨43512, 41424, 41944, 1⟩, [.el false ⟨72, 80, 88, 1⟩]),
   (⟨73112, 71264, 71024, 0⟩, [.mul false ⟨40336, 40168, 39776, 0⟩ ⟨43512, 41424, 41944, 0⟩]),
   (⟨73112, 71264, 71024, 1⟩, [.mul false ⟨40336, 40168, 39776, 1⟩ ⟨43512, 41424, 41944, 1⟩]),
   (⟨73880, 71776, 72048, 0⟩, [.el false ⟨73112, 71264, 71024, 0⟩]),
   (⟨73880, 71776, 72048, 1⟩, [.el false ⟨73112, 71264, 71024, 1⟩, .el true ⟨38592, 35056, 34552, 1⟩]),
   (⟨77744, 77032, 73608, 0⟩, [.el false ⟨73880, 71776, 72048, 0⟩]),
   (⟨77744, 77032, 73608, 1⟩, [.el false ⟨73880, 71776, 72048, 1⟩]),
   (⟨79528, 77504, 74712, 0⟩, [.el false ⟨77744, 77032, 73608, 0⟩, .el false ⟨77744, 77032, 73608, 0⟩, .el false ⟨77744, 77032, 73608, 0⟩, .el false ⟨77744, 77032, 73608, 0⟩]),
   (⟨79528, 77504, 74712, 1⟩, [.el false ⟨77744, 77032, 73608, 1⟩, .el false ⟨77744, 77032, 73608, 1⟩]),
   (⟨75760, 74856, 74184, 1⟩, [.el false ⟨38592, 35056, 34552, 0⟩]),
   (⟨80280, 78688, 76760, 0⟩, [.el false ⟨79528, 77504, 74712, 0⟩]),
   (⟨80280, 78688, 76760, 1⟩, [.el false ⟨75760, 74856, 74184, 1⟩, .el true ⟨77744, 77032, 73608, 1⟩]),
   (⟨84848, 82424, 81776, 0⟩, [.el false ⟨0, 8, 16, 1⟩]),
   (⟨85752, 83952, 82536, 0⟩, [.el false ⟨84848, 82424, 81776, 0⟩, .el false ⟨84848, 82424, 81776, 0⟩]),
   (⟨86736, 84648, 83392, 0⟩, [.el false ⟨0, 8, 16, 0⟩, .el false ⟨85752, 83952, 82536, 0⟩]),
   (⟨86736, 84648, 83392, 1⟩, [.el false ⟨80280, 78688, 76760, 1⟩]),
   (⟨114928, 113800, 112352, 0⟩, [.mul false ⟨80280, 78688, 76760, 0⟩ ⟨86736, 84648, 83392, 0⟩]),
   (⟨114928, 113800, 112352, 1⟩, [.mul false ⟨80280, 78688, 76760, 1⟩ ⟨86736, 84648, 83392, 1⟩, .all true 2]),
   (⟨119416, 117648, 115816, 0⟩, [.el false ⟨114928, 113800, 112352, 0⟩]),
   (⟨119416, 117648, 115816, 1⟩, [.el false ⟨114928, 113800, 112352, 1⟩, .all false 2]),
   (⟨147696, 147424, 149440, 1⟩, [.mul false ⟨79528, 77504, 74712, 1⟩ ⟨40336, 40168, 39776, 0⟩]),
   (⟨153288, 152456, 150472, 1⟩, [.el false ⟨147696, 147424, 149440, 1⟩]),
   (⟨149120, 148648, 147896, 0⟩, [.el false ⟨119416, 117648, 115816, 1⟩]),
   (⟨150680, 152160, 152024, 0⟩, [.el false ⟨149120, 148648, 147896, 0⟩, .el true ⟨119416, 117648, 115816, 0⟩]),
   (⟨150680, 152160, 152024, 1⟩, [.el false ⟨80280, 78688, 76760, 1⟩]),
   (⟨154792, 155536, 156392, 0⟩, [.el false ⟨150680, 152160, 152024, 0⟩]),
   (⟨154792, 155536, 156392, 1⟩, [.el false ⟨24, 32, 40, 0⟩]),
   (⟨186560, 185056, 183944, 0⟩, [.mul false ⟨154792, 155536, 156392, 0⟩ ⟨150680, 152160, 152024, 0⟩]),
   (⟨186560, 185056, 183944, 1⟩, [.mul false ⟨154792, 155536, 156392, 1⟩ ⟨150680, 152160, 152024, 0⟩]),
   (⟨189664, 188560, 186040, 0⟩, [.el false ⟨186560, 185056, 183944, 0⟩]),
   (⟨189664, 188560, 186040, 1⟩, [.el false ⟨186560, 185056, 183944, 1⟩]),
   (⟨190152, 187528, 190632, 0⟩, [.el false ⟨150680, 152160, 152024, 1⟩]),
   (⟨190152, 187528, 190632, 1⟩, [.el false ⟨153288, 152456, 150472, 1⟩]),
   (⟨191680, 189032, 188280, 0⟩, [.el false ⟨150680, 152160, 152024, 0⟩]),
   (⟨191680, 189032, 188280, 1⟩, [.el false ⟨79528, 77504, 74712, 0⟩]),
   (⟨220584, 221928, 220312, 0⟩, [.mul false ⟨190152, 187528, 190632, 0⟩ ⟨191680, 189032, 188280, 0⟩]),
   (⟨220584, 221928, 220312, 1⟩, [.mul false ⟨190152, 187528, 190632, 1⟩ ⟨191680, 189032, 188280, 1⟩]),
   (⟨227064, 225472, 224424, 0⟩, [.el false ⟨220584, 221928, 220312, 0⟩]),
   (⟨227064, 225472, 224424, 1⟩, [.el false ⟨220584, 221928, 220312, 1⟩]),
   (⟨221384, 222568, 224152, 0⟩, [.el false ⟨189664, 188560, 186040, 1⟩]),
   (⟨221384, 222568, 224152, 1⟩, [.el false ⟨24, 32, 40, 1⟩]),
   (⟨255080, 255864, 253896, 0⟩, [.mul false ⟨221384, 222568, 224152, 0⟩ ⟨189664, 188560, 186040, 0⟩]),
   (⟨255080, 255864, 253896, 1⟩, [.mul false ⟨221384, 222568, 224152, 1⟩ ⟨189664, 188560, 186040, 0⟩]),
   (⟨259352, 259104, 257320, 0⟩, [.el false ⟨255080, 255864, 253896, 0⟩]),
   (⟨259352, 259104, 257320, 1⟩, [.el false ⟨255080, 255864, 253896, 1⟩]),
   (⟨253416, 254304, 255368, 0⟩, [.el false ⟨227064, 225472, 224424, 1⟩]),
   (⟨253416, 254304, 255368, 1⟩, [.el false ⟨227064, 225472, 224424, 0⟩]),
   (⟨260144, 256056, 257088, 0⟩, [.el false ⟨227064, 225472, 224424, 0⟩, .el false ⟨253416, 254304, 255368, 0⟩]),
   (⟨260144, 256056, 257088, 1⟩, [.el false ⟨227064, 225472, 224424, 1⟩, .el false ⟨253416, 254304, 255368, 1⟩]),
   (⟨260400, 257848, 259648, 0⟩, [.el false ⟨260144, 256056, 257088, 0⟩]),
   (⟨260400, 257848, 259648, 1⟩, [.el false ⟨260144, 256056, 257088, 1⟩, .el false ⟨253416, 254304, 255368, 1⟩]),
   (⟨264304, 260984, 259016, 0⟩, [.el false ⟨79528, 77504, 74712, 1⟩]),
   (⟨264304, 260984, 259016, 1⟩, [.el false ⟨153288, 152456, 150472, 1⟩]),
   (⟨291064, 290752, 290032, 0⟩, [.mul false ⟨260400, 257848, 259648, 0⟩ ⟨264304, 260984, 259016, 0⟩]),
   (⟨291064, 290752, 290032, 1⟩, [.mul false ⟨260400, 257848, 259648, 1⟩ ⟨264304, 260984, 259016, 1⟩]),
   (⟨296320, 294608, 295104, 0⟩, [.el false ⟨291064, 290752, 290032, 0⟩]),
   (⟨296320, 294608, 295104, 1⟩, [.el false ⟨291064, 290752, 290032, 1⟩]),
   (⟨289144, 290472, 291168, 0⟩, [.el false ⟨259352, 259104, 257320, 1⟩]),
   (⟨289144, 290472, 291168, 1⟩, [.el false ⟨259352, 259104, 257320, 1⟩]),
   (⟨323680, 320920, 321128, 0⟩, [.mul false ⟨289144, 290472, 291168, 0⟩ ⟨524400, 0, 0, 2⟩, .all true 2]),
   (⟨323680, 320920, 321128, 1⟩, [.mul false ⟨289144, 290472, 291168, 1⟩ ⟨524400, 0, 0, 3⟩]),
   (⟨325728, 321432, 321640, 0⟩, [.el false ⟨323680, 320920, 321128, 0⟩]),
   (⟨325728, 321432, 321640, 1⟩, [.el false ⟨323680, 320920, 321128, 1⟩, .el false ⟨296320, 294608, 295104, 1⟩]),
   (⟨327936, 327688, 326416, 0⟩, [.el false ⟨325728, 321432, 321640, 0⟩, .all false 2]),
   (⟨327936, 327688, 326416, 1⟩, [.el false ⟨325728, 321432, 321640, 1⟩]),
   (⟨324232, 323960, 324520, 0⟩, [.el false ⟨189664, 188560, 186040, 0⟩, .el false ⟨296320, 294608, 295104, 0⟩]),
   (⟨324680, 325968, 326232, 1⟩, [.el false ⟨324232, 323960, 324520, 0⟩])]

/-- What a column's step leaves. -/
def colOuts : List QOut :=
  outs false lCU ⟨327936, 327688, 326416, 0⟩ ++
  outs false lCX ⟨327936, 327688, 326416, 1⟩ ++
  outs false lCe ⟨259352, 259104, 257320, 0⟩ ++
  outs false lCz ⟨259352, 259104, 257320, 1⟩ ++
  outs false lCK ⟨260400, 257848, 259648, 1⟩ ++
  outs false lCu ⟨324680, 325968, 326232, 1⟩

theorem col_ok1 : (cuts colCut cBody).all diOk = true ∧ (cuts colCut cBody).length ≤ 2046 := by decide +kernel

theorem col_chk : runChk lowP lowS p duoConsts W (bds 32 colLs) planeB (cuts colCut cBody) colEqs colOuts = true := by lit_decide

/-! ## The entry -/

theorem planes_at (b j i : Nat) (hi : i < 11) : nth 0 (El.at ⟨b, 0, 0, j + 2⟩) i = b + 8 * slotRow i + j := by
  have h : Nat.ble 2 (j + 2) = true := Nat.ble_eq_true_of_le (by omega)
  unfold El.at
  rw [h]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem slotRow_lt11 (i : Nat) : slotRow i < 11 := Nat.mod_lt _ (by decide)

/-- An element of the atoms before a run: of the planes. -/
theorem fe_plane (C : Nat → Nat → BitVec 64) (u : MS) (is : List DI) {b j : Nat} (hb : b < 100) (hj : j < 8) :
    fe W (atomsOf C u is) ⟨524288 + 8 * b, 0, 0, j + 2⟩ = pv u.m b j := by
  refine fe_congr fun i hi => ?_
  have hr := slotRow_lt11 i
  rw [planes_at _ _ _ hi, planes_at _ _ _ hi]
  refine ⟨?_, by unfold one; omega, by unfold one; omega⟩
  rw [atomsOf, ite_eq_right (by omega), ite_eq_right (by omega),
    show (524288 + 8 * b + 8 * slotRow i + j - 524288) / 8 = b + slotRow i by omega,
    show (524288 + 8 * b + 8 * slotRow i + j) % 8 = j by omega,
    show (8 * b + 8 * slotRow i + j) / 8 = b + slotRow i by omega,
    show (8 * b + 8 * slotRow i + j) % 8 = j by omega]

theorem cInv_bds {f : Nat → Nat → BitVec 64} {U X e z K u : Fin p} (h : CInv f U X e z K u) : InB (bds 32 colLs) f := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine inB_bds fun l hl => ?_
  simp only [colLs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩]

theorem planeB_ok {f : Nat → Nat → BitVec 64} {x' x n m : Fin p} (h1 : IsP f 14 0 XA XC x') (h2 : IsP f 14 1 XA XC x)
    (h3 : IsP f 25 0 NA NC n) (h4 : IsP f 25 1 NA NC m) : InB planeB f := by
  have key : ∀ (l : List (List (Option (Nat × Nat)))) (a : Nat) (l' : List (List (Option (Nat × Nat)))),
      nth [] (l ++ l') a = if a < l.length then nth [] l a else nth [] l' (a - l.length) := by
    intro l
    induction l with
    | nil => intro a l'; rfl
    | cons x l ih =>
      intro a l'
      cases a with
      | zero => rfl
      | succ a =>
        show nth [] (l ++ l') a = if a + 1 < l.length + 1 then nth [] l a else nth [] l' (a + 1 - (l.length + 1))
        rw [ih]
        simp only [Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
  have two : ∀ {y z : Nat} {b : Nat × Nat} {j : Nat}, nth none [some (0, y), some (0, z)] j = some b →
      j = 0 ∧ b = (0, y) ∨ j = 1 ∧ b = (0, z) := by
    intro y z b j h
    match j with
    | 0 => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1 => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    | j + 2 => cases j <;> cases h
  intro a j b hj hb
  rw [planeB, List.append_assoc, key, show (bds 14 []).length = 14 from rfl] at hb
  split at hb
  · exact inB_bds (n := 14) (L := []) (fun _ h => by cases h) a j b hj hb
  rename_i ha
  rw [key, List.length_map, List.length_range] at hb
  split at hb
  · rename_i ha'
    rw [nth_map_range, ite_eq_left ha'] at hb
    have e : 14 + (a - 14) = a := by omega
    rcases two hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := h1.bd _ ha'; rw [e] at h; exact ⟨Nat.zero_le _, h⟩
    · have h := h2.bd _ ha'; rw [e] at h; exact ⟨Nat.zero_le _, h⟩
  · rename_i ha'
    rw [nth_map_range] at hb
    split at hb
    · rename_i ha2
      have e : 25 + (a - 14 - 11) = a := by omega
      rcases two hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h := h3.bd _ ha2; rw [e] at h; exact ⟨Nat.zero_le _, h⟩
      · have h := h4.bd _ ha2; rw [e] at h; exact ⟨Nat.zero_le _, h⟩
    · cases j <;> cases hb

theorem cin_alg {m : Nat} [NeZero m] {A : Nat → Nat} (E : ∀ e ∈ cinEqs, fe (p := m) W A e.1 = ft W A e.2) :
    fe (p := m) W A ⟨7680, 6920, 6416, 0⟩ = fe W A ⟨524336, 524344, 524352, 1⟩ ∧
    fe (p := m) W A ⟨7680, 6920, 6416, 1⟩ = fe W A ⟨524288, 524296, 524304, 0⟩ ∧
    fe (p := m) W A ⟨2840, 2592, 3368, 0⟩ = (1 : Fin m) ∧
    fe (p := m) W A ⟨2840, 2592, 3368, 1⟩ = (1 : Fin m) ∧
    fe (p := m) W A ⟨3632, 3128, 5696, 1⟩ = (2 : Fin m) ∧
    fe (p := m) W A ⟨6728, 6224, 7512, 1⟩ = fe W A ⟨524312, 524320, 524328, 0⟩ := by
  simp only [cinEqs, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq, ft, ETm.sub,
    ↓reduceIte, Bool.false_eq_true] at E
  have h1 : Fin.ofNat m 1 = 1 := rfl
  rw [h1] at E
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind -lia

/-- The entry: from `2 P` and the first column's `x` in rows. -/
theorem cin_ok {X Y U : Fin p} {u : MS} (h1 : Is u.m (lR 0 0) X) (h2 : Is u.m (lR 3 0) Y) (h3 : Is u.m (lR 6 1) U) :
    CInv (run duoC u cIn).r U X 1 1 2 Y := by
  have hk := runChk_ok duoC_ok cin_ok1.1 cin_ok1.2 (by decide) (by decide) (inB_bds (L := []) fun _ h => by cases h)
    (inB_bds (L := [lR 0 0, lR 3 0, lR 6 1]) fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      exacts [⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩])
    cin_chk
  rw [cuts_fst] at hk
  have r1 := (fe_row duoC u cIn (b := 0) (e := 0) (by decide) (by decide)).trans h1.val
  have r2 := (fe_row duoC u cIn (b := 3) (e := 0) (by decide) (by decide)).trans h2.val
  have r3 := (fe_row duoC u cIn (b := 6) (e := 1) (by decide) (by decide)).trans h3.val
  obtain ⟨E, O⟩ := hk
  simp only [cinOuts, List.mem_append, or_imp, forall_and] at O
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := O
  replace o1 := is_of_outs (by decide) (by decide) o1
  replace o2 := is_of_outs (by decide) (by decide) o2
  replace o3 := is_of_outs (by decide) (by decide) o3
  replace o4 := is_of_outs (by decide) (by decide) o4
  replace o5 := is_of_outs (by decide) (by decide) o5
  replace o6 := is_of_outs (by decide) (by decide) o6
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := cin_alg E
  exact ⟨o1.to (a1.trans r3), o2.to (a2.trans r1), o3.to a3, o4.to a4, o5.to a5, o6.to (a6.trans r2)⟩

/-! ## A column -/

open Fin.CommRing in
/-- The column's equations are the step's. -/
theorem col_alg {m : Nat} [NeZero m] {A : Nat → Nat} (E : ∀ e ∈ colEqs, fe (p := m) W A e.1 = ft W A e.2)
    {U X e z K u x' x n m' : Fin m}
    (r1 : fe W A ⟨0, 8, 16, 0⟩ = U)
    (r2 : fe W A ⟨0, 8, 16, 1⟩ = X)
    (r3 : fe W A ⟨24, 32, 40, 0⟩ = e)
    (r4 : fe W A ⟨24, 32, 40, 1⟩ = z)
    (r5 : fe W A ⟨48, 56, 64, 1⟩ = K)
    (r6 : fe W A ⟨72, 80, 88, 1⟩ = u)
    (q1 : fe W A ⟨524400, 0, 0, 2⟩ = x')
    (q2 : fe W A ⟨524400, 0, 0, 3⟩ = x)
    (q3 : fe W A ⟨524488, 0, 0, 2⟩ = n)
    (q4 : fe W A ⟨524488, 0, 0, 3⟩ = m') :
    ∃ I N1 G rr Sv d u1 EE f dk' Nn EEE z2 w2 e2 X1' U' : Fin m,
      VG.Proof.Weierstrass.Step5r4.Prods 0 m' z (K * u) e X U x n x' I N1 G rr Sv d u1 EE f dk' Nn EEE z2 w2 e2 X1' U' ∧
      fe (p := m) W A ⟨327936, 327688, 326416, 0⟩ = U' ∧
      fe W A ⟨327936, 327688, 326416, 1⟩ = X1' + 4 * dk' ∧
      fe W A ⟨259352, 259104, 257320, 0⟩ = e2 ∧
      fe W A ⟨259352, 259104, 257320, 1⟩ = z2 ∧
      fe W A ⟨260400, 257848, 259648, 1⟩ * fe W A ⟨324680, 325968, 326232, 1⟩ = 2 * w2 := by
  simp only [colEqs, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq, ft, ETm.sub,
    ↓reduceIte, Bool.false_eq_true, r1, r2, r3, r4, r5, r6, q1, q2, q3, q4] at E
  generalize Fin.ofNat m 2 * Fin.ofNat m (sumW W) = c2 at E
  generalize fe (p := m) W A ⟨1128, 608, 1392, 0⟩ = v0 at E ⊢
  generalize fe (p := m) W A ⟨1128, 608, 1392, 1⟩ = v1 at E ⊢
  generalize fe (p := m) W A ⟨32728, 30816, 30664, 0⟩ = v2 at E ⊢
  generalize fe (p := m) W A ⟨32728, 30816, 30664, 1⟩ = v3 at E ⊢
  generalize fe (p := m) W A ⟨38592, 35056, 34552, 0⟩ = v4 at E ⊢
  generalize fe (p := m) W A ⟨38592, 35056, 34552, 1⟩ = v5 at E ⊢
  generalize fe (p := m) W A ⟨38296, 37992, 37800, 0⟩ = v6 at E ⊢
  generalize fe (p := m) W A ⟨40336, 40168, 39776, 0⟩ = v8 at E ⊢
  generalize fe (p := m) W A ⟨40336, 40168, 39776, 1⟩ = v9 at E ⊢
  generalize fe (p := m) W A ⟨43512, 41424, 41944, 0⟩ = v10 at E ⊢
  generalize fe (p := m) W A ⟨43512, 41424, 41944, 1⟩ = v11 at E ⊢
  generalize fe (p := m) W A ⟨73112, 71264, 71024, 0⟩ = v12 at E ⊢
  generalize fe (p := m) W A ⟨73112, 71264, 71024, 1⟩ = v13 at E ⊢
  generalize fe (p := m) W A ⟨73880, 71776, 72048, 0⟩ = v14 at E ⊢
  generalize fe (p := m) W A ⟨73880, 71776, 72048, 1⟩ = v15 at E ⊢
  generalize fe (p := m) W A ⟨77744, 77032, 73608, 0⟩ = v16 at E ⊢
  generalize fe (p := m) W A ⟨77744, 77032, 73608, 1⟩ = v17 at E ⊢
  generalize fe (p := m) W A ⟨79528, 77504, 74712, 0⟩ = v18 at E ⊢
  generalize fe (p := m) W A ⟨79528, 77504, 74712, 1⟩ = v19 at E ⊢
  generalize fe (p := m) W A ⟨75760, 74856, 74184, 1⟩ = v21 at E ⊢
  generalize fe (p := m) W A ⟨80280, 78688, 76760, 0⟩ = v22 at E ⊢
  generalize fe (p := m) W A ⟨80280, 78688, 76760, 1⟩ = v23 at E ⊢
  generalize fe (p := m) W A ⟨84848, 82424, 81776, 0⟩ = v24 at E ⊢
  generalize fe (p := m) W A ⟨85752, 83952, 82536, 0⟩ = v26 at E ⊢
  generalize fe (p := m) W A ⟨86736, 84648, 83392, 0⟩ = v28 at E ⊢
  generalize fe (p := m) W A ⟨86736, 84648, 83392, 1⟩ = v29 at E ⊢
  generalize fe (p := m) W A ⟨114928, 113800, 112352, 0⟩ = v30 at E ⊢
  generalize fe (p := m) W A ⟨114928, 113800, 112352, 1⟩ = v31 at E ⊢
  generalize fe (p := m) W A ⟨119416, 117648, 115816, 0⟩ = v32 at E ⊢
  generalize fe (p := m) W A ⟨119416, 117648, 115816, 1⟩ = v33 at E ⊢
  generalize fe (p := m) W A ⟨147696, 147424, 149440, 1⟩ = v35 at E ⊢
  generalize fe (p := m) W A ⟨153288, 152456, 150472, 1⟩ = v37 at E ⊢
  generalize fe (p := m) W A ⟨149120, 148648, 147896, 0⟩ = v38 at E ⊢
  generalize fe (p := m) W A ⟨150680, 152160, 152024, 0⟩ = v40 at E ⊢
  generalize fe (p := m) W A ⟨150680, 152160, 152024, 1⟩ = v41 at E ⊢
  generalize fe (p := m) W A ⟨154792, 155536, 156392, 0⟩ = v42 at E ⊢
  generalize fe (p := m) W A ⟨154792, 155536, 156392, 1⟩ = v43 at E ⊢
  generalize fe (p := m) W A ⟨186560, 185056, 183944, 0⟩ = v44 at E ⊢
  generalize fe (p := m) W A ⟨186560, 185056, 183944, 1⟩ = v45 at E ⊢
  generalize fe (p := m) W A ⟨189664, 188560, 186040, 0⟩ = v46 at E ⊢
  generalize fe (p := m) W A ⟨189664, 188560, 186040, 1⟩ = v47 at E ⊢
  generalize fe (p := m) W A ⟨190152, 187528, 190632, 0⟩ = v48 at E ⊢
  generalize fe (p := m) W A ⟨190152, 187528, 190632, 1⟩ = v49 at E ⊢
  generalize fe (p := m) W A ⟨191680, 189032, 188280, 0⟩ = v50 at E ⊢
  generalize fe (p := m) W A ⟨191680, 189032, 188280, 1⟩ = v51 at E ⊢
  generalize fe (p := m) W A ⟨220584, 221928, 220312, 0⟩ = v52 at E ⊢
  generalize fe (p := m) W A ⟨220584, 221928, 220312, 1⟩ = v53 at E ⊢
  generalize fe (p := m) W A ⟨227064, 225472, 224424, 0⟩ = v54 at E ⊢
  generalize fe (p := m) W A ⟨227064, 225472, 224424, 1⟩ = v55 at E ⊢
  generalize fe (p := m) W A ⟨221384, 222568, 224152, 0⟩ = v56 at E ⊢
  generalize fe (p := m) W A ⟨221384, 222568, 224152, 1⟩ = v57 at E ⊢
  generalize fe (p := m) W A ⟨255080, 255864, 253896, 0⟩ = v58 at E ⊢
  generalize fe (p := m) W A ⟨255080, 255864, 253896, 1⟩ = v59 at E ⊢
  generalize fe (p := m) W A ⟨259352, 259104, 257320, 0⟩ = v60 at E ⊢
  generalize fe (p := m) W A ⟨259352, 259104, 257320, 1⟩ = v61 at E ⊢
  generalize fe (p := m) W A ⟨253416, 254304, 255368, 0⟩ = v62 at E ⊢
  generalize fe (p := m) W A ⟨253416, 254304, 255368, 1⟩ = v63 at E ⊢
  generalize fe (p := m) W A ⟨260144, 256056, 257088, 0⟩ = v64 at E ⊢
  generalize fe (p := m) W A ⟨260144, 256056, 257088, 1⟩ = v65 at E ⊢
  generalize fe (p := m) W A ⟨260400, 257848, 259648, 0⟩ = v66 at E ⊢
  generalize fe (p := m) W A ⟨260400, 257848, 259648, 1⟩ = v67 at E ⊢
  generalize fe (p := m) W A ⟨264304, 260984, 259016, 0⟩ = v68 at E ⊢
  generalize fe (p := m) W A ⟨264304, 260984, 259016, 1⟩ = v69 at E ⊢
  generalize fe (p := m) W A ⟨291064, 290752, 290032, 0⟩ = v70 at E ⊢
  generalize fe (p := m) W A ⟨291064, 290752, 290032, 1⟩ = v71 at E ⊢
  generalize fe (p := m) W A ⟨296320, 294608, 295104, 0⟩ = v72 at E ⊢
  generalize fe (p := m) W A ⟨296320, 294608, 295104, 1⟩ = v73 at E ⊢
  generalize fe (p := m) W A ⟨289144, 290472, 291168, 0⟩ = v74 at E ⊢
  generalize fe (p := m) W A ⟨289144, 290472, 291168, 1⟩ = v75 at E ⊢
  generalize fe (p := m) W A ⟨323680, 320920, 321128, 0⟩ = v76 at E ⊢
  generalize fe (p := m) W A ⟨323680, 320920, 321128, 1⟩ = v77 at E ⊢
  generalize fe (p := m) W A ⟨325728, 321432, 321640, 0⟩ = v78 at E ⊢
  generalize fe (p := m) W A ⟨325728, 321432, 321640, 1⟩ = v79 at E ⊢
  generalize fe (p := m) W A ⟨327936, 327688, 326416, 0⟩ = v80 at E ⊢
  generalize fe (p := m) W A ⟨327936, 327688, 326416, 1⟩ = v81 at E ⊢
  generalize fe (p := m) W A ⟨324232, 323960, 324520, 0⟩ = v82 at E ⊢
  generalize fe (p := m) W A ⟨324680, 325968, 326232, 1⟩ = v85 at E ⊢
  obtain ⟨L0, L1, E2, E3, L4, L5, L6, L8, L9, L10, L11, E12, E13, L14, L15, L16, L17, L18, L19, L21, L22, L23, L24, L26,
    L28, L29, E30, E31, L32, L33, E35, L37, L38, L40, L41, L42, L43, E44, E45, L46, L47, L48, L49, L50, L51, E52, E53,
    L54, L55, L56, L57, E58, E59, L60, L61, L62, L63, L64, L65, L66, L67, L68, L69, E70, E71, L72, L73, L74, L75, E76,
    E77, L78, L79, L80, L81, L82, L85⟩ := E
  simp only [L0, L1, L4, L5, L6, L8, L9, L10, L11, L14, L15, L16, L17, L18, L19, L21, L22, L23, L24, L26, L28, L29, L32,
        L33, L37, L38, L40, L41, L42, L43, L46, L47, L48, L49, L50, L51, L54, L55, L56, L57, L60, L61, L62, L63, L64,
        L65, L66, L67, L68, L69, L72, L73, L74, L75, L78, L79, L80, L81, L82, L85] at E2 E3 E12 E13 E30 E31 E35 E44 E45 E52 E53 E58 E59 E70 E71 E76 E77 ⊢
  refine ⟨v12, v2 + c2, v3, v31 + c2, v12 * (U + 2 * X), (U - X) * (K * u - v3), v52, v44, (U - X) * (K * u - v3) * v12, _,
    _, _, v59, _, v58, v77, v76 + c2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [E12]; ring
  · simp only [E2]; ring
  · simp only [E3]; ring
  · simp only [E31, E13]; ring
  · ring
  · ring
  · simp only [E52, E30, E13]; ring
  · simp only [E44, E30]; ring
  · simp only [E59]; ring
  · simp only [E58, E45, E30]; ring
  · simp only [E77]; ring
  · simp only [E76]; ring
  · ring
  · simp only [E71, E53, E35, E13]; ring
  · ring
  · ring
  · simp only [E70, E53, E35, E13]; ring


open Fin.CommRing in
/-- A column: from the state, and `x` and `n` of the columns at quadwords 0 and 1 of the planes. -/
theorem col_ok {U X e z K u x' x n m : Fin p} {v : MS} (h : CInv v.r U X e z K u) (h1 : IsP v.m 14 0 XA XC x')
    (h2 : IsP v.m 14 1 XA XC x) (h3 : IsP v.m 25 0 NA NC n) (h4 : IsP v.m 25 1 NA NC m) :
    ∃ I N1 G rr Sv d u1 EE f dk' Nn EEE z2 w2 e2 X1' U' K' u' : Fin p,
      VG.Proof.Weierstrass.Step5r4.Prods 0 m z (K * u) e X U x n x' I N1 G rr Sv d u1 EE f dk' Nn EEE z2 w2 e2 X1' U' ∧ K' * u' = 2 * w2 ∧
      CInv (run duoC v cBody).r U' (X1' + 4 * dk') e2 z2 K' u' := by
  have hk := runChk_ok duoC_ok col_ok1.1 col_ok1.2 (by decide) (by decide) (cInv_bds h) (planeB_ok h1 h2 h3 h4) col_chk
  rw [cuts_fst] at hk
  have r1 := (fe_reg duoC v cBody (b := 0) (e := 0) (by decide) (by decide)).trans h.hU.val
  have r2 := (fe_reg duoC v cBody (b := 0) (e := 1) (by decide) (by decide)).trans h.hX.val
  have r3 := (fe_reg duoC v cBody (b := 3) (e := 0) (by decide) (by decide)).trans h.he.val
  have r4 := (fe_reg duoC v cBody (b := 3) (e := 1) (by decide) (by decide)).trans h.hz.val
  have r5 := (fe_reg duoC v cBody (b := 6) (e := 1) (by decide) (by decide)).trans h.hK.val
  have r6 := (fe_reg duoC v cBody (b := 9) (e := 1) (by decide) (by decide)).trans h.hu.val
  have q1 := (fe_plane duoC v cBody (b := 14) (j := 0) (by decide) (by decide)).trans h1.val
  have q2 := (fe_plane duoC v cBody (b := 14) (j := 1) (by decide) (by decide)).trans h2.val
  have q3 := (fe_plane duoC v cBody (b := 25) (j := 0) (by decide) (by decide)).trans h3.val
  have q4 := (fe_plane duoC v cBody (b := 25) (j := 1) (by decide) (by decide)).trans h4.val
  obtain ⟨E, O⟩ := hk
  simp only [colOuts, List.mem_append, or_imp, forall_and] at O
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := O
  replace o1 := is_of_outs (by decide) (by decide) o1
  replace o2 := is_of_outs (by decide) (by decide) o2
  replace o3 := is_of_outs (by decide) (by decide) o3
  replace o4 := is_of_outs (by decide) (by decide) o4
  replace o5 := is_of_outs (by decide) (by decide) o5
  replace o6 := is_of_outs (by decide) (by decide) o6
  obtain ⟨I, N1, G, rr, Sv, d, u1, EE, f, dk', Nn, EEE, z2, w2, e2, X1', U', hp, a1, a2, a3, a4, a5⟩ :=
    col_alg E r1 r2 r3 r4 r5 r6 q1 q2 q3 q4
  exact ⟨I, N1, G, rr, Sv, d, u1, EE, f, dk', Nn, EEE, z2, w2, e2, X1', U', _, _, hp, a5,
    ⟨o1.to a1, o2.to a2, o3.to a3, o4.to a4, o5, o6⟩⟩

end VG.Proof.Fe48.X86_64.P521Duo
