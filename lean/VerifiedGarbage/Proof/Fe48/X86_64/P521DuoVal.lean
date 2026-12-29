module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Duo
public import VerifiedGarbage.Proof.Fe48.X86_64.DuoSound
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Plane
public import VerifiedGarbage.Spec.P521
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

-- separate module: the kernel's checks of the doublings take seconds, and what the machine does (`P521DuoRun`) changes without them

/-!
# P-521 on x86-64 with AVX512_IFMA: doublings in the slope plane, two products at a time: the values

What the three programs of `P521Duo.dblsCode` do to the state's field elements (`in_ok`, `body_ok`, `out_ok`), by
`Duo.runChk`'s equations between the elements at the programs' steps, which the kernel checks (`body_chk`, …), and the
doubling's formulas.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Duo

open VG.Impl.Fe48.X86_64.Duo VG.Impl.Fe48.X86_64.P521Duo
open VG.Proof.Fe48.X86_64.Duo
open VG.Proof.Fe48.X86_64.P384Plane (PS PS.dbl)
open VG.Spec.P521 (p)

/-! ## Elements in registers and rows -/

/-- The exponents of the places. -/
def W : List Nat := [143, 285, 427, 48, 190, 332, 474, 95, 237, 379, 0]

/-- The bits of the low parts of the programs' products of limbs (`eqnChk`), and of their squares. -/
def lowP : Nat := 0x3ffffffffffbffffaffffabfffaafffaabffaaaffaaabfaaaafaaaabaaaaa
def lowS : List Nat := [0xeeb9a69ea9ea675955655566551995656, 0xffffefefffffffaeaabeaabfaaabfabaa]

/-- A bound of each place's limb: `a` where the limb has 47 bits, and `b` where it has 48. -/
def bnd (a b : Nat) : List Nat := [a, a, a, a, a, a, a, b, b, b, b]

/-- An element of `f`'s registers (or rows): the odd quadwords (`e` 1) or the even ones (0) of `b` to `b + 2`, with
bounds of its limbs. -/
structure Loc where
  b : Nat
  e : Nat
  lo : List Nat
  hi : List Nat

/-- The value of the element in `b` to `b + 2`. -/
def rv (f : Nat → Nat → BitVec 64) (b e : Nat) : Fin p :=
  fe W (fun x => (f (x / 8) (x % 8)).toNat) ⟨8 * b, 8 * (b + 1), 8 * (b + 2), e⟩

/-- The element's limbs are within its bounds, and its value is `x`. -/
structure Is (f : Nat → Nat → BitVec 64) (l : Loc) (x : Fin p) : Prop where
  bd : ∀ i < 11, nth 0 l.lo i ≤ (f (l.b + i / 4) (2 * (i % 4) + l.e)).toNat ∧
    (f (l.b + i / 4) (2 * (i % 4) + l.e)).toNat ≤ nth 0 l.hi i
  val : rv f l.b l.e = x

/-- The bounds of quadword `j` of `a` that the elements give. -/
def bdOf (a j : Nat) : List Loc → Option (Nat × Nat)
  | [] => none
  | l :: L =>
    bif Nat.ble l.b a && Nat.ble (4 * a + j / 2 + 1) (4 * l.b + 11) && Nat.beq (j % 2) l.e then
      some (nth 0 l.lo (4 * (a - l.b) + j / 2), nth 0 l.hi (4 * (a - l.b) + j / 2))
    else bdOf a j L

/-- The bounds of `n` registers. -/
def bds (n : Nat) (L : List Loc) : List (List (Option (Nat × Nat))) :=
  (List.range n).map fun a => (List.range 8).map fun j => bdOf a j L

/-- The outputs that an element's atoms `x` are to be in `l`. -/
def outs (row : Bool) (l : Loc) (x : El) : List QOut :=
  (List.range 11).map fun i => ⟨row, l.b + i / 4, 2 * (i % 4) + l.e, nth 0 l.lo i, nth 0 l.hi i, nth 0 x.at i⟩

/-- The instructions with a mark where bit `k` of `m` is set for instruction `k`. -/
def cuts : Nat → List DI → List (DI × Bool)
  | _, [] => []
  | m, i :: is => (i, Nat.beq (m % 2) 1) :: cuts (m / 2) is

theorem cuts_fst (m : Nat) (is : List DI) : (cuts m is).map Prod.fst = is := by
  induction is generalizing m with
  | nil => rfl
  | cons i is ih => rw [cuts, List.map_cons, ih]

theorem nth_map_range {α : Type} (d : α) (g : Nat → α) (n i : Nat) : nth d ((List.range n).map g) i = if i < n then g i else d := by
  have key : ∀ (n a i : Nat), nth d ((List.range' a n).map g) i = if i < n then g (a + i) else d := by
    intro n
    induction n with
    | zero => intro a i; rfl
    | succ n ih =>
      intro a i
      rw [List.range'_succ, List.map_cons]
      cases i with
      | zero => rfl
      | succ i =>
        show nth d ((List.range' (a + 1) n).map g) i = _
        rw [ih]
        simp only [Nat.add_lt_add_iff_right, show a + 1 + i = a + (i + 1) by omega]
  rw [List.range_eq_range', key, Nat.zero_add]

theorem bdOf_ok {f : Nat → Nat → BitVec 64} {a j : Nat} (hj : j < 8) {b : Nat × Nat} {L : List Loc}
    (h : ∀ l ∈ L, ∃ x, Is f l x) (hb : bdOf a j L = some b) : b.1 ≤ (f a j).toNat ∧ (f a j).toNat ≤ b.2 := by
  induction L with
  | nil => cases hb
  | cons l L ih =>
    rw [bdOf] at hb
    cases hc : Nat.ble l.b a && Nat.ble (4 * a + j / 2 + 1) (4 * l.b + 11) && Nat.beq (j % 2) l.e
    · rw [hc] at hb
      exact ih (fun l hl => h l (List.mem_cons_of_mem _ hl)) hb
    · rw [hc] at hb
      cases hb
      simp only [Bool.and_eq_true] at hc
      have h1 := Nat.le_of_ble_eq_true hc.1.1
      have h2 := Nat.le_of_ble_eq_true hc.1.2
      have h3 := Nat.eq_of_beq_eq_true hc.2
      obtain ⟨x, hx⟩ := h l List.mem_cons_self
      have := hx.bd (4 * (a - l.b) + j / 2) (by omega)
      rwa [show l.b + (4 * (a - l.b) + j / 2) / 4 = a by omega,
        show 2 * ((4 * (a - l.b) + j / 2) % 4) + l.e = j by omega] at this

theorem inB_bds {f : Nat → Nat → BitVec 64} {n : Nat} {L : List Loc} (h : ∀ l ∈ L, ∃ x, Is f l x) : InB (bds n L) f := by
  intro a j b hj hb
  rw [bds, nth_map_range] at hb
  split at hb
  · rw [nth_map_range, ite_eq_left hj] at hb
    exact bdOf_ok hj h hb
  · cases j <;> cases hb

theorem at_nth (x : El) (he : x.e < 2) {i : Nat} (hi : i < 11) :
    nth 0 x.at i = (if i / 4 = 0 then x.b0 else if i / 4 = 1 then x.b1 else x.b2) + 2 * (i % 4) + x.e := by
  have h : Nat.ble 2 x.e = false := by
    cases h : Nat.ble 2 x.e with
    | false => rfl
    | true => have := Nat.le_of_ble_eq_true h; omega
  unfold El.at
  rw [h]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Elements with the same limbs modulo `p`. -/
theorem fe_congr {A B : Nat → Nat} {x y : El} (h : ∀ i < 11, A (nth 0 x.at i) % p = B (nth 0 y.at i) % p ∧
    nth 0 x.at i < one ∧ nth 0 y.at i < one) : fe (p := p) W A x = fe W B y := by
  have key : ∀ (W l m : List Nat), l.length = m.length → (∀ i < l.length, A (nth 0 l i) % p = B (nth 0 m i) % p ∧
      nth 0 l i < one ∧ nth 0 m i < one) → Duo.ev A (lin W l) % p = Duo.ev B (lin W m) % p := by
    intro W
    induction W with
    | nil => intro l m _ _; rfl
    | cons w W ih =>
      intro l m hl h
      cases l with
      | nil => cases m with
        | nil => rfl
        | cons _ _ => cases hl
      | cons a l => cases m with
        | nil => cases hl
        | cons b m =>
          obtain ⟨h1, h2, h3⟩ := h 0 (Nat.succ_pos _)
          have h2 : a < one := h2
          have h3 : b < one := h3
          rw [ev_lin _ _ _ _ h2, ev_lin _ _ _ _ h3, Nat.add_mod, Nat.mul_mod,
            ih l m (Nat.succ.inj hl) fun i hi => h (i + 1) (Nat.succ_lt_succ hi)]
          have h1 : A a % p = B b % p := h1
          rw [h1, ← Nat.mul_mod, ← Nat.add_mod]
  apply Fin.ext
  exact key W x.at y.at (x.at_len.trans y.at_len.symm) fun i hi => h i (x.at_len ▸ hi)

theorem is_of_outs {A : Nat → Nat} {u : MS} {row : Bool} {l : Loc} {x : El} (hb : l.b < 1000) (he : l.e < 2)
    (h : ∀ o ∈ outs row l x, OutIs p A u o) : Is (bif row then u.m else u.r) l (fe W A x) := by
  have h' : ∀ i < 11, OutIs p A u ⟨row, l.b + i / 4, 2 * (i % 4) + l.e, nth 0 l.lo i, nth 0 l.hi i, nth 0 x.at i⟩ :=
    fun i hi => h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  refine ⟨fun i hi => ⟨(h' i hi).1, (h' i hi).2.1⟩, fe_congr fun i hi => ?_⟩
  obtain ⟨-, -, h3, h4⟩ := h' i hi
  rw [at_nth ⟨8 * l.b, 8 * (l.b + 1), 8 * (l.b + 2), l.e⟩ he hi]
  have e : (if i / 4 = 0 then 8 * l.b else if i / 4 = 1 then 8 * (l.b + 1) else 8 * (l.b + 2)) + 2 * (i % 4) + l.e =
      8 * (l.b + i / 4) + (2 * (i % 4) + l.e) := by
    split
    · omega
    · split <;> omega
  rw [e, show (8 * (l.b + i / 4) + (2 * (i % 4) + l.e)) / 8 = l.b + i / 4 by omega,
    show (8 * (l.b + i / 4) + (2 * (i % 4) + l.e)) % 8 = 2 * (i % 4) + l.e by omega]
  exact ⟨h3, by unfold one; omega, h4⟩

/-- An element of the atoms before a run: of the registers. -/
theorem fe_reg (C : Nat → Nat → BitVec 64) (u : MS) (is : List DI) {b : Nat} (hb : b < 30) {e : Nat} (he : e < 2) :
    fe W (atomsOf C u is) ⟨8 * b, 8 * (b + 1), 8 * (b + 2), e⟩ = rv u.r b e := by
  refine fe_congr fun i hi => ?_
  have h := at_nth ⟨8 * b, 8 * (b + 1), 8 * (b + 2), e⟩ he hi
  have hn : nth 0 (El.at ⟨8 * b, 8 * (b + 1), 8 * (b + 2), e⟩) i < 256 := by rw [h]; simp only; split <;> [skip; split] <;> omega
  refine ⟨?_, by unfold one; omega, by unfold one; omega⟩
  rw [atomsOf, ite_eq_left hn]

/-- And of the rows. -/
theorem fe_row (C : Nat → Nat → BitVec 64) (u : MS) (is : List DI) {b : Nat} (hb : b < 30) {e : Nat} (he : e < 2) :
    fe W (atomsOf C u is) ⟨524288 + 8 * b, 524288 + 8 * (b + 1), 524288 + 8 * (b + 2), e⟩ = rv u.m b e := by
  refine fe_congr fun i hi => ?_
  have h := at_nth ⟨524288 + 8 * b, 524288 + 8 * (b + 1), 524288 + 8 * (b + 2), e⟩ he hi
  have h' := at_nth ⟨8 * b, 8 * (b + 1), 8 * (b + 2), e⟩ he hi
  have hn : nth 0 (El.at ⟨524288 + 8 * b, 524288 + 8 * (b + 1), 524288 + 8 * (b + 2), e⟩) i =
      524288 + nth 0 (El.at ⟨8 * b, 8 * (b + 1), 8 * (b + 2), e⟩) i := by
    rw [h, h']; simp only; split <;> [skip; split] <;> omega
  have hs : nth 0 (El.at ⟨8 * b, 8 * (b + 1), 8 * (b + 2), e⟩) i < 256 := by rw [h']; simp only; split <;> [skip; split] <;> omega
  rw [hn]
  refine ⟨?_, by unfold one; omega, by unfold one; omega⟩
  rw [atomsOf, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
    show (524288 + nth 0 (El.at ⟨8 * b, 8 * (b + 1), 8 * (b + 2), e⟩) i) % 8 =
      nth 0 (El.at ⟨8 * b, 8 * (b + 1), 8 * (b + 2), e⟩) i % 8 by omega]

/-! ## The state -/

def lQ : Loc := ⟨0, 0, bnd 281474959917056 562949936627712, bnd 562949970264064 1125899923685376⟩
def lT : Loc := ⟨0, 1, bnd 0 0, bnd 140737505148928 281474993504256⟩
def lS : Loc := ⟨3, 0, bnd 0 0, bnd 140737505148928 281474993504256⟩
def lE : Loc := ⟨3, 1, bnd 0 0, bnd 140737505148928 281474993504256⟩
def lF : Loc := ⟨6, 1, bnd 0 0, bnd 422212481892352 844424946958336⟩

/-- The state `S` in `zmm0` to `zmm8`. -/
def DInv (S : PS p) (f : Nat → Nat → BitVec 64) : Prop :=
  Is f lQ (S.H - S.t) ∧ Is f lT S.t ∧ Is f lS S.s ∧ ∃ h F, Is f lE h ∧ Is f lF F ∧ h * F = S.eta

/-- An element in rows, its limbs below `2 ^ w + 2 ^ 24`. -/
def lR (b e : Nat) : Loc := ⟨b, e, bnd 0 0, bnd (2 ^ 47 + 2 ^ 24) (2 ^ 48 + 2 ^ 24)⟩

/-- An element in rows, its limbs below `2 ^ (w + 3)`. -/
def lO (b e : Nat) : Loc := ⟨b, e, bnd 0 0, bnd (2 ^ 50) (2 ^ 51)⟩

theorem dInv_bds {S : PS p} {f : Nat → Nat → BitVec 64} (h : DInv S f) : InB (bds 32 [lQ, lT, lS, lE, lF]) f := by
  obtain ⟨h1, h2, h3, x, y, h4, h5, _⟩ := h
  refine inB_bds fun l hl => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩]

/-! ## The programs -/

/-- Where the entry's elements become atoms. -/
def inCut : Nat := 0x2cfa0

/-- What the entry's elements are, in terms of those before. -/
def inEqs : List (El × List ETm) :=
  [(⟨1584, 2360, 2112, 0⟩, [.num false 1]), (⟨1584, 2360, 2112, 1⟩, [.num false 1]),
   (⟨2920, 2656, 3184, 0⟩, [.el false ⟨524312, 524320, 524328, 1⟩]),
   (⟨2920, 2656, 3184, 1⟩, [.el false ⟨524312, 524320, 524328, 0⟩]),
   (⟨4096, 3848, 4624, 0⟩, [.el false ⟨2920, 2656, 3184, 0⟩, .el true ⟨524312, 524320, 524328, 0⟩]),
   (⟨4096, 3848, 4624, 1⟩, [.el false ⟨2920, 2656, 3184, 1⟩])]

/-- What the entry leaves. -/
def inOuts : List QOut :=
  outs false lQ ⟨4096, 3848, 4624, 0⟩ ++
  outs false lT ⟨4096, 3848, 4624, 1⟩ ++
  outs false lS ⟨524288, 524296, 524304, 0⟩ ++
  outs false lE ⟨524288, 524296, 524304, 1⟩ ++
  outs false lF ⟨1584, 2360, 2112, 1⟩

theorem in_ok1 : (cuts inCut dIn).all diOk = true ∧ (cuts inCut dIn).length ≤ 2046 := by decide +kernel

theorem in_chk : runChk lowP lowS p duoConsts W (bds 32 []) (bds 9 [lR 0 0, lR 0 1, lR 3 0, lR 3 1]) (cuts inCut dIn) inEqs inOuts = true := by lit_decide

/-- Where the doubling's elements become atoms. -/
def bodyCut : Nat := 0x3801060000000000000182001a00000000000001011061008500000000010000002a0060d12204100004800000090000000000000000000000000010040002816d5

/-- What the doubling's elements are, in terms of those before. -/
def bodyEqs : List (El × List ETm) :=
  [(⟨1368, 848, 328, 0⟩, [.el false ⟨24, 32, 40, 0⟩]), (⟨1368, 848, 328, 1⟩, [.el false ⟨24, 32, 40, 0⟩]),
   (⟨10056, 2920, 2144, 0⟩, [.el false ⟨0, 8, 16, 1⟩]), (⟨10056, 2920, 2144, 1⟩, [.el false ⟨0, 8, 16, 1⟩]),
   (⟨3416, 2640, 1864, 0⟩, [.el false ⟨0, 8, 16, 0⟩, .el true ⟨24, 32, 40, 0⟩]),
   (⟨3416, 2640, 1864, 1⟩, [.el false ⟨1368, 848, 328, 1⟩]),
   (⟨12616, 5736, 5216, 0⟩, [.el false ⟨3416, 2640, 1864, 0⟩, .el false ⟨10056, 2920, 2144, 0⟩]),
   (⟨12616, 5736, 5216, 1⟩, [.el false ⟨10056, 2920, 2144, 1⟩]),
   (⟨48968, 41200, 40288, 0⟩, [.mul false ⟨3416, 2640, 1864, 0⟩ ⟨3416, 2640, 1864, 0⟩]),
   (⟨48968, 41200, 40288, 1⟩, [.mul false ⟨3416, 2640, 1864, 1⟩ ⟨3416, 2640, 1864, 0⟩, .all true 2]),
   (⟨55200, 53632, 48240, 0⟩, [.el false ⟨48968, 41200, 40288, 0⟩]),
   (⟨55200, 53632, 48240, 1⟩, [.el false ⟨48968, 41200, 40288, 1⟩, .all false 2]),
   (⟨62032, 59824, 60568, 0⟩, [.mul false ⟨12616, 5736, 5216, 1⟩ ⟨12616, 5736, 5216, 1⟩, .all true 4]),
   (⟨62032, 59824, 60568, 1⟩, [.mul false ⟨12616, 5736, 5216, 0⟩ ⟨12616, 5736, 5216, 0⟩]),
   (⟨65672, 65240, 62392, 0⟩, [.el false ⟨62032, 59824, 60568, 0⟩, .all false 4]),
   (⟨65672, 65240, 62392, 1⟩, [.el false ⟨62032, 59824, 60568, 1⟩]),
   (⟨58864, 57944, 57000, 0⟩, [.el false ⟨55200, 53632, 48240, 0⟩]),
   (⟨58864, 57944, 57000, 1⟩, [.el false ⟨24, 32, 40, 1⟩]),
   (⟨72960, 66256, 60296, 0⟩, [.el false ⟨55200, 53632, 48240, 1⟩]),
   (⟨72960, 66256, 60296, 1⟩, [.el false ⟨48, 56, 64, 1⟩]),
   (⟨108144, 109024, 108744, 0⟩, [.mul false ⟨58864, 57944, 57000, 0⟩ ⟨72960, 66256, 60296, 0⟩]),
   (⟨108144, 109024, 108744, 1⟩, [.mul false ⟨58864, 57944, 57000, 1⟩ ⟨72960, 66256, 60296, 1⟩]),
   (⟨113944, 113696, 112336, 0⟩, [.el false ⟨108144, 109024, 108744, 0⟩]),
   (⟨113944, 113696, 112336, 1⟩, [.el false ⟨108144, 109024, 108744, 1⟩]),
   (⟨83872, 83328, 85056, 1⟩, [.el false ⟨55200, 53632, 48240, 1⟩, .el true ⟨65672, 65240, 62392, 1⟩]),
   (⟨91488, 87368, 89048, 0⟩, [.el false ⟨83872, 83328, 85056, 1⟩]),
   (⟨91488, 87368, 89048, 1⟩, [.el false ⟨83872, 83328, 85056, 1⟩]),
   (⟨93536, 88648, 90584, 0⟩, [.el false ⟨65672, 65240, 62392, 0⟩, .el true ⟨91488, 87368, 89048, 0⟩]),
   (⟨93536, 88648, 90584, 1⟩, [.el false ⟨91488, 87368, 89048, 1⟩]),
   (⟨130440, 128616, 128912, 0⟩, [.mul false ⟨93536, 88648, 90584, 0⟩ ⟨83872, 83328, 85056, 1⟩, .all true 2]),
   (⟨130440, 128616, 128912, 1⟩, [.mul false ⟨93536, 88648, 90584, 1⟩ ⟨83872, 83328, 85056, 1⟩]),
   (⟨133632, 133384, 133136, 0⟩, [.el false ⟨130440, 128616, 128912, 0⟩, .all false 2]),
   (⟨133632, 133384, 133136, 1⟩, [.el false ⟨130440, 128616, 128912, 1⟩])]

/-- What the doubling leaves. -/
def bodyOuts : List QOut :=
  outs false lQ ⟨133632, 133384, 133136, 0⟩ ++
  outs false lT ⟨133632, 133384, 133136, 1⟩ ++
  outs false lS ⟨113944, 113696, 112336, 0⟩ ++
  outs false lE ⟨113944, 113696, 112336, 1⟩ ++
  outs false lF ⟨83872, 83328, 85056, 1⟩

theorem body_ok1 : (cuts bodyCut dBody).all diOk = true ∧ (cuts bodyCut dBody).length ≤ 2046 := by decide +kernel

theorem body_chk : runChk lowP lowS p duoConsts W (bds 32 [lQ, lT, lS, lE, lF]) (bds 9 []) (cuts bodyCut dBody) bodyEqs bodyOuts = true := by lit_decide

/-- Where the exit's elements become atoms. -/
def outCut : Nat := 0x356b7

/-- What the exit's elements are, in terms of those before. -/
def outEqs : List (El × List ETm) :=
  [(⟨592, 328, 1640, 0⟩, [.num false 1]), (⟨592, 328, 1640, 1⟩, [.num false 1]),
   (⟨2160, 856, 1376, 0⟩, [.el false ⟨0, 8, 16, 1⟩]), (⟨2160, 856, 1376, 1⟩, [.el false ⟨0, 8, 16, 0⟩]),
   (⟨3952, 2648, 2912, 0⟩, [.el false ⟨2160, 856, 1376, 0⟩]),
   (⟨3952, 2648, 2912, 1⟩, [.el false ⟨2160, 856, 1376, 1⟩, .el false ⟨0, 8, 16, 1⟩]),
   (⟨4744, 3448, 4480, 0⟩, [.el false ⟨592, 328, 1640, 0⟩]), (⟨4744, 3448, 4480, 1⟩, [.el false ⟨48, 56, 64, 1⟩])]

/-- What the exit leaves. -/
def outOuts : List QOut :=
  outs true (lO 0 0) ⟨24, 32, 40, 0⟩ ++
  outs true (lO 0 1) ⟨24, 32, 40, 1⟩ ++
  outs true (lO 3 0) ⟨3952, 2648, 2912, 0⟩ ++
  outs true (lO 3 1) ⟨3952, 2648, 2912, 1⟩ ++
  outs true (lO 6 0) ⟨4744, 3448, 4480, 0⟩ ++
  outs true (lO 6 1) ⟨4744, 3448, 4480, 1⟩

theorem out_ok1 : (cuts outCut dOut).all diOk = true ∧ (cuts outCut dOut).length ≤ 2046 := by decide +kernel

theorem out_chk : runChk lowP lowS p duoConsts W (bds 32 [lQ, lT, lS, lE, lF]) (bds 9 []) (cuts outCut dOut) outEqs outOuts = true := by lit_decide

/-- The constant vectors, as the machine has them. -/
def duoC (c j : Nat) : BitVec 64 := BitVec.ofNat 64 (nth 0 (nth [] duoConsts c) j)

theorem duoC_ok : ConstsQ duoC duoConsts := by
  have h : duoConsts.all (fun l => l.all fun x => decide (x < 2 ^ 64)) = true := by decide +kernel
  have key : ∀ (l : List Nat) (j : Nat), l.all (fun x => decide (x < 2 ^ 64)) = true → nth 0 l j < 2 ^ 64 := by
    intro l
    induction l with
    | nil => intro j _; exact Nat.two_pow_pos _
    | cons a l ih =>
      intro j h
      rw [List.all_cons, Bool.and_eq_true] at h
      cases j with
      | zero => exact of_decide_eq_true h.1
      | succ j => exact ih j h.2
  have key2 : ∀ (L : List (List Nat)) (c : Nat), L.all (fun l => l.all fun x => decide (x < 2 ^ 64)) = true →
      (nth [] L c).all (fun x => decide (x < 2 ^ 64)) = true := by
    intro L
    induction L with
    | nil => intro c _; rfl
    | cons a L ih =>
      intro c h
      rw [List.all_cons, Bool.and_eq_true] at h
      cases c with
      | zero => exact h.1
      | succ c => exact ih c h.2
  intro c j _
  rw [duoC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (key _ _ (key2 _ _ h))]

theorem Is.to {f : Nat → Nat → BitVec 64} {l : Loc} {x y : Fin p} (h : Is f l x) (e : x = y) : Is f l y := e ▸ h

/-- What the exit leaves in rows, for the state `S`: `s` and `h`, `t` and `H`, and 1 and `F`, where `h F` is `η`. -/
def DOut (S : PS p) (f : Nat → Nat → BitVec 64) : Prop :=
  Is f (lO 0 0) S.s ∧ Is f (lO 3 0) S.t ∧ Is f (lO 3 1) S.H ∧ Is f (lO 6 0) 1 ∧
    ∃ h F, Is f (lO 0 1) h ∧ Is f (lO 6 1) F ∧ h * F = S.eta

theorem in_alg {m : Nat} [NeZero m] {S : PS m} {A : Nat → Nat}
    (E : ∀ e ∈ inEqs, fe (p := m) W A e.1 = ft W A e.2)
    (r2 : fe W A ⟨524288, 524296, 524304, 1⟩ = S.eta)
    (r3 : fe W A ⟨524312, 524320, 524328, 0⟩ = S.t)
    (r4 : fe W A ⟨524312, 524320, 524328, 1⟩ = S.H) :
    fe W A ⟨4096, 3848, 4624, 0⟩ = S.H - S.t ∧ fe W A ⟨4096, 3848, 4624, 1⟩ = S.t ∧ fe W A ⟨524288, 524296, 524304, 1⟩ * fe W A ⟨1584, 2360, 2112, 1⟩ = S.eta := by
  simp only [inEqs, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq, ft, ETm.sub,
    ↓reduceIte, Bool.false_eq_true] at E
  have h1 : Fin.ofNat m 1 = 1 := rfl
  rw [h1] at E
  refine ⟨?_, ?_, ?_⟩ <;> grind -lia

/-- The entry. -/
theorem in_ok {S : PS p} {u : MS} (h1 : Is u.m (lR 0 0) S.s) (h2 : Is u.m (lR 0 1) S.eta) (h3 : Is u.m (lR 3 0) S.t)
    (h4 : Is u.m (lR 3 1) S.H) : DInv S (run duoC u dIn).r := by
  have hk := runChk_ok duoC_ok in_ok1.1 in_ok1.2 (by decide) (by decide) (inB_bds (L := []) fun _ h => by cases h)
    (inB_bds (L := [lR 0 0, lR 0 1, lR 3 0, lR 3 1]) fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      exacts [⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩])
    in_chk
  rw [cuts_fst] at hk
  have r1 := (fe_row duoC u dIn (b := 0) (e := 0) (by decide) (by decide)).trans h1.val
  have r2 := (fe_row duoC u dIn (b := 0) (e := 1) (by decide) (by decide)).trans h2.val
  have r3 := (fe_row duoC u dIn (b := 3) (e := 0) (by decide) (by decide)).trans h3.val
  have r4 := (fe_row duoC u dIn (b := 3) (e := 1) (by decide) (by decide)).trans h4.val
  obtain ⟨E, O⟩ := hk
  simp only [inOuts, List.mem_append, or_imp, forall_and] at O
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := O
  replace o1 := is_of_outs (by decide) (by decide) o1
  replace o2 := is_of_outs (by decide) (by decide) o2
  replace o3 := is_of_outs (by decide) (by decide) o3
  replace o4 := is_of_outs (by decide) (by decide) o4
  replace o5 := is_of_outs (by decide) (by decide) o5
  obtain ⟨a1, a2, a3⟩ := in_alg E r2 r3 r4
  exact ⟨o1.to a1, o2.to a2, o3.to r1, _, _, o4, o5, a3⟩

theorem body_alg {m : Nat} [NeZero m] {S : PS m} {A : Nat → Nat} {x y : Fin m} (hxy : x * y = S.eta)
    (E : ∀ e ∈ bodyEqs, fe (p := m) W A e.1 = ft W A e.2)
    (r1 : fe W A ⟨0, 8, 16, 0⟩ = S.H - S.t)
    (r2 : fe W A ⟨0, 8, 16, 1⟩ = S.t)
    (r3 : fe W A ⟨24, 32, 40, 0⟩ = S.s)
    (r4 : fe W A ⟨24, 32, 40, 1⟩ = x)
    (r5 : fe W A ⟨48, 56, 64, 1⟩ = y) :
    fe W A ⟨133632, 133384, 133136, 0⟩ = S.dbl.H - S.dbl.t ∧ fe W A ⟨133632, 133384, 133136, 1⟩ = S.dbl.t ∧
    fe W A ⟨113944, 113696, 112336, 0⟩ = S.dbl.s ∧ fe W A ⟨113944, 113696, 112336, 1⟩ * fe W A ⟨83872, 83328, 85056, 1⟩ = S.dbl.eta := by
  simp only [bodyEqs, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq, ft, ETm.sub,
    ↓reduceIte, Bool.false_eq_true] at E
  generalize Fin.ofNat m 2 * Fin.ofNat m (sumW W) = w2 at E
  generalize Fin.ofNat m 4 * Fin.ofNat m (sumW W) = w4 at E
  simp only [PS.dbl, ← hxy, E, r1, r2, r3, r4, r5]
  clear E r1 r2 r3 r4 r5 hxy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind -lia

/-- One doubling. -/
theorem body_ok {S : PS p} {u : MS} (h : DInv S u.r) : DInv S.dbl (run duoC u dBody).r := by
  have hk := runChk_ok duoC_ok body_ok1.1 body_ok1.2 (by decide) (by decide) (dInv_bds h)
    (inB_bds (L := []) fun _ h => by cases h) body_chk
  rw [cuts_fst] at hk
  obtain ⟨h1, h2, h3, x, y, h4, h5, hxy⟩ := h
  have r1 := (fe_reg duoC u dBody (b := 0) (e := 0) (by decide) (by decide)).trans h1.val
  have r2 := (fe_reg duoC u dBody (b := 0) (e := 1) (by decide) (by decide)).trans h2.val
  have r3 := (fe_reg duoC u dBody (b := 3) (e := 0) (by decide) (by decide)).trans h3.val
  have r4 := (fe_reg duoC u dBody (b := 3) (e := 1) (by decide) (by decide)).trans h4.val
  have r5 := (fe_reg duoC u dBody (b := 6) (e := 1) (by decide) (by decide)).trans h5.val
  obtain ⟨E, O⟩ := hk
  simp only [bodyOuts, List.mem_append, or_imp, forall_and] at O
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := O
  replace o1 := is_of_outs (by decide) (by decide) o1
  replace o2 := is_of_outs (by decide) (by decide) o2
  replace o3 := is_of_outs (by decide) (by decide) o3
  replace o4 := is_of_outs (by decide) (by decide) o4
  replace o5 := is_of_outs (by decide) (by decide) o5
  obtain ⟨a1, a2, a3, a4⟩ := body_alg hxy E r1 r2 r3 r4 r5
  exact ⟨o1.to a1, o2.to a2, o3.to a3, _, _, o4, o5, a4⟩

theorem out_alg {m : Nat} [NeZero m] {S : PS m} {A : Nat → Nat} {x y : Fin m} (hxy : x * y = S.eta)
    (E : ∀ e ∈ outEqs, fe (p := m) W A e.1 = ft W A e.2)
    (r1 : fe W A ⟨0, 8, 16, 0⟩ = S.H - S.t)
    (r2 : fe W A ⟨0, 8, 16, 1⟩ = S.t)
    (r4 : fe W A ⟨24, 32, 40, 1⟩ = x)
    (r5 : fe W A ⟨48, 56, 64, 1⟩ = y) :
    fe W A ⟨3952, 2648, 2912, 0⟩ = S.t ∧ fe W A ⟨3952, 2648, 2912, 1⟩ = S.H ∧
    fe W A ⟨4744, 3448, 4480, 0⟩ = (1 : Fin m) ∧ fe W A ⟨24, 32, 40, 1⟩ * fe W A ⟨4744, 3448, 4480, 1⟩ = S.eta := by
  simp only [outEqs, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq, ft, ETm.sub,
    ↓reduceIte, Bool.false_eq_true] at E
  have h1 : Fin.ofNat m 1 = 1 := rfl
  rw [h1] at E
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind -lia

/-- The exit. -/
theorem out_ok {S : PS p} {u : MS} (h : DInv S u.r) : DOut S (run duoC u dOut).m := by
  have hk := runChk_ok duoC_ok out_ok1.1 out_ok1.2 (by decide) (by decide) (dInv_bds h)
    (inB_bds (L := []) fun _ h => by cases h) out_chk
  rw [cuts_fst] at hk
  obtain ⟨h1, h2, h3, x, y, h4, h5, hxy⟩ := h
  have r1 := (fe_reg duoC u dOut (b := 0) (e := 0) (by decide) (by decide)).trans h1.val
  have r2 := (fe_reg duoC u dOut (b := 0) (e := 1) (by decide) (by decide)).trans h2.val
  have r3 := (fe_reg duoC u dOut (b := 3) (e := 0) (by decide) (by decide)).trans h3.val
  have r4 := (fe_reg duoC u dOut (b := 3) (e := 1) (by decide) (by decide)).trans h4.val
  have r5 := (fe_reg duoC u dOut (b := 6) (e := 1) (by decide) (by decide)).trans h5.val
  obtain ⟨E, O⟩ := hk
  simp only [outOuts, List.mem_append, or_imp, forall_and] at O
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := O
  replace o1 := is_of_outs (by decide) (by decide) o1
  replace o2 := is_of_outs (by decide) (by decide) o2
  replace o3 := is_of_outs (by decide) (by decide) o3
  replace o4 := is_of_outs (by decide) (by decide) o4
  replace o5 := is_of_outs (by decide) (by decide) o5
  replace o6 := is_of_outs (by decide) (by decide) o6
  obtain ⟨a1, a2, a3, a4⟩ := out_alg hxy E r1 r2 r4 r5
  exact ⟨o1.to r3, o3.to a1, o4.to a2, o5.to a3, _, _, o2, o6, a4⟩

end VG.Proof.Fe48.X86_64.P521Duo
