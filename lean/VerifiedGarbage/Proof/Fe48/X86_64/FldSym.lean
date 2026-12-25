module

public import VerifiedGarbage.Proof.Fe48.X86_64.Pts
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the values of long programs of blocks, for any field's code, apart from P-384's blocks

/-!
# The values of a program of blocks, symbolically

A long program's values (`seqX`) are linear combinations, after each block, of *atoms*: its inputs and the outputs of
its products. Here each element's value is such a combination (`List Tm` over atom numbers), computed for a whole
program by evaluation (`symRun`), and each product's output is a new atom. For any values of the atoms (`env`) that
agree with the products (`oblig`: each new atom is the product of the two combinations multiplied), the program's
values are the combinations' values (`seqX_sym`). So a program's values reduce to one equation per product, about
two combinations of atoms, instead of an expression that grows with the program.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG

/-- `t` times each term of `L`. -/
def scaleT (t : Tm) (L : List Tm) : List Tm := L.map fun u => ⟨u.i, t.c * u.c, xor t.s u.s⟩

/-- A combination of elements, with the elements' combinations `S`. -/
def substT (S : List (List Tm)) (l : List Tm) : List Tm := l.flatMap fun t => scaleT t (S.getD t.i [])

/-- The four atoms of a product numbered `a`: `4a`, …, `4a + 3`. -/
def atoms4 (a : Nat) : List (List Tm) := [[⟨4 * a, 1, false⟩], [⟨4 * a + 1, 1, false⟩], [⟨4 * a + 2, 1, false⟩],
  [⟨4 * a + 3, 1, false⟩]]

/-- The combinations after a block, with the product's atoms numbered `a`. -/
def symBlk (S : List (List Tm)) (a : Nat) : Blk → List (List Tm)
  | .sqr => atoms4 a ++ S.drop 4
  | .mul => atoms4 a ++ S.drop 8
  | .lin o _ => o.map fun out => substT S out.l

/-- The combinations after a program, the products numbered by `ids`. -/
def symRun : List (List Tm) → List Blk → List Nat → List (List Tm)
  | S, [], _ => S
  | S, .lin o is :: l, ids => symRun (symBlk S 0 (.lin o is)) l ids
  | S, .sqr :: l, a :: ids => symRun (symBlk S a .sqr) l ids
  | S, .mul :: l, a :: ids => symRun (symBlk S a .mul) l ids
  | S, _ :: _, [] => S

/-- What the products' atoms must be: `(atom, factor, factor)`. -/
def oblig : List (List Tm) → List Blk → List Nat → List (Nat × List Tm × List Tm)
  | _, [], _ => []
  | S, .lin o is :: l, ids => oblig (symBlk S 0 (.lin o is)) l ids
  | S, .sqr :: l, a :: ids =>
    (List.range 4).map (fun k => (4 * a + k, S.getD k [], S.getD k [])) ++ oblig (symBlk S a .sqr) l ids
  | S, .mul :: l, a :: ids =>
    (List.range 4).map (fun k => (4 * a + k, S.getD k [], S.getD (4 + k) [])) ++ oblig (symBlk S a .mul) l ids
  | _, _ :: _, [] => [(0, [], [⟨0, 1, false⟩])]

/-- Every product numbered, one for each product. -/
def numbered : List Blk → List Nat → Bool
  | [], _ => true
  | .lin _ _ :: l, ids => numbered l ids
  | _ :: l, _ :: ids => numbered l ids
  | _ :: _, [] => false

variable {m : Nat} [NeZero m]

theorem ofNat_mul' (a b : Nat) : Fin.ofNat m (a * b) = Fin.ofNat m a * Fin.ofNat m b := by
  apply Fin.ext
  show (a * b) % m = (a % m) * (b % m) % m
  exact Nat.mul_mod a b m

theorem evF_append (x : Nat → Fin m) : ∀ l₁ l₂ : List Tm, evF x (l₁ ++ l₂) = evF x l₁ + evF x l₂
  | [], l₂ => by simp only [List.nil_append, evF]; grind
  | t :: l₁, l₂ => by
    simp only [List.cons_append, evF]
    rw [evF_append x l₁ l₂]
    cases t.s <;> simp only [Bool.cond_true, Bool.cond_false] <;> grind

theorem evF_scaleT (x : Nat → Fin m) (t : Tm) : ∀ L : List Tm,
    evF x (scaleT t L) = bif t.s then -(Fin.ofNat m t.c * evF x L) else Fin.ofNat m t.c * evF x L
  | [] => by cases t.s <;> simp only [scaleT, List.map_nil, evF, Bool.cond_true, Bool.cond_false] <;> grind
  | u :: L => by
    have ih := evF_scaleT x t L
    simp only [scaleT, List.map_cons, evF] at ih ⊢
    rw [ih, ofNat_mul']
    cases t.s <;> cases u.s <;> simp only [Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
      Bool.cond_true, Bool.cond_false] <;> grind

theorem evF_substT (x : Nat → Fin m) (S : List (List Tm)) : ∀ l : List Tm,
    evF x (substT S l) = evF (fun j => evF x (S.getD j [])) l
  | [] => rfl
  | t :: l => by
    have ih := evF_substT x S l
    simp only [substT, List.flatMap_cons] at ih ⊢
    rw [evF_append, ih, evF_scaleT]
    simp only [evF]
    cases t.s <;> simp only [Bool.cond_true, Bool.cond_false] <;> grind

theorem getD_map_subst (S : List (List Tm)) : ∀ (o : List Out) (i : Nat),
    (o.map fun out => substT S out.l).getD i [] = substT S (o.getD i ⟨0, 0, []⟩).l
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: o, i + 1 => getD_map_subst S o i

theorem getD_atoms (a : Nat) (S : List (List Tm)) (c i : Nat) :
    (atoms4 a ++ S.drop c).getD i [] = if i < 4 then [⟨4 * a + i, 1, false⟩] else S.getD (i - 4 + c) [] := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h
  · rfl
  · rfl
  · rfl
  · rfl
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i - 4, by omega⟩
    show (S.drop c).getD j [] = if j + 4 < 4 then _ else S.getD (j + 4 - 4 + c) []
    simp only [show ¬ (j + 4 < 4) by omega, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2; omega

theorem evF_atom (x : Nat → Fin m) (n : Nat) : evF x [⟨n, 1, false⟩] = x n := by
  simp only [evF, Bool.cond_false, fin1]; grind

/-- A program's values are its combinations' values, for atoms that agree with its products. -/
theorem seqX_sym (env : Nat → Fin m) : ∀ (l : List Blk) (S : List (List Tm)) (ids : List Nat),
    numbered l ids = true → (∀ q ∈ oblig S l ids, env q.1 = evF env q.2.1 * evF env q.2.2) →
    seqX (fun i => evF env (S.getD i [])) l = fun i => evF env ((symRun S l ids).getD i [])
  | [], _, _, _, _ => rfl
  | .lin o is :: l, S, ids, hn, h => by
    have e : Blk.val (fun i => evF env (S.getD i [])) (.lin o is) =
        fun i => evF env ((symBlk S 0 (.lin o is)).getD i []) := by
      funext i
      simp only [Blk.val, outX, symBlk, getD_map_subst, evF_substT]
    simp only [seqX, symRun]
    rw [e]
    exact seqX_sym env l _ ids hn h
  | .sqr :: l, S, a :: ids, hn, h => by
    have h' : ∀ q ∈ oblig (symBlk S a .sqr) l ids, env q.1 = evF env q.2.1 * evF env q.2.2 :=
      fun q hq => h q (List.mem_append_right _ hq)
    have e : Blk.val (fun i => evF env (S.getD i [])) .sqr = fun i => evF env ((symBlk S a .sqr).getD i []) := by
      funext i
      simp only [Blk.val, sq4, symBlk, getD_atoms]
      by_cases hi : i < 4
      · simp only [hi, ite_true, evF_atom]
        exact (h (4 * a + i, S.getD i [], S.getD i []) (List.mem_append_left _
          (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))).symm
      · simp only [hi, ite_false]
    simp only [seqX, symRun]
    rw [e]
    exact seqX_sym env l _ ids hn h'
  | .mul :: l, S, a :: ids, hn, h => by
    have h' : ∀ q ∈ oblig (symBlk S a .mul) l ids, env q.1 = evF env q.2.1 * evF env q.2.2 :=
      fun q hq => h q (List.mem_append_right _ hq)
    have e : Blk.val (fun i => evF env (S.getD i [])) .mul = fun i => evF env ((symBlk S a .mul).getD i []) := by
      funext i
      simp only [Blk.val, ml4, symBlk, getD_atoms]
      by_cases hi : i < 4
      · simp only [hi, ite_true, evF_atom]
        exact (h (4 * a + i, S.getD i [], S.getD (4 + i) []) (List.mem_append_left _
          (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))).symm
      · simp only [hi, ite_false]
    simp only [seqX, symRun]
    rw [e]
    exact seqX_sym env l _ ids hn h'
  | .sqr :: _, _, [], hn, _ => by simp only [numbered] at hn; exact absurd hn Bool.false_ne_true
  | .mul :: _, _, [], hn, _ => by simp only [numbered] at hn; exact absurd hn Bool.false_ne_true

end VG.Proof.Fe48.X86_64
