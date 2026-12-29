module

public import VerifiedGarbage.Proof.Fe48.X86_64.FldS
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

deriving instance DecidableEq for Tm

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

/-! ## The check

The combinations after a program and its obligations, compared with the ones given, in one walk over the blocks, with every
combination evaluated once: most outputs of a block copy an element, whose combination it takes as it is. -/

/-- `c` of `L` with its numbers evaluated. -/
noncomputable def termsF {β : Type} (L : List Tm) : (List Tm → β) → β :=
  List.rec (motive := fun _ => (List Tm → β) → β) (fun c => c [])
    (fun t _ ih c => Tm.rec (motive := fun _ => β) (fun i n s => natF i fun i => natF n fun n =>
      Bool.rec (motive := fun _ => β) (ih fun L => c (⟨i, n, false⟩ :: L)) (ih fun L => c (⟨i, n, true⟩ :: L)) s) t) L

theorem termsF_eq {β : Type} : ∀ (L : List Tm) (c : List Tm → β), termsF L c = c L
  | [], _ => rfl
  | ⟨i, n, s⟩ :: L, c => by
    show natF i (fun i => natF n fun n => Bool.rec (motive := fun _ => β) (termsF L fun L => c (⟨i, n, false⟩ :: L))
      (termsF L fun L => c (⟨i, n, true⟩ :: L)) s) = _
    rw [natF_eq, natF_eq]
    cases s <;> exact termsF_eq L _

/-- `c` of the combinations after a linear block, `T` the ones of `S` from `cur` on. -/
noncomputable def symR {β : Type} (S : List (List Tm)) (outs : List Out) : Nat → List (List Tm) → (List (List Tm) → β) → β :=
  List.rec (motive := fun _ => Nat → List (List Tm) → (List (List Tm) → β) → β) (fun _ _ c => c []) (fun o _ ih cur T c =>
    cpI o.l (termsF (substT S o.l) fun e => ih cur T fun L => c (e :: L)) fun i =>
      walkS S cur T i (termsF (substT S o.l) fun e => ih cur T fun L => c (e :: L)) fun e T' => ih i T' fun L => c (e :: L)) outs

theorem scaleT_one : ∀ L : List Tm, scaleT ⟨0, 1, false⟩ L = L
  | [] => rfl
  | ⟨i, c, s⟩ :: L => by
    show (⟨i, 1 * c, xor false s⟩ : Tm) :: scaleT ⟨0, 1, false⟩ L = _
    rw [scaleT_one L, Nat.one_mul, Bool.false_xor]

theorem symR_eq {β : Type} {S : List (List Tm)} : ∀ {outs : List Out} {cur : Nat} {T : List (List Tm)} {c : List (List Tm) → β},
    T = S.drop cur → symR S outs cur T c = c (outs.map fun o => substT S o.l)
  | [], _, _, _, _ => rfl
  | o :: outs, cur, T, c, hT => by
    have e0 : (termsF (substT S o.l) fun e => symR S outs cur T fun L => c (e :: L)) = c ((o :: outs).map fun o => substT S o.l) := by
      rw [termsF_eq, symR_eq hT]; rfl
    show cpI o.l (termsF (substT S o.l) fun e => symR S outs cur T fun L => c (e :: L)) (fun i =>
      walkS S cur T i (termsF (substT S o.l) fun e => symR S outs cur T fun L => c (e :: L)) fun e T' =>
        symR S outs i T' fun L => c (e :: L)) = _
    rw [e0]
    rcases cpI_cases o.l (c ((o :: outs).map fun o => substT S o.l)) (fun i => walkS S cur T i (c ((o :: outs).map fun o => substT S o.l))
      fun e T' => symR S outs i T' fun L => c (e :: L)) with e | ⟨i, hl, e⟩
    · exact e
    · rw [e, walkS_eq (a := []) hT]
      cases Nat.blt i S.length with
      | false => rfl
      | true =>
        rw [Bool.cond_true, symR_eq rfl]
        show _ = c (substT S o.l :: outs.map fun o => substT S o.l)
        rw [hl, show substT S [⟨i, 1, false⟩] = S.getD i [] from (List.append_nil _).trans (scaleT_one _)]

/-- Whether two combinations are the same. -/
noncomputable def eqTs (L : List Tm) : List Tm → Bool :=
  List.rec (motive := fun _ => List Tm → Bool) (fun M => List.rec true (fun _ _ _ => false) M)
    (fun t _ ih M => List.rec false (fun u M _ => Tm.rec (motive := fun _ => Bool) (fun i n s => Tm.rec (motive := fun _ => Bool)
      (fun j k r => bif Nat.beq i j then bif Nat.beq n k then bif Bool.rec (Bool.not r) r s then ih M else false else false else false) u) t) M) L

theorem eqTs_ok : ∀ {L M : List Tm}, eqTs L M = true → L = M
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | ⟨i, n, s⟩ :: L, ⟨j, k, r⟩ :: M, h => by
    replace h : (bif Nat.beq i j then bif Nat.beq n k then bif Bool.rec (Bool.not r) r s then eqTs L M else false else false
      else false) = true := h
    obtain ⟨h1, h⟩ := bif_true h
    obtain ⟨h2, h⟩ := bif_true h
    obtain ⟨h3, h⟩ := bif_true h
    rw [Nat.beq_eq.mp h1, Nat.beq_eq.mp h2, eqTs_ok h, show s = r by cases s <;> cases r <;> first | rfl | exact Bool.noConfusion h3]

/-- Whether two lists of combinations are the same. -/
noncomputable def eqSS (L : List (List Tm)) : List (List Tm) → Bool :=
  List.rec (motive := fun _ => List (List Tm) → Bool) (fun M => List.rec true (fun _ _ _ => false) M)
    (fun e _ ih M => List.rec false (fun f M _ => bif eqTs e f then ih M else false) M) L

theorem eqSS_ok : ∀ {L M : List (List Tm)}, eqSS L M = true → L = M
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | e :: L, f :: M, h => by
    replace h : (bif eqTs e f then eqSS L M else false) = true := h
    obtain ⟨h1, h⟩ := bif_true h
    rw [eqTs_ok h1, eqSS_ok h]

/-- Whether `O` starts with the products of the first `n` combinations of `S` and `T`, for the atoms from `a` on, and `c` holds of
the rest. -/
noncomputable def obF (c : List (Nat × List Tm × List Tm) → Bool) (n : Nat) :
    List (List Tm) → List (List Tm) → Nat → List (Nat × List Tm × List Tm) → Bool :=
  Nat.rec (motive := fun _ => List (List Tm) → List (List Tm) → Nat → List (Nat × List Tm × List Tm) → Bool) (fun _ _ _ O => c O)
    (fun _ ih S T a O => List.rec false (fun s S _ => List.rec false (fun t T _ => List.rec false (fun q O _ =>
      Prod.rec (fun b p => Prod.rec (fun f g => bif Nat.beq a b then bif eqTs s f then bif eqTs t g then ih S T (Nat.succ a) O
        else false else false else false) p) q) O) T) S) n

theorem obF_ok {c : List (Nat × List Tm × List Tm) → Bool} : ∀ {n : Nat} {S T : List (List Tm)} {a : Nat}
    {O : List (Nat × List Tm × List Tm)}, obF c n S T a O = true →
    ∃ O', O = (List.range n).map (fun k => (a + k, S.getD k [], T.getD k [])) ++ O' ∧ c O' = true
  | 0, _, _, _, O, h => ⟨O, rfl, h⟩
  | _ + 1, [], _, _, _, h => Bool.noConfusion h
  | _ + 1, _ :: _, [], _, _, h => Bool.noConfusion h
  | _ + 1, _ :: _, _ :: _, _, [], h => Bool.noConfusion h
  | n + 1, s :: S, t :: T, a, (b, f, g) :: O, h => by
    replace h : (bif Nat.beq a b then bif eqTs s f then bif eqTs t g then obF c n S T (Nat.succ a) O else false else false
      else false) = true := h
    obtain ⟨h1, h⟩ := bif_true h
    obtain ⟨h2, h⟩ := bif_true h
    obtain ⟨h3, h⟩ := bif_true h
    obtain ⟨O', e, h⟩ := obF_ok h
    refine ⟨O', ?_, h⟩
    have h0 : (List.range n).map ((fun k => (a + k, (s :: S).getD k [], (t :: T).getD k [])) ∘ Nat.succ) =
        (List.range n).map fun k => (Nat.succ a + k, S.getD k [], T.getD k []) :=
      List.map_congr_left fun k _ => by
        show (a + (k + 1), _, _) = (a + 1 + k, _, _)
        rw [Nat.add_right_comm, Nat.add_assoc]; rfl
    rw [e, ← Nat.beq_eq.mp h1, ← eqTs_ok h2, ← eqTs_ok h3, List.range_succ_eq_map, List.map_cons, List.map_map, h0]
    rfl

/-- Whether the program `l`, from the combinations `S`, its products numbered by `ids`, has the obligations `O` and gives `S'`. -/
noncomputable def symOk (S' : List (List Tm)) (l : List Blk) :
    List (List Tm) → List Nat → List (Nat × List Tm × List Tm) → Bool :=
  List.rec (motive := fun _ => List (List Tm) → List Nat → List (Nat × List Tm × List Tm) → Bool)
    (fun S _ O => List.rec (eqSS S S') (fun _ _ _ => false) O)
    (fun b _ ih S ids O => Blk.rec (motive := fun _ => Bool)
      (List.rec false (fun a ids _ => obF (ih (atoms4 a ++ S.drop 4) ids) 4 S S (Nat.mul 4 a) O) ids)
      (List.rec false (fun a ids _ => obF (ih (atoms4 a ++ S.drop 8) ids) 4 S (S.drop 4) (Nat.mul 4 a) O) ids)
      (fun o _ => symR S o 0 S fun S => ih S ids O) b) l

theorem symOk_ok {S' : List (List Tm)} : ∀ {l : List Blk} {S : List (List Tm)} {ids : List Nat} {O : List (Nat × List Tm × List Tm)},
    symOk S' l S ids O = true → numbered l ids = true ∧ oblig S l ids = O ∧ symRun S l ids = S'
  | [], _, _, [], h => ⟨rfl, rfl, eqSS_ok h⟩
  | [], _, _, _ :: _, h => Bool.noConfusion h
  | .lin o is :: l, S, ids, O, h => by
    replace h : symR S o 0 S (fun S => symOk S' l S ids O) = true := h
    obtain ⟨h1, h2, h3⟩ := symOk_ok ((symR_eq (S := S) (cur := 0) (T := S) rfl).symm.trans h)
    exact ⟨h1, h2, h3⟩
  | .sqr :: _, _, [], _, h => Bool.noConfusion h
  | .mul :: _, _, [], _, h => Bool.noConfusion h
  | .sqr :: l, S, a :: ids, O, h => by
    obtain ⟨O', e, h⟩ := obF_ok (show obF (symOk S' l (atoms4 a ++ S.drop 4) ids) 4 S S (4 * a) O = true from h)
    obtain ⟨h1, h2, h3⟩ := symOk_ok h
    exact ⟨h1, by rw [e, ← h2]; rfl, h3⟩
  | .mul :: l, S, a :: ids, O, h => by
    obtain ⟨O', e, h⟩ := obF_ok (show obF (symOk S' l (atoms4 a ++ S.drop 8) ids) 4 S (S.drop 4) (4 * a) O = true from h)
    obtain ⟨h1, h2, h3⟩ := symOk_ok h
    refine ⟨h1, ?_, h3⟩
    rw [e, ← h2]
    refine congrArg (· ++ _) (List.map_congr_left fun k _ => ?_)
    rw [List.getD_eq_getElem?_getD (l := S.drop 4), List.getElem?_drop, ← List.getD_eq_getElem?_getD]

/-- A checked program's values are the combinations' values, for atoms that agree with its products. -/
theorem seqX_symOk (env : Nat → Fin m) {l : List Blk} {S S' : List (List Tm)} {ids : List Nat} {O : List (Nat × List Tm × List Tm)}
    (h : symOk S' l S ids O = true) (hO : ∀ q ∈ O, env q.1 = evF env q.2.1 * evF env q.2.2) :
    seqX (fun i => evF env (S.getD i [])) l = fun i => evF env (S'.getD i []) := by
  obtain ⟨h1, rfl, rfl⟩ := symOk_ok h
  exact seqX_sym env l S ids h1 hO

end VG.Proof.Fe48.X86_64
