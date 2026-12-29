module

public import VerifiedGarbage.Impl.Ed25519.X86_64.VerifyShared
public import VerifiedGarbage.Proof.Framework.X86_64.OutlineIndexed

/-!
# Ed25519's verification runs as the code whose repeated parts it calls (x86-64)

`same`: with its calls inlined, `verifyEquation` runs as `verifyEquationWith` does with the point
functions' bodies, the code that `VerifyCall.lean` proves.
-/

-- separate module: only about what is shared; `VerifyCall.lean` is long already, and about what the code computes.

@[expose] public section

namespace VG.Proof.Ed25519.X86_64.Shared

open VG VG.X86_64 VG.Impl.Ed25519.X86_64 VG.Impl.Ed25519.X86_64.Shared VG.Proof.Outline.X86_64

/-! ## The field operations -/

theorem unlessRead_ok {f : X86_64.Shared} (h : f.Ok) : (unlessRead f).Ok := fun l k args hs =>
  h l k args (Option.eq_some_of_filter_eq_some hs)

/-- The conditions of `indexed_ok`, for every piece. -/
theorem pieces_ok : ([sumPiece Impl.X25519.X86_64.add, sumPiece Impl.X25519.X86_64.addL,
    sumPiece Impl.X25519.X86_64.sub, sumPiece Impl.X25519.X86_64.subL,
    mulPiece Impl.X25519.X86_64.baseline.mul, sqrPiece Impl.X25519.X86_64.baseline.sqr,
    mulPiece Impl.X25519.X86_64.baseline.mul2, sqrPiece Impl.X25519.X86_64.baseline.sqr2,
    mulXPiece Impl.X25519.X86_64.adx.mul, sqrXPiece Impl.X25519.X86_64.adx.sqr,
    mulXPiece Impl.X25519.X86_64.adx.mul2, sqrXPiece Impl.X25519.X86_64.adx.sqr2].all (·.ok)) = true := by
  decide +kernel

/-- Every shared function runs as the code it replaces. -/
theorem fns_ok : ∀ f ∈ sums ++ products ++ productsX, f.Ok := by
  obtain h := List.all_eq_true.mp pieces_ok
  intro f hf
  simp only [sums, products, productsX, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact indexed_ok (h _ (by simp))

theorem fnsOf_ok (n : String) : ∀ f ∈ fnsOf n, f.Ok := by
  have hs : ∀ f ∈ sums, f.Ok := fun f h => fns_ok f (by simp [h])
  have hp : ∀ f ∈ products, f.Ok := fun f h => fns_ok f (by simp [h])
  have hx : ∀ f ∈ productsX, f.Ok := fun f h => fns_ok f (by simp [h])
  have hu : ∀ l : List X86_64.Shared, (∀ f ∈ l, f.Ok) → ∀ f ∈ l.map unlessRead, f.Ok := by
    intro l hl f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact unlessRead_ok (hl g hg)
  intro f hf
  unfold fnsOf at hf
  split at hf
  · exact (List.mem_append.mp hf).elim (hp f) (hs f)
  split at hf
  · exact (List.mem_append.mp hf).elim (hx f) (hs f)
  split at hf
  · exact (List.mem_append.mp hf).elim (hu _ hp f) (hs f)
  split at hf
  · exact (List.mem_append.mp hf).elim (hu _ hx f) (hs f)
  split at hf
  · exact hs f hf
  · exact absurd hf List.not_mem_nil

/-! ## The additions and the doubling -/

variable {fld : Arith}

theorem fieldCodeFrom_append : ∀ (B : Slot → Bool) (l l' : List FieldOp),
    ∃ B', fieldCodeFrom fld B (l ++ l') = fieldCodeFrom fld B l ++ fieldCodeFrom fld B' l'
  | B, [], _ => ⟨B, rfl⟩
  | B, op :: l, l' => by
    obtain ⟨B', h⟩ := fieldCodeFrom_append (bndStep op B) l l'
    exact ⟨B', by simp only [List.cons_append, fieldCodeFrom, h, List.append_assoc]⟩

/-- A program that ends with the product into `T`. -/
theorem fieldCode_mulT (l : List FieldOp) (a b : Slot) :
    fieldCode fld (l ++ ([.mul 3 a b] : List FieldOp)) = fieldCode fld l ++ mulT fld a b := by
  obtain ⟨B', h⟩ := fieldCodeFrom_append (fld := fld) (fun _ => false) l [.mul 3 a b]
  rw [fieldCode, h]
  simp only [fieldCode, fieldCodeFrom, FieldOp.codeB, mulT, List.append_nil]

theorem addFn_same (t : Bool) : SameRuns (Point64.addFn fld t) (Shared.addFn fld t).inlineAll := by
  have e : Point64.addFn fld t = .block (Point64.saves ++ (fieldCode fld (addCachedOps false) ++
      if t then mulT fld 12 15 ++ Point64.restores else Point64.restores)) := by
    cases t
    · simp only [Point64.addFn, Point64.fn, List.append_assoc, Bool.false_eq_true, ite_false]
    · have := fieldCode_mulT (fld := fld) (addCachedOps false) 12 15
      rw [Point64.addFn, Point64.fn, show addCachedOps true = addCachedOps false ++ [.mul 3 12 15] from rfl, this]
      simp only [List.append_assoc, ite_true]
  rw [e]
  exact (SameRuns.split _ _).trans (SameRuns.seq (SameRuns.refl _) (SameRuns.split _ _))

theorem dblAt_same : SameRuns (Impl.Ed25519.X86_64.dblAt fld) (Shared.dblAt fld).inlineAll := by
  refine SameRuns.seq (SameRuns.refl _) (SameRuns.ite ?_ (SameRuns.refl _))
  have := fieldCode_mulT (fld := fld) (dblOpsH false) 11 14
  rw [dblIn, show dblOpsH true = dblOpsH false ++ [.mul 3 11 14] from rfl, this]
  exact SameRuns.split _ _

/-! ## The equation -/

theorem addDigit_same {o : Nat} {a a' : Prog isa} (h : SameRuns a a'.inlineAll) :
    SameRuns (addDigit o a) (addDigit o a').inlineAll :=
  .ite (.seq (.refl _) (.seq (.refl _) h)) (.refl _)

theorem addsAt_same {b b' : Prog isa} (h : SameRuns b b'.inlineAll) :
    SameRuns (addsAt (Point64.bodies fld) b) (addsAt (Shared.calls fld) b').inlineAll :=
  .seq (.refl _) (.ite (.seq (.refl _) (.seq (addDigit_same (addFn_same true))
      (.seq (.refl _) (.ite (.seq (.refl _) (.seq (.refl _) h)) (.refl _)))))
    (.seq (.refl _) (addDigit_same (addFn_same false))))

theorem windows_same : SameRuns (windowsWith fld (Point64.bodies fld)) (windows fld).inlineAll :=
  .seq (.refl _) (.seq (addsAt_same (addFn_same false)) (.seq (.refl _)
    (.ite (.loop (.seq (.refl _) (.seq dblAt_same (.seq (addsAt_same (.refl _)) (.refl _))))) (.refl _))))

theorem aTable_same : SameRuns (aTable fld (Point64.bodies fld)) (aTable fld (Shared.tableOps fld)).inlineAll :=
  .seq (.seq (.refl _) (.seq (.refl _) (.refl _)))
    (.loop (.seq (.refl _) (.seq (addFn_same true) (.refl _))))

theorem points_same {win win' : Prog isa} (h : SameRuns win win'.inlineAll) :
    SameRuns (verifyEquationPoints fld (Point64.bodies fld) win) (points fld win').inlineAll :=
  .seq (.refl _) (.seq aTable_same (.seq (.refl _) (.seq (.refl _) (.seq (.refl _) (.seq h
    (.seq (.refl _) (.refl _)))))))

theorem equation_same {win win' : Prog isa} (h : SameRuns win win'.inlineAll) :
    SameRuns (verifyEquationWith fld (Point64.bodies fld) win) (equation fld win').inlineAll :=
  have r := points_same (fld := fld) h
  .seq (.refl _) (.seq (.seq (.refl _) (.ite (.seq (.refl _) (.seq (.refl _) (.seq (.refl _)
    (.seq (.refl _) (.ite (.seq (.refl _) (.seq (.refl _) (.seq (.refl _) (.seq (.refl _)
      (.seq (.refl _) (.ite (.seq (.refl _) r) (.refl _))))))) (.refl _)))))) (.refl _))) (.refl _))

/-- With its calls inlined, `verifyEquation` runs as `verifyEquationWith` does. -/
theorem same {win win' : Prog isa} (h : SameRuns win win'.inlineAll) :
    SameRuns (verifyEquationWith fld (Point64.bodies fld) win) (verifyEquation fld win').inlineAll :=
  (equation_same h).trans (SameRuns.outline fnsOf_ok (fun _ h => absurd h List.not_mem_nil) _)

end VG.Proof.Ed25519.X86_64.Shared
