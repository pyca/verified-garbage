module

public import VerifiedGarbage.Proof.Framework.Inline
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.Omega

/-!
# A longer array argument, on every target

A function proven against `sig.contract A pre post …` whose parameter `nm`
is an array of `n` elements is proven against the same contract with that
array `n' ≥ n` elements long (`Verified.widenArg`), given what the longer
contract's precondition, postcondition and leak say of the shorter's: the
code runs as it does from the state with the array's region narrowed to its
first `n` elements (`narrowArg`), which permits less and is otherwise the
same (`RegionModel.inline`), and its result is the same (`RetAbi.widenArg`).

What this needs of a target is that its calling convention reads the
arguments, the stack pointer and the memory of a state alike whatever the
regions it permits (`ArgRegions`), which each target's `WidenArg.lean`
proves. Those files also move `NoResidue`, which each target states of its
own states, and give the bytes of the longer array beyond the shorter's
that a run leaves as they were.
-/

@[expose] public section

namespace VG

/-- What moving a proof to a longer array argument needs of a calling
convention `A` of `T`: the regions and memory of its states are those of a
region model, and narrowing a state's regions changes nothing else the
convention reads of it. -/
structure ArgRegions (T : Target) (A : Abi T.isa) where
  R : RegionModel T.isa
  /-- The regions a state may read beyond those `A` gives the arguments (the
  tables of constants of `Abi.withConsts`), which narrowing keeps. -/
  keep : T.isa.State → List Region
  rd_split (s : T.isa.State) : R.rd s = A.rd s ++ keep s
  rd_with {ws : List Nat} {n : Nat} {s : T.isa.State} (r w : List Region) :
    A.wf ws n s → A.rd (R.withRegions s (r ++ keep s) w) = r
  wr_eq (s : T.isa.State) : A.wr s = R.wr s
  mem_eq (s : T.isa.State) : A.mem s = R.mem s
  args_with {ws : List Nat} {vals : T.isa.State → List (BitVec 64)} :
    A.args ws = some vals → ∀ s r w, vals (R.withRegions s r w) = vals s
  wf_with {ws : List Nat} {n : Nat} {s : T.isa.State} (r w : List Region) :
    List.Forall₂ Region.Prefix w (A.wr s) → A.wf ws n s → A.wf ws n (R.withRegions s (r ++ keep s) w)
  reserved_with (n : Nat) (s : T.isa.State) (r w : List Region) :
    A.reserved n (R.withRegions s r w) = A.reserved n s
  argArea_with (ws : List Nat) (s : T.isa.State) (r w : List Region) :
    A.argArea ws (R.withRegions s r w) = A.argArea ws s
  pub_with {s₁ s₂ : T.isa.State} (r₁ w₁ r₂ w₂ : List Region) :
    A.pub s₁ s₂ → A.pub (R.withRegions s₁ r₁ w₁) (R.withRegions s₂ r₂ w₂)
  ret_with (s : T.isa.State) (r w : List Region) : A.ret (R.withRegions s r w) = A.ret s
  tret_with (s : T.isa.State) (r w : List Region) : T.abi.ret (R.withRegions s r w) = T.abi.ret s
  abi_with (s s₁ : T.isa.State) (r w : List Region) :
    T.abiPreserved (R.withRegions s r w) s₁ → T.abiPreserved s (R.withRegions s₁ (R.rd s) (R.wr s))

/-! ## The signatures -/

/-- The parameters `ps₁`, the array `nm` of `n` elements of `e` (writable if
`w`), then `ps₂`. -/
abbrev arraySig (ps₁ : List (String × Param)) (nm : String) (w : Bool) (e : Elem) (n : Nat)
    (ps₂ : List (String × Param)) (ret : Option IntTy) : Sig :=
  { params := ps₁ ++ (nm, .array w e n) :: ps₂, ret := ret }

/-- Every parameter is an array. -/
def AllArrays (ps : List (String × Param)) : Prop := ∀ p ∈ ps, ∃ w e n, p.2 = .array w e n

namespace WidenArg

variable {ps₁ ps₂ : List (String × Param)} {nm : String} {w : Bool} {e : Elem} {n n' : Nat}
  {ret : Option IntTy}

theorem words_eq (pb : Nat) :
    (arraySig ps₁ nm w e n' ps₂ ret).words pb = (arraySig ps₁ nm w e n ps₂ ret).words pb := by
  simp only [Sig.words, List.flatMap_append, List.flatMap_cons, Param.words]

/-- Two lists of buffers alike but for the length of their regions, each of
the first at most that of the second. -/
def Narrower (l l' : List (Region × Bool)) : Prop :=
  List.Forall₂ (fun a b => a.2 = b.2 ∧ Region.Prefix a.1 b.1) l l'

theorem forall₂_append {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {l₁' l₂' : List β}
    (h₁ : List.Forall₂ R l₁ l₁') (h₂ : List.Forall₂ R l₂ l₂') : List.Forall₂ R (l₁ ++ l₂) (l₁' ++ l₂') := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

theorem Narrower.refl : ∀ l : List (Region × Bool), Narrower l l
  | [] => .nil
  | _ :: l => .cons ⟨rfl, rfl, Nat.le_refl _⟩ (Narrower.refl l)

theorem Narrower.append {l₁ l₁' l₂ l₂' : List (Region × Bool)} (h₁ : Narrower l₁ l₁')
    (h₂ : Narrower l₂ l₂') : Narrower (l₁ ++ l₂) (l₁' ++ l₂') := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

theorem bufs_narrower (hn : n ≤ n') (h₁ : AllArrays ps₁) :
    ∀ vs, Narrower (Sig.bufs (ps₁ ++ (nm, .array w e n) :: ps₂) vs)
      (Sig.bufs (ps₁ ++ (nm, .array w e n') :: ps₂) vs) := by
  induction ps₁ with
  | nil =>
    intro vs
    cases vs with
    | nil => exact .nil
    | cons p vs =>
      exact .cons ⟨rfl, rfl, Nat.mul_le_mul_right _ hn⟩ (Narrower.refl _)
  | cons q ps ih =>
    obtain ⟨⟨qn, qp⟩⟩ := q
    obtain ⟨w', e', k, hq⟩ := h₁ _ (List.mem_cons_self ..)
    dsimp only at hq; subst hq
    have ih' := ih fun p hp => h₁ p (List.mem_cons_of_mem _ hp)
    intro vs
    cases vs with
    | nil => exact .nil
    | cons p vs => exact .cons ⟨rfl, rfl, Nat.le_refl _⟩ (ih' vs)

theorem lists_eq (pb : Nat) (m : Mem) (h₁ : AllArrays ps₁) :
    ∀ vs, Sig.lists pb m (ps₁ ++ (nm, .array w e n') :: ps₂) vs =
      Sig.lists pb m (ps₁ ++ (nm, .array w e n) :: ps₂) vs := by
  induction ps₁ with
  | nil => intro vs; cases vs <;> rfl
  | cons q ps ih =>
    obtain ⟨⟨qn, qp⟩⟩ := q
    obtain ⟨w', e', k, hq⟩ := h₁ _ (List.mem_cons_self ..)
    dsimp only at hq; subst hq
    have ih' := ih fun p hp => h₁ p (List.mem_cons_of_mem _ hp)
    intro vs
    cases vs with
    | nil => rfl
    | cons p vs => exact ih' vs

theorem descs_eq (pb : Nat) (h₁ : AllArrays ps₁) :
    ∀ vs, Sig.descs pb (ps₁ ++ (nm, .array w e n') :: ps₂) vs =
      Sig.descs pb (ps₁ ++ (nm, .array w e n) :: ps₂) vs := by
  induction ps₁ with
  | nil => intro vs; cases vs <;> rfl
  | cons q ps ih =>
    obtain ⟨⟨qn, qp⟩⟩ := q
    obtain ⟨w', e', k, hq⟩ := h₁ _ (List.mem_cons_self ..)
    dsimp only at hq; subst hq
    have ih' := ih fun p hp => h₁ p (List.mem_cons_of_mem _ hp)
    intro vs
    cases vs with
    | nil => rfl
    | cons p vs => exact ih' vs

theorem alignedBufs_eq (h₁ : AllArrays ps₁) :
    ∀ vs, Sig.alignedBufs (ps₁ ++ (nm, .array w e n') :: ps₂) vs =
      Sig.alignedBufs (ps₁ ++ (nm, .array w e n) :: ps₂) vs := by
  induction ps₁ with
  | nil => intro vs; cases vs <;> rfl
  | cons q ps ih =>
    obtain ⟨⟨qn, qp⟩⟩ := q
    obtain ⟨w', e', k, hq⟩ := h₁ _ (List.mem_cons_self ..)
    dsimp only at hq; subst hq
    have ih' := ih fun p hp => h₁ p (List.mem_cons_of_mem _ hp)
    intro vs
    cases vs with
    | nil => rfl
    | cons p vs =>
      simp only [List.cons_append, Sig.alignedBufs]
      rw [ih' vs]

theorem pubs_eq :
    (ps₁ ++ (nm, .array w e n') :: ps₂).flatMap (·.2.pubs) =
      (ps₁ ++ (nm, .array w e n) :: ps₂).flatMap (·.2.pubs) := by
  simp only [List.flatMap_append, List.flatMap_cons, Param.pubs]

/-! ## Narrower lists of buffers -/

theorem Narrower.mem {l l' : List (Region × Bool)} (h : Narrower l l') :
    ∀ a ∈ l, ∃ b ∈ l', a.2 = b.2 ∧ Region.Prefix a.1 b.1 := by
  induction h with
  | nil => intro a ha; cases ha
  | @cons a b _ _ hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, List.mem_cons_self .., hab⟩
    · obtain ⟨y, hy, h⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem Narrower.sub {l l' : List (Region × Bool)} (h : Narrower l l') :
    ∀ a ∈ l, ∃ b ∈ l', a.2 = b.2 ∧ Region.Sub a.1 b.1 := by
  induction h with
  | nil => intro a ha; cases ha
  | @cons a b _ _ hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨h2, hb, hl⟩ := hab
      refine ⟨b, List.mem_cons_self .., h2, ?_⟩
      obtain ⟨⟨p, k⟩, f⟩ := x
      obtain ⟨⟨p', k'⟩, f'⟩ := b
      dsimp only at hb hl ⊢; subst hb
      exact Region.sub_prefix hl
    · obtain ⟨y, hy, h⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem Narrower.pairwise {l l' : List (Region × Bool)} (h : Narrower l l')
    (hp : l'.Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1)) :
    l.Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) := by
  induction h with
  | nil => exact .nil
  | @cons a b _ _ hab ht ih =>
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun x hx hw => ?_, ih hp.2⟩
    obtain ⟨y, hy, h2, hs⟩ := Narrower.sub ht x hx
    obtain ⟨⟨p, k⟩, f⟩ := a
    obtain ⟨⟨p', k'⟩, f'⟩ := b
    obtain ⟨hf, hb, hl⟩ := hab
    dsimp only at hf hb hl hw ⊢; subst hf hb
    exact ((hp.1 y hy (by rwa [← h2])).sub_left (Region.sub_prefix hl)).sub_right hs

theorem Narrower.filter_map {l l' : List (Region × Bool)} (h : Narrower l l') (b : Bool) :
    List.Forall₂ Region.Prefix ((l.filter (·.2 == b)).map (·.1)) ((l'.filter (·.2 == b)).map (·.1)) := by
  induction h with
  | nil => exact .nil
  | @cons x y _ _ hxy _ ih =>
    obtain ⟨h2, hp⟩ := hxy
    simp only [List.filter_cons, h2]
    split
    · exact .cons hp ih
    · exact ih

theorem filter_not (l : List (Region × Bool)) : l.filter (!·.2) = l.filter (·.2 == false) := by
  congr 1

theorem filter_id (l : List (Region × Bool)) : l.filter (·.2) = l.filter (·.2 == true) := by
  congr 1

theorem forall₂_refl : ∀ l : List Region, List.Forall₂ Region.Prefix l l
  | [] => .nil
  | _ :: l => .cons ⟨rfl, Nat.le_refl _⟩ (forall₂_refl l)

/-- The buffers of the parameters, split at the array. -/
theorem bufs_split (h₁ : AllArrays ps₁) :
    ∀ vs : List (BitVec 64), ps₁.length < vs.length → ∃ B₁ B₂, ∀ k,
      Sig.bufs (ps₁ ++ (nm, .array w e k) :: ps₂) vs =
        B₁ ++ (⟨vs.getD ps₁.length 0, k * e.size⟩, w) :: B₂ := by
  induction ps₁ with
  | nil =>
    intro vs hl
    cases vs with
    | nil => simp at hl
    | cons p vs => exact ⟨[], Sig.bufs ps₂ vs, fun _ => rfl⟩
  | cons q ps ih =>
    obtain ⟨⟨qn, qp⟩⟩ := q
    obtain ⟨w', e', k', hq⟩ := h₁ _ (List.mem_cons_self ..)
    dsimp only at hq; subst hq
    have ih' := ih fun p hp => h₁ p (List.mem_cons_of_mem _ hp)
    intro vs hl
    cases vs with
    | nil => simp at hl
    | cons p vs =>
      obtain ⟨B₁, B₂, hB⟩ := ih' vs (by simp at hl; omega)
      exact ⟨(⟨p, k' * e'.size⟩, w') :: B₁, B₂, fun k => by
        simp only [List.cons_append, Sig.bufs, hB k, List.length_cons, List.getD_cons_succ]⟩

theorem lists_nil (pb : Nat) (m : Mem) :
    ∀ (ps : List (String × Param)), AllArrays ps → ∀ vs, Sig.lists pb m ps vs = []
  | [], _, vs => by cases vs <;> rfl
  | (qn, qp) :: ps, h, vs => by
    obtain ⟨w', e', k', hq⟩ := h _ (List.mem_cons_self ..)
    dsimp only at hq; subst hq
    cases vs with
    | nil => rfl
    | cons p vs => exact lists_nil pb m ps (fun p hp => h p (List.mem_cons_of_mem _ hp)) vs

theorem words_all_addr (pb : Nat) :
    ∀ (ps : List (String × Param)), AllArrays ps →
      (ps.flatMap fun p => p.2.words pb) = ps.map fun _ => .addr
  | [], _ => rfl
  | (qn, qp) :: ps, h => by
    obtain ⟨w', e', k', hq⟩ := h _ (List.mem_cons_self ..)
    dsimp only at hq; subst hq
    rw [List.flatMap_cons, words_all_addr pb ps fun p hp => h p (List.mem_cons_of_mem _ hp)]
    rfl

theorem pubs_all_true :
    ∀ (ps : List (String × Param)), AllArrays ps → (ps.flatMap fun p => p.2.pubs) = ps.map fun _ => true
  | [], _ => rfl
  | (qn, qp) :: ps, h => by
    obtain ⟨w', e', k', hq⟩ := h _ (List.mem_cons_self ..)
    dsimp only at hq; subst hq
    rw [List.flatMap_cons, pubs_all_true ps fun p hp => h p (List.mem_cons_of_mem _ hp)]
    rfl

/-- A region of `rd ++ wr`, as `Sig.contract` lists them, is one of `all`. -/
theorem mem_rd_wr {all : List (Region × Bool)} {r : Region} :
    r ∈ (all.filter (!·.2)).map (·.1) ++ (all.filter (·.2)).map (·.1) ↔ ∃ a ∈ all, a.1 = r := by
  simp only [List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro (⟨a, ⟨ha, -⟩, rfl⟩ | ⟨a, ⟨ha, -⟩, rfl⟩) <;> exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    cases h : a.2
    · exact .inl ⟨a, ⟨ha, by simp [h]⟩, rfl⟩
    · exact .inr ⟨a, ⟨ha, h⟩, rfl⟩

end WidenArg

/-! ## Narrowing a state -/

namespace ArgRegions

variable {T : Target} {A : Abi T.isa} (G : ArgRegions T A)

/-- The buffers of `sig`'s parameters and the arguments' area, each with
whether it is writable, as `Sig.contract` lists them. -/
def allOf (sig : Sig) (wa : Bool) (vals : List (BitVec 64)) (s : T.isa.State) : List (Region × Bool) :=
  (Sig.bufs sig.params vals ++
      (Sig.lists A.ptrBits (A.mem s) sig.params vals).map fun r => (r, false)) ++
    (A.argArea ((sig.words A.ptrBits).map (·.bits A.ptrBits)) s).map fun x => (x.1, x.2 && wa)

/-- `s` permitted to read and write only the buffers of `sig` and the
arguments' area, for the arguments `s` passes. -/
def narrowArg (sig : Sig) (wa : Bool) (s : T.isa.State) : T.isa.State :=
  match A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => s
  | some vals =>
    G.R.withRegions s ((((allOf (A := A) sig wa (vals s) s).filter (!·.2)).map (·.1)) ++ G.keep s)
      (((allOf (A := A) sig wa (vals s) s).filter (·.2)).map (·.1))

/-- The run of `c` from `s` ending in `s₁` from `narrowArg`, with the
regions of the state it started in. -/
abbrev widenTo (s s₁ : T.isa.State) : T.isa.State := G.R.withRegions s₁ (G.R.rd s) (G.R.wr s)

/-! ## The contracts -/

section
open WidenArg

variable {ps₁ ps₂ : List (String × Param)} {nm : String} {w : Bool} {e : Elem} {n n' : Nat}
  {ret : Option IntTy} {wa : Bool} {stack : Nat}
  {pre : Curry ((arraySig ps₁ nm w e n ps₂ ret).words A.ptrBits) (Mem → Prop)}
  {pre' : Curry ((arraySig ps₁ nm w e n' ps₂ ret).words A.ptrBits) (Mem → Prop)}
  {post : (arraySig ps₁ nm w e n ps₂ ret).Post A.ptrBits}
  {post' : (arraySig ps₁ nm w e n' ps₂ ret).Post A.ptrBits}
  {leak : Option (Curry ((arraySig ps₁ nm w e n ps₂ ret).words A.ptrBits) (Mem → List Nat))}
  {leak' : Option (Curry ((arraySig ps₁ nm w e n' ps₂ ret).words A.ptrBits) (Mem → List Nat))}

theorem widths_eq :
    ((arraySig ps₁ nm w e n' ps₂ ret).words A.ptrBits).map (·.bits A.ptrBits) =
      ((arraySig ps₁ nm w e n ps₂ ret).words A.ptrBits).map (·.bits A.ptrBits) := by
  rw [words_eq]

theorem narrowArg_eq {sig : Sig} {wa : Bool} {vals : T.isa.State → List (BitVec 64)}
    (h : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) = some vals) (s : T.isa.State) :
    G.narrowArg sig wa s = G.R.withRegions s
      ((((allOf (A := A) sig wa (vals s) s).filter (!·.2)).map (·.1)) ++ G.keep s)
      (((allOf (A := A) sig wa (vals s) s).filter (·.2)).map (·.1)) := by
  unfold narrowArg; rw [h]

/-- The precondition of the contract with the longer array gives the one with
the shorter, of the state narrowed to it. -/
theorem pre_narrowArg (hn : n ≤ n') (h₁ : AllArrays ps₁)
    (hp : ∀ vs m, Curry.apply _ pre' vs m → Curry.apply _ pre vs m) {s : T.isa.State}
    (hs : ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack leak').pre s) :
    ((arraySig ps₁ nm w e n ps₂ ret).contract A pre post wa stack leak).pre
      (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s) := by
  dsimp only [Sig.contract] at hs ⊢
  rw [widths_eq] at hs
  split at hs
  · exact hs.elim
  rename_i vals hvals
  rw [G.narrowArg_eq hvals, hvals]
  dsimp only
  have hN : Narrower (allOf (A := A) (arraySig ps₁ nm w e n ps₂ ret) wa (vals s) s)
      (allOf (A := A) (arraySig ps₁ nm w e n' ps₂ ret) wa (vals s) s) := by
    unfold allOf
    rw [lists_eq _ _ h₁, widths_eq]
    exact ((bufs_narrower hn h₁ _).append (Narrower.refl _)).append (Narrower.refl _)
  generalize hRD : ((allOf (A := A) (arraySig ps₁ nm w e n ps₂ ret) wa (vals s) s).filter
    (!·.2)).map (·.1) = RD
  generalize hWR : ((allOf (A := A) (arraySig ps₁ nm w e n ps₂ ret) wa (vals s) s).filter
    (·.2)).map (·.1) = WR
  have hv := G.args_with hvals s (RD ++ G.keep s) WR
  have hm : A.mem (G.R.withRegions s (RD ++ G.keep s) WR) = A.mem s := by
    rw [G.mem_eq, G.R.mem_with, ← G.mem_eq]
  rw [alignedBufs_eq (n := n) h₁] at hs
  obtain ⟨hwf, -, hwr, hpw, hres, hb, hpre⟩ := hs
  rw [hv, hm, G.argArea_with, G.reserved_with, G.rd_with _ _ hwf, G.wr_eq, G.R.wr_with]
  have hall : allOf (A := A) (arraySig ps₁ nm w e n' ps₂ ret) wa (vals s) s =
      (Sig.bufs (ps₁ ++ (nm, .array w e n') :: ps₂) (vals s) ++
        (Sig.lists A.ptrBits (A.mem s) (ps₁ ++ (nm, .array w e n') :: ps₂) (vals s)).map
          fun r => (r, false)) ++
      (A.argArea (((arraySig ps₁ nm w e n ps₂ ret).words A.ptrBits).map (·.bits A.ptrBits)) s).map
        fun x => (x.1, x.2 && wa) := by
    unfold allOf; rw [widths_eq]
  rw [← hall] at hpw hres
  have hWp : List.Forall₂ Region.Prefix WR (A.wr s) := by
    rw [← hWR, hwr, ← hall, filter_id, filter_id]; exact hN.filter_map true
  refine ⟨G.wf_with _ _ hWp hwf, hRD.symm, hWR.symm, hN.pairwise hpw, fun r hr a ha => ?_, fun a ha => ?_, ?_⟩
  · obtain ⟨b, hb', -, hs'⟩ := hN.sub a ha
    exact (hres r hr b hb').sub_right hs'
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨b, hb', -, hbs, hl⟩ :=
        (bufs_narrower (ps₂ := ps₂) (nm := nm) (w := w) (e := e) hn h₁ (vals s)).mem a ha
      have := hb b (List.mem_append_left _ hb')
      rw [hbs]; omega
    · exact hb a (List.mem_append_right _ (by rw [lists_eq (n := n) _ _ h₁]; exact ha))
  · cases h : A.alignsBufs <;> simp only [h, Bool.cond_false, Bool.cond_true] at hpre ⊢
    · exact hp _ _ hpre
    · exact ⟨hp _ _ hpre.1, hpre.2⟩

/-- The regions of the narrowed state are extended by those of the state. -/
theorem prefix_narrowArg (hn : n ≤ n') (h₁ : AllArrays ps₁) {s : T.isa.State}
    (hs : ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack leak').pre s) :
    List.Forall₂ Region.Prefix (G.R.rd (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s))
      (G.R.rd s) ∧
    List.Forall₂ Region.Prefix (G.R.wr (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s))
      (G.R.wr s) := by
  dsimp only [Sig.contract] at hs
  rw [widths_eq] at hs
  split at hs
  · exact hs.elim
  rename_i vals hvals
  obtain ⟨-, hrd, hwr, -⟩ := hs
  have hN : Narrower (allOf (A := A) (arraySig ps₁ nm w e n ps₂ ret) wa (vals s) s)
      (allOf (A := A) (arraySig ps₁ nm w e n' ps₂ ret) wa (vals s) s) := by
    unfold allOf
    rw [lists_eq _ _ h₁, widths_eq]
    exact ((bufs_narrower hn h₁ _).append (Narrower.refl _)).append (Narrower.refl _)
  have hall : allOf (A := A) (arraySig ps₁ nm w e n' ps₂ ret) wa (vals s) s =
      (Sig.bufs (ps₁ ++ (nm, .array w e n') :: ps₂) (vals s) ++
        (Sig.lists A.ptrBits (A.mem s) (ps₁ ++ (nm, .array w e n') :: ps₂) (vals s)).map
          fun r => (r, false)) ++
      (A.argArea (((arraySig ps₁ nm w e n ps₂ ret).words A.ptrBits).map (·.bits A.ptrBits)) s).map
        fun x => (x.1, x.2 && wa) := by
    unfold allOf; rw [widths_eq]
  rw [← hall] at hrd hwr
  rw [G.narrowArg_eq hvals, G.R.rd_with, G.R.wr_with, G.rd_split, ← G.wr_eq, hrd, hwr,
    filter_not, filter_not, filter_id, filter_id]
  exact ⟨forall₂_append (hN.filter_map false) (forall₂_refl _), hN.filter_map true⟩

theorem covers_narrowArg (hn : n ≤ n') (h₁ : AllArrays ps₁) {s : T.isa.State}
    (hs : ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack leak').pre s) :
    Covers (G.R.rd (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s) ++
        G.R.wr (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s)) (G.R.rd s ++ G.R.wr s) ∧
      Covers (G.R.wr (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s)) (G.R.wr s) := by
  obtain ⟨hr, hw⟩ := G.prefix_narrowArg hn h₁ hs
  exact ⟨fun _ _ h => InRegions.of_prefix (forall₂_append hr hw) h, fun _ _ h => InRegions.of_prefix hw h⟩

theorem narrowArg_withRegions {sig : Sig} (s : T.isa.State)
    (hs : (A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits))).isSome) :
    G.narrowArg sig wa s = G.R.withRegions s (G.R.rd (G.narrowArg sig wa s)) (G.R.wr (G.narrowArg sig wa s)) := by
  unfold narrowArg
  split
  · rename_i h; rw [h] at hs; cases hs
  · rw [G.R.rd_with, G.R.wr_with]

/-- A run from a state of the longer contract is the run from the narrowed
state, with the state's regions. -/
theorem exec_narrowArg (hn : n ≤ n') (h₁ : AllArrays ps₁) {c : Prog T.isa} {s s₁ : T.isa.State}
    {t : List Leak}
    (hs : ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack leak').pre s)
    (he : Exec T.isa c (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s) t s₁) :
    Exec T.isa c s t (G.widenTo s s₁) := by
  obtain ⟨hc, hw⟩ := G.covers_narrowArg hn h₁ hs
  have hS : (A.args (((arraySig ps₁ nm w e n ps₂ ret).words A.ptrBits).map (·.bits A.ptrBits))).isSome := by
    dsimp only [Sig.contract] at hs; rw [widths_eq] at hs
    split at hs
    · exact hs.elim
    · rename_i h; rw [h]; rfl
  rw [G.narrowArg_withRegions s hS] at he
  exact (G.R.inline he hc hw).1

/-- The arguments of the narrowed state are the state's. -/
theorem vals_narrowArg {sig : Sig} {vals : T.isa.State → List (BitVec 64)}
    (h : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) = some vals) (s : T.isa.State) :
    vals (G.narrowArg sig wa s) = vals s := by
  rw [G.narrowArg_eq h]; exact G.args_with h _ _ _

theorem mem_narrowArg {sig : Sig} (s : T.isa.State) : A.mem (G.narrowArg sig wa s) = A.mem s := by
  unfold narrowArg
  split
  · rfl
  · rw [G.mem_eq, G.R.mem_with, ← G.mem_eq]

theorem reserved_narrowArg {sig : Sig} (k : Nat) (s : T.isa.State) :
    A.reserved k (G.narrowArg sig wa s) = A.reserved k s := by
  unfold narrowArg
  split
  · rfl
  · exact G.reserved_with _ _ _ _

theorem mem_widenTo (s s₁ : T.isa.State) : A.mem (G.widenTo s s₁) = A.mem s₁ := by
  rw [G.mem_eq, G.R.mem_with, ← G.mem_eq]

/-- The postconditions of the narrowed run and of the run, as the
postconditions of the arguments' values and the memories. -/
theorem post_narrowArg {s s₁ : T.isa.State}
    (hs : ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack leak').pre s)
    (hpost : ∀ vals, A.args (((arraySig ps₁ nm w e n ps₂ ret).words A.ptrBits).map (·.bits A.ptrBits)) =
      some vals →
      Curry.apply _ post (vals s) (A.mem s) (A.mem s₁) ((A.ret s₁).setWidth _) →
      Curry.apply _ post' (vals s) (A.mem s) (A.mem s₁) ((A.ret s₁).setWidth _))
    (h : ((arraySig ps₁ nm w e n ps₂ ret).contract A pre post wa stack leak).post
      (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s) s₁) :
    ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack leak').post s (G.widenTo s s₁) := by
  dsimp only [Sig.contract] at hs h ⊢
  rw [widths_eq] at hs ⊢
  split at hs
  · exact hs.elim
  rename_i vals hvals
  rw [hvals] at h ⊢
  dsimp only at h ⊢
  rw [G.vals_narrowArg hvals, G.mem_narrowArg] at h
  rw [G.mem_widenTo, G.ret_with]
  exact hpost vals hvals h


/-- A run from the narrowed state that writes only its writable regions and
the reserved area leaves the bytes of the longer array after its first `n`
elements as they were. -/
theorem tail_frame (h₁ : AllArrays ps₁) {s : T.isa.State}
    (hs : ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack leak').pre s) {m' : Mem}
    (hf : Frame (G.R.wr (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s) ++ A.reserved stack s)
      (A.mem s) m')
    {vals : T.isa.State → List (BitVec 64)}
    (hv : A.args (((arraySig ps₁ nm w e n ps₂ ret).words A.ptrBits).map (·.bits A.ptrBits)) = some vals)
    (hl : ps₁.length < (vals s).length) {x : Addr}
    (hx : (⟨(vals s).getD ps₁.length 0, n' * e.size⟩ : Region).Contains x 1)
    (hxn : ¬ (⟨(vals s).getD ps₁.length 0, n * e.size⟩ : Region).Contains x 1) :
    m' x = A.mem s x := by
  apply hf x
  dsimp only [Sig.contract] at hs
  rw [widths_eq, hv] at hs
  dsimp only at hs
  obtain ⟨-, -, -, hpw, hres, -, -⟩ := hs
  obtain ⟨B₁, B₂, hB⟩ := bufs_split (ps₂ := ps₂) (nm := nm) (w := w) (e := e) h₁ (vals s) hl
  rw [hB n'] at hpw hres
  simp only [List.append_assoc, List.cons_append] at hpw hres
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rw [G.narrowArg_eq hv, G.R.wr_with] at hr
    unfold allOf at hr
    dsimp only at hr
    rw [← lists_eq (n := n) (n' := n') _ _ h₁ (vals s), hB n] at hr
    simp only [List.append_assoc, List.cons_append, List.mem_map, List.mem_filter] at hr
    obtain ⟨a, ⟨ha, hw⟩, rfl⟩ := hr
    rw [List.pairwise_append] at hpw
    obtain ⟨-, hpw₂, hpw₁₂⟩ := hpw
    rw [List.pairwise_cons] at hpw₂
    rcases List.mem_append.mp ha with ha | ha
    · exact fun hc => hpw₁₂ a ha _ (List.mem_cons_self ..) (by rw [hw]; rfl) x hc hx
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hxn
    · exact fun hc => hpw₂.1 a ha (by rw [hw, Bool.or_true]) x hx hc
  · exact fun hc => hres r hr _ (List.mem_append_right _ (List.mem_cons_self ..)) x hc hx

/-- What two states of the longer contract agree on that is public, their
narrowed states agree on, if the leak of the longer contract gives that of
the shorter. -/
theorem pub_narrowArg {f : Curry ((arraySig ps₁ nm w e n ps₂ ret).words A.ptrBits) (Mem → List Nat)}
    {f' : Curry ((arraySig ps₁ nm w e n' ps₂ ret).words A.ptrBits) (Mem → List Nat)}
    (h₁ : AllArrays ps₁)
    (hleak : ∀ vs₁ vs₂ m₁ m₂, Curry.apply _ f' vs₁ m₁ = Curry.apply _ f' vs₂ m₂ →
      Curry.apply _ f vs₁ m₁ = Curry.apply _ f vs₂ m₂)
    {s₁ s₂ : T.isa.State}
    (h : ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack (some f')).pub s₁ s₂) :
    ((arraySig ps₁ nm w e n ps₂ ret).contract A pre post wa stack (some f)).pub
      (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s₁) (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s₂) := by
  dsimp only [Sig.contract] at h ⊢
  rw [widths_eq] at h
  split at h
  · exact h.elim
  rename_i vals hvals
  rw [hvals]
  dsimp only at h ⊢
  rw [G.vals_narrowArg hvals, G.vals_narrowArg hvals, G.mem_narrowArg, G.mem_narrowArg,
    G.narrowArg_eq hvals s₁, G.narrowArg_eq hvals s₂]
  obtain ⟨⟨hA, hl⟩, hp, hd⟩ := h
  rw [pubs_eq (n := n) (n' := n')] at hp
  rw [descs_eq (n := n) (n' := n') _ h₁] at hd
  exact ⟨⟨G.pub_with _ _ _ _ hA, hleak _ _ _ _ hl⟩, hp, hd⟩


theorem isSome_of_pre {s : T.isa.State}
    (hs : ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack leak').pre s) :
    (A.args (((arraySig ps₁ nm w e n ps₂ ret).words A.ptrBits).map (·.bits A.ptrBits))).isSome := by
  dsimp only [Sig.contract] at hs; rw [widths_eq] at hs
  split at hs
  · exact hs.elim
  · rename_i h; rw [h]; rfl

include G in
/-- Moving a proof to the contract with the longer array. -/
theorem verified_widenArg (hn : n ≤ n') (h₁ : AllArrays ps₁) {c : Prog T.isa}
    {f : Curry ((arraySig ps₁ nm w e n ps₂ ret).words A.ptrBits) (Mem → List Nat)}
    {f' : Curry ((arraySig ps₁ nm w e n' ps₂ ret).words A.ptrBits) (Mem → List Nat)}
    (h : Verified T c ((arraySig ps₁ nm w e n ps₂ ret).contract A pre post wa stack (some f)))
    (hp : ∀ vs m, Curry.apply _ pre' vs m → Curry.apply _ pre vs m)
    (hleak : ∀ vs₁ vs₂ m₁ m₂, Curry.apply _ f' vs₁ m₁ = Curry.apply _ f' vs₂ m₂ →
      Curry.apply _ f vs₁ m₁ = Curry.apply _ f vs₂ m₂)
    (hpost : ∀ s t s₁, ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack (some f')).pre s →
      Exec T.isa c (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s) t s₁ →
      ((arraySig ps₁ nm w e n ps₂ ret).contract A pre post wa stack (some f)).post
        (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s) s₁ →
      ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack (some f')).post s (G.widenTo s s₁))
    (hsat : ∃ s, ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack (some f')).pre s) :
    Verified T c ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack (some f')) := by
  refine h.of_narrow (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa) G.widenTo
    (fun s hs => G.pre_narrowArg hn h₁ hp hs) (fun s t s₁ hs he => G.exec_narrowArg hn h₁ hs he)
    (fun s t s₁ hs he ha hq => ⟨?_, hpost s t s₁ hs he hq⟩)
    (fun s₁ s₂ _ _ hp' => G.pub_narrowArg h₁ hleak hp') hsat
  rw [G.narrowArg_withRegions s (isSome_of_pre (A := A) hs)] at ha
  exact G.abi_with _ _ _ _ ha

/-- Each run from a state of the longer contract is the run from the
narrowed state, with the state's regions. -/
theorem run_narrowArg (hn : n ≤ n') (h₁ : AllArrays ps₁) {c : Prog T.isa}
    (h : Verified T c ((arraySig ps₁ nm w e n ps₂ ret).contract A pre post wa stack leak))
    (hp : ∀ vs m, Curry.apply _ pre' vs m → Curry.apply _ pre vs m) {s s' : T.isa.State} {t : List Leak}
    (hs : ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack leak').pre s)
    (he : Exec T.isa c s t s') :
    ∃ s₁, Exec T.isa c (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s) t s₁ ∧ s' = G.widenTo s s₁ ∧
      ((arraySig ps₁ nm w e n ps₂ ret).contract A pre post wa stack leak).post
        (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s) s₁ := by
  obtain ⟨u, s₁, f, -, hq⟩ := h.1 _ (G.pre_narrowArg hn h₁ hp hs)
  obtain ⟨rfl, rfl⟩ := Exec.det he (G.exec_narrowArg hn h₁ hs f)
  exact ⟨s₁, f, rfl, hq⟩

include G in
/-- The result as the calling convention requires, with the longer array. -/
theorem retAbi_widenArg (hn : n ≤ n') (h₁ : AllArrays ps₁) {c : Prog T.isa}
    (h : Verified T c ((arraySig ps₁ nm w e n ps₂ ret).contract A pre post wa stack leak))
    (hr : RetAbi T c ((arraySig ps₁ nm w e n ps₂ ret).contract A pre post wa stack leak))
    (hp : ∀ vs m, Curry.apply _ pre' vs m → Curry.apply _ pre vs m) :
    RetAbi T c ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack leak') := by
  intro ty g hg hk s t s' hs he
  obtain ⟨s₁, f, rfl, -⟩ := G.run_narrowArg hn h₁ h hp hs he
  rw [G.tret_with]
  exact hr ty g hg hk _ _ _ (G.pre_narrowArg hn h₁ hp hs) f

include G in
/-- What a function leaves public with the longer array: from what it leaves
public with the shorter (`ho`), if the outputs of each run with the longer
follow from those with the shorter and what holds of every run (`hrun`). -/
theorem publicOut_widenArg (hn : n ≤ n') (h₁ : AllArrays ps₁) {c : Prog T.isa}
    {o : PublicOut (arraySig ps₁ nm w e n ps₂ ret)} {o' : PublicOut (arraySig ps₁ nm w e n' ps₂ ret)}
    {f : Curry ((arraySig ps₁ nm w e n ps₂ ret).words A.ptrBits) (Mem → List Nat)}
    {f' : Curry ((arraySig ps₁ nm w e n' ps₂ ret).words A.ptrBits) (Mem → List Nat)}
    (h : Verified T c ((arraySig ps₁ nm w e n ps₂ ret).contract A pre post wa stack (some f)))
    (ho : o.Of A c ((arraySig ps₁ nm w e n ps₂ ret).contract A pre post wa stack (some f)))
    (hp : ∀ vs m, Curry.apply _ pre' vs m → Curry.apply _ pre vs m)
    (hleak : ∀ vs₁ vs₂ m₁ m₂, Curry.apply _ f' vs₁ m₁ = Curry.apply _ f' vs₂ m₂ →
      Curry.apply _ f vs₁ m₁ = Curry.apply _ f vs₂ m₂)
    (P : List (BitVec 64) → Mem → Mem → Prop)
    (hrun : ∀ s t s₁ vals, ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack (some f')).pre s →
      A.args (((arraySig ps₁ nm w e n ps₂ ret).words A.ptrBits).map (·.bits A.ptrBits)) = some vals →
      Exec T.isa c (G.narrowArg (arraySig ps₁ nm w e n ps₂ ret) wa s) t s₁ → P (vals s) (A.mem s) (A.mem s₁))
    (hgiven : ∀ vs₁ vs₂ m₁ m₂, Curry.apply _ (o'.given A.ptrBits) vs₁ m₁ = Curry.apply _ (o'.given A.ptrBits) vs₂ m₂ →
      Curry.apply _ (o.given A.ptrBits) vs₁ m₁ = Curry.apply _ (o.given A.ptrBits) vs₂ m₂)
    (hout : ∀ vs₁ vs₂ m₁ m₂ m₁' m₂' r₁ r₂,
      Curry.apply _ (o'.given A.ptrBits) vs₁ m₁ = Curry.apply _ (o'.given A.ptrBits) vs₂ m₂ →
      P vs₁ m₁ m₁' → P vs₂ m₂ m₂' →
      Curry.apply _ (o.out A.ptrBits) vs₁ m₁ m₁' r₁ = Curry.apply _ (o.out A.ptrBits) vs₂ m₂ m₂' r₂ →
      Curry.apply _ (o'.out A.ptrBits) vs₁ m₁ m₁' r₁ = Curry.apply _ (o'.out A.ptrBits) vs₂ m₂ m₂' r₂) :
    o'.Of A c ((arraySig ps₁ nm w e n' ps₂ ret).contract A pre' post' wa stack (some f')) := by
  unfold PublicOut.Of at ho ⊢
  rw [widths_eq]
  split
  · trivial
  rename_i vals hvals
  rw [hvals] at ho
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁' h₂' hpb hg e₁ e₂
  obtain ⟨u₁, f₁, rfl, -⟩ := G.run_narrowArg hn h₁ h hp h₁' e₁
  obtain ⟨u₂, f₂, rfl, -⟩ := G.run_narrowArg hn h₁ h hp h₂' e₂
  have := ho _ _ _ _ _ _ (G.pre_narrowArg hn h₁ hp h₁') (G.pre_narrowArg hn h₁ hp h₂')
    (G.pub_narrowArg h₁ hleak hpb)
    (by rw [G.vals_narrowArg hvals, G.vals_narrowArg hvals, G.mem_narrowArg, G.mem_narrowArg]
        exact hgiven _ _ _ _ hg) f₁ f₂
  rw [G.vals_narrowArg hvals, G.vals_narrowArg hvals, G.mem_narrowArg, G.mem_narrowArg] at this
  rw [G.mem_widenTo, G.mem_widenTo, G.ret_with, G.ret_with]
  exact hout _ _ _ _ _ _ _ _ hg (hrun _ _ _ _ h₁' hvals f₁) (hrun _ _ _ _ h₂' hvals f₂) this

end

/-- The calling convention with the addresses of functions public
(`Abi.withFns`), whose states the same regions narrow. -/
def withFns (fs : List String) : ArgRegions T (A.withFns fs) where
  R := G.R
  keep := G.keep
  rd_split s := by cases fs <;> exact G.rd_split s
  rd_with r w h := by cases fs <;> exact G.rd_with r w h
  wr_eq s := by cases fs <;> exact G.wr_eq s
  mem_eq s := by cases fs <;> exact G.mem_eq s
  args_with h := by cases fs <;> exact G.args_with h
  wf_with r w hw h := by cases fs <;> exact G.wf_with r w hw h
  reserved_with k s r w := by cases fs <;> exact G.reserved_with k s r w
  argArea_with ws s r w := by cases fs <;> exact G.argArea_with ws s r w
  pub_with r₁ w₁ r₂ w₂ h := by
    cases fs with
    | nil => exact G.pub_with r₁ w₁ r₂ w₂ h
    | cons f fs =>
      exact ⟨G.pub_with r₁ w₁ r₂ w₂ h.1, fun g hg => by
        rw [G.R.fnAddr_with, G.R.fnAddr_with]; exact h.2 g hg⟩
  ret_with s r w := by cases fs <;> exact G.ret_with s r w
  tret_with := G.tret_with
  abi_with := G.abi_with

end ArgRegions

theorem Abi.args_withFns {M : ISA} (A : Abi M) (fs : List String) : (A.withFns fs).args = A.args := by
  cases fs <;> rfl

theorem Abi.ptrBits_withFns {M : ISA} (A : Abi M) (fs : List String) :
    (A.withFns fs).ptrBits = A.ptrBits := by
  cases fs <;> rfl

theorem Abi.ptrBits_withConsts {M : ISA} (A : Abi M) (cs : List (String × List (BitVec 64))) :
    (A.withConsts cs).ptrBits = A.ptrBits := by
  unfold Abi.withConsts; split <;> rfl

theorem Abi.args_withConsts {M : ISA} (A : Abi M) (cs : List (String × List (BitVec 64))) :
    (A.withConsts cs).args = A.args := by
  unfold Abi.withConsts; split <;> rfl

/-- A region disjoint from every region of a list is disjoint from every
region of a list of their prefixes. -/
theorem disjoint_of_prefixes {w W : List Region} (hw : List.Forall₂ Region.Prefix w W) {t : Region}
    (h : ∀ x ∈ W, t.Disjoint x) : ∀ x ∈ w, t.Disjoint x := by
  induction hw with
  | nil => intro x hx; cases hx
  | @cons a b _ _ hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨hb, hl⟩ := hab
      exact (h b (List.mem_cons_self ..)).sub_right fun y hy => by
        simp only [Region.Contains] at hy ⊢; rw [← hb]; omega_using [hl, hy]
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx

end VG
