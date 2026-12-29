module

public import VerifiedGarbage.TCB.Artifact
public import VerifiedGarbage.Proof.Framework.Mem
public meta import Lean

/-!
# Contracts that read the memory on entry only within the buffers

`EntryLocal`: a function's precondition, postcondition and leakage say the
same of two memories on entry that agree on the function's buffers.
`entry_local` proves it of a contract, following the memory through its
definitions down to the bytes they read, each at an offset of a buffer that
`omega` finds within it.
-/

@[expose] public section

namespace VG

/-- The memories agree on the buffers of the parameters `ps`, whose arguments
are `vs`. -/
def EntryLocal.Agree (m m' : Mem) (ps : List (String × Param)) (vs : List (BitVec 64)) : Prop :=
  ∀ b ∈ Sig.bufs ps vs, ∀ a, b.1.Contains a 1 → m a = m' a

/-- The memories agree on the lists of slices and the tables of functions of the
parameters `ps`, whose arguments are `vs`. -/
def EntryLocal.AgreeLists (pb : Nat) (m m' : Mem) (ps : List (String × Param)) (vs : List (BitVec 64)) : Prop :=
  ∀ r ∈ Sig.lists pb m ps vs, ∀ a, r.Contains a 1 → m a = m' a

/-- The memories agree on the buffers of the parameters `ps`, whose arguments
are `vs`, on their lists of slices and on their tables of functions. -/
def EntryLocal.AgreeAll (pb : Nat) (m m' : Mem) (ps : List (String × Param)) (vs : List (BitVec 64)) : Prop :=
  Agree m m' ps vs ∧ AgreeLists pb m m' ps vs

/-- The contract reads the memory only within the function's buffers, and that
on entry within its lists of slices and its tables of functions too. -/
structure EntryLocal (pb : Nat) (sig : Sig) (pre : Curry (sig.words pb) (Mem → Prop))
    (post : sig.Post pb) (leak : Option (Curry (sig.words pb) (Mem → List Nat))) : Prop where
  onPre : ∀ vs m m', vs.length = (sig.words pb).length →
    EntryLocal.AgreeAll pb m m' sig.params vs →
    Curry.apply (sig.words pb) pre vs m → Curry.apply (sig.words pb) pre vs m'
  onPost : ∀ vs m m' m₁ r, vs.length = (sig.words pb).length →
    EntryLocal.AgreeAll pb m m' sig.params vs →
    Curry.apply (sig.words pb) pre vs m → Curry.apply (sig.words pb) pre vs m' →
    Curry.apply (sig.words pb) post vs m m₁ r → Curry.apply (sig.words pb) post vs m' m₁ r
  onExit : ∀ vs m m₁ m₂ r, vs.length = (sig.words pb).length →
    EntryLocal.Agree m₁ m₂ sig.params vs →
    Curry.apply (sig.words pb) pre vs m → Curry.apply (sig.words pb) post vs m m₁ r → Curry.apply (sig.words pb) post vs m m₂ r
  onLeak : ∀ g, leak = some g → ∀ vs m m', vs.length = (sig.words pb).length →
    EntryLocal.AgreeAll pb m m' sig.params vs →
    Curry.apply (sig.words pb) pre vs m → Curry.apply (sig.words pb) g vs m = Curry.apply (sig.words pb) g vs m'

/-- The contracts `K` of a function of signature `sig`, for each number of bytes
of stack, are `EntryLocal`. -/
def LocalContract {M : ISA} (A : Abi M) (sig : Sig) (K : Nat → Contract M) : Prop :=
  ∃ pre post wa leak, (∀ n, K n = sig.contract A pre post wa n leak) ∧ EntryLocal A.ptrBits sig pre post leak

namespace EntryLocal

theorem imp_ctx {a a' b b' : Prop} (h₁ : a = a') (h₂ : a → b = b') : (a → b) = (a' → b') := by
  subst h₁; exact propext ⟨fun h x => h₂ x ▸ h x, fun h x => (h₂ x).symm ▸ h x⟩

theorem mem_cons_ctx {α : Type _} {P P' : α → Prop} {a : α} {l : List α} (h₁ : P a = P' a)
    (h₂ : (∀ x, x ∈ l → P x) = ∀ x, x ∈ l → P' x) : (∀ x, x ∈ a :: l → P x) = ∀ x, x ∈ a :: l → P' x := by
  rw [List.forall_mem_cons, List.forall_mem_cons, h₁, h₂]

theorem mem_nil_ctx {α : Type _} {P P' : α → Prop} : (∀ x, x ∈ ([] : List α) → P x) = ∀ x, x ∈ ([] : List α) → P' x :=
  propext ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ _ h => absurd h List.not_mem_nil⟩

theorem and_ctx {a a' b b' : Prop} (h₁ : a = a') (h₂ : a → b = b') : (a ∧ b) = (a' ∧ b') := by
  subst h₁; exact propext ⟨fun h => ⟨h.1, h₂ h.1 ▸ h.2⟩, fun h => ⟨h.1, (h₂ h.1).symm ▸ h.2⟩⟩

theorem ite_ctx {α : Sort _} {c c' : Prop} {d : Decidable c} {d' : Decidable c'} {t t' e e' : α} (h : c = c')
    (h₁ : c → t = t') (h₂ : ¬ c → e = e') : @ite α c d t e = @ite α c' d' t' e' := by
  subst h; cases Subsingleton.elim d d'
  split
  · exact h₁ (by assumption)
  · exact h₂ (by assumption)

/-- A match on an optional value, as a function `G` of it: the kernel would evaluate `d` to
compare one match on it with another. -/
theorem option_ctx {α : Type _} {β : Sort _} {G G' : Option α → β} {d d' : Option α} (h : d = d')
    (h₁ : ∀ x, d = some x → G (some x) = G' (some x)) (h₂ : d = none → G none = G' none) : G d = G' d' := by
  subst h
  cases d with
  | none => exact h₂ rfl
  | some x => exact h₁ x rfl

theorem decide_ctx {c c' : Prop} {d : Decidable c} {d' : Decidable c'} (h : c = c') :
    @decide c d = @decide c' d' := by
  subst h; cases Subsingleton.elim d d'; rfl

theorem map_ctx {α β : Type _} {l l' : List α} {f f' : α → β} (h : l = l') (h' : ∀ x, x ∈ l → f x = f' x) :
    l.map f = l'.map f' := by
  subst h; exact List.map_congr_left h'

theorem flatMap_ctx {α β : Type _} {l l' : List α} {f f' : α → List β} (h : l = l') (h' : ∀ x, x ∈ l → f x = f' x) :
    l.flatMap f = l'.flatMap f' := by
  subst h; rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h']

theorem map_range_ctx {β : Type _} {n n' : Nat} {f f' : Nat → β} (h : n = n') (h' : ∀ x, x < n → f x = f' x) :
    (List.range n).map f = (List.range n').map f' :=
  map_ctx (congrArg _ h) fun x hx => h' x (List.mem_range.mp hx)

theorem flatMap_range_ctx {β : Type _} {n n' : Nat} {f f' : Nat → List β} (h : n = n') (h' : ∀ x, x < n → f x = f' x) :
    (List.range n).flatMap f = (List.range n').flatMap f' :=
  flatMap_ctx (congrArg _ h) fun x hx => h' x (List.mem_range.mp hx)

theorem foldl_ctx {α β : Type _} {l l' : List α} {f f' : β → α → β} {b b' : β} (h : l = l')
    (h' : ∀ y x, x ∈ l → f y x = f' y x) (hb : b = b') : l.foldl f b = l'.foldl f' b' := by
  subst h hb
  induction l generalizing b with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, List.foldl_cons, h' b x (.head l)]
    exact ih fun y z hz => h' y z (.tail x hz)

theorem foldl_range_ctx {β : Type _} {n n' : Nat} {f f' : β → Nat → β} {b b' : β} (h : n = n')
    (h' : ∀ y x, x < n → f y x = f' y x) (hb : b = b') : (List.range n).foldl f b = (List.range n').foldl f' b' :=
  foldl_ctx (congrArg _ h) (fun y x hx => h' y x (List.mem_range.mp hx)) hb

theorem read_ctx {m m' : Mem} {a : Addr} {n : Nat} (h : ∀ i, i < n → m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)) :
    m.read a n = m'.read a n := Mem.read_congr h

theorem readW_ctx {m m' : Mem} {a : Addr} {w : Nat}
    (h : ∀ i, i < w / 8 → m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)) :
    m.readW a w = m'.readW a w := congrArg (BitVec.setWidth w) (Mem.read_congr h)

theorem off_ofNat {x p : Addr} {a b : Nat} (h : x = p + BitVec.ofNat 64 a) :
    x + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [h, BitVec.add_assoc, BitVec.ofNat_add]

theorem off_bv {x p y : Addr} {a : Nat} (h : x = p + BitVec.ofNat 64 a) : x + y = p + BitVec.ofNat 64 (a + y.toNat) := by
  rw [h, BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem off_zero (p : Addr) : p = p + BitVec.ofNat 64 0 := (BitVec.add_zero p).symm

theorem byte_ctx {m m' : Mem} {x p : Addr} {n d : Nat} (h : ∀ a, (Region.mk p n).Contains a 1 → m a = m' a)
    (hx : x = p + BitVec.ofNat 64 d) (hd : d < n) : m x = m' x := by
  subst hx
  refine h _ ?_
  simp only [Region.Contains]
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hd

theorem contains_ctx {m m' : Mem} {x p : Addr} {n k : Nat} (h : ∀ a, (Region.mk p n).Contains a 1 → m a = m' a)
    (hx : (Region.mk p k).Contains x 1) (hk : k ≤ n) : m x = m' x :=
  h x (Nat.le_trans hx hk)

section
variable {m m' : Mem} {ps : List (String × Param)} {vs : List (BitVec 64)} {s : String}

theorem Agree.int {t : IntTy} {b : Bool} {v : BitVec 64} (h : Agree m m' ((s, .int t b) :: ps) (v :: vs)) :
    Agree m m' ps vs := h

theorem Agree.table {t : TableIface} {v : BitVec 64} (h : Agree m m' ((s, .table t) :: ps) (v :: vs)) :
    Agree m m' ps vs := h

theorem Agree.slices {e : Elem} {k : String} {v l : BitVec 64}
    (h : Agree m m' ((s, .slices e k) :: ps) (v :: l :: vs)) : Agree m m' ps vs := h

theorem Agree.array {b : Bool} {e : Elem} {n k : Nat} {p : BitVec 64} (h : Agree m m' ((s, .array b e n) :: ps) (p :: vs))
    (hk : n * e.size = k) : (∀ a, (Region.mk p k).Contains a 1 → m a = m' a) ∧ Agree m m' ps vs := by
  subst hk; exact List.forall_mem_cons.mp h

theorem Agree.slice {b : Bool} {e : Elem} {l : String} {k : Nat} {p n : BitVec 64}
    (h : Agree m m' ((s, .slice b e l) :: ps) (p :: n :: vs)) (hk : e.size = k) :
    (∀ a, (Region.mk p (n.toNat * k)).Contains a 1 → m a = m' a) ∧ Agree m m' ps vs := by
  subst hk; exact List.forall_mem_cons.mp h

theorem toNat_setWidth_le (n : Nat) (v : BitVec 64) : (v.setWidth n).toNat ≤ v.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _

theorem Agree.inOut {e : Elem} {d l : String} {k : Nat} {p q n : BitVec 64}
    (h : Agree m m' ((s, .inOutSlice e d l) :: ps) (p :: q :: n :: vs)) (hk : e.size = k) :
    (∀ a, (Region.mk p (n.toNat * k)).Contains a 1 → m a = m' a) ∧
      (∀ a, (Region.mk q (n.toNat * k)).Contains a 1 → m a = m' a) ∧ Agree m m' ps vs := by
  subst hk
  simp only [Agree, Sig.bufs] at h ⊢
  split at h
  · next e => subst e; simp only [List.forall_mem_cons] at h; exact ⟨h.1, h⟩
  · simp only [List.forall_mem_cons] at h; exact h

section
variable {pb : Nat}

theorem AgreeLists.int {t : IntTy} {b : Bool} {v : BitVec 64} (h : AgreeLists pb m m' ((s, .int t b) :: ps) (v :: vs)) :
    AgreeLists pb m m' ps vs := h

theorem AgreeLists.array {b : Bool} {e : Elem} {n : Nat} {v : BitVec 64}
    (h : AgreeLists pb m m' ((s, .array b e n) :: ps) (v :: vs)) : AgreeLists pb m m' ps vs := h

theorem AgreeLists.slice {b : Bool} {e : Elem} {l : String} {v n : BitVec 64}
    (h : AgreeLists pb m m' ((s, .slice b e l) :: ps) (v :: n :: vs)) : AgreeLists pb m m' ps vs := h

theorem AgreeLists.inOut {e : Elem} {d l : String} {v w n : BitVec 64}
    (h : AgreeLists pb m m' ((s, .inOutSlice e d l) :: ps) (v :: w :: n :: vs)) : AgreeLists pb m m' ps vs := h

theorem AgreeLists.table {t : TableIface} {v : BitVec 64} {k : Nat} (h : AgreeLists pb m m' ((s, .table t) :: ps) (v :: vs))
    (hk : t.words = k) :
    (∀ a, (Region.mk v (k * (pb / 8))).Contains a 1 → m a = m' a) ∧ AgreeLists pb m m' ps vs := by
  subst hk; exact List.forall_mem_cons.mp h

theorem AgreeLists.slices {e : Elem} {k : String} {v l : BitVec 64}
    (h : AgreeLists pb m m' ((s, .slices e k) :: ps) (v :: l :: vs)) :
    (∀ a, (Region.mk v (l.toNat * (2 * (pb / 8)))).Contains a 1 → m a = m' a) ∧
      (∀ r ∈ Sig.listed pb m e v l.toNat, ∀ a, r.Contains a 1 → m a = m' a) ∧ AgreeLists pb m m' ps vs := by
  have h := List.forall_mem_cons.mp h
  exact ⟨h.1, List.forall_mem_append.mp h.2⟩

/-- `AgreeLists.slices` of a slice among fewer of the list's. -/
theorem slice_ctx {pb : Nat} {e : Elem} {v : BitVec 64} {k n : Nat} {r : Region} {m m' : Mem}
    (h : ∀ r ∈ Sig.listed pb m e v k, ∀ a, r.Contains a 1 → m a = m' a) (hr : r ∈ Sig.listed pb m e v n) (hn : n ≤ k) :
    ∀ a, (Region.mk r.base r.len).Contains a 1 → m a = m' a := by
  refine h r ?_
  simp only [Sig.listed, List.mem_map, List.mem_range] at hr ⊢
  exact hr.imp fun _ hi => ⟨Nat.lt_of_lt_of_le hi.1 hn, hi.2⟩

/-- An offset within the descriptor of slice `i` is within those of the list. -/
theorem descriptor_lt {d i k n w : Nat} (hk : k ≤ n) (hi : i < k) (hd : d < i * (2 * w) + 2 * w) : d < n * (2 * w) :=
  Nat.lt_of_lt_of_le (Nat.succ_mul i _ ▸ hd) (Nat.mul_le_mul_right _ (Nat.le_trans hi hk))

end

end

end EntryLocal

end VG

public meta section

namespace VG.EntryLocal

open Lean Meta Elab Tactic

/-- `x = p + BitVec.ofNat 64 d`, for the base `p` of the sum `x`: `p`, `d` and
the proof. -/
partial def splitOff (x : Expr) : MetaM (Expr × Expr × Expr) := do
  match x.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, y, o]) =>
    let (p, d, h) ← splitOff y
    let nat? : Option Expr := match o.getAppFnArgs with
      | (``BitVec.ofNat, #[_, n]) => some n
      | (``OfNat.ofNat, #[_, n, _]) => some (if let some k := n.rawNatLit? then mkNatLit k else n)
      | _ => none
    match nat? with
    | some n =>
      let pf ← mkAppOptM ``off_ofNat #[some y, some p, some d, some n, some h]
      return (p, ← mkAppM ``HAdd.hAdd #[d, n], pf)
    | none =>
      let pf ← mkAppOptM ``off_bv #[some y, some p, some o, some d, some h]
      return (p, ← mkAppM ``HAdd.hAdd #[d, ← mkAppM ``BitVec.toNat #[o]], pf)
  | _ => return (x, mkNatLit 0, ← mkAppM ``off_zero #[x])

structure Ctx where
  m : Expr
  m' : Expr
  /-- For each buffer, its base, its length and the proof that the memories agree on it. -/
  hs : Array (Expr × Expr × Expr)
  /-- For each list of slices, the proof that the memories agree on each of them. -/
  ls : Array Expr
  /-- Definitions the bounds are stated with. -/
  defs : TSyntaxArray `ident

/-- `e` with its closed subterms of type `Nat` evaluated. -/
def evalNats (e : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars e) (pre := fun e => do
    if e.isAppOf ``Fin.val then return .done e
    if e.hasFVar || e.hasMVar || e.hasLooseBVars || e.isLit || e.isAppOf ``OfNat.ofNat then return .continue
    if !e.isApp && !e.isConst then return .continue
    unless (← inferType e).isConstOf ``Nat do return .continue
    match ← whnf e with
    | .lit (.natVal n) => return .done (mkNatLit n)
    | _ => return .continue)

/-- The buffer `(p, n, h)` of `h : ∀ a, (Region.mk p n).Contains a 1 → m a = m' a`. -/
def entry (h : Expr) : MetaM (Expr × Expr × Expr) := do
  let .forallE _ _ b _ ← whnfR (← inferType h) | throwError "entry_local: {h}"
  let (``Region.Contains, #[r, _, _]) := b.bindingDomain!.getAppFnArgs | throwError "entry_local: {b}"
  let (``Region.mk, #[p, n]) := r.getAppFnArgs | throwError "entry_local: {r}"
  return (p, n, h)

/-- The descriptors of lists of slices and the tables of functions among the parameters
`ps`, on which `h : AgreeLists pb m m' ps vs`. -/
partial def lists (h : Expr) : MetaM (Array (Expr × Expr × Expr)) := do
  let (``AgreeLists, #[pb, m, m', ps, vs]) := (← whnfR (← inferType h)).getAppFnArgs | throwError "entry_local: {h}"
  let (``List.cons, #[_, p, ps']) := (← whnf ps).getAppFnArgs | return #[]
  let (``Prod.mk, #[_, _, n, p]) := (← whnf p).getAppFnArgs | throwError "entry_local: {p}"
  let p ← whnf p
  let h ← mkExpectedTypeHint h (← mkAppM ``AgreeLists #[pb, m, m', ← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[n, p], ps'], vs])
  match p.getAppFnArgs with
  | (``Param.int, _) => lists (← mkAppM ``AgreeLists.int #[h])
  | (``Param.array, _) => lists (← mkAppM ``AgreeLists.array #[h])
  | (``Param.slice, _) => lists (← mkAppM ``AgreeLists.slice #[h])
  | (``Param.inOutSlice, _) => lists (← mkAppM ``AgreeLists.inOut #[h])
  | (``Param.table, #[t]) =>
    let sz ← mkAppM ``TableIface.words #[t]
    let .lit (.natVal k) ← whnf sz | throwError "entry_local: {sz}"
    let h ← mkAppM ``AgreeLists.table #[h, ← mkExpectedTypeHint (← mkEqRefl sz) (← mkEq sz (mkNatLit k))]
    return #[← entry (← mkAppM ``And.left #[h])] ++ (← lists (← mkAppM ``And.right #[h]))
  | (``Param.slices, _) =>
    let h ← mkAppM ``AgreeLists.slices #[h]
    return #[← entry (← mkAppM ``And.left #[h])] ++ (← lists (← mkAppM ``And.right #[← mkAppM ``And.right #[h]]))
  | _ => throwError "entry_local: {p}"

/-- For each list of slices among the parameters `ps`, on which `h : AgreeLists pb m m' ps vs`, the
proof that the memories agree on its slices. -/
partial def slices (h : Expr) : MetaM (Array Expr) := do
  let (``AgreeLists, #[pb, m, m', ps, vs]) := (← whnfR (← inferType h)).getAppFnArgs | throwError "entry_local: {h}"
  let (``List.cons, #[_, p, ps']) := (← whnf ps).getAppFnArgs | return #[]
  let (``Prod.mk, #[_, _, n, p]) := (← whnf p).getAppFnArgs | throwError "entry_local: {p}"
  let p ← whnf p
  let h ← mkExpectedTypeHint h (← mkAppM ``AgreeLists #[pb, m, m', ← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[n, p], ps'], vs])
  match p.getAppFnArgs with
  | (``Param.int, _) => slices (← mkAppM ``AgreeLists.int #[h])
  | (``Param.array, _) => slices (← mkAppM ``AgreeLists.array #[h])
  | (``Param.slice, _) => slices (← mkAppM ``AgreeLists.slice #[h])
  | (``Param.inOutSlice, _) => slices (← mkAppM ``AgreeLists.inOut #[h])
  | (``Param.table, #[t]) =>
    let sz ← mkAppM ``TableIface.words #[t]
    slices (← mkAppM ``And.right #[← mkAppM ``AgreeLists.table #[h, ← mkEqRefl sz]])
  | (``Param.slices, _) =>
    let h ← mkAppM ``And.right #[← mkAppM ``AgreeLists.slices #[h]]
    return #[← mkAppM ``And.left #[h]] ++ (← slices (← mkAppM ``And.right #[h]))
  | _ => throwError "entry_local: {p}"

/-- The buffers of the parameters `ps`, on which `h : Agree m m' ps vs`. -/
partial def buffers (h : Expr) : MetaM (Array (Expr × Expr × Expr)) := do
  let (``Agree, #[m, m', ps, vs]) := (← whnfR (← inferType h)).getAppFnArgs | throwError "entry_local: {h}"
  let (``List.cons, #[_, p, ps']) := (← whnf ps).getAppFnArgs | return #[]
  let (``Prod.mk, #[_, _, n, p]) := (← whnf p).getAppFnArgs | throwError "entry_local: {p}"
  let p ← whnf p
  let h ← mkExpectedTypeHint h (← mkAppM ``Agree #[m, m', ← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[n, p], ps'], vs])
  -- The lemma, and the proof that a size is what it evaluates to: a number, or one times the length `n`.
  let sized (l : Name) (sz : Expr) (n? : Option (Expr × Expr) := none) : MetaM Expr := do
    let v ← match ← whnf sz, n? with
      | .lit (.natVal k), _ => pure (mkNatLit k)
      | _, some (n, e) => match ← whnf (← mkAppM ``Elem.size #[e]) with
        | .lit (.natVal k) => mkAppM ``HMul.hMul #[n, mkNatLit k]
        | _ => throwError "entry_local: {sz}"
      | _, none => throwError "entry_local: {sz}"
    mkAppM l #[h, ← mkExpectedTypeHint (← mkEqRefl sz) (← mkEq sz v)]
  match p.getAppFnArgs with
  | (``Param.int, _) => buffers (← mkAppM ``Agree.int #[h])
  | (``Param.table, _) => buffers (← mkAppM ``Agree.table #[h])
  | (``Param.slices, _) => buffers (← mkAppM ``Agree.slices #[h])
  | (``Param.array, #[_, e, n]) =>
    let h ← sized ``Agree.array (← mkAppM ``HMul.hMul #[n, ← mkAppM ``Elem.size #[e]]) (n, e)
    return #[← entry (← mkAppM ``And.left #[h])] ++ (← buffers (← mkAppM ``And.right #[h]))
  | (``Param.slice, #[_, e, _]) =>
    let h ← sized ``Agree.slice (← mkAppM ``Elem.size #[e])
    return #[← entry (← mkAppM ``And.left #[h])] ++ (← buffers (← mkAppM ``And.right #[h]))
  | (``Param.inOutSlice, #[e, _, _]) =>
    let h ← sized ``Agree.inOut (← mkAppM ``Elem.size #[e])
    let h' ← mkAppM ``And.right #[h]
    return #[← entry (← mkAppM ``And.left #[h]), ← entry (← mkAppM ``And.left #[h'])] ++ (← buffers (← mkAppM ``And.right #[h']))
  | _ => throwError "entry_local: {p}"

/-- `f a`, with the projections of pairs reduced. -/
def applyPair (f a : Expr) : MetaM Expr :=
  Core.transform (mkApp f a).headBeta (post := fun e => match e.getAppFnArgs with
    | (``Prod.fst, #[_, _, p]) => return .done (if p.isAppOfArity ``Prod.mk 4 then p.getAppArgs[2]! else e)
    | (``Prod.snd, #[_, _, p]) => return .done (if p.isAppOfArity ``Prod.mk 4 then p.getAppArgs[3]! else e)
    | _ => return .done e)

/-- The goal `d < n` or `d ≤ n`, by `omega`, or left to the user. -/
def bound (c : Ctx) (ty : Expr) : StateRefT (Array MVarId) MetaM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar (← evalNats ty)
  let st : Meta.SavedState ← Meta.saveState
  let ids := c.defs
  for t in #[← `(tactic| omega), ← `(tactic| (simp only [$[$ids:ident],*] at *; omega)),
      ← `(tactic| exact descriptor_lt (by assumption) (by assumption) (by omega))] do
    try
      let r ← Term.TermElabM.run' (Tactic.run g.mvarId! do evalTactic t)
      if r.isEmpty then return ← instantiateMVars g
    catch _ => pure ()
    st.restore
  modify (·.push g.mvarId!)
  return g

/-- Whether the memory `m` is itself an argument of `e`. -/
def hasMemArg (c : Ctx) (e : Expr) : Bool := e.getAppArgs.any (· == c.m)

/-- The proof of `e = e[m'/m]`. -/
partial def go (c : Ctx) (e : Expr) : StateRefT (Array MVarId) MetaM Expr := do
  let e := (← instantiateMVars e).consumeMData
  unless e.containsFVar c.m.fvarId! do return ← mkEqRefl e
  let sub (x : Expr) : Expr := x.replaceFVar c.m c.m'
  let hint (pf : Expr) : MetaM Expr := do mkExpectedTypeHint pf (← mkEq e (sub e))
  match e with
  | .letE _ _ v b _ => hint (← go c (b.instantiate1 v))
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => do
      let pf ← withFin x do go c (b.instantiate1 x)
      hint (← mkFunExt (← mkLambdaFVars #[x] pf))
  | .forallE n t b bi =>
    if !b.hasLooseBVars && (← isProp t) then
      let h₁ ← go c t
      let h₂ ← withLocalDecl n .default t fun x => do mkLambdaFVars #[x] (← go c b)
      hint (← mkAppM ``imp_ctx #[h₁, h₂])
    else
      -- Each element of a list that is written out.
      if let .forallE _ d b' _ := b then if !b'.hasLooseBVar 0 then
        if let (``Membership.mem, #[_, _, _, l, .bvar 0]) := d.getAppFnArgs then if !l.hasLooseBVars then
          let P := .lam n t (b'.lowerLooseBVars 1 1) bi
          match (← whnfR l).getAppFnArgs with
          | (``List.cons, #[_, a, l]) =>
            let rest ← withLocalDecl n bi t fun x => do
              mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[l, x]) (mkApp P x).headBeta)
            let h₁ ← mkExpectedTypeHint (← go c (← applyPair P a)) (← mkEq (mkApp P a) (mkApp (sub P) (sub a)))
            let h₂ ← go c rest
            return ← hint (← mkAppOptM ``mem_cons_ctx #[none, some P, some (sub P), none, none, some h₁, some h₂])
          | (``List.nil, _) => return ← hint (← mkAppOptM ``mem_nil_ctx #[none, some P, some (sub P)])
          | _ => pure ()
      withLocalDecl n bi t fun x => do
        let pf ← withFin x do go c (b.instantiate1 x)
        hint (← mkAppM ``forall_congr #[← mkLambdaFVars #[x] pf])
  | .proj .. =>
    let some e' ← unfoldProjInst? e | throwError "entry_local: {e}"
    hint (← go c e')
  | _ => do
  let args := e.getAppArgs
  if e.getAppFn == c.m then
    let #[x] := args | throwError "entry_local: {e}"
    let mut last : Option Expr := none
    let base (p : Expr) : MetaM (Option Expr) := c.hs.findSomeM? fun (q, _, h) => do
      if ← withReducible (isDefEq p q) then return some h else return none
    if x.isFVar then
      for d in ← getLCtx do
        if let (``Region.Contains, #[r, y, _]) := d.type.getAppFnArgs then
          if y == x then if let (``Region.mk, #[p, _]) := r.getAppFnArgs then
            if let some h ← base p then
              let pf ← mkAppM ``contains_ctx #[h, d.toExpr]
              let .forallE _ ty _ _ ← whnfR (← inferType pf) | throwError "entry_local"
              last := some (mkApp pf (← bound c ty))
    let (p, d, hx) ← splitOff x
    -- The base of a slice of a list of slices.
    let slice (r : Expr) : StateRefT (Array MVarId) MetaM (Option Expr) := do
      for hd in ← getLCtx do
        if let (``Membership.mem, #[_, _, _, _, y]) := hd.type.getAppFnArgs then if y == r then
          for h in c.ls do
            if let some pf ← (observing? (mkAppM ``slice_ctx #[h, hd.toExpr]) : MetaM (Option Expr)) then
              let .forallE _ ty _ _ ← whnfR (← inferType pf) | throwError "entry_local"
              return some (mkApp pf (← bound c ty))
      return none
    let h? ← match p.getAppFnArgs with
      | (``Region.base, #[r]) => if let some h ← base p then pure (some h) else slice r
      | _ => base p
    if let some h := h? then
      let pf ← mkAppOptM ``byte_ctx #[some c.m, some c.m', some x, some p, none, some d, some h, some hx]
      let .forallE _ ty _ _ ← whnfR (← inferType pf) | throwError "entry_local"
      last := some (mkApp pf (← bound c ty))
    let some pf := last | throwError "entry_local: no buffer holds {x}{← ppGoal (← mkFreshExprMVar none).mvarId!}"
    -- The address may be read from the memory too.
    if x.containsFVar c.m.fvarId! then return ← hint (← mkEqTrans pf (← mkCongrArg c.m' (← go c x)))
    return pf
  let binderCtx (l : Name) (n f : Expr) (bound : Expr → MetaM Expr) : StateRefT (Array MVarId) MetaM Expr := do
    let h₁ ← go c n
    let .forallE _ t _ _ ← whnf (← inferType f) | throwError "entry_local: {f}"
    let h₂ ← withLocalDecl `i .default t fun x => do
      withLocalDecl `hi .default (← bound x) fun hx => do mkLambdaFVars #[x, hx] (← go c (mkApp f x).headBeta)
    hint (← mkAppM l #[h₁, h₂])
  match e.getAppFnArgs with
  | (``And, #[a, b]) =>
    let h₁ ← go c a
    let h₂ ← withLocalDecl `h .default a fun x => do mkLambdaFVars #[x] (← go c b)
    return ← hint (← mkAppM ``and_ctx #[h₁, h₂])
  | (``ite, #[_, p, d, t, f]) =>
    let h₁ ← go c p
    let h₂ ← withLocalDecl `h .default p fun x => do mkLambdaFVars #[x] (← go c t)
    let h₃ ← withLocalDecl `h .default (mkNot p) fun x => do mkLambdaFVars #[x] (← go c f)
    let α ← inferType e
    return ← hint (← mkAppOptM ``ite_ctx #[α, none, none, some d, some ((sub e).getAppArgs[2]!), none, none, none, none, h₁, h₂, h₃])
  | (``Decidable.decide, #[p, d]) =>
    return ← hint (← mkAppOptM ``decide_ctx #[none, none, some d, some ((sub e).getAppArgs[1]!), some (← go c p)])
  | (``List.map, #[_, β, f, l]) =>
    match (← whnfR l).getAppFnArgs with
    | (``List.cons, #[_, a, l]) =>
      return ← hint (← go c (← mkAppM ``List.cons #[← applyPair f a, ← mkAppM ``List.map #[f, l]]))
    | (``List.nil, _) => return ← hint (← mkEqRefl (← mkAppOptM ``List.nil #[some β]))
    | _ => pure ()
    if l.isAppOfArity ``List.range 1 then
      return ← binderCtx ``map_range_ctx l.appArg! f fun x => do mkLt x (← evalNats l.appArg!)
    return ← binderCtx ``map_ctx l f fun x => mkAppM ``Membership.mem #[l, x]
  | (``List.flatMap, #[_, _, f, l]) =>
    if l.isAppOfArity ``List.range 1 then
      return ← binderCtx ``flatMap_range_ctx l.appArg! f fun x => do mkLt x (← evalNats l.appArg!)
    return ← binderCtx ``flatMap_ctx l f fun x => mkAppM ``Membership.mem #[l, x]
  | (``List.foldl, #[α, β, f, b, l]) =>
    let n? := if l.isAppOfArity ``List.range 1 then some l.appArg! else none
    let h₁ ← go c (n?.getD l)
    let h₂ ← withLocalDecl `y .default α fun y => withLocalDecl `x .default β fun x => do
      let t ← match n? with
        | some n => mkLt x (← evalNats n)
        | none => mkAppM ``Membership.mem #[l, x]
      withLocalDecl `hx .default t fun hx => do mkLambdaFVars #[y, x, hx] (← go c (mkApp2 f y x).headBeta)
    return ← hint (← mkAppM (if n?.isSome then ``foldl_range_ctx else ``foldl_ctx) #[h₁, h₂, ← go c b])
  | (``Mem.read, #[_, a, n]) | (``Mem.readW, #[_, a, n]) =>
    if (args[0]! == c.m) then
      let W := e.isAppOf ``Mem.readW
      let n ← if W then mkAppM ``HDiv.hDiv #[n, mkNatLit 8] else pure n
      let h ← withLocalDecl `i .default (mkConst ``Nat) fun i => do
        withLocalDecl `hi .default (← mkLt i n) fun hi => do
          let x ← mkAppM ``HAdd.hAdd #[a, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, i]]
          mkLambdaFVars #[i, hi] (← go c (mkApp c.m x))
      return ← hint (← mkAppM (if W then ``readW_ctx else ``read_ctx) #[h])
  | _ => pure ()
  -- A match on an optional value: each case is of that value.
  if let some app ← matchMatcherApp? e then
    if let (#[d], #[a₁, a₂]) := (app.discrs, app.alts) then
      if let (``Option, #[α]) := (← whnfR (← inferType d)).getAppFnArgs then
        let thunk (a : Expr) : MetaM Bool := do
          let t ← whnf (← inferType a)
          return !t.isForall || t.bindingDomain!.isConstOf ``Unit || t.bindingDomain!.isConstOf ``PUnit
        let (f, z) := if ← thunk a₁ then (a₂, a₁) else (a₁, a₂)
        -- Not of a pattern that looks into the value.
        if let .forallE _ α' β _ ← whnf (← inferType f) then if !β.isForall && (← isDefEq α α') then
          let z' ← if (← whnf (← inferType z)).isForall then pure (mkApp z (mkConst ``Unit.unit)).headBeta else pure z
          let G ← withLocalDecl `o .default (← inferType d) fun o => do
            mkLambdaFVars #[o] { app with discrs := #[o] }.toExpr
          let case (o pf : Expr) : MetaM Expr := do mkExpectedTypeHint pf (← mkEq (mkApp G o) (mkApp (sub G) o))
          let h ← go c d
          let h₁ ← withLocalDecl `x .default α fun x => do
            withLocalDecl `hx .default (← mkEq d (← mkAppM ``Option.some #[x])) fun hx => do
              mkLambdaFVars #[x, hx] (← case (← mkAppM ``Option.some #[x]) (← go c (mkApp f x).headBeta))
          let h₂ ← withLocalDecl `hx .default (← mkEq d (← mkAppOptM ``Option.none #[α])) fun hx => do
            mkLambdaFVars #[hx] (← case (← mkAppOptM ``Option.none #[α]) (← go c z'))
          let args := #[α, ← inferType e, G, sub G, d, sub d, h, h₁, h₂]
          return ← hint (← mkAppOptM ``option_ctx (args.map some))
  if hasMemArg c e || e.getAppFn.isLambda then
    if e.getAppFn.isLambda then return ← hint (← go c e.headBeta)
    let some e' ← unfoldDefinition? e | throwError "entry_local: cannot unfold {e}"
    let e' := e'.headBeta
    let pf ← go c e'
    -- The kernel would evaluate what a match is of to compare it with `e`: it compares the function with its value.
    if (← matchMatcherApp? e').isSome then if let .const n us := e.getAppFn then
      let v ← instantiateValueLevelParams (← getConstInfo n) us
      let u ← withLocalDeclD `f (← inferType e.getAppFn) fun f => do
        mkCongrArg (← mkLambdaFVars #[f] (mkAppN f args)) (← mkExpectedTypeHint (← mkEqRefl v) (← mkEq e.getAppFn v))
      let u ← mkExpectedTypeHint u (← mkEq e e')
      return ← mkEqTrans u (← mkEqTrans pf (← mkEqSymm (sub u)))
    return ← hint pf
  -- The arguments that read the memory, one at a time.
  let mut cur := e.getAppFn
  let mut pf ← mkEqRefl cur
  if cur.containsFVar c.m.fvarId! then
    pf ← go c cur
  for a in args do
    if a.containsFVar c.m.fvarId! then
      let ha ← go c a
      try
        pf ← mkCongr pf ha
      catch _ => throwError "entry_local: the type depends on the memory: {e}"
    else
      pf ← mkCongrFun pf a
  hint pf
where
  /-- An index of `Fin n` is below `n`. -/
  withFin {α : Type} (x : Expr) (k : StateRefT (Array MVarId) MetaM α) : StateRefT (Array MVarId) MetaM α := do
    let t ← whnfR (← inferType x)
    if t.isAppOfArity ``Fin 1 then
      let h ← mkAppM ``Fin.isLt #[x]
      withLetDecl `hlt (← inferType h) h fun _ => k
    else k

/-- `Curry.apply ws f vs`, applied to the arguments `vs`, and the terms after
it. Collects the proofs that each integer is at most the word it is passed in. -/
partial def applyArgs (e : Expr) : StateRefT (Array Expr) MetaM Expr := do
  let e ← instantiateMVars e
  unless e.isAppOf ``Curry.apply do return e
  let args := e.getAppArgs
  if args[2]!.isAppOfArity ``Curry.const 3 then return (mkAppN args[2]!.getAppArgs[1]! args[4:]).headBeta
  let ws ← whnf args[1]!
  match ws.getAppFnArgs with
  | (``List.nil, _) => return (mkAppN args[2]! args[4:]).headBeta
  | (``List.cons, #[_, w, ws']) =>
    let (``List.cons, #[_, v, vs']) := (← whnfR args[3]!).getAppFnArgs | throwError "entry_local: {args[3]!}"
    let w ← whnf w
    let v ← match w.getAppFnArgs with
      | (``ArgWord.addr, _) => pure v
      | (``ArgWord.int, #[n]) =>
        let n ← match ← whnfR n with
          | .proj S i b => mkProjection b (getStructureFields (← getEnv) S)[i]!
          | n => pure n
        modify (·.push (mkApp2 (mkConst ``toNat_setWidth_le) n v))
        mkAppM ``BitVec.setWidth #[n, v]
      | _ => throwError "entry_local: {w}"
    applyArgs (mkAppN (mkAppN e.getAppFn #[args[0]!, ws', (mkApp args[2]! v).headBeta, vs']) args[4:])
  | _ => throwError "entry_local: {ws}"

/-- Closes `a → b` or `a = b`, whose sides are applications of `Curry.apply` that
differ by reading the memory `m'` rather than `m`. -/
elab "mem_local" "[" ids:ident,* "]" m:ident m':ident hb:ident : tactic => withMainContext do
  -- The facts the precondition gives, for `omega`.
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.type.isAppOf ``Curry.apply then g ← g.changeLocalDecl d.fvarId (← (applyArgs d.type).run' #[])
  replaceMainGoal [g]
  withMainContext do
  let m ← getFVarId m
  let m' ← getFVarId m'
  let hb := .fvar (← getFVarId hb)
  let (hs, ls) ← if (← whnfR (← inferType hb)).isAppOf ``AgreeAll then
      let r ← mkAppM ``And.right #[hb]
      pure ((← buffers (← mkAppM ``And.left #[hb])) ++ (← lists r), ← slices r)
    else pure (← buffers hb, #[])
  let c : Ctx := { m := .fvar m, m' := .fvar m', hs, ls, defs := ids.getElems }
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let (isEq, l) ← match t.eq? with
    | some (_, l, _) => pure (true, l)
    | none => match t with
      | .forallE _ l _ _ => pure (false, l)
      | _ => throwError "mem_local: {t}"
  -- The contract's function is a variable while the kernel follows its arguments.
  let applied (l : Expr) : MetaM (Expr × Array Expr × Option Expr) := do
    unless l.isAppOf ``Curry.apply do return (l, #[], none)
    let args := l.getAppArgs
    withLocalDeclD `p (← inferType args[2]!) fun p => do
      let a := mkAppN l.getAppFn (args.set! 2 p)
      let (b, les) ← (applyArgs a).run #[]
      if b == a || les.any (·.containsFVar p.fvarId!) then
        let (l, les) ← (applyArgs l).run #[]
        return (l, les, none)
      let pf ← mkLambdaFVars #[p] (← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a b))
      let l' := (b.replaceFVar p args[2]!).headBeta
      return (l', les, some (← mkExpectedTypeHint (mkApp pf args[2]!) (← mkEq l l')))
  let (l, les, eq?) ← applied l
  let mut fs := #[]
  for h in les do fs := fs.push { userName := `hle, type := ← inferType h, value := h }
  let (_, g) ← g.assertHypotheses fs
  g.withContext do
  let (pf, gs) ← (go c l).run #[]
  let pf ← match eq? with
    | some e => mkEqTrans e (← mkEqTrans pf (← mkEqSymm (e.replaceFVar c.m c.m')))
    | none => pure pf
  g.assign (← mkExpectedTypeHint (← if isEq then pure pf else mkAppM ``Eq.mp #[pf]) t)
  replaceMainGoal gs.toList

theorem args_cons {α : Type _} {ws : List α} {w : α} {ws' : List α} (e : ws = w :: ws') {vs : List (BitVec 64)}
    (h : vs.length = ws.length) : ∃ v vs', vs = v :: vs' ∧ vs'.length = ws'.length := by
  subst e
  cases vs with
  | nil => cases h
  | cons v vs' => exact ⟨v, vs', rfl, Nat.succ.inj h⟩

theorem args_nil {α : Type _} {ws : List α} (e : ws = []) {vs : List (BitVec 64)} (h : vs.length = ws.length) : vs = [] := by
  subst e; exact List.eq_nil_of_length_eq_zero h

/-- Splits a list `vs` of the length of a list that evaluates to a literal. -/
macro "split_args " vs:ident h:ident : tactic => `(tactic| (
  repeat (replace $h := args_cons (by with_unfolding_all rfl) $h; obtain ⟨v, $vs, hv, $h⟩ := $h; subst hv)
  have hv := args_nil (by with_unfolding_all rfl) $h; subst hv))

/-- Proves `LocalContract A sig K`, `sig` the first of the names given; the
others are unfolded in the bounds too. -/
macro "entry_local" "[" ids:ident,* "]" : tactic => `(tactic| (
  refine ⟨_, _, _, _, fun _ => rfl, ⟨fun vs m m' hl hb => ?_, fun vs m m' m₁ r hl hb hp hp' => ?_,
    fun vs m₀ m m' r hl hb hp => ?_, fun g hg vs m m' hl hb hp => ?_⟩⟩
  rotate_left 3
  first | (have hg := Option.some.inj hg; subst hg) | cases hg
  all_goals split_args vs hl
  all_goals mem_local [$ids,*] m m' hb))

end VG.EntryLocal
