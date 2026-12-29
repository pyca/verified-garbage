module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Spec.Ecdh.Generic
public import VerifiedGarbage.Proof.Framework.Mem

/-!
# A longer working space for ECDH, on any target

`vg_ecdh_<name>` proven with `n` words of working space is proven with
`n' ≥ n`: it writes only the first `n`, which the longer space begins with.
Each target's `Verified.widen` moves a proof to writable regions that extend
the ones it was proven with; what it needs of the contracts, for the
writable regions `narrowWr n` of a state (the working space's region cut to
`n` words), is here (`pre_narrow`, `post_narrow`, `pub_narrow`), from what a
target's calling convention keeps when only the writable regions change
(`Narrows`).
-/

@[expose] public section

namespace VG.Proof.Ecdh

open VG

variable {M : ISA}

/-- What the calling convention `A` keeps of a state that `W s r w` permits
to read `r` and write `w` instead of what it did (`R s` are the regions `s`
permits reading, as the state holds them): everything it reads but the
writable regions, which are `w`, and what it requires of the entry state, if
`w` is no more than it was. -/
structure Narrows (A : Abi M) (W : M.State → List Region → List Region → M.State)
    (R : M.State → List Region) : Prop where
  rd : ∀ s w, A.rd (W s (R s) w) = A.rd s
  wr : ∀ s r w, A.wr (W s r w) = w
  mem : ∀ s r w, A.mem (W s r w) = A.mem s
  ret : ∀ s r w, A.ret (W s r w) = A.ret s
  args : ∀ ws f, A.args ws = some f → ∀ s r w, f (W s r w) = f s
  len : ∀ ws f, A.args ws = some f → ∀ s, (f s).length = ws.length
  argArea : ∀ ws s r w, A.argArea ws (W s r w) = A.argArea ws s
  reserved : ∀ n s r w, A.reserved n (W s r w) = A.reserved n s
  wf : ∀ ws n s w, List.Forall₂ Region.Prefix w (A.wr s) → A.wf ws n s → A.wf ws n (W s (R s) w)
  pub : ∀ s₁ s₂ r₁ w₁ r₂ w₂, A.pub s₁ s₂ → A.pub (W s₁ r₁ w₁) (W s₂ r₂ w₂)
  sym : ∀ f, A.sym = some f → ∀ s r w, f (W s r w) = f s

/-- A buffer of a contract (a region, and whether it is writable) that is the
start of another. -/
def Shr (a b : Region × Bool) : Prop := a.2 = b.2 ∧ a.1.base = b.1.base ∧ a.1.len ≤ b.1.len

theorem Shr.refl (a : Region × Bool) : Shr a a := ⟨rfl, rfl, Nat.le_refl _⟩

theorem Shr.sub {a b : Region × Bool} (h : Shr a b) : Region.Sub a.1 b.1 := by
  obtain ⟨⟨ba, la⟩, _⟩ := a
  obtain ⟨⟨bb, lb⟩, _⟩ := b
  obtain ⟨-, hb, hl⟩ := h
  dsimp only at hb hl
  subst hb
  exact Region.sub_prefix hl

theorem forall₂_shr_refl : ∀ l : List (Region × Bool), List.Forall₂ Shr l l
  | [] => .nil
  | a :: l => .cons (Shr.refl a) (forall₂_shr_refl l)

theorem forall₂_prefix_refl : ∀ l : List Region, List.Forall₂ Region.Prefix l l
  | [] => .nil
  | _ :: l => .cons ⟨rfl, Nat.le_refl _⟩ (forall₂_prefix_refl l)

theorem exists_of_forall₂ {α β : Type} {R : α → β → Prop} :
    ∀ {l' : List α} {l : List β}, List.Forall₂ R l' l → ∀ {x'}, x' ∈ l' → ∃ x ∈ l, R x' x
  | _, _, .nil, _, hx => absurd hx List.not_mem_nil
  | _, _, .cons (b := b) h hl, _, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, List.mem_cons_self .., h⟩
    · obtain ⟨x, hx, hr⟩ := exists_of_forall₂ hl hx
      exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

theorem pairwise_of_shr :
    ∀ {l' l : List (Region × Bool)}, List.Forall₂ Shr l' l →
      l.Pairwise (fun a b => (a.2 || b.2) = true → a.1.Disjoint b.1) →
      l'.Pairwise (fun a b => (a.2 || b.2) = true → a.1.Disjoint b.1)
  | _, _, .nil, _ => .nil
  | _, _, .cons h hl, hp => by
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun b' hb' hw => ?_, pairwise_of_shr hl hp.2⟩
    obtain ⟨b, hb, hr⟩ := exists_of_forall₂ hl hb'
    rw [h.1, hr.1] at hw
    exact ((hp.1 b hb hw).sub_left h.sub).sub_right hr.sub

/-- What a calling convention keeps, it keeps for code that reads tables of
constants. -/
theorem Narrows.withConsts {A : Abi M} {W : M.State → List Region → List Region → M.State}
    {R : M.State → List Region} (hN : Narrows A W R) (cs : List (String × List (BitVec 64))) :
    Narrows (A.withConsts cs) W R := by
  unfold Abi.withConsts
  split
  · exact hN
  · exact hN
  rename_i f hf _
  refine ⟨fun s w => by simp only [hN.rd], hN.wr, hN.mem, hN.ret, hN.args, hN.len, hN.argArea, hN.reserved, ?_, ?_,
    ?_⟩
  · intro ws n s w hp h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [hN.rd, hN.mem, hN.sym f hf, hN.wr, hN.reserved]
    refine ⟨hN.wf ws n s w hp h1, h2, h3, fun t ht => ⟨(h4 t ht).1, fun r hr => ?_, (h4 t ht).2.2⟩, h5⟩
    obtain ⟨r', hr', hp'⟩ := exists_of_forall₂ hp hr
    obtain ⟨b, l⟩ := r
    obtain ⟨b', l'⟩ := r'
    obtain ⟨hb, hl⟩ := hp'
    dsimp only at hb hl
    subst hb
    exact ((h4 t ht).2.1 _ hr').sub_right (Region.sub_prefix hl)
  · intro s₁ s₂ r₁ w₁ r₂ w₂ h
    simp only [hN.sym f hf]
    exact ⟨hN.pub _ _ _ _ _ _ h.1, h.2⟩
  · intro g hg s r w
    exact hN.sym g hg s r w

/-- The writable regions of ECDH's contract with the working space, the
second, cut to `n` words. -/
def narrowWr (n : Nat) : List Region → List Region
  | o :: r :: rest => o :: ⟨r.base, n * 8⟩ :: rest
  | l => l


variable {A : Abi M} {W : M.State → List Region → List Region → M.State} {R : M.State → List Region} {I : Spec.EcKey.Instance} {stack n n' : Nat}

theorem words_eq (n n' : Nat) (pb : Nat) :
    (Spec.Ecdh.Instance.exchangeSig I n).words pb = (Spec.Ecdh.Instance.exchangeSig I n').words pb := rfl

/-- A list of the arguments' four words. -/
theorem quad {l : List (BitVec 64)} {ws : List Nat}
    (h : l.length = ws.length) (hw : ws.length = 4 := by simp [Spec.Ecdh.Instance.exchangeSig, Sig.words, Param.words]) :
    ∃ v0 v1 v2 v3, l = [v0, v1, v2, v3] := by
  rw [hw] at h
  match_len l, h with
  | [v0, v1, v2, v3], _ => exact ⟨v0, v1, v2, v3, rfl⟩

theorem pre_narrow (hN : Narrows A W R) (hn : n ≤ n') {s : M.State}
    (hs : (Spec.Ecdh.Instance.exchangeContract I A stack n').pre s) :
    List.Forall₂ Region.Prefix (narrowWr n (A.wr s)) (A.wr s) ∧
      (Spec.Ecdh.Instance.exchangeContract I A stack n).pre (W s (R s) (narrowWr n (A.wr s))) := by
  simp only [Spec.Ecdh.Instance.exchangeContract, Sig.contract] at hs ⊢
  rw [words_eq n n']
  split at hs
  · exact hs.elim
  rename_i f hf
  have hl := hN.len _ _ hf s
  simp only [Spec.Ecdh.Instance.exchangeSig, Sig.words, List.flatMap_cons, List.flatMap_nil, Param.words,
    List.cons_append, List.nil_append, List.append_nil, List.length_map, List.length_cons, List.length_nil] at hl
  obtain ⟨v0, v1, v2, v3, e⟩ : ∃ v0 v1 v2 v3, f s = [v0, v1, v2, v3] := by
    match f s, hl with
    | [v0, v1, v2, v3], _ => exact ⟨v0, v1, v2, v3, rfl⟩
  generalize List.map (fun x => ArgWord.bits A.ptrBits x) ((Spec.Ecdh.Instance.exchangeSig I n').words A.ptrBits) = ws
    at hf hs ⊢
  simp only [hN.rd, hN.wr, hN.mem, hN.argArea, hN.reserved, hN.args _ _ hf, e] at hs ⊢
  generalize A.argArea ws s = L at hs ⊢
  simp only [Spec.Ecdh.Instance.exchangeSig, Sig.bufs, Sig.lists, List.map_nil, List.append_nil, Elem.size,
    Bool.and_true, List.map_id', List.cons_append, List.nil_append, List.filter_cons, Bool.not_true, Bool.not_false,
    List.map_cons, Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at hs ⊢
  obtain ⟨hwf, hrd, hwr, hpw, hres, hbd, hpre⟩ := hs
  have hP : List.Forall₂ Region.Prefix (narrowWr n (A.wr s)) (A.wr s) := by
    rw [hwr]
    exact .cons ⟨rfl, Nat.le_refl _⟩ (.cons ⟨rfl, Nat.mul_le_mul_right 8 hn⟩ (forall₂_prefix_refl _))
  have hS : List.Forall₂ Shr
      (({ base := v0, len := I.curve.len }, true) :: ({ base := v1, len := I.curve.len }, false) ::
        ({ base := v2, len := 2 * I.curve.len + 1 }, false) :: ({ base := v3, len := n * 8 }, true) :: L)
      (({ base := v0, len := I.curve.len }, true) :: ({ base := v1, len := I.curve.len }, false) ::
        ({ base := v2, len := 2 * I.curve.len + 1 }, false) :: ({ base := v3, len := n' * 8 }, true) :: L) :=
    .cons (Shr.refl _) (.cons (Shr.refl _) (.cons (Shr.refl _)
      (.cons ⟨rfl, rfl, Nat.mul_le_mul_right 8 hn⟩ (forall₂_shr_refl L))))
  refine ⟨hP, hN.wf _ _ _ _ hP hwf, hrd, by rw [hwr]; rfl, pairwise_of_shr hS hpw, fun r hr a ha => ?_,
    fun a ha => ?_, hpre⟩
  · obtain ⟨b, hb, hab⟩ := exists_of_forall₂ hS ha
    exact (hres r hr b hb).sub_right hab.sub
  · have hS4 : List.Forall₂ Shr
        [({ base := v0, len := I.curve.len }, true), ({ base := v1, len := I.curve.len }, false),
          ({ base := v2, len := 2 * I.curve.len + 1 }, false), ({ base := v3, len := n * 8 }, true)]
        [({ base := v0, len := I.curve.len }, true), ({ base := v1, len := I.curve.len }, false),
          ({ base := v2, len := 2 * I.curve.len + 1 }, false), ({ base := v3, len := n' * 8 }, true)] :=
      .cons (Shr.refl _) (.cons (Shr.refl _) (.cons (Shr.refl _) (.cons ⟨rfl, rfl, Nat.mul_le_mul_right 8 hn⟩ .nil)))
    obtain ⟨b, hb, -, hbb, hbl⟩ := exists_of_forall₂ hS4 ha
    have := hbd b hb
    rw [hbb]
    omega

theorem post_narrow (hN : Narrows A W R) {s s' : M.State} {r w : List Region}
    (h : (Spec.Ecdh.Instance.exchangeContract I A stack n).post (W s r w) (W s' r w)) :
    (Spec.Ecdh.Instance.exchangeContract I A stack n').post s s' := by
  simp only [Spec.Ecdh.Instance.exchangeContract, Sig.contract] at h ⊢
  split
  · rename_i hf
    rw [show A.args (List.map (fun x => ArgWord.bits A.ptrBits x)
      ((Spec.Ecdh.Instance.exchangeSig I n).words A.ptrBits)) = none from hf] at h
    exact h
  rename_i f hf
  rw [show A.args (List.map (fun x => ArgWord.bits A.ptrBits x)
    ((Spec.Ecdh.Instance.exchangeSig I n).words A.ptrBits)) = some f from hf] at h
  simp only [hN.args _ _ hf, hN.mem, hN.ret] at h
  exact h

theorem pub_narrow (hN : Narrows A W R) {s₁ s₂ : M.State} {r₁ w₁ r₂ w₂ : List Region}
    (h : (Spec.Ecdh.Instance.exchangeContract I A stack n').pub s₁ s₂) :
    (Spec.Ecdh.Instance.exchangeContract I A stack n).pub (W s₁ r₁ w₁) (W s₂ r₂ w₂) := by
  simp only [Spec.Ecdh.Instance.exchangeContract, Sig.contract] at h ⊢
  split at h
  · exact h.elim
  rename_i f hf
  rw [show A.args (List.map (fun x => ArgWord.bits A.ptrBits x)
    ((Spec.Ecdh.Instance.exchangeSig I n).words A.ptrBits)) = some f from hf]
  simp only [hN.args _ _ hf, hN.mem]
  refine ⟨⟨hN.pub _ _ _ _ _ _ h.1.1, h.1.2⟩, ?_⟩
  have h2 := h.2
  have e₁ := quad (hN.len _ _ hf s₁)
  have e₂ := quad (hN.len _ _ hf s₂)
  simp only [Spec.Ecdh.Instance.exchangeSig, Sig.words, List.flatMap_cons, List.flatMap_nil, Param.words,
    Param.pubs, List.cons_append, List.nil_append, List.append_nil] at e₁ e₂ h2 ⊢
  obtain ⟨_, _, _, _, e₁⟩ := e₁
  obtain ⟨_, _, _, _, e₂⟩ := e₂
  rw [e₁, e₂] at h2 ⊢
  simp only [Sig.descs] at h2 ⊢
  exact h2

end VG.Proof.Ecdh
