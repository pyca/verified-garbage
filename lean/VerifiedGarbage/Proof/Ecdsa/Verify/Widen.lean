module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.Proof.Ecdh.Widen

/-!
# A longer working space for ECDSA verification, on any target

`vg_ecdsa_<name>_verify` proven with `n` words of working space is proven with
`n' ≥ n`: it writes only the first `n`, which the longer space begins with.
What each target's `Verified.widen` needs of the contracts, for the writable
regions `narrowWr n` of a state (the working space's region cut to `n`
words), is here (`pre_narrow`, `post_narrow`, `pub_narrow`), from what the
target's calling convention keeps when only the writable regions change
(`Proof.Ecdh.Narrows`), as for ECDH (`Proof/Ecdh/Widen.lean`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify

open VG VG.Proof.Ecdh

variable {M : ISA}

/-- The writable regions of verification's contract, the working space
first, with it cut to `n` words. -/
def narrowWr (n : Nat) : List Region → List Region
  | r :: rest => ⟨r.base, n * 8⟩ :: rest
  | l => l

variable {A : Abi M} {W : M.State → List Region → List Region → M.State} {R : M.State → List Region}
  {I : Spec.Ecdsa.Instance} {stack n n' : Nat}

theorem words_eq (n n' : Nat) (pb : Nat) :
    (Spec.Ecdsa.Instance.verifyHashSig I n).words pb = (Spec.Ecdsa.Instance.verifyHashSig I n').words pb := rfl

/-- A list of the arguments' five words. -/
theorem quint {l : List (BitVec 64)} (h : l.length = 5) : ∃ v0 v1 v2 v3 v4, l = [v0, v1, v2, v3, v4] := by
  match_len l, h with
  | [v0, v1, v2, v3, v4], _ => exact ⟨v0, v1, v2, v3, v4, rfl⟩

theorem pre_narrow (hN : Narrows A W R) (hn : n ≤ n') {s : M.State}
    (hs : (Spec.Ecdsa.Instance.verifyHashContract I A stack n').pre s) :
    List.Forall₂ Region.Prefix (narrowWr n (A.wr s)) (A.wr s) ∧
      (Spec.Ecdsa.Instance.verifyHashContract I A stack n).pre (W s (R s) (narrowWr n (A.wr s))) := by
  simp only [Spec.Ecdsa.Instance.verifyHashContract, Sig.contract] at hs ⊢
  rw [words_eq n n']
  split at hs
  · exact hs.elim
  rename_i f hf
  have hl := hN.len _ _ hf s
  simp only [Spec.Ecdsa.Instance.verifyHashSig, Sig.words, List.flatMap_cons, List.flatMap_nil, Param.words,
    List.cons_append, List.nil_append, List.append_nil, List.length_map, List.length_cons, List.length_nil] at hl
  obtain ⟨v0, v1, v2, v3, v4, e⟩ := quint hl
  generalize List.map (fun x => ArgWord.bits A.ptrBits x) ((Spec.Ecdsa.Instance.verifyHashSig I n').words A.ptrBits) = ws
    at hf hs ⊢
  simp only [hN.rd, hN.wr, hN.mem, hN.argArea, hN.reserved, hN.args _ _ hf, e] at hs ⊢
  generalize A.argArea ws s = L at hs ⊢
  simp only [Spec.Ecdsa.Instance.verifyHashSig, Sig.bufs, Sig.lists, List.map_nil, List.append_nil, Elem.size,
    Bool.and_true, List.map_id', List.cons_append, List.nil_append, List.filter_cons, Bool.not_true, Bool.not_false,
    List.map_cons, Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at hs ⊢
  obtain ⟨hwf, hrd, hwr, hpw, hres, hbd, hpre⟩ := hs
  have hP : List.Forall₂ Region.Prefix (narrowWr n (A.wr s)) (A.wr s) := by
    rw [hwr]
    exact .cons ⟨rfl, Nat.mul_le_mul_right 8 hn⟩ (forall₂_prefix_refl _)
  have hS : List.Forall₂ Shr
      (({ base := v0, len := 2 * I.curve.len + 1 }, false) :: ({ base := v1, len := v2.toNat }, false) ::
        ({ base := v3, len := 2 * I.curve.len }, false) :: ({ base := v4, len := n * 8 }, true) :: L)
      (({ base := v0, len := 2 * I.curve.len + 1 }, false) :: ({ base := v1, len := v2.toNat }, false) ::
        ({ base := v3, len := 2 * I.curve.len }, false) :: ({ base := v4, len := n' * 8 }, true) :: L) :=
    .cons (Shr.refl _) (.cons (Shr.refl _) (.cons (Shr.refl _)
      (.cons ⟨rfl, rfl, Nat.mul_le_mul_right 8 hn⟩ (forall₂_shr_refl L))))
  refine ⟨hP, hN.wf _ _ _ _ hP hwf, hrd, by rw [hwr]; rfl, pairwise_of_shr hS hpw, fun r hr a ha => ?_,
    fun a ha => ?_, hpre⟩
  · obtain ⟨b, hb, hab⟩ := exists_of_forall₂ hS ha
    exact (hres r hr b hb).sub_right hab.sub
  · have hS4 : List.Forall₂ Shr
        [({ base := v0, len := 2 * I.curve.len + 1 }, false), ({ base := v1, len := v2.toNat }, false),
          ({ base := v3, len := 2 * I.curve.len }, false), ({ base := v4, len := n * 8 }, true)]
        [({ base := v0, len := 2 * I.curve.len + 1 }, false), ({ base := v1, len := v2.toNat }, false),
          ({ base := v3, len := 2 * I.curve.len }, false), ({ base := v4, len := n' * 8 }, true)] :=
      .cons (Shr.refl _) (.cons (Shr.refl _) (.cons (Shr.refl _) (.cons ⟨rfl, rfl, Nat.mul_le_mul_right 8 hn⟩ .nil)))
    obtain ⟨b, hb, -, hbb, hbl⟩ := exists_of_forall₂ hS4 ha
    have := hbd b hb
    rw [hbb]
    omega

/-- What the calling convention with tables of constants requires of a state
holds with other writable regions, apart from the tables, if what the
calling convention without them requires does not depend on the regions. -/
theorem wf_withConsts (hN : Narrows A W R) (hwf0 : ∀ ws k s w, A.wf ws k s → A.wf ws k (W s (R s) w))
    (cs : List (String × List (BitVec 64))) {ws : List Nat} {k : Nat} {s : M.State} {w : List Region}
    (hd : ∀ f, A.sym = some f → ∀ t ∈ Abi.constRegions (f s) cs, ∀ r ∈ w, t.Disjoint r)
    (h : (A.withConsts cs).wf ws k s) : (A.withConsts cs).wf ws k (W s (R s) w) := by
  unfold Abi.withConsts at h ⊢
  split at h
  · exact hwf0 _ _ _ _ h
  · exact hwf0 _ _ _ _ h
  rename_i f hf _
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [hN.rd, hN.mem, hN.sym f hf, hN.wr, hN.reserved]
  exact ⟨hwf0 _ _ _ _ h1, h2, h3, fun t ht => ⟨(h4 t ht).1, fun r hr => hd f hf t ht r hr, (h4 t ht).2.2⟩, h5⟩

/-- The writable regions of verification's contract, the working space
first, with it `n'` words long. -/
def widenWr (n' : Nat) : List Region → List Region := narrowWr n'

/-- A state that meets the contract with `n` words of working space meets it
with `n'`, if the longer space overlaps none of the state's other regions
and does not wrap around: what a target's witness of the longer contract
(`Verified.widen`'s `hsat`) is made from. -/
theorem pre_widen (hN : Narrows A W R)
    {s : M.State} (hwf : ∀ ws k, A.wf ws k s → A.wf ws k (W s (R s) (widenWr n' (A.wr s))))
    (hs : (Spec.Ecdsa.Instance.verifyHashContract I A stack n).pre s)
    (hsep : ∀ b ∈ (A.wr s).head?, ∀ r ∈ A.rd s ++ (A.wr s).tail ++ A.reserved stack s,
      Region.Disjoint ⟨b.base, n' * 8⟩ r)
    (hfit : ∀ b ∈ (A.wr s).head?, b.base.toNat + n' * 8 ≤ 2 ^ A.ptrBits) :
    (Spec.Ecdsa.Instance.verifyHashContract I A stack n').pre (W s (R s) (widenWr n' (A.wr s))) := by
  simp only [Spec.Ecdsa.Instance.verifyHashContract, Sig.contract] at hs ⊢
  rw [words_eq n' n]
  split at hs
  · exact hs.elim
  rename_i f hf
  have hl := hN.len _ _ hf s
  simp only [Spec.Ecdsa.Instance.verifyHashSig, Sig.words, List.flatMap_cons, List.flatMap_nil, Param.words,
    List.cons_append, List.nil_append, List.append_nil, List.length_map, List.length_cons, List.length_nil] at hl
  obtain ⟨v0, v1, v2, v3, v4, e⟩ := quint hl
  generalize List.map (fun x => ArgWord.bits A.ptrBits x) ((Spec.Ecdsa.Instance.verifyHashSig I n).words A.ptrBits) = ws
    at hf hs ⊢
  simp only [hN.rd, hN.wr, hN.mem, hN.argArea, hN.reserved, hN.args _ _ hf, e] at hs hsep hfit ⊢
  generalize A.argArea ws s = L at hs ⊢
  simp only [Spec.Ecdsa.Instance.verifyHashSig, Sig.bufs, Sig.lists, List.map_nil, List.append_nil, Elem.size,
    Bool.and_true, List.map_id', List.cons_append, List.nil_append, List.filter_cons, Bool.not_true, Bool.not_false,
    List.map_cons, Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at hs ⊢
  obtain ⟨hwf0, hrd, hwr, hpw, hres, hbd, hpre⟩ := hs
  rw [hwr] at hsep hfit
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', List.tail_cons] at hsep hfit
  have dS : ∀ b ∈ ({ base := v0, len := 2 * I.curve.len + 1 }, false) :: ({ base := v1, len := v2.toNat }, false) ::
      ({ base := v3, len := 2 * I.curve.len }, false) :: L,
      Region.Disjoint ⟨v4, n' * 8⟩ b.1 := by
    intro b hb
    apply hsep
    simp only [List.mem_append, List.mem_map, List.mem_filter]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl (.inl (by rw [hrd]; exact List.mem_cons_self ..))
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl (.inl (by rw [hrd]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl (.inl (by rw [hrd]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    cases e2 : b.2
    · refine .inl (.inl ?_)
      rw [hrd]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, by rw [e2]; rfl⟩, rfl⟩)))
    · exact .inl (.inr ⟨b, ⟨hb, e2⟩, rfl⟩)
  refine ⟨hwf _ _ hwf0, hrd, by rw [hwr]; rfl, ?_, fun r hr a ha => ?_, fun a ha => ?_, hpre⟩
  · simp only [List.pairwise_cons] at hpw ⊢
    obtain ⟨p0, p1, p2, -, pL⟩ := hpw
    have keep : ∀ b, b ∈ ({ base := v1, len := v2.toNat }, false) :: ({ base := v3, len := 2 * I.curve.len }, false) ::
        ({ base := v4, len := n' * 8 }, true) :: L →
        b = ({ base := v4, len := n' * 8 }, true) ∨
          b ∈ ({ base := v1, len := v2.toNat }, false) :: ({ base := v3, len := 2 * I.curve.len }, false) ::
            ({ base := v4, len := n * 8 }, true) :: L := by
      intro b hb
      simp only [List.mem_cons] at hb ⊢
      rcases hb with h | h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inl h
      · exact .inr (.inr (.inr (.inr h)))
    refine ⟨fun b hb hw => ?_, fun b hb hw => ?_, fun b hb hw => ?_, fun b hb _ => dS b (by simp [hb]), pL⟩
    · rcases keep b hb with rfl | hb
      · exact (dS _ (List.mem_cons_self ..)).symm
      · exact p0 b hb hw
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · exact p1 _ (List.mem_cons_self ..) hw
      · exact (dS _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).symm
      · exact p1 b (by simp [hb]) hw
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact (dS _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).symm
      · exact p2 b (by simp [hb]) hw
  · simp only [List.mem_cons] at ha
    rcases ha with rfl | rfl | rfl | rfl | ha
    · exact hres r hr _ (by simp)
    · exact hres r hr _ (by simp)
    · exact hres r hr _ (by simp)
    · exact (hsep r (List.mem_append_right _ hr)).symm
    · exact hres r hr a (by simp [ha])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hbd _ (by simp)
    · exact hbd _ (by simp)
    · exact hbd _ (by simp)
    · exact hfit

theorem post_narrow (hN : Narrows A W R) {s s' : M.State} {r w : List Region}
    (h : (Spec.Ecdsa.Instance.verifyHashContract I A stack n).post (W s r w) (W s' r w)) :
    (Spec.Ecdsa.Instance.verifyHashContract I A stack n').post s s' := by
  simp only [Spec.Ecdsa.Instance.verifyHashContract, Sig.contract] at h ⊢
  split
  · rename_i hf
    rw [show A.args (List.map (fun x => ArgWord.bits A.ptrBits x)
      ((Spec.Ecdsa.Instance.verifyHashSig I n).words A.ptrBits)) = none from hf] at h
    exact h
  rename_i f hf
  rw [show A.args (List.map (fun x => ArgWord.bits A.ptrBits x)
    ((Spec.Ecdsa.Instance.verifyHashSig I n).words A.ptrBits)) = some f from hf] at h
  simp only [hN.args _ _ hf, hN.mem, hN.ret] at h
  exact h

theorem pub_narrow (hN : Narrows A W R) {s₁ s₂ : M.State} {r₁ w₁ r₂ w₂ : List Region}
    (h : (Spec.Ecdsa.Instance.verifyHashContract I A stack n').pub s₁ s₂) :
    (Spec.Ecdsa.Instance.verifyHashContract I A stack n).pub (W s₁ r₁ w₁) (W s₂ r₂ w₂) := by
  simp only [Spec.Ecdsa.Instance.verifyHashContract, Sig.contract] at h ⊢
  split at h
  · exact h.elim
  rename_i f hf
  rw [show A.args (List.map (fun x => ArgWord.bits A.ptrBits x)
    ((Spec.Ecdsa.Instance.verifyHashSig I n).words A.ptrBits)) = some f from hf]
  simp only [hN.args _ _ hf, hN.mem]
  refine ⟨⟨hN.pub _ _ _ _ _ _ h.1.1, h.1.2⟩, ?_⟩
  have h2 := h.2
  have l₁ := hN.len _ _ hf s₁
  have l₂ := hN.len _ _ hf s₂
  simp only [Spec.Ecdsa.Instance.verifyHashSig, Sig.words, List.flatMap_cons, List.flatMap_nil, Param.words,
    List.cons_append, List.nil_append, List.append_nil, List.length_map, List.length_cons, List.length_nil] at l₁ l₂
  obtain ⟨_, _, _, _, _, e₁⟩ := quint l₁
  obtain ⟨_, _, _, _, _, e₂⟩ := quint l₂
  simp only [Spec.Ecdsa.Instance.verifyHashSig, Sig.words, List.flatMap_cons, List.flatMap_nil, Param.words,
    Param.pubs, List.cons_append, List.nil_append, List.append_nil] at h2 ⊢
  rw [e₁, e₂] at h2 ⊢
  simp only [Sig.descs] at h2 ⊢
  exact h2

end VG.Proof.Ecdsa.Verify
