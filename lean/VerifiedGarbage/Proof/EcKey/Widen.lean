module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Spec.EcKey.Generic
public import VerifiedGarbage.Proof.Ecdh.Widen

/-!
# A longer working space for public keys, on any target

`vg_ec_<name>_public_key` proven with `n` words of working space is proven
with `n' ≥ n`: it writes only the first `n`, which the longer space begins
with. What each target's `Verified.widen` needs of the contracts, for the
writable regions `Proof.Ecdh.narrowWr n` of a state (the working space's
region cut to `n` words), is here (`pre_narrow`, `post_narrow`,
`pub_narrow`), from what the target's calling convention keeps when only the
writable regions change (`Proof.Ecdh.Narrows`), as for ECDH
(`Proof/Ecdh/Widen.lean`).
-/

@[expose] public section

namespace VG.Proof.EcKey

open VG VG.Proof.Ecdh

variable {M : ISA} {A : Abi M} {W : M.State → List Region → List Region → M.State} {R : M.State → List Region}
  {I : Spec.EcKey.Instance} {stack n n' : Nat}

theorem words_eq (n n' : Nat) (pb : Nat) : (I.publicKeySig n).words pb = (I.publicKeySig n').words pb := rfl

/-- A list of the arguments' three words. -/
theorem triple {l : List (BitVec 64)} (h : l.length = 3) : ∃ v0 v1 v2, l = [v0, v1, v2] := by
  match_len l, h with
  | [v0, v1, v2], _ => exact ⟨v0, v1, v2, rfl⟩

theorem pre_narrow (hN : Narrows A W R) (hn : n ≤ n') {s : M.State}
    (hs : (I.publicKeyContract A stack n').pre s) :
    List.Forall₂ Region.Prefix (narrowWr n (A.wr s)) (A.wr s) ∧
      (I.publicKeyContract A stack n).pre (W s (R s) (narrowWr n (A.wr s))) := by
  simp only [Spec.EcKey.Instance.publicKeyContract, Sig.contract] at hs ⊢
  rw [words_eq n n']
  split at hs
  · exact hs.elim
  rename_i f hf
  have hl := hN.len _ _ hf s
  simp only [Spec.EcKey.Instance.publicKeySig, Sig.words, List.flatMap_cons, List.flatMap_nil, Param.words,
    List.cons_append, List.nil_append, List.append_nil, List.length_map, List.length_cons, List.length_nil] at hl
  obtain ⟨v0, v1, v2, e⟩ := triple hl
  generalize List.map (fun x => ArgWord.bits A.ptrBits x) ((I.publicKeySig n').words A.ptrBits) = ws at hf hs ⊢
  simp only [hN.rd, hN.wr, hN.mem, hN.argArea, hN.reserved, hN.args _ _ hf, e] at hs ⊢
  generalize A.argArea ws s = L at hs ⊢
  simp only [Spec.EcKey.Instance.publicKeySig, Sig.bufs, Sig.lists, List.map_nil, List.append_nil, Elem.size,
    Bool.and_true, List.map_id', List.cons_append, List.nil_append, List.filter_cons, Bool.not_true, Bool.not_false,
    List.map_cons, Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at hs ⊢
  obtain ⟨hwf, hrd, hwr, hpw, hres, hbd, hpre⟩ := hs
  have hP : List.Forall₂ Region.Prefix (narrowWr n (A.wr s)) (A.wr s) := by
    rw [hwr]
    exact .cons ⟨rfl, Nat.le_refl _⟩ (.cons ⟨rfl, Nat.mul_le_mul_right 8 hn⟩ (forall₂_prefix_refl _))
  have hS := fun L => List.Forall₂.cons (Shr.refl (⟨v0, 2 * I.curve.len + 1⟩, true))
    (.cons (Shr.refl (⟨v1, I.curve.len⟩, false))
      (.cons (R := Shr) (a := (⟨v2, n * 8⟩, true)) (b := (⟨v2, n' * 8⟩, true))
        ⟨rfl, rfl, Nat.mul_le_mul_right 8 hn⟩ (forall₂_shr_refl L)))
  refine ⟨hP, hN.wf _ _ _ _ hP hwf, hrd, by rw [hwr]; rfl, pairwise_of_shr (hS _) hpw, fun r hr a ha => ?_,
    fun a ha => ?_, hpre⟩
  · obtain ⟨b, hb, hab⟩ := exists_of_forall₂ (hS _) ha
    exact (hres r hr b hb).sub_right hab.sub
  · obtain ⟨b, hb, -, hbb, hbl⟩ := exists_of_forall₂ (hS _) ha
    have := hbd b hb
    rw [hbb]
    omega

theorem post_narrow (hN : Narrows A W R) {s s' : M.State} {r w : List Region}
    (h : (I.publicKeyContract A stack n).post (W s r w) (W s' r w)) :
    (I.publicKeyContract A stack n').post s s' := by
  simp only [Spec.EcKey.Instance.publicKeyContract, Sig.contract] at h ⊢
  split
  · rename_i hf
    rw [show A.args (List.map (fun x => ArgWord.bits A.ptrBits x) ((I.publicKeySig n).words A.ptrBits)) = none from hf] at h
    exact h
  rename_i f hf
  rw [show A.args (List.map (fun x => ArgWord.bits A.ptrBits x) ((I.publicKeySig n).words A.ptrBits)) =
    some f from hf] at h
  simp only [hN.args _ _ hf, hN.mem, hN.ret] at h
  exact h

theorem pub_narrow (hN : Narrows A W R) {s₁ s₂ : M.State} {r₁ w₁ r₂ w₂ : List Region}
    (h : (I.publicKeyContract A stack n').pub s₁ s₂) :
    (I.publicKeyContract A stack n).pub (W s₁ r₁ w₁) (W s₂ r₂ w₂) := by
  simp only [Spec.EcKey.Instance.publicKeyContract, Sig.contract] at h ⊢
  split at h
  · exact h.elim
  rename_i f hf
  rw [show A.args (List.map (fun x => ArgWord.bits A.ptrBits x) ((I.publicKeySig n).words A.ptrBits)) =
    some f from hf]
  simp only [hN.args _ _ hf, hN.mem]
  refine ⟨hN.pub _ _ _ _ _ _ h.1, h.2.1, ?_⟩
  have h2 := h.2.2
  have e₁ := hN.len _ _ hf s₁
  simp only [Spec.EcKey.Instance.publicKeySig, Sig.words, List.flatMap_cons, List.flatMap_nil, Param.words,
    List.cons_append, List.nil_append, List.append_nil, List.length_map, List.length_cons, List.length_nil] at e₁
  obtain ⟨_, _, _, e₁⟩ := triple e₁
  rw [e₁] at h2 ⊢
  exact h2

end VG.Proof.EcKey
