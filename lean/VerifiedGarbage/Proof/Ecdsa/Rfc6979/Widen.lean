module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Table
public import VerifiedGarbage.Proof.Ecdh.Widen

/-!
# A longer working space for deterministic ECDSA, on any target

`vg_ecdsa_<curve>_sign` proven with 8 KiB of working space (`cut T`) is proven
with the working space of its curve `T`, if that is at least as long
(`WordsOk`): it writes only the first 8 KiB, which the longer space begins
with. What each target's `Verified.widen` needs of the contracts is here
(`pre_narrow`, `post_narrow`, `pub_narrow`), from what the target's calling
convention keeps when only the writable regions change
(`Proof.Ecdh.Narrows`), with its tables of functions
(`Narrows.withTables`) and functions of public address (`Narrows.withFns`).
-/

@[expose] public section

namespace VG.Proof.Ecdh

open VG

variable {M : ISA} {A : Abi M} {W : M.State → List Region → List Region → M.State} {R : M.State → List Region}

/-- What a calling convention keeps, it keeps for code that calls functions
of public address, which do not move when the regions change. -/
theorem Narrows.withFns (hN : Narrows A W R) (hfn : ∀ s r w f, M.fnAddr (W s r w) f = M.fnAddr s f)
    (fns : List String) : Narrows (A.withFns fns) W R := by
  unfold Abi.withFns
  split
  · exact hN
  exact ⟨hN.rd, hN.wr, hN.mem, hN.ret, hN.args, hN.len, hN.argArea, hN.reserved, hN.wf,
    fun s₁ s₂ r₁ w₁ r₂ w₂ h => ⟨hN.pub _ _ _ _ _ _ h.1, fun f hf => by rw [hfn, hfn]; exact h.2 f hf⟩, hN.sym⟩

/-- What a calling convention keeps, it keeps for code that takes tables of
functions. -/
theorem Narrows.withTables (hN : Narrows A W R) (hfn : ∀ s r w f, M.fnAddr (W s r w) f = M.fnAddr s f)
    (sig : Sig) (ts : List (String × List FnTable)) : Narrows (A.withTables sig ts) W R := by
  have hw : ∀ s r w T, FnTable.words M (W s r w) T = FnTable.words M s T := fun s r w T => by
    simp only [FnTable.words, show M.fnAddr (W s r w) = M.fnAddr s from funext (hfn s r w)]
  unfold Abi.withTables
  split
  · exact hN
  refine ⟨hN.rd, hN.wr, hN.mem, hN.ret, hN.args, hN.len, hN.argArea, hN.reserved, ?_, ?_, hN.sym⟩
  · intro ws n s w hp h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨hN.wf ws n s w hp h1, ?_, by simpa only [hfn] using h3⟩
    split at h2
    · exact h2
    rename_i f hf
    simp only [hN.args _ _ hf, hN.mem, hw]
    exact h2
  · intro s₁ s₂ r₁ w₁ r₂ w₂ h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨hN.pub _ _ _ _ _ _ h1, by simpa only [hfn] using h2, ?_⟩
    split at h3
    · exact h3
    rename_i f hf
    simp only [hN.args _ _ hf, hN.mem, hw]
    exact h3

end VG.Proof.Ecdh

namespace VG.Proof.Ecdsa.Rfc6979

open VG VG.Proof.Ecdh VG.Spec.Ecdsa.Rfc6979

/-- `T` with the working space its implementations are proven with: `n` words, 8 KiB unless said. -/
def cut (T : TableInstance) (n : Nat := 1024) : TableInstance := { T with scratchWords := n }

/-- The working spaces the implementations' proofs are moved to: at least the
`n` words they are proven with (8 KiB unless said), and no more than fits the states that meet the
contracts. By `rfl` for a curve. -/
abbrev WordsOk (T : TableInstance) (n : Nat := 1024) : Prop :=
  (Nat.ble n T.scratchWords && Nat.ble T.scratchWords 3072) = true

theorem WordsOk.le {T : TableInstance} {n : Nat} (h : WordsOk T n) : n ≤ T.scratchWords ∧ T.scratchWords ≤ 3072 := by
  simpa only [Bool.and_eq_true, Nat.ble_eq] using h

variable {M : ISA} {A : Abi M} {W : M.State → List Region → List Region → M.State} {R : M.State → List Region}
  {T : TableInstance} {n stack : Nat}

theorem withTables_cut (A : Abi M) (T : TableInstance) {n : Nat} (ts : List (String × List FnTable)) :
    A.withTables (cut T n).signSig ts = A.withTables T.signSig ts := by
  cases ts <;> rfl

/-- A list of the arguments' six words. -/
theorem sext {l : List (BitVec 64)} (h : l.length = 6) :
    ∃ v0 v1 v2 v3 v4 v5, l = [v0, v1, v2, v3, v4, v5] := by
  match_len l, h with
  | [v0, v1, v2, v3, v4, v5], _ => exact ⟨v0, v1, v2, v3, v4, v5, rfl⟩

theorem pre_narrow (hN : Narrows A W R) (hsw : WordsOk T n) {s : M.State} (hs : (T.signContract A stack).pre s) :
    List.Forall₂ Region.Prefix (narrowWr n (A.wr s)) (A.wr s) ∧
      ((cut T n).signContract A stack).pre (W s (R s) (narrowWr n (A.wr s))) := by
  have hn := hsw.le.1
  simp only [TableInstance.signContract, Sig.contract] at hs ⊢
  rw [show List.map (fun x => ArgWord.bits A.ptrBits x) ((cut T n).signSig.words A.ptrBits) =
    List.map (fun x => ArgWord.bits A.ptrBits x) (T.signSig.words A.ptrBits) from rfl]
  split at hs
  · exact hs.elim
  rename_i f hf
  have hl := hN.len _ _ hf s
  simp only [TableInstance.signSig, Spec.HmacTable.param, Sig.words, List.flatMap_cons, List.flatMap_nil, Param.words,
    List.cons_append, List.nil_append, List.append_nil, List.length_map, List.length_cons, List.length_nil] at hl
  obtain ⟨v0, v1, v2, v3, v4, v5, e⟩ := sext hl
  generalize List.map (fun x => ArgWord.bits A.ptrBits x) (T.signSig.words A.ptrBits) = ws at hf hs ⊢
  simp only [hN.rd, hN.wr, hN.mem, hN.argArea, hN.reserved, hN.args _ _ hf, e] at hs ⊢
  generalize A.argArea ws s = L at hs ⊢
  simp only [TableInstance.signSig, Spec.HmacTable.param, cut, Sig.bufs, Sig.lists, List.map_nil, Elem.size,
    Bool.and_true, List.map_id', List.cons_append, List.nil_append, List.filter_cons, Bool.not_true, Bool.not_false,
    List.map_cons, Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at hs ⊢
  obtain ⟨hwf, hrd, hwr, hpw, hres, hbd, hpre⟩ := hs
  have hP : List.Forall₂ Region.Prefix (narrowWr n (A.wr s)) (A.wr s) := by
    rw [hwr]
    exact .cons ⟨rfl, Nat.le_refl _⟩ (.cons ⟨rfl, Nat.mul_le_mul_right 8 hn⟩ (forall₂_prefix_refl _))
  have hS := fun L => List.Forall₂.cons (Shr.refl (⟨v0, 2 * T.ecdsa.curve.len⟩, true))
    (.cons (Shr.refl (⟨v1, T.ecdsa.curve.len⟩, false)) (.cons (Shr.refl (⟨v2, v3.toNat⟩, false))
      (.cons (R := Shr) (a := (⟨v4, n * 8⟩, true)) (b := (⟨v4, T.scratchWords * 8⟩, true))
        ⟨rfl, rfl, Nat.mul_le_mul_right 8 hn⟩ (forall₂_shr_refl L))))
  refine ⟨hP, hN.wf _ _ _ _ hP hwf, hrd, by rw [hwr]; rfl, pairwise_of_shr (hS _) hpw, fun r hr a ha => ?_,
    fun a ha => ?_, hpre⟩
  · obtain ⟨b, hb, hab⟩ := exists_of_forall₂ (hS _) ha
    exact (hres r hr b hb).sub_right hab.sub
  · obtain ⟨b, hb, -, hbb, hbl⟩ := exists_of_forall₂ (hS _) ha
    have := hbd b hb
    rw [hbb]
    omega

theorem post_narrow (hN : Narrows A W R) {s s' : M.State} {r w : List Region}
    (h : ((cut T n).signContract A stack).post (W s r w) (W s' r w)) : (T.signContract A stack).post s s' := by
  simp only [TableInstance.signContract, Sig.contract] at h ⊢
  split
  · rename_i hf
    rw [show A.args (List.map (fun x => ArgWord.bits A.ptrBits x) ((cut T n).signSig.words A.ptrBits)) = none from hf] at h
    exact h
  rename_i f hf
  rw [show A.args (List.map (fun x => ArgWord.bits A.ptrBits x) ((cut T n).signSig.words A.ptrBits)) =
    some f from hf] at h
  simp only [hN.args _ _ hf, hN.mem, hN.ret] at h
  exact h

theorem pub_narrow (hN : Narrows A W R) {s₁ s₂ : M.State} {r₁ w₁ r₂ w₂ : List Region}
    (h : (T.signContract A stack).pub s₁ s₂) : ((cut T n).signContract A stack).pub (W s₁ r₁ w₁) (W s₂ r₂ w₂) := by
  simp only [TableInstance.signContract, Sig.contract] at h ⊢
  split at h
  · exact h.elim
  rename_i f hf
  rw [show A.args (List.map (fun x => ArgWord.bits A.ptrBits x) ((cut T n).signSig.words A.ptrBits)) =
    some f from hf]
  simp only [hN.args _ _ hf, hN.mem]
  refine ⟨⟨hN.pub _ _ _ _ _ _ h.1.1, h.1.2⟩, h.2.1, ?_⟩
  have h2 := h.2.2
  have e₁ := hN.len _ _ hf s₁
  simp only [TableInstance.signSig, Spec.HmacTable.param, Sig.words, List.flatMap_cons, List.flatMap_nil, Param.words,
    List.cons_append, List.nil_append, List.append_nil, List.length_map, List.length_cons, List.length_nil] at e₁
  obtain ⟨_, _, _, _, _, _, e₁⟩ := sext e₁
  rw [e₁] at h2 ⊢
  exact h2

end VG.Proof.Ecdsa.Rfc6979
