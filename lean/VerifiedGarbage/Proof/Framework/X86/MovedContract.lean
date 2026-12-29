module

public import VerifiedGarbage.Proof.Framework.X86.MoveArgs
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86.Exec

/-!
# A contract holds of a state whose stack arguments moved (x86, 32-bit)

From a state `s` that meets a contract with `n + d` bytes of stack, `σ`, with
its stack pointer `d` bytes lower, the arguments copied there (`Moved`) and the
permissions moved to the copies (`movedRd`, `movedWr`), meets it with `n`
(`contract_pre_moved`); what the contract says on return is the same of both
(`contract_post_moved`), as is what it says is public (`contract_pub_moved`).
-/

@[expose] public section

namespace VG.X86

open Scrub (ScrubAbi)

section
variable {A : Abi isa} {sig : Sig} {j : Nat} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

theorem MoveAbi.widths_eq (h : MoveAbi A sig j) :
    (sig.words A.ptrBits).map (·.bits A.ptrBits) = widths sig := by rw [h.scr.ptrBits]; rfl

theorem MoveAbi.args_eq (h : MoveAbi A sig j) : A.args (widths sig) = some (stackArgs sig) := by
  rw [h.args]; exact args_widths sig

theorem MoveAbi.args_len (h : MoveAbi A sig j) (s : State) :
    (stackArgs sig s).length = (sig.words A.ptrBits).length := by
  rw [h.scr.ptrBits]; exact stackArgs_length sig s

theorem MoveAbi.lists_eq (h : MoveAbi A sig j) (m : Mem) (vs : List (BitVec 64)) :
    Sig.lists A.ptrBits m sig.params vs = Sig.lists abi.ptrBits m sig.params vs := by rw [h.scr.ptrBits]; rfl

/-- The precondition of a contract, every argument on the stack. -/
theorem MoveAbi.pre_iff (h : MoveAbi A sig j) {n : Nat} {s : State} :
    (sig.contract A pre post wa n leak).pre s ↔
      A.wf (widths sig) n s ∧
      s.rd.take (s.rd.length - j) = ((allRegionsL sig wa s).filter (!·.2)).map (·.1) ∧
      s.wr = ((allRegionsL sig wa s).filter (·.2)).map (·.1) ∧
      (allRegionsL sig wa s).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) ∧
      (∀ r ∈ abi.reserved n s, ∀ a ∈ allRegionsL sig wa s, r.Disjoint a.1) ∧
      (∀ a ∈ bufRegions sig s, a.1.base.toNat + a.1.len ≤ 2 ^ 32) ∧
      Curry.apply (sig.words A.ptrBits) pre (stackArgs sig s) s.mem := by
  have hall : bufRegions sig s ++ (abi.argArea (widths sig) s).map (fun (r, w) => (r, w && wa)) =
      allRegionsL sig wa s := congrArg (bufRegions sig s ++ ·) (argArea_stack sig wa s)
  have hp : 2 ^ A.ptrBits = 2 ^ 32 := by rw [h.scr.ptrBits]
  simp only [Sig.contract, h.widths_eq, h.args_eq, h.lists_eq, h.scr.mem, h.scr.wr, h.scr.reserved, h.argArea,
    h.aligns, h.rd, Bool.cond_false, hp]
  rw [← hall]
  exact Iff.rfl

/-- The postcondition of a contract, every argument on the stack. -/
theorem MoveAbi.post_iff (h : MoveAbi A sig j) {n : Nat} {s s' : State} :
    (sig.contract A pre post wa n leak).post s s' ↔
      Curry.apply (sig.words A.ptrBits) post (stackArgs sig s) s.mem s'.mem
        ((s'.gpr .edx ++ s'.gpr .eax).setWidth _) := by
  simp only [Sig.contract, h.widths_eq, h.args_eq, h.scr.mem, h.scr.ret]

/-- The public data of a contract, every argument on the stack. -/
theorem MoveAbi.pub_iff (h : MoveAbi A sig j) {n : Nat} {s₁ s₂ : State} :
    (sig.contract A pre post wa n leak).pub s₁ s₂ ↔
      (A.pub s₁ s₂ ∧ leakAgree leak (stackArgs sig s₁) s₁.mem (stackArgs sig s₂) s₂.mem) ∧
      (∀ i, (sig.params.flatMap (·.2.pubs)).getD i false = true →
        ((stackArgs sig s₁).getD i 0).setWidth ((widths sig).getD i 64) =
          ((stackArgs sig s₂).getD i 0).setWidth ((widths sig).getD i 64)) ∧
      ∀ r ∈ Sig.descs A.ptrBits sig.params (stackArgs sig s₁), ∀ i < r.len,
        s₁.mem (r.base + BitVec.ofNat 64 i) = s₂.mem (r.base + BitVec.ofNat 64 i) := by
  simp only [Sig.contract]
  rw [h.widths_eq, h.args_eq]
  simp only [h.scr.mem]
  cases leak with
  | none => simp only [leakAgree, and_true]
  | some f => exact Iff.rfl

end

/-- The arguments are those of the slots. -/
theorem stackArgs_congr (sig : Sig) {s σ : State} (h : ∀ i < slots sig, arg σ i = arg s i) :
    stackArgs sig σ = stackArgs sig s := by
  unfold stackArgs
  refine List.map_congr_left fun p hp => ?_
  have hl := argSlots_lt (widths sig) 0 p hp
  have hw := widths_mem sig p.1 (List.of_mem_zip hp).1
  simp only [Nat.zero_add] at hl
  simp only [argVal]
  rcases hw with hw | hw <;> rw [hw] at hl
  · simp only [hw, show (32 : Nat) ≠ 64 by decide, ite_false]
    rw [h _ (by simp only [slots]; omega_using [hl])]
  · simp only [hw, ite_true]
    rw [h _ (by simp only [slots]; omega_using [hl]), h _ (by simp only [slots]; omega_using [hl])]

/-- `σ` is `s` with its arguments moved `d` bytes down, and its permissions with them. -/
structure MovedTo (sig : Sig) (j : Nat) (wa : Bool) (d : Nat) (s σ : State) : Prop where
  st : Moved d (slots sig) s σ
  rd : σ.rd = movedRd j (slots sig) wa d s
  wr : σ.wr = movedWr (slots sig) wa d s

section
variable {A : Abi isa} {sig : Sig} {j : Nat} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
  {n d : Nat} {s σ : State}

theorem MoveAbi.room (h : MoveAbi A sig j) (hs : (sig.contract A pre post wa n leak).pre s) :
    n ≤ (s.gpr .esp).toNat ∧ (s.gpr .esp).toNat + 4 + 4 * slots sig ≤ 2 ^ 32 :=
  abi_wf_iff.mp (h.fits (h.pre_iff.mp hs).1)

/-- The function's buffers and lists lie outside the stack that it may use. -/
theorem MoveAbi.out (h : MoveAbi A sig j) (hs : (sig.contract A pre post wa (n + d) leak).pre s) (hd : 0 < d) :
    ∀ b ∈ bufRegions sig s, (below (s.gpr .esp) (n + d)).Disjoint b.1 := fun b hb =>
  (h.pre_iff.mp hs).2.2.2.2.1 _ (below_reserved (by omega_using [hd]) (h.room hs).1) b (List.mem_append_left _ hb)

theorem MoveAbi.agree (h : MoveAbi A sig j) (hs : (sig.contract A pre post wa (n + d) leak).pre s) (hd : 0 < d)
    (hm : Moved d (slots sig) s σ) : ∀ b ∈ bufRegions sig s, ∀ x, b.1.Contains x 1 → s.mem x = σ.mem x :=
  fun b hb x hx => (hm.mem x fun hc => h.out hs hd b hb x ((below_split (h.room hs).1).1 x hc) hx).symm

theorem MoveAbi.agreeAll (h : MoveAbi A sig j) (hs : (sig.contract A pre post wa (n + d) leak).pre s) (hd : 0 < d)
    (hm : Moved d (slots sig) s σ) : EntryLocal.AgreeAll A.ptrBits s.mem σ.mem sig.params (stackArgs sig s) := by
  refine ⟨fun b hb => h.agree hs hd hm b (List.mem_append_left _ hb), fun r hr => ?_⟩
  rw [h.lists_eq] at hr
  exact h.agree hs hd hm (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))

theorem agree32 (h : MoveAbi A sig j)
    (ha : EntryLocal.AgreeAll A.ptrBits s.mem σ.mem sig.params (stackArgs sig s)) :
    EntryLocal.AgreeLists 32 s.mem σ.mem sig.params (stackArgs sig s) := by
  have := ha.2; rwa [h.scr.ptrBits] at this

/-- The buffers, lists and arguments of `σ`. -/
theorem allRegions_moved (h : MoveAbi A sig j) (hs : (sig.contract A pre post wa (n + d) leak).pre s) (hd : 0 < d)
    (hm : Moved d (slots sig) s σ) :
    bufRegions sig σ = bufRegions sig s ∧
    allRegionsL sig wa σ = bufRegions sig s ++
      (if slots sig = 0 then [] else [(argsAt (s.gpr .esp - BitVec.ofNat 32 d) (slots sig), wa)]) := by
  have ha := stackArgs_congr sig hm.args
  have hl := Sig.lists_eq_of_agree 32 (agree32 h (h.agreeAll hs hd hm))
  have hb : bufRegions sig σ = bufRegions sig s := by
    rw [bufRegions, bufRegions, ha]
    exact congrArg (fun l => Sig.bufs sig.params (stackArgs sig s) ++ l.map fun r => (r, false)) hl.symm
  refine ⟨hb, ?_⟩
  rw [allRegionsL, hb]
  by_cases h0 : slots sig = 0
  · simp only [h0, ite_true]
  · simp only [h0, ite_false]; rw [argAddr_zero, hm.esp]

theorem filter_snoc {α : Type _} (p : α → Bool) (l : List α) (x : α) :
    (l ++ [x]).filter p = l.filter p ++ (if p x then [x] else []) := by
  rw [List.filter_append]; cases h : p x <;> simp [h]

/-- The permissions of `σ`: the tables of constants stay last among what it reads. -/
theorem moved_perms (h : MoveAbi A sig j) (hs : (sig.contract A pre post wa (n + d) leak).pre s) (hd : 0 < d)
    (hm : MovedTo sig j wa d s σ) :
    j ≤ σ.rd.length ∧ σ.rd.drop (σ.rd.length - j) = s.rd.drop (s.rd.length - j) ∧
      σ.rd.take (σ.rd.length - j) = ((allRegionsL sig wa σ).filter (!·.2)).map (·.1) ∧
      σ.wr = ((allRegionsL sig wa σ).filter (·.2)).map (·.1) := by
  have hall := (allRegions_moved h hs hd hm.st).2
  obtain ⟨hwf, hrd, hwr, -, -, -, -⟩ := h.pre_iff.mp hs
  have hj := h.len _ _ _ hwf
  rw [hall, hm.rd, hm.wr]
  by_cases h0 : slots sig = 0
  · have e : movedRd j (slots sig) wa d s = s.rd := by simp only [movedRd, h0, true_or, ite_true]
    have e' : movedWr (slots sig) wa d s = s.wr := by simp only [movedWr, h0, true_or, ite_true]
    rw [e, e', hrd, hwr, allRegionsL]
    simp only [h0, ite_true]
    exact ⟨hj, trivial, trivial, trivial⟩
  · rw [allRegionsL] at hrd hwr
    simp only [h0, ite_false, filter_snoc] at hrd hwr ⊢
    cases wa with
    | true =>
      have e : movedRd j (slots sig) true d s = s.rd := by simp only [movedRd, or_true, ite_true]
      have e' : movedWr (slots sig) true d s =
          ((bufRegions sig s).filter (·.2)).map (·.1) ++ [argsAt (s.gpr .esp - BitVec.ofNat 32 d) (slots sig)] := by
        simp only [movedWr, h0, Bool.true_eq_false, or_self, ite_false]
        rw [hwr]
        simp only [ite_true, List.map_append, List.map_cons, List.map_nil]
        exact moveArea_of _ [] _ _
      rw [e, e']
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, List.append_nil, ite_true, List.map_append,
        List.map_cons, List.map_nil] at hrd ⊢
      exact ⟨hj, trivial, hrd, trivial⟩
    | false =>
      have e' : movedWr (slots sig) false d s = s.wr := by simp only [movedWr, or_true, ite_true]
      simp only [Bool.not_false, Bool.false_eq_true, ite_false, List.append_nil, ite_true, List.map_append,
        List.map_cons, List.map_nil] at hrd hwr ⊢
      have hC : (s.rd.drop (s.rd.length - j)).length = j := by rw [List.length_drop]; omega_using [hj]
      have e : movedRd j (slots sig) false d s = ((bufRegions sig s).filter (!·.2)).map (·.1) ++
          argsAt (s.gpr .esp - BitVec.ofNat 32 d) (slots sig) :: s.rd.drop (s.rd.length - j) := by
        have hsplit := (List.take_append_drop (s.rd.length - j) s.rd).symm
        rw [hrd, List.append_assoc, List.singleton_append] at hsplit
        simp only [movedRd, h0, Bool.false_eq_true, or_self, ite_false]
        generalize s.rd.drop (s.rd.length - j) = C at hC hsplit ⊢
        subst hC
        rw [hsplit]; exact moveArea_of _ _ _ _
      rw [e, e']
      generalize s.rd.drop (s.rd.length - j) = C at hC ⊢
      subst hC
      generalize ((bufRegions sig s).filter (!·.2)).map (·.1) = B
      generalize argsAt (s.gpr .esp - BitVec.ofNat 32 d) (slots sig) = a
      have hL : (B ++ a :: C).length - C.length = (B ++ [a]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega_using []
      rw [hL, show B ++ a :: C = (B ++ [a]) ++ C by simp only [List.append_assoc, List.singleton_append],
        List.drop_left, List.take_left]
      exact ⟨by rw [List.length_append]; exact Nat.le_add_left _ _, rfl, rfl, hwr⟩

/-- The moved arguments are above the stack that `σ` reserves. -/
theorem reserved_args {e : BitVec 32} {m : Nat} (hd : d ≤ e.toNat) (hm : 4 + 4 * m ≤ d) (h0 : 0 < m)
    (hσ : σ.gpr .esp = e - BitVec.ofNat 32 d) (hn : n + d ≤ e.toNat) {r : Region} (hr : r ∈ abi.reserved n σ) :
    r.Disjoint (argsAt (e - BitVec.ofNat 32 d) m) := by
  have hs := sub_toNat hd
  have hl := e.isLt
  have hsN : (σ.gpr .esp).toNat = e.toNat - d := by rw [hσ, hs]
  intro x hx hc
  rw [argsAt_contains (by rw [hs]; omega_using [hd, hm, hl]) h0, hs] at hc
  rcases reserved_mem hr with rfl | ⟨-, hr⟩
  · have hx' : (x - (σ.gpr .esp).setWidth 64).toNat + 1 ≤ 4 := hx
    have hx2 := x.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_setWidth, hsN, Nat.mod_eq_of_lt (a := e.toNat - d) (by omega_using [hl])] at hx'
    omega_using [hx', hc, hl, hx2]
  · rw [hr (by rw [hsN]; omega_using [hn]), below_contains (by rw [hsN]; omega_using [hn]), hsN] at hx
    omega_using [hx, hc]

theorem contract_pre_moved (h : MoveAbi A sig j) (hloc : EntryLocal A.ptrBits sig pre post leak)
    (hd : 4 + 4 * slots sig ≤ d) (hs : (sig.contract A pre post wa (n + d) leak).pre s)
    (hm : MovedTo sig j wa d s σ) : (sig.contract A pre post wa n leak).pre σ := by
  have hd0 : 0 < d := by omega_using [hd]
  have ha := stackArgs_congr sig hm.st.args
  have hag := h.agreeAll hs hd0 hm.st
  have hroom := (h.room hs).1
  obtain ⟨hB, hall⟩ := allRegions_moved h hs hd0 hm.st
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := moved_perms h hs hd0 hm
  have hout := h.out hs hd0
  have hsub := (below_split hroom).1
  have hd' : d ≤ (s.gpr .esp).toNat := hm.st.room
  obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpr⟩ := h.pre_iff.mp hs
  refine h.pre_iff.mpr ⟨?_, hp₃, hp₄, ?_, ?_, by rw [hB]; exact hnw, ?_⟩
  · refine h.wf hwf hm.st hd ha (agree32 h hag) hp₁ hp₂ fun r hr => ?_
    rw [hp₄, hall, List.filter_append, List.map_append] at hr
    rcases List.mem_append.mp hr with hr | hr
    · refine .inl ?_
      rw [hwr, allRegionsL, List.filter_append, List.map_append]
      exact List.mem_append_left _ hr
    · right
      by_cases h0 : slots sig = 0
      · simp only [h0, ite_true, List.filter_nil, List.map_nil, List.not_mem_nil] at hr
      · simp only [h0, ite_false] at hr
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        rw [List.mem_singleton.mp (List.mem_filter.mp ha).1]
        exact argsAt_sub_below hd' hd (Nat.pos_of_ne_zero h0)
  · rw [hall]
    refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp hpw).1, ?_, fun a ha b hb _ => ?_⟩
    · split
      · exact .nil
      · exact List.pairwise_singleton _ _
    · by_cases h0 : slots sig = 0
      · simp only [h0, ite_true, List.not_mem_nil] at hb
      · simp only [h0, ite_false, List.mem_singleton] at hb; subst hb
        exact ((hout a ha).symm.sub_right hsub).sub_right (argsAt_sub_below hd' hd (Nat.pos_of_ne_zero h0))
  · rw [hall]
    intro r hr a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact reserved_moved hm.st (by omega_using [hd]) hroom (hout a ha) r hr
    · by_cases h0 : slots sig = 0
      · simp only [h0, ite_true, List.not_mem_nil] at ha
      · simp only [h0, ite_false, List.mem_singleton] at ha; subst ha
        exact reserved_args hd' hd (Nat.pos_of_ne_zero h0) hm.st.esp hroom hr
  · rw [ha]; exact hloc.onPre _ _ _ (h.args_len s) hag hpr

/-- What the contract says on return from `σ`, it says of a return to `s` with
the same result and the same buffers. -/
theorem contract_post_moved (h : MoveAbi A sig j) (hloc : EntryLocal A.ptrBits sig pre post leak)
    (hd : 4 + 4 * slots sig ≤ d) (hs : (sig.contract A pre post wa (n + d) leak).pre s)
    (hm : MovedTo sig j wa d s σ) {σ' s' : State} (hp : (sig.contract A pre post wa n leak).post σ σ')
    (hax : s'.gpr .eax = σ'.gpr .eax) (hdx : s'.gpr .edx = σ'.gpr .edx)
    (hmem : ∀ b ∈ bufRegions sig s, ∀ x, b.1.Contains x 1 → s'.mem x = σ'.mem x) :
    (sig.contract A pre post wa (n + d) leak).post s s' := by
  have hd0 : 0 < d := by omega_using [hd]
  have ha := stackArgs_congr sig hm.st.args
  have hag := h.agreeAll hs hd0 hm.st
  have hσ := (h.pre_iff.mp (contract_pre_moved h hloc hd hs hm)).2.2.2.2.2.2
  have hpr := (h.pre_iff.mp hs).2.2.2.2.2.2
  have hl := h.args_len s
  rw [h.post_iff, ha] at hp
  rw [ha] at hσ
  rw [h.post_iff, hax, hdx]
  have hag' : EntryLocal.AgreeAll A.ptrBits σ.mem s.mem sig.params (stackArgs sig s) := by
    refine ⟨fun b hb x hx => (hag.1 b hb x hx).symm, fun r hr x hx => (hag.2 r ?_ x hx).symm⟩
    rwa [Sig.lists_eq_of_agree _ hag.2]
  exact hloc.onExit _ _ _ _ _ hl (fun b hb x hx => (hmem b (List.mem_append_left _ hb) x hx).symm) hpr
    (hloc.onPost _ _ _ _ _ hl hag' hσ hpr hp)

/-- What the contract says is public of two states it says of the two they are moved to. -/
theorem contract_pub_moved (h : MoveAbi A sig j) (hloc : EntryLocal A.ptrBits sig pre post leak)
    (hd : 4 + 4 * slots sig ≤ d) {s₁ s₂ σ₁ σ₂ : State} (hs₁ : (sig.contract A pre post wa (n + d) leak).pre s₁)
    (hs₂ : (sig.contract A pre post wa (n + d) leak).pre s₂) (hm₁ : Moved d (slots sig) s₁ σ₁)
    (hm₂ : Moved d (slots sig) s₂ σ₂) (hp : (sig.contract A pre post wa (n + d) leak).pub s₁ s₂) :
    (sig.contract A pre post wa n leak).pub σ₁ σ₂ := by
  have hd0 : 0 < d := by omega_using [hd]
  have a₁ := stackArgs_congr sig hm₁.args
  have a₂ := stackArgs_congr sig hm₂.args
  have g₁ := h.agreeAll hs₁ hd0 hm₁
  have g₂ := h.agreeAll hs₂ hd0 hm₂
  have esp := h.scr.pub _ _ (h.pub_iff.mp hp).1.1
  obtain ⟨⟨hA, hl⟩, hv, hD⟩ := h.pub_iff.mp hp
  refine h.pub_iff.mpr ⟨⟨h.pub hA hm₁ hm₂ a₁ a₂ (agree32 h g₁) (agree32 h g₂), ?_⟩, by rw [a₁, a₂]; exact hv, ?_⟩
  · rw [a₁, a₂]
    cases leak with
    | none => trivial
    | some f =>
      have e₁ := hloc.onLeak f rfl _ _ _ (h.args_len s₁) g₁ (h.pre_iff.mp hs₁).2.2.2.2.2.2
      have e₂ := hloc.onLeak f rfl _ _ _ (h.args_len s₂) g₂ (h.pre_iff.mp hs₂).2.2.2.2.2.2
      exact e₁.symm.trans (Eq.trans hl e₂)
  · rw [a₁]
    intro r hr i hi
    have hx := Region.contains_ofNat r.base hi
    have hr' := Sig.descs_sub_lists A.ptrBits s₁.mem _ _ r hr
    rw [← g₁.2 r hr' _ hx, hD r hr i hi, hm₂.mem _ fun hc => ?_]
    rw [← esp] at hc
    rw [h.lists_eq] at hr'
    exact h.out hs₁ hd0 (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr', rfl⟩)) _
      ((below_split (h.room hs₁).1).1 _ hc) hx

end

end VG.X86
