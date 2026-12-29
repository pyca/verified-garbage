module

public import VerifiedGarbage.Proof.Framework.Arm.MoveArgs
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Arm.Exec

/-!
# A contract holds of a state whose stack arguments moved (32-bit ARM)

From a state `s` that meets a contract with `n + d` bytes of stack, `σ`, with
its stack pointer `d` bytes lower, the stack arguments copied there (`Moved`)
and leave to read the copies (`movedRd`), meets it with `n`
(`contract_pre_moved`); what the contract says on return is the same of both
(`contract_post_moved`), as is what it says is public (`contract_pub_moved`).
-/

@[expose] public section

namespace VG.Arm.Rec

open Scrub (ScrubAbi)
open VG.Arm.FrameStack

/-- The arguments of a state with the same argument registers and the same slots. -/
theorem armArgs_moved {sig : Sig} {d m : Nat} {s σ : State} (h : slotsOk sig m = true) (hm : Moved d m s σ) :
    armArgs sig σ = armArgs sig s := by
  unfold armArgs
  exact List.map_congr_left fun l hl => Loc.val_congr hm.regs (fun i hi => hm.args i (by omega_using [hi])) l
    (List.all_eq_true.mp (slotsOk_iff.mp h).2 l hl)

section
variable {A : Abi isa} {sig : Sig} {j m : Nat} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

theorem MoveAbi.widths_eq (h : MoveAbi A sig j m) :
    (sig.words A.ptrBits).map (·.bits A.ptrBits) = widths sig := by rw [h.scr.ptrBits]; rfl

theorem MoveAbi.args_eq (h : MoveAbi A sig j m) : A.args (widths sig) = some (armArgs sig) := by
  rw [h.args]; exact args_arm sig

theorem MoveAbi.args_len (h : MoveAbi A sig j m) (s : State) :
    (armArgs sig s).length = (sig.words A.ptrBits).length := by
  rw [h.scr.ptrBits]; exact armArgs_length sig s

theorem MoveAbi.lists_eq (h : MoveAbi A sig j m) (M : Mem) (vs : List (BitVec 64)) :
    Sig.lists A.ptrBits M sig.params vs = Sig.lists abi.ptrBits M sig.params vs := by rw [h.scr.ptrBits]; rfl

/-- The precondition of a contract. -/
theorem MoveAbi.pre_iff (h : MoveAbi A sig j m) {n : Nat} {s : State} :
    (sig.contract A pre post wa n leak).pre s ↔
      A.wf (widths sig) n s ∧
      s.rd.take (s.rd.length - j) = ((allRegionsL sig s).filter (!·.2)).map (·.1) ∧
      s.wr = ((allRegionsL sig s).filter (·.2)).map (·.1) ∧
      (allRegionsL sig s).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) ∧
      (∀ r ∈ abi.reserved n s, ∀ a ∈ allRegionsL sig s, r.Disjoint a.1) ∧
      (∀ a ∈ bufRegions sig s, a.1.base.toNat + a.1.len ≤ 2 ^ 32) ∧
      Curry.apply (sig.words A.ptrBits) pre (armArgs sig s) s.mem := by
  have hall : bufRegions sig s ++ (abi.argArea (widths sig) s).map (fun (r, w) => (r, w && wa)) =
      allRegionsL sig s := congrArg (bufRegions sig s ++ ·) (argArea_arm sig wa s)
  have hp : 2 ^ A.ptrBits = 2 ^ 32 := by rw [h.scr.ptrBits]
  simp only [Sig.contract, h.widths_eq, h.args_eq, h.lists_eq, h.scr.mem, h.scr.wr, h.scr.reserved, h.argArea,
    h.aligns, h.rd, Bool.cond_false, hp]
  rw [← hall]
  exact Iff.rfl

/-- The postcondition of a contract. -/
theorem MoveAbi.post_iff (h : MoveAbi A sig j m) {n : Nat} {s s' : State} :
    (sig.contract A pre post wa n leak).post s s' ↔
      Curry.apply (sig.words A.ptrBits) post (armArgs sig s) s.mem s'.mem
        ((s'.gpr .r1 ++ s'.gpr .r0).setWidth _) := by
  simp only [Sig.contract, h.widths_eq, h.args_eq, h.scr.mem, h.scr.ret]

/-- The public data of a contract. -/
theorem MoveAbi.pub_iff (h : MoveAbi A sig j m) {n : Nat} {s₁ s₂ : State} :
    (sig.contract A pre post wa n leak).pub s₁ s₂ ↔
      (A.pub s₁ s₂ ∧ leakAgree leak (armArgs sig s₁) s₁.mem (armArgs sig s₂) s₂.mem) ∧
      (∀ i, (sig.params.flatMap (·.2.pubs)).getD i false = true →
        ((armArgs sig s₁).getD i 0).setWidth ((widths sig).getD i 64) =
          ((armArgs sig s₂).getD i 0).setWidth ((widths sig).getD i 64)) ∧
      ∀ r ∈ Sig.descs A.ptrBits sig.params (armArgs sig s₁), ∀ i < r.len,
        s₁.mem (r.base + BitVec.ofNat 64 i) = s₂.mem (r.base + BitVec.ofNat 64 i) := by
  simp only [Sig.contract]
  rw [h.widths_eq, h.args_eq]
  simp only [h.scr.mem]
  cases leak with
  | none => simp only [leakAgree, and_true]
  | some f => exact Iff.rfl

end

/-- `σ` is `s` with its stack arguments moved `d` bytes down, and leave to read them with them. -/
structure MovedTo (j d m : Nat) (s σ : State) : Prop where
  st : Moved d m s σ
  rd : σ.rd = movedRd j m d s
  wr : σ.wr = s.wr

section
variable {A : Abi isa} {sig : Sig} {j m : Nat} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
  {n d : Nat} {s σ : State}

theorem MoveAbi.nsaa_eq (h : MoveAbi A sig j m) : nsaa sig = 4 * m := (slotsOk_iff.mp h.slots).1

theorem MoveAbi.room (h : MoveAbi A sig j m) (hs : (sig.contract A pre post wa n leak).pre s) :
    n ≤ s.sp.toNat ∧ s.sp.toNat + 4 * m ≤ 2 ^ 32 := by
  have := abi_wf_iff.mp (h.fits (h.pre_iff.mp hs).1)
  rw [← h.nsaa_eq]; exact this

/-- The function's buffers and lists lie outside the stack that it may use. -/
theorem MoveAbi.out (h : MoveAbi A sig j m) (hs : (sig.contract A pre post wa (n + d) leak).pre s) (hd : 0 < d) :
    ∀ b ∈ bufRegions sig s, (belowA s.sp (n + d)).Disjoint b.1 := fun b hb =>
  (h.pre_iff.mp hs).2.2.2.2.1 _ (below_reserved (by omega_using [hd]) (h.room hs).1) b (List.mem_append_left _ hb)

theorem MoveAbi.agree (h : MoveAbi A sig j m) (hs : (sig.contract A pre post wa (n + d) leak).pre s) (hd : 0 < d)
    (hm : Moved d m s σ) : ∀ b ∈ bufRegions sig s, ∀ x, b.1.Contains x 1 → s.mem x = σ.mem x :=
  fun b hb x hx => (hm.mem x fun hc => h.out hs hd b hb x ((below_split (h.room hs).1).1 x hc) hx).symm

theorem MoveAbi.agreeAll (h : MoveAbi A sig j m) (hs : (sig.contract A pre post wa (n + d) leak).pre s) (hd : 0 < d)
    (hm : Moved d m s σ) : EntryLocal.AgreeAll A.ptrBits s.mem σ.mem sig.params (armArgs sig s) := by
  refine ⟨fun b hb => h.agree hs hd hm b (List.mem_append_left _ hb), fun r hr => ?_⟩
  rw [h.lists_eq] at hr
  exact h.agree hs hd hm (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))

theorem agree32 (h : MoveAbi A sig j m)
    (ha : EntryLocal.AgreeAll A.ptrBits s.mem σ.mem sig.params (armArgs sig s)) :
    EntryLocal.AgreeLists 32 s.mem σ.mem sig.params (armArgs sig s) := by
  have := ha.2; rwa [h.scr.ptrBits] at this

/-- The buffers, lists and stack arguments of `σ`. -/
theorem allRegions_moved (h : MoveAbi A sig j m) (hs : (sig.contract A pre post wa (n + d) leak).pre s) (hd : 0 < d)
    (hm : Moved d m s σ) :
    bufRegions sig σ = bufRegions sig s ∧
    allRegionsL sig σ = bufRegions sig s ++
      (if m = 0 then [] else [(argsAt (s.sp - BitVec.ofNat 32 d) m, false)]) := by
  have ha := armArgs_moved h.slots hm
  have hl := Sig.lists_eq_of_agree 32 (agree32 h (h.agreeAll hs hd hm))
  have hb : bufRegions sig σ = bufRegions sig s := by
    rw [bufRegions, bufRegions, ha]
    exact congrArg (fun l => Sig.bufs sig.params (armArgs sig s) ++ l.map fun r => (r, false)) hl.symm
  exact ⟨hb, by rw [allRegionsL, hb, argArea_slots h.slots, hm.sp]⟩

theorem filter_snoc {α : Type _} (p : α → Bool) (l : List α) (x : α) :
    (l ++ [x]).filter p = l.filter p ++ (if p x then [x] else []) := by
  rw [List.filter_append]; cases h : p x <;> simp [h]

/-- The permissions of `σ`: the tables of constants stay last among what it reads. -/
theorem moved_perms (h : MoveAbi A sig j m) (hs : (sig.contract A pre post wa (n + d) leak).pre s) (hd : 0 < d)
    (hm : MovedTo j d m s σ) :
    j ≤ σ.rd.length ∧ σ.rd.drop (σ.rd.length - j) = s.rd.drop (s.rd.length - j) ∧
      σ.rd.take (σ.rd.length - j) = ((allRegionsL sig σ).filter (!·.2)).map (·.1) ∧
      σ.wr = ((allRegionsL sig σ).filter (·.2)).map (·.1) := by
  have hall := (allRegions_moved h hs hd hm.st).2
  obtain ⟨hwf, hrd, hwr, -, -, -, -⟩ := h.pre_iff.mp hs
  have hj := h.len _ _ _ hwf
  rw [hall, hm.rd, hm.wr]
  rw [allRegionsL, argArea_slots h.slots] at hrd hwr
  by_cases h0 : m = 0
  · have e : movedRd j m d s = s.rd := by simp only [movedRd, h0, ite_true]
    rw [e, hrd, hwr]
    simp only [h0, ite_true]
    exact ⟨hj, trivial, trivial, trivial⟩
  · simp only [h0, ite_false, filter_snoc] at hrd hwr ⊢
    simp only [Bool.not_false, Bool.false_eq_true, ite_false, List.append_nil, ite_true, List.map_append,
      List.map_cons, List.map_nil] at hrd hwr ⊢
    have hC : (s.rd.drop (s.rd.length - j)).length = j := by rw [List.length_drop]; omega_using [hj]
    have e : movedRd j m d s = ((bufRegions sig s).filter (!·.2)).map (·.1) ++
        argsAt (s.sp - BitVec.ofNat 32 d) m :: s.rd.drop (s.rd.length - j) := by
      have hsplit := (List.take_append_drop (s.rd.length - j) s.rd).symm
      rw [hrd, List.append_assoc, List.singleton_append] at hsplit
      simp only [movedRd, h0, ite_false]
      generalize s.rd.drop (s.rd.length - j) = C at hC hsplit ⊢
      subst hC
      rw [hsplit]; exact moveArea_of _ _ _ _
    rw [e]
    generalize s.rd.drop (s.rd.length - j) = C at hC ⊢
    subst hC
    generalize ((bufRegions sig s).filter (!·.2)).map (·.1) = B
    generalize argsAt (s.sp - BitVec.ofNat 32 d) m = a
    have hL : (B ++ a :: C).length - C.length = (B ++ [a]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega_using []
    rw [hL, show B ++ a :: C = (B ++ [a]) ++ C by simp only [List.append_assoc, List.singleton_append],
      List.drop_left, List.take_left]
    exact ⟨by rw [List.length_append]; exact Nat.le_add_left _ _, rfl, rfl, hwr⟩

/-- The moved arguments are above the stack that `σ` reserves. -/
theorem reserved_args {e : BitVec 32} (hd : d ≤ e.toNat) (hm : 4 * m ≤ d)
    (hσ : σ.sp = e - BitVec.ofNat 32 d) (hn : n + d ≤ e.toNat) {r : Region} (hr : r ∈ abi.reserved n σ) :
    r.Disjoint (argsAt (e - BitVec.ofNat 32 d) m) := by
  have hs := sub_toNat' hd
  have hl := e.isLt
  have hsN : σ.sp.toNat = e.toNat - d := by rw [hσ, hs]
  intro x hx hc
  rw [argsAt_contains (by rw [hs]; omega_using [hd, hm, hl]), hs] at hc
  rw [(reserved_mem hr).2 (by rw [hsN]; omega_using [hn]), below_contains (by rw [hsN]; omega_using [hn]), hsN] at hx
  omega_using [hx, hc]

theorem contract_pre_moved (h : MoveAbi A sig j m) (hloc : EntryLocal A.ptrBits sig pre post leak) (hd0 : 0 < d)
    (hd : 4 * m ≤ d) (hs : (sig.contract A pre post wa (n + d) leak).pre s)
    (hm : MovedTo j d m s σ) : (sig.contract A pre post wa n leak).pre σ := by
  have ha := armArgs_moved h.slots hm.st
  have hag := h.agreeAll hs hd0 hm.st
  have hroom := (h.room hs).1
  obtain ⟨hB, hall⟩ := allRegions_moved h hs hd0 hm.st
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := moved_perms h hs hd0 hm
  have hout := h.out hs hd0
  have hsub := (below_split hroom).1
  have hd' : d ≤ s.sp.toNat := hm.st.room
  obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpr⟩ := h.pre_iff.mp hs
  refine h.pre_iff.mpr ⟨h.wf hwf hm.st hd0 ha (agree32 h hag) hp₁ hp₂ hm.wr, hp₃, hp₄, ?_, ?_,
    by rw [hB]; exact hnw, by rw [ha]; exact hloc.onPre _ _ _ (h.args_len s) hag hpr⟩
  · rw [hall]
    refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp hpw).1, ?_, fun a ha b hb _ => ?_⟩
    · split
      · exact .nil
      · exact List.pairwise_singleton _ _
    · by_cases h0 : m = 0
      · simp only [h0, ite_true, List.not_mem_nil] at hb
      · simp only [h0, ite_false, List.mem_singleton] at hb; subst hb
        exact ((hout a ha).symm.sub_right hsub).sub_right (argsAt_sub_below hd' hd)
  · rw [hall]
    intro r hr a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact reserved_moved hm.st hroom (hout a ha) r hr
    · by_cases h0 : m = 0
      · simp only [h0, ite_true, List.not_mem_nil] at ha
      · simp only [h0, ite_false, List.mem_singleton] at ha; subst ha
        exact reserved_args hd' hd hm.st.sp hroom hr

/-- What the contract says on return from `σ`, it says of a return to `s` with
the same result and the same buffers. -/
theorem contract_post_moved (h : MoveAbi A sig j m) (hloc : EntryLocal A.ptrBits sig pre post leak) (hd0 : 0 < d)
    (hd : 4 * m ≤ d) (hs : (sig.contract A pre post wa (n + d) leak).pre s)
    (hm : MovedTo j d m s σ) {σ' s' : State} (hp : (sig.contract A pre post wa n leak).post σ σ')
    (h0 : s'.gpr .r0 = σ'.gpr .r0) (h1 : s'.gpr .r1 = σ'.gpr .r1)
    (hmem : ∀ b ∈ bufRegions sig s, ∀ x, b.1.Contains x 1 → s'.mem x = σ'.mem x) :
    (sig.contract A pre post wa (n + d) leak).post s s' := by
  have ha := armArgs_moved h.slots hm.st
  have hag := h.agreeAll hs hd0 hm.st
  have hσ := (h.pre_iff.mp (contract_pre_moved h hloc hd0 hd hs hm)).2.2.2.2.2.2
  have hpr := (h.pre_iff.mp hs).2.2.2.2.2.2
  have hl := h.args_len s
  rw [h.post_iff, ha] at hp
  rw [ha] at hσ
  rw [h.post_iff, h0, h1]
  have hag' : EntryLocal.AgreeAll A.ptrBits σ.mem s.mem sig.params (armArgs sig s) := by
    refine ⟨fun b hb x hx => (hag.1 b hb x hx).symm, fun r hr x hx => (hag.2 r ?_ x hx).symm⟩
    rwa [Sig.lists_eq_of_agree _ hag.2]
  exact hloc.onExit _ _ _ _ _ hl (fun b hb x hx => (hmem b (List.mem_append_left _ hb) x hx).symm) hpr
    (hloc.onPost _ _ _ _ _ hl hag' hσ hpr hp)

/-- What the contract says is public of two states it says of the two they are moved to. -/
theorem contract_pub_moved (h : MoveAbi A sig j m) (hloc : EntryLocal A.ptrBits sig pre post leak) (hd0 : 0 < d)
    {s₁ s₂ σ₁ σ₂ : State} (hs₁ : (sig.contract A pre post wa (n + d) leak).pre s₁)
    (hs₂ : (sig.contract A pre post wa (n + d) leak).pre s₂) (hm₁ : Moved d m s₁ σ₁)
    (hm₂ : Moved d m s₂ σ₂) (hp : (sig.contract A pre post wa (n + d) leak).pub s₁ s₂) :
    (sig.contract A pre post wa n leak).pub σ₁ σ₂ := by
  have a₁ := armArgs_moved h.slots hm₁
  have a₂ := armArgs_moved h.slots hm₂
  have g₁ := h.agreeAll hs₁ hd0 hm₁
  have g₂ := h.agreeAll hs₂ hd0 hm₂
  have hsp := h.scr.pub _ _ (h.pub_iff.mp hp).1.1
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
    rw [← hsp] at hc
    rw [h.lists_eq] at hr'
    exact h.out hs₁ hd0 (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr', rfl⟩)) _
      ((below_split (h.room hs₁).1).1 _ hc) hx

end

end VG.Arm.Rec
