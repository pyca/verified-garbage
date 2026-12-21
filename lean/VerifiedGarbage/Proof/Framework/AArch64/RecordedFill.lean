module

-- separate module: records in code that is generic over the functions it calls, apart from `Recorded.lean`,
-- which every function with records imports.

public import VerifiedGarbage.Proof.Framework.AArch64.Recorded
public import VerifiedGarbage.Proof.Framework.AArch64.SideFill
public import VerifiedGarbage.Proof.Framework.AArch64.SideFillI
public import VerifiedGarbage.Proof.Framework.AArch64.CallWipe
import VerifiedGarbage.Proof.Framework.AArch64.RelCT

/-!
# Frame records in code that is the same for every implementation it calls (AArch64)

`Verified.recordCalls` needs code to be `plain`. Of code with holes for the
functions of a variant (`Code.fillCalls`, `Code.fill2`), the kernel evaluates
that once, of the closed code, and it holds with the holes filled by any
function that `plain` code may call. The code with the records is then code as
any other: its cleanup needs `sideAll` and the depth of its frames
(`sideAll_recorded`, `depth_recorded`), and a function that only calls it saves
just its frame record (`Verified.framedCall`).
-/

@[expose] public section

namespace VG.AArch64

open VG VG.AArch64.Scrub VG.Impl.Frame.AArch64

/-! ## Code with its holes filled -/

theorem plain_icall_of {fr : Frames} {lf : Bool} {i : Instr} {n : String} {b nx : Prog isa}
    (h : (plainT i && plain b fr lf && plain nx fr lf) = true) : plain (.icall i n b nx) fr lf = true := by
  unfold plain
  split <;> rename_i e <;> cases e
  · rw [Bool.and_eq_true, Bool.and_eq_true] at h; cases h.1.2
  · exact h

theorem plain_call_of {fr : Frames} {lf : Bool} {n : String} {b : Prog isa} (h : plain b fr lf = true) :
    plain (.call n b) fr lf = true := by
  unfold plain
  split <;> rename_i e <;> cases e
  · cases h
  · cases h
  · exact h

theorem plain_call_framed {lf : Bool} {n : String} {b : Prog isa} (h : plain b .rust lf = true) :
    plain (.call n (framed b)) .rust lf = true := by
  rw [framed, plain, h]; rfl

theorem plain_fillCalls {fr : Frames} {lf : Bool} {n : String} {b e : Prog isa} (hb : plain (.call n b) fr lf = true)
    (he : plain e fr lf = true) : plain (Code.fillCalls n b e) fr lf = true := by
  fun_induction plain e fr lf with
  | case1 => exact he
  | case8 => rw [Code.fillCalls, plain]; exact he
  | case9 => rw [Code.fillCalls]; exact plain_icall_of he
  | case2 _ _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true] at he
    rw [Code.fillCalls, plain, ih₁ hb he.1, ih₂ hb he.2]; rfl
  | case3 _ _ _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at he
    rw [Code.fillCalls, plain, he.1.1, ih₁ hb he.1.2, ih₂ hb he.2]; rfl
  | case4 _ _ _ _ ih =>
    rw [Bool.and_eq_true] at he
    rw [Code.fillCalls, plain, he.1, ih hb he.2]; rfl
  | case5 _ _ _ _ ih =>
    rw [Bool.and_eq_true] at he
    exact Bool.and_eq_true_iff.mpr ⟨he.1, ih hb he.2⟩
  | case6 => exact he
  | case7 _ _ _ _ _ _ ih =>
    unfold Code.fillCalls
    split
    · exact hb
    · exact plain_call_of (ih hb he)
  | case10 => cases he

theorem plain_fill2 {fr : Frames} {lf : Bool} {a b e : Prog isa} (ha : plain a fr lf = true) (hb : plain b fr lf = true)
    (he : plain e fr lf = true) : plain (Code.fill2 a b e) fr lf = true := by
  fun_induction plain e fr lf with
  | case1 => exact he
  | case8 => rw [Code.fill2, plain]; exact he
  | case9 => rw [Code.fill2]; exact plain_icall_of he
  | case2 _ _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true] at he
    rw [Code.fill2, plain, ih₁ ha hb he.1, ih₂ ha hb he.2]; rfl
  | case3 _ _ _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at he
    rw [Code.fill2, plain, he.1.1, ih₁ ha hb he.1.2, ih₂ ha hb he.2]; rfl
  | case4 _ _ _ _ ih =>
    rw [Bool.and_eq_true] at he
    rw [Code.fill2, plain, he.1, ih ha hb he.2]; rfl
  | case5 _ _ _ _ ih =>
    rw [Bool.and_eq_true] at he
    exact Bool.and_eq_true_iff.mpr ⟨he.1, ih ha hb he.2⟩
  | case6 => exact he
  | case7 _ _ _ _ _ _ ih =>
    unfold Code.fill2
    split
    · exact ha
    · exact hb
    · exact plain_call_of (ih ha hb he)
  | case10 => cases he

/-! ## What the cleanup needs of the code with the records -/

/-- An indirect call of what a call accepts, but for a block with data in a frame of its own. -/
theorem plain_icall_call {fr : Impl.Frame.AArch64.Frames} {lf : Bool} {i : Instr} {n : String} {b nx : Prog isa} (hl : isLeaf b = false)
    (hi : plainT i = true) (hb : plain (.call n b) fr lf = true) (hx : plain nx fr lf = true) :
    plain (.icall i n b nx) fr lf = true := by
  unfold plain at hb ⊢
  split at hb <;> rename_i e <;> cases e
  · simp only [Bool.and_eq_true] at hb ⊢
    exact ⟨⟨hi, hb⟩, hx⟩
  · cases hl
  · split <;> rename_i e <;> cases e
    · rename_i h _; exact absurd rfl (h _)
    · simp only [Bool.and_eq_true]
      exact ⟨⟨hi, hb⟩, hx⟩

/-- `plain_fillCalls` for holes that are indirect calls too. -/
theorem plain_fillCallsI {fr : Impl.Frame.AArch64.Frames} {lf : Bool} {n : String} {b e : Prog isa} (hl : isLeaf b = false)
    (hb : plain (.call n b) fr lf = true)
    (he : plain e fr lf = true) : plain (Code.fillCallsI n b e) fr lf = true := by
  fun_induction plain e fr lf with
  | case1 => exact he
  | case8 _ _ _ _ _ _ _ ih₂ =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at he
    unfold Code.fillCallsI
    rw [plain, he.1.1, he.1.2, ih₂ hb he.2]; rfl
  | case9 _ _ _ _ _ _ _ _ ih₂ =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at he
    unfold Code.fillCallsI
    split
    · exact plain_icall_call hl he.1.1 hb (ih₂ hb he.2)
    · exact plain_icall_of (by rw [he.1.1, he.1.2, ih₂ hb he.2]; rfl)
  | case2 _ _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true] at he
    rw [Code.fillCallsI, plain, ih₁ hb he.1, ih₂ hb he.2]; rfl
  | case3 _ _ _ _ _ ih₁ ih₂ =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at he
    rw [Code.fillCallsI, plain, he.1.1, ih₁ hb he.1.2, ih₂ hb he.2]; rfl
  | case4 _ _ _ _ ih =>
    rw [Bool.and_eq_true] at he
    rw [Code.fillCallsI, plain, he.1, ih hb he.2]; rfl
  | case5 _ _ _ _ ih =>
    rw [Bool.and_eq_true] at he
    exact Bool.and_eq_true_iff.mpr ⟨he.1, ih hb he.2⟩
  | case6 => exact he
  | case7 _ _ _ _ _ _ ih =>
    unfold Code.fillCallsI
    split
    · exact hb
    · exact plain_call_of (ih hb he)
  | case10 => cases he

/-- Code whose instructions meet what its cleanup needs, but those of frame records, does with records in the
functions it calls. -/
theorem Recs.recAll {lf : Bool} {j : Nat} {c c' : Prog isa} (h : Recs .rust lf j c c') :
    (AArch64.recAll (fun i => !i.writesDit) c = true → AArch64.recAll (fun i => !i.writesDit) c' = true) ∧
      ∀ x, c = .seq (.block [.addSp .x29 0]) x → AArch64.recAll (fun i => !i.writesDit) x = true →
        ∃ x', c' = .seq (.block [.addSp .x29 0]) x' ∧ AArch64.recAll (fun i => !i.writesDit) x' = true := by
  induction h with
  | @block j is =>
    refine ⟨fun h => ?_, fun _ h => by cases h⟩
    rw [AArch64.recAll, Code.allInstrs_eq, List.all_eq_true] at h
    rw [AArch64.recAll, Code.allInstrs_eq, List.all_eq_true, shifted_eq]
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
    have := h k hk
    cases k <;> exact this
  | seq h₁ _ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun x e hx => ?_⟩
    · rw [AArch64.recAll, Bool.and_eq_true] at h
      rw [AArch64.recAll, ih₁.1 h.1, ih₂.1 h.2]; rfl
    · cases e
      cases h₁
      exact ⟨_, by rw [shifted_eq]; rfl, ih₂.1 hx⟩
  | ite _ _ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun _ h => by cases h⟩
    rw [AArch64.recAll, Bool.and_eq_true] at h
    rw [AArch64.recAll, ih₁.1 h.1, ih₂.1 h.2]; rfl
  | loop _ ih | call _ _ ih => exact ⟨fun h => by rw [AArch64.recAll] at h ⊢; exact ih.1 h, fun _ h => by cases h⟩
  | leaf => exact ⟨id, fun _ h => by cases h⟩
  | callRec _ _ _ ih =>
    exact ⟨fun h => by rw [AArch64.recAll] at h ⊢; exact (recAll_framed _).trans (ih.1 h), fun _ h => by cases h⟩
  | frame _ ih =>
    refine ⟨fun h => ?_, fun _ h => by cases h⟩
    unfold AArch64.recAll at h
    split at h <;> rename_i e <;> cases e
    · obtain ⟨x', rfl, hx⟩ := ih.2 _ rfl h
      exact (recAll_framed x').trans hx
    · rw [Bool.and_eq_true, Bool.and_eq_true] at h
      exact recAll_frame h.1.1 (ih.1 h.1.2) h.2
  | icall _ _ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun _ h => by cases h⟩
    rw [AArch64.recAll, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [AArch64.recAll, h.1.1, ih₁.1 h.1.2, ih₂.1 h.2]; rfl
  | icallRec _ _ _ _ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun _ h => by cases h⟩
    rw [AArch64.recAll, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [AArch64.recAll, h.1.1, show AArch64.recAll _ (framedAs .rust _) = _ from recAll_framed _, ih₁.1 h.1.2, ih₂.1 h.2]; rfl

theorem recAll_recorded {d : Nat} {c : Prog isa} {skip : List String} {lf : Bool}
    (h : AArch64.recAll (fun i => !i.writesDit) c = true) :
    AArch64.recAll (fun i => !i.writesDit) (framed (recordCalls d c skip (lf := lf))) = true :=
  (recAll_framed _).trans ((recordCalls_recs d c).recAll.1 h)

theorem Recs.sideAll {lf : Bool} {j : Nat} {c c' : Prog isa} (h : Recs .rust lf j c c') :
    (sideAll (fun i => !i.writesDit) c = true → sideAll (fun i => !i.writesDit) c' = true) ∧
      ∀ x, c = .seq (.block [.addSp .x29 0]) x → sideAll (fun i => !i.writesDit) x = true →
        ∃ x', c' = .seq (.block [.addSp .x29 0]) x' ∧ sideAll (fun i => !i.writesDit) x' = true := by
  induction h with
  | @block j is =>
    refine ⟨fun h => ?_, fun _ h => by cases h⟩
    rw [Scrub.sideAll, Code.allInstrs_eq, List.all_eq_true] at h
    rw [Scrub.sideAll, Code.allInstrs_eq, List.all_eq_true, shifted_eq]
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
    have := h k hk
    cases k <;> exact this
  | seq h₁ _ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun x e hx => ?_⟩
    · rw [Scrub.sideAll, Bool.and_eq_true] at h
      rw [Scrub.sideAll, ih₁.1 h.1, ih₂.1 h.2]; rfl
    · cases e
      cases h₁
      exact ⟨_, by rw [shifted_eq]; rfl, ih₂.1 hx⟩
  | ite _ _ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun _ h => by cases h⟩
    rw [Scrub.sideAll, Bool.and_eq_true] at h
    rw [Scrub.sideAll, ih₁.1 h.1, ih₂.1 h.2]; rfl
  | loop _ ih | call _ _ ih => exact ⟨fun h => by rw [Scrub.sideAll] at h ⊢; exact ih.1 h, fun _ h => by cases h⟩
  | leaf => exact ⟨id, fun _ h => by cases h⟩
  | callRec _ _ _ ih =>
    exact ⟨fun h => by rw [Scrub.sideAll] at h ⊢; exact (sideAll_framed _).trans (ih.1 h), fun _ h => by cases h⟩
  | frame _ ih =>
    refine ⟨fun h => ?_, fun _ h => by cases h⟩
    unfold Scrub.sideAll at h
    split at h <;> rename_i e <;> cases e
    · obtain ⟨x', rfl, hx⟩ := ih.2 _ rfl h
      exact (sideAll_framed x').trans hx
    · rw [Bool.and_eq_true, Bool.and_eq_true] at h
      exact sideAll_frame h.1.1 (ih.1 h.1.2) h.2
  | icall | icallRec => exact ⟨fun h => (by cases h), fun _ h => by cases h⟩

theorem sideAll_recorded {d : Nat} {c : Prog isa} {skip : List String} {lf : Bool}
    (h : sideAll (fun i => !i.writesDit) c = true) :
    sideAll (fun i => !i.writesDit) (framed (recordCalls d c skip (lf := lf))) = true :=
  (sideAll_framed _).trans ((recordCalls_recs d c).sideAll.1 h)

theorem depth_recorded {d m : Nat} {c : Prog isa} {skip : List String} {lf : Bool} (h : c.aarch64Depth ≤ m) :
    (framed (recordCalls d c skip (lf := lf))).aarch64Depth ≤ m + d + 1 := by
  rw [depth_framed]
  exact Nat.add_le_add_right (Nat.le_trans (recordCalls_depth (fr := .rust) (j := 0) d c)
    (Nat.add_le_add h (Nat.le_of_eq (Nat.mul_one d)))) 1

/-! ## A function that only calls one -/

/-- `Verified.framed` for a function that only calls one that is verified, and saves nothing for
it but the frame record. -/
theorem _root_.VG.Verified.framedCall {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {name : String} {c : Prog isa} {stack : Nat} (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hl : Sig.noLists sig.params = true)
    (hd : 16 * c.aarch64Depth ≤ stack)
    (hpostR : ∀ vs m m₁ m₂ x, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ x → Curry.apply (sig.words abi.ptrBits) post vs m m₂ x)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + 16) leak).pre s) :
    Verified target (Impl.Frame.AArch64.framed (.call name c)) (sig.contract abi pre post wa (stack + 16) leak) := by
  have hargs : ∀ s : State, regArgs sig ((inner s).callEntry.withRegions s.rd s.wr) = regArgs sig (inner s) := fun s =>
    List.map_congr_left fun q hq => by
      rw [State.withRegions_gpr, State.callEntry_gpr _ (argRegs_not_link q (List.mem_of_mem_take hq))]
  have hent : ∀ s, (sig.contract abi pre post wa (stack + 16) leak).pre s →
      16 ≤ s.sp.toNat ∧ (∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r) ∧
        (sig.contract abi pre post wa stack leak).pre ((inner s).callEntry.withRegions s.rd s.wr) := fun s hs => by
    obtain ⟨h₁, h₂, h₃⟩ := FrameAbi.abi.contractPre hk hs
    refine ⟨h₁, h₂, (pre_regs' hk hl).mpr ?_⟩
    rw [hargs]
    exact (pre_regs' hk hl).mp h₃
  have hwp : ∀ s, (sig.contract abi pre post wa (stack + 16) leak).pre s →
      WP isa (.call name c) (inner s) fun u => (∀ r ∈ preserved, r ≠ .x30 → u.gpr r = (inner s).gpr r) ∧
        (∀ r ∈ preservedV, (u.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) ∧
        (sig.contract abi pre post wa stack leak).post (inner s) u := fun s hs => by
    obtain ⟨h₁, -, h₃⟩ := hent s hs
    have hsp := ((pre_regs' hk hl).mp hs).1
    have := s.sp.isLt
    refine WP.callFV h.1 h₃ (Covers.refl _) (Covers.refl _) (fun u _ _ _ _ hg hv hq => ⟨hg, hv, ?_⟩)
      (by omega_using [hd, hsp, this])
    rw [post_regs hk, hargs] at hq
    exact (post_regs hk).mpr hq
  have hkept := FrameAbi.abi.kept_of_out (A := abi) (stack := stack) (wa := wa) (leak := leak) (pre := pre) hk
    fun vs m m₁ m₂ r hv _ ha hq => hpostR vs m m₁ m₂ r hv ha hq
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨h₁, h₂, -⟩ := hent s hs
    refine WP.framed h₁ h₂ (WP.mono (hwp s hs) fun u ⟨hg, hv, hq⟩ m f => ⟨⟨fun r hr => ?_, rfl, hv⟩, ?_⟩)
    · exact framedEnd_kept (hg r hr)
    · exact hkept s u m hs hq fun x hx => (f x fun r hr hc => by
        simp only [List.mem_singleton] at hr; subst hr; exact hx hc)
  · obtain ⟨hsp, hp'⟩ := FrameAbi.abi.contractPub hk hp
    refine (RelCT.framedInner (P := fun a b => a = s₁ ∧ b = s₂) (R := fun _ _ => True)
      (fun a b ⟨ha, hb⟩ => by rw [ha, hb, hsp]) (fun a b ⟨ha, hb⟩ s hs => ?_)
      (RelCT.callEx h.1 h.2.1 fun a b ⟨_, _, ⟨hs, ht⟩, ha, hb⟩ => ?_) _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1
    · have hs' : (sig.contract abi pre post wa (stack + 16) leak).pre s := by
        rcases hs with rfl | rfl <;> subst_vars <;> with_reducible assumption
      exact ⟨(hent s hs').1, (hent s hs').2.1, (hwp s hs').mono fun _ _ => trivial⟩
    · subst hs ht ha hb
      refine ⟨_, _, _, _, (hent _ h₁).2.2, (hent _ h₂).2.2, ?_, Covers.refl _, Covers.refl _, Covers.refl _, Covers.refl _⟩
      rw [pub_regs hk, hargs, hargs]
      exact (pub_regs hk).mp hp'

end VG.AArch64
