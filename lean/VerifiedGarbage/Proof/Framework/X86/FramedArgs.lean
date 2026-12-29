module

public import VerifiedGarbage.Proof.Framework.X86.FramedRun
public import VerifiedGarbage.Proof.Framework.X86.MovedContract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86.Exec
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.X86.ScrubWiped
import VerifiedGarbage.Proof.Framework.X86.Syms

/-!
# A function with a frame record meets its contract (x86, 32-bit)

`VerifiedScrubbed.framedX86`: code that meets a contract with `n` bytes of stack,
in constant time and without secret residue, does so in a frame that holds its
frame record and copies of its arguments (`framedThen`), with `argDrop m` bytes
of stack more for `m` argument slots. The contract must read the memory only
within the function's buffers (`EntryLocal`), and every argument must be public:
the copies are left on the stack, or overwritten (`afterOf`) if the contract
lets the code write its arguments, which may leave a secret there.
-/

@[expose] public section

namespace VG.X86

open VG.Impl.Frame.X86
open Scrub (ScrubAbi)

/-! ## The arguments of two runs -/

theorem argByte_eq (p x : Addr) :
    p + BitVec.ofNat 64 (4 * ((x - p).toNat / 4)) + BitVec.ofNat 64 ((x - p).toNat % 4) = x := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.div_add_mod, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
    BitVec.sub_add_cancel]

/-- The bytes of the arguments are the same in states that have the same arguments. -/
theorem argByte {m : Nat} {s₁ s₂ : State} (hs : s₁.gpr .esp = s₂.gpr .esp) (h : ∀ i < m, arg s₁ i = arg s₂ i)
    (hf : (s₁.gpr .esp).toNat + 4 + 4 * m ≤ 2 ^ 32) {x : Addr} (hx : (argsAt (s₁.gpr .esp) m).Contains x 1) :
    s₁.mem x = s₂.mem x := by
  have hx : (x - (s₁.gpr .esp + 4).setWidth 64).toNat < 4 * m := hx
  have hd := Nat.div_lt_of_lt_mul hx
  have hr : (x - (s₁.gpr .esp + 4).setWidth 64).toNat % 4 < 4 := Nat.mod_lt _ (by decide)
  have h := h _ hd
  have ha : ∀ i < m, argAddr s₁ i = (s₁.gpr .esp + 4).setWidth 64 + BitVec.ofNat 64 (4 * i) := fun i hi => by
    show addr (s₁.gpr .esp) (4 + 4 * i) = addr (s₁.gpr .esp) 4 + _
    rw [addr_eq (by omega_using [hf, hi]), addr_eq (k := 4) (by omega_using [hf, hi]), BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have ha₂ : ∀ i, argAddr s₂ i = argAddr s₁ i := fun i => by simp only [argAddr, hs]
  rw [arg, arg, ha₂, ha _ hd] at h
  have h := congrArg (BitVec.extractLsb' (8 * ((x - (s₁.gpr .esp + 4).setWidth 64).toNat % 4)) 8) h
  rw [← Mem.readW_byte _ _ hr, ← Mem.readW_byte _ _ hr, argByte_eq] at h
  exact h

theorem append32_inj {a b c d : BitVec 32} (h : a ++ b = c ++ d) : a = c ∧ b = d := by
  have h := congrArg BitVec.toNat h
  rw [BitVec.toNat_append, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_comm c.toNat,
    ← Nat.two_pow_add_eq_or_of_lt b.isLt, ← Nat.two_pow_add_eq_or_of_lt d.isLt] at h
  constructor <;> bv_omega

/-- Slots of arguments that agree at their widths are the same. -/
theorem slots_eq {s₁ s₂ : State} : ∀ (ws : List Nat) (i : Nat), (∀ w ∈ ws, w = 32 ∨ w = 64) →
    (∀ n, (((ws.zip (argSlots ws i)).map fun (w, i) => argVal s₁ w i).getD n 0).setWidth (ws.getD n 64) =
      (((ws.zip (argSlots ws i)).map fun (w, i) => argVal s₂ w i).getD n 0).setWidth (ws.getD n 64)) →
    ∀ k, i ≤ k → k < i + (ws.map (· / 32)).sum → arg s₁ k = arg s₂ k
  | [], i, _, _, k, h1, h2 => by simp only [List.map_nil, List.sum_nil] at h2; omega_using [h1, h2]
  | w :: ws, i, hw, h, k, h1, h2 => by
    have h0 := h 0
    simp only [argSlots, List.zip_cons_cons, List.map_cons, List.getD_cons_zero, argVal] at h0
    simp only [List.map_cons, List.sum_cons] at h2
    have rest := slots_eq ws (i + w / 32) (fun w' h' => hw w' (List.mem_cons_of_mem _ h')) (fun n => by
      have := h (n + 1)
      simp only [argSlots, List.zip_cons_cons, List.map_cons, List.getD_cons_succ] at this
      exact this)
    rcases hw w (List.mem_cons_self ..) with rfl | rfl
    · simp only [show (32 : Nat) ≠ 64 by decide, ite_false] at h0
      by_cases hk : k = i
      · subst hk
        have := congrArg (BitVec.setWidth 32) h0
        simpa using this
      · exact rest k (by omega_using [h1, hk]) (by omega_using [h2])
    · change (argVal s₁ 64 i).setWidth 64 = (argVal s₂ 64 i).setWidth 64 at h0
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq] at h0
      obtain ⟨hi, lo⟩ := append32_inj h0
      by_cases hk : k = i
      · subst hk; exact lo
      by_cases hk' : k = i + 1
      · subst hk'; exact hi
      · exact rest k (by omega_using [h1, hk, hk']) (by omega_using [h2])

/-- Every argument of `sig` is public. -/
def argsPublic (sig : Sig) : Bool := (sig.params.flatMap (·.2.pubs)).all id

/-- The slots of public arguments are the same in two runs. -/
theorem slots_pub {sig : Sig} (hp : argsPublic sig = true) {s₁ s₂ : State}
    (h : ∀ i, (sig.params.flatMap (·.2.pubs)).getD i false = true →
      ((stackArgs sig s₁).getD i 0).setWidth ((widths sig).getD i 64) =
        ((stackArgs sig s₂).getD i 0).setWidth ((widths sig).getD i 64)) :
    ∀ i < slots sig, arg s₁ i = arg s₂ i := by
  intro i hi
  refine slots_eq (widths sig) 0 (widths_mem sig) (fun n => ?_) i (Nat.zero_le _) (by rw [Nat.zero_add]; exact hi)
  by_cases hn : n < (sig.params.flatMap (·.2.pubs)).length
  · refine h n ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    exact List.all_eq_true.mp hp _ (List.getElem_mem hn)
  · have hl : ∀ s, (stackArgs sig s).length ≤ n := fun s => by
      rw [stackArgs_length, ← Sig.pubs_length sig.params abi.ptrBits]; exact Nat.le_of_not_lt hn
    show ((stackArgs sig s₁).getD n 0).setWidth _ = ((stackArgs sig s₂).getD n 0).setWidth _
    have hz : ∀ s, (stackArgs sig s).getD n 0 = 0 := fun s => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (hl s)]; rfl
    rw [hz, hz]

/-! ## The states the code runs from -/

/-- The slots that the copies are written to. -/
theorem copies_region {m : Nat} {e : BitVec 32} (hd : argDrop m ≤ e.toNat) :
    (⟨(e - BitVec.ofNat 32 (argDrop m)).setWidth 64 + 4, 4 * m⟩ : Region) = argsAt (e - BitVec.ofNat 32 (argDrop m)) m := by
  obtain ⟨-, -, -, h4⟩ := argFrame_ok m
  have hl := e.isLt
  have hn := sub_toNat hd
  have e4 : (e - BitVec.ofNat 32 (argDrop m) + 4).setWidth 64 = (e - BitVec.ofNat 32 (argDrop m)).setWidth 64 + 4 :=
    addr_eq (k := 4) (by rw [hn]; omega_using [hd, hl, h4])
  rw [argsAt, e4]

/-- The frame record holds the caller's `ebp`. -/
theorem frameEntered_record {m : Nat} {s : State} (hd : argDrop m ≤ (s.gpr .esp).toNat)
    (hf : (s.gpr .esp).toNat + 4 + 4 * m ≤ 2 ^ 32) :
    (frameEntered m s).mem.readW ((s.gpr .esp - BitVec.ofNat 32 (4 * 1)).setWidth 64) 32 = s.gpr .ebp := by
  obtain ⟨h1, h2, h3, h4⟩ := argFrame_ok m
  have he := entry_esp m s
  have hl := (s.gpr .esp).isLt
  have hn := sub_toNat hd
  obtain ⟨f, -⟩ := copiedState_mem (bytes := argDrop m) (u := allocFrame (argFrame m) (recorded s)) m
    (by rw [he, hn]; omega_using [hd, hf, h4]) (by omega_using [h1, h4])
  have hp := pushed_word (rs := [.ebp]) (s := s) (by decide) (by show 4 * 1 ≤ _; omega_using [hd, h4]) (i := 0) (by decide)
  rw [pushed_esp] at hp
  refine (f.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)).trans
    (Eq.trans (congrArg (fun a => (recorded s).mem.readW (BitVec.setWidth 64 a) 32) (BitVec.add_zero _).symm) hp)
  rw [List.mem_singleton.mp hr, he, copies_region hd]
  intro x hx hc
  have hx := (below_contains (e := s.gpr .esp) (d := 4 * 1) (by omega_using [hd, h4])).mp hx
  by_cases h0 : m = 0
  · subst h0; simp only [argsAt, Region.Contains] at hc; omega_using [hc]
  · rw [argsAt_contains (by rw [hn]; omega_using [hd, hl, h1, h4]) (Nat.pos_of_ne_zero h0), hn] at hc
    omega_using [hx, hc, h1, h4, hd]

section
variable {A : Abi isa} {sig : Sig} {j : Nat} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
  {n : Nat}

/-- The contract the framed code meets. -/
local notation "K" => fun n => sig.contract A pre post wa n leak

theorem movedTo_st (m : Nat) (hm : m = slots sig) {s : State} (hs : (K (n + argDrop m)).pre s) (h : MoveAbi A sig j) :
    MovedTo sig j wa (argDrop m) s (movedSt m j wa s) := by
  subst hm
  have hr := h.room hs
  have hM := frameEntered_moved (m := slots sig) (s := s) (by omega_using [hr.1]) hr.2
  exact ⟨⟨hM.esp, hM.room, hM.args, hM.mem, hM.syms⟩, rfl, rfl⟩

/-- The arguments of the caller are readable. -/
theorem args_mem (h : MoveAbi A sig j) {s : State} (hs : (K n).pre s) (h0 : slots sig ≠ 0) :
    argsAt (s.gpr .esp) (slots sig) ∈ s.rd ++ s.wr := by
  obtain ⟨-, hrd, hwr, -⟩ := h.pre_iff.mp hs
  have ha : (argsAt (s.gpr .esp) (slots sig), wa) ∈ allRegionsL sig wa s := by
    rw [allRegionsL]; simp only [h0, ite_false]; exact List.mem_append_right _ (List.mem_singleton_self _)
  cases wa with
  | false =>
    exact List.mem_append_left _ (List.mem_of_mem_take (hrd ▸ List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨ha, rfl⟩, rfl⟩))
  | true => exact List.mem_append_right _ (hwr ▸ List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨ha, rfl⟩, rfl⟩)

/-- The writable regions of the caller lie outside the stack that it lets the function use and its
return address. -/
theorem wr_out (h : MoveAbi A sig j) {s : State} (hs : (K n).pre s) : ∀ r ∈ s.wr, ∀ q ∈ abi.reserved n s, q.Disjoint r := by
  obtain ⟨-, -, hwr, -, hres, -⟩ := h.pre_iff.mp hs
  intro r hr q hq
  rw [hwr] at hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  exact hres q hq a (List.mem_filter.mp ha).1

/-- The code in the frame changes memory only within the caller's buffers and the stack below it. -/
theorem inner_frame (h : MoveAbi A sig j) {c : Prog isa} (hns : NoSp c) (hd : stackUse c ≤ n) {s σ' : State}
    {t : List Leak} (hs : (K (n + argDrop (slots sig))).pre s)
    (he : Exec isa c (movedSt (slots sig) j wa s) t σ') :
    Frame ((movedSt (slots sig) j wa s).wr ++ [below (s.gpr .esp - BitVec.ofNat 32 (argDrop (slots sig))) n])
      (movedSt (slots sig) j wa s).mem σ'.mem := by
  have hr := (h.room hs).1
  have e : (movedSt (slots sig) j wa s).gpr .esp = s.gpr .esp - BitVec.ofNat 32 (argDrop (slots sig)) := frameEntered_esp _ _
  have hn : n ≤ (s.gpr .esp - BitVec.ofNat 32 (argDrop (slots sig))).toNat := by
    rw [sub_toNat (by omega_using [hr])]; omega_using [hr]
  have f := Exec.frameSp he hns (by rw [e]; exact Nat.le_trans hd hn)
  rw [e] at f
  exact Frame.below_mono f hd hn

/-- A region that is apart from all that the code in the frame writes. -/
theorem inner_keep {s : State} {R : Region}
    (hw : ∀ r ∈ s.wr, R.Disjoint r) (ha : slots sig ≠ 0 → wa = true →
      R.Disjoint (argsAt (s.gpr .esp - BitVec.ofNat 32 (argDrop (slots sig))) (slots sig)))
    (hb : R.Disjoint (below (s.gpr .esp - BitVec.ofNat 32 (argDrop (slots sig))) n)) :
    ∀ r ∈ (movedSt (slots sig) j wa s).wr ++ [below (s.gpr .esp - BitVec.ofNat 32 (argDrop (slots sig))) n],
      R.Disjoint r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases mem_movedWr hr with hr | ⟨h0, hw', rfl⟩
    · exact hw r hr
    · exact ha h0 hw'
  · rw [List.mem_singleton.mp hr]; exact hb

/-- The function's frame record, as a region. -/
abbrev recordAt (e : BitVec 32) : Region := below e (4 * 1)

/-- The record survives the code in the frame. -/
theorem inner_record (h : MoveAbi A sig j) {c : Prog isa} (hns : NoSp c) (hd : stackUse c ≤ n) {s σ' : State}
    {t : List Leak} (hs : (K (n + argDrop (slots sig))).pre s)
    (he : Exec isa c (movedSt (slots sig) j wa s) t σ') :
    σ'.mem.readW ((s.gpr .esp - BitVec.ofNat 32 (4 * 1)).setWidth 64) 32 = s.gpr .ebp := by
  obtain ⟨h1, h2, h3, h4⟩ := argFrame_ok (slots sig)
  obtain ⟨hr, hf⟩ := h.room hs
  have hl := (s.gpr .esp).isLt
  have hdr : argDrop (slots sig) ≤ (s.gpr .esp).toNat := by omega_using [hr]
  have hn := sub_toNat hdr
  have hbel := below_reserved (s := s) (n := n + argDrop (slots sig)) (by omega_using [h4]) hr
  refine ((inner_frame h hns hd hs he).readW (r := recordAt (s.gpr .esp)) (Region.contains_self _ _)
    (inner_keep (fun r hr' => ?_) (fun h0 _ x hx hc => ?_) (fun x hx hc => ?_)) (by decide)).trans
      (frameEntered_record hdr hf)
  · exact Region.Disjoint.sub_left (wr_out h hs r hr' _ hbel) (below_sub (by omega_using [h4]) hr)
  · rw [below_contains (by omega_using [hdr, h4])] at hx
    rw [argsAt_contains (by rw [hn]; omega_using [hdr, hl, h1, h4]) (Nat.pos_of_ne_zero h0), hn] at hc
    omega_using [hx, hc, h1, h4, hdr]
  · rw [below_contains (by omega_using [hdr, h4])] at hx
    rw [below_contains (by rw [hn]; omega_using [hr]), hn] at hc
    omega_using [hx, hc, h4, hdr]

/-- The memory `framed_run` ends with differs from the inner code's only in the frame. -/
theorem end_frame {m : Nat} {s σ' u : State} (hd : argDrop m ≤ (s.gpr .esp).toNat) (e : FramedEnd wa m s σ' u) :
    Frame [below (s.gpr .esp) (argDrop m)] σ'.mem u.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := argFrame_ok m
  have hl := (s.gpr .esp).isLt
  have hn := sub_toNat hd
  have hF : Region.Sub ⟨(s.gpr .esp - BitVec.ofNat 32 (argDrop m)).setWidth 64, argFrame m⟩
      (below (s.gpr .esp) (argDrop m)) := Region.sub_prefix (by omega_using [h4])
  have one : ∀ {R : Region} {M M' : Mem}, Region.Sub R (below (s.gpr .esp) (argDrop m)) → Frame [R] M M' →
      Frame [below (s.gpr .esp) (argDrop m)] M M' := fun hR f =>
    Frame.sub f fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact hR⟩
  rw [e.mem]
  refine Frame.trans (Frame.trans ?_ (one hF (lose_frame _ _ _ _)))
    (one (below_sub (a := 4 * 1) (by omega_using [h4]) hd) (lose_frame _ _ _ _))
  cases wa with
  | false => exact Frame.refl _ _
  | true => exact one hF (owMem_frame m fun i hi => slot_frame hd hi)

/-- The run of the framed code, from the caller's state, and what the contracts of the two say. -/
theorem framed_runs (h : MoveAbi A sig j) (hloc : EntryLocal A.ptrBits sig pre post leak) {c : Prog isa}
    (hv : Verified target c (K n)) (hns : NoSp c) (hd : stackUse c ≤ n) (hM : argFrame (slots sig) ≤ frameMax)
    {s : State} (hs : (K (n + argDrop (slots sig))).pre s) :
    ∃ t σ' u, Exec isa c (movedSt (slots sig) j wa s) t σ' ∧ (K n).pre (movedSt (slots sig) j wa s) ∧
      Exec isa (framedThen (slots sig) (afterOf wa (slots sig)) c) s (framedTrace wa (slots sig) (s.gpr .esp) t) u ∧
      FramedEnd wa (slots sig) s σ' u ∧ abiPreserved s u ∧ (K (n + argDrop (slots sig))).post s u := by
  obtain ⟨h1, h2, h3, h4⟩ := argFrame_ok (slots sig)
  obtain ⟨hr, hf⟩ := h.room hs
  have hdr : argDrop (slots sig) ≤ (s.gpr .esp).toNat := by omega_using [hr]
  have hm := movedTo_st _ rfl hs h
  have hd' : 4 + 4 * slots sig ≤ argDrop (slots sig) := by omega_using [h1, h4]
  have hσ := contract_pre_moved h hloc hd' hs hm
  obtain ⟨t, σ', he, habi, hpost⟩ := hv.1 _ hσ
  obtain ⟨u, hu, e⟩ := framed_run hM hns hdr hf (args_mem h hs) (inner_record h hns hd hs he) he
  have hEnd := end_frame hdr e
  have hbel := below_reserved (s := s) (n := n + argDrop (slots sig)) (by omega_using [h4]) hr
  refine ⟨t, σ', u, he, hσ, hu, e, ⟨fun r hr' => ?_, ?_⟩, ?_⟩
  · by_cases h1 : r = .esp
    · rw [h1]; exact e.esp
    by_cases h2 : r = .ebp
    · rw [h2]; exact e.ebp
    rw [e.gpr r h1 h2, habi.1 r hr']
    exact frameEntered_gpr _ s (by rintro rfl; simp [calleeSaved] at hr') h1 h2
  · have hret := Scrub.ret_slot_disjoint hr
    have hsub := below_split hr
    have hret0 : (⟨(s.gpr .esp).setWidth 64, 4⟩ : Region) ∈ abi.reserved (n + argDrop (slots sig)) s := by
      simp only [abi]; exact List.mem_cons_self ..
    refine (hEnd.readW (Region.contains_self _ _) (fun r hr' => ?_) (by decide)).trans
      (((inner_frame h hns hd hs he).readW (Region.contains_self _ _)
        (inner_keep (fun r hr' => wr_out h hs r hr' _ hret0) (fun h0 _ => ?_) ?_) (by decide)).trans
        (Frame.readW (rs := [below (s.gpr .esp) (argDrop (slots sig))]) (fun x hx => hm.st.mem x fun hc =>
          hx _ (List.mem_singleton_self _) hc) (Region.contains_self _ _) (fun r hr' => ?_) (by decide)))
    · rw [List.mem_singleton.mp hr']; exact (hret _ (List.mem_singleton_self _)).sub_right hsub.1
    · exact ((hret _ (List.mem_singleton_self _)).sub_right hsub.1).sub_right
        (argsAt_sub_below hdr hd' (Nat.pos_of_ne_zero h0))
    · exact (hret _ (List.mem_singleton_self _)).sub_right hsub.2
    · rw [List.mem_singleton.mp hr']; exact (hret _ (List.mem_singleton_self _)).sub_right hsub.1
  · refine contract_post_moved h hloc hd' hs hm hpost (e.gpr _ (by decide) (by decide)) (e.gpr _ (by decide) (by decide))
      fun b hb x hx => hEnd x fun r hr' hc => ?_
    rw [List.mem_singleton.mp hr'] at hc
    exact h.out hs (by omega_using [h4]) b hb x ((below_split hr).1 x hc) hx

/-! ## No residue -/

/-- A region of the caller's is one of the inner code's, but for the caller's arguments. -/
theorem regions_cases (h : MoveAbi A sig j) {s : State} (hs : (K (n + argDrop (slots sig))).pre s) {r : Region}
    (hr : r ∈ s.rd ++ s.wr) : r ∈ (movedSt (slots sig) j wa s).rd ++ (movedSt (slots sig) j wa s).wr ∨
      (slots sig ≠ 0 ∧ r = argsAt (s.gpr .esp) (slots sig)) := by
  have hd0 : 0 < argDrop (slots sig) := by have := (argFrame_ok (slots sig)).2.2.2; omega_using [this]
  have hm := movedTo_st _ rfl hs h
  obtain ⟨-, hrd, hwr, -⟩ := h.pre_iff.mp hs
  obtain ⟨-, hdrop, htake, hw⟩ := moved_perms h hs hd0 hm
  have hall := (allRegions_moved h hs hd0 hm.st).2
  have key : ∀ (p : Region × Bool → Bool), r ∈ ((allRegionsL sig wa s).filter p).map (·.1) →
      r ∈ ((allRegionsL sig wa (movedSt (slots sig) j wa s)).filter p).map (·.1) ∨
        (slots sig ≠ 0 ∧ r = argsAt (s.gpr .esp) (slots sig)) := by
    intro p hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hp⟩ := List.mem_filter.mp ha
    rcases List.mem_append.mp ha with ha | ha
    · left; rw [hall]
      exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ ha, hp⟩, rfl⟩
    · right
      by_cases h0 : slots sig = 0
      · simp only [h0, ite_true, List.not_mem_nil] at ha
      · simp only [h0, ite_false, List.mem_singleton] at ha; subst ha; exact ⟨h0, rfl⟩
  rcases List.mem_append.mp hr with hr | hr
  · rw [← List.take_append_drop (s.rd.length - j) s.rd, hrd, ← hdrop] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (key _ hr).imp_left fun h => List.mem_append_left _ (List.mem_of_mem_take (htake ▸ h))
    · exact .inl (List.mem_append_left _ (List.mem_of_mem_drop hr))
  · rw [hwr] at hr
    exact (key _ hr).imp_left fun h => List.mem_append_right _ (hw ▸ h)

/-- `eax` after the copies is the last argument. -/
theorem frameEntered_eax {m : Nat} {s : State} (hd : argDrop (m + 1) ≤ (s.gpr .esp).toNat)
    (hf : (s.gpr .esp).toNat + 4 + 4 * (m + 1) ≤ 2 ^ 32) : (frameEntered (m + 1) s).gpr .eax = arg s m := by
  rw [← (frameEntered_moved hd hf).args m (Nat.lt_succ_self m)]
  rw [arg, show argAddr (frameEntered (m + 1) s) m = addr ((frameEntered (m + 1) s).gpr .esp) (4 + 4 * m) from rfl]
  simp only [frameEntered, copiedState, copyState, State.setReg, copiedState_esp, reduceCtorEq, ite_true, ite_false]
  rw [Mem.readW_writeW_self32]

/-- The states the code in the frame runs from agree outside its regions where the caller's do, if the
arguments are the same. -/
theorem frameEntered_outside (h : MoveAbi A sig j) {s₁ s₂ : State} (hs₁ : (K (n + argDrop (slots sig))).pre s₁)
    (hs₂ : (K (n + argDrop (slots sig))).pre s₂) (ho : Outside 0 s₁ s₂) (hargs : ∀ i < slots sig, arg s₁ i = arg s₂ i) :
    Outside 0 (movedSt (slots sig) j wa s₁) (movedSt (slots sig) j wa s₂) := by
  obtain ⟨h1, h2, h3, h4⟩ := argFrame_ok (slots sig)
  obtain ⟨ord, owr, oreg, ores, -, -, -, -, oxmm, omm, ommx, omxcsr, omcdt, omem⟩ := ho
  have esp := oreg .esp (by decide) (by decide)
  have m₁ := movedTo_st _ rfl hs₁ h
  have m₂ := movedTo_st _ rfl hs₂ h
  obtain ⟨hr₁, hf₁⟩ := h.room hs₁
  obtain ⟨hr₂, hf₂⟩ := h.room hs₂
  have hdr₁ : argDrop (slots sig) ≤ (s₁.gpr .esp).toNat := by omega_using [hr₁]
  have hdr₂ : argDrop (slots sig) ≤ (s₂.gpr .esp).toNat := by omega_using [hr₂]
  have hl := (s₁.gpr .esp).isLt
  have hn := sub_toNat hdr₁
  have hres : s₁.gpr .eax = s₂.gpr .eax ∧ s₁.gpr .edx = s₂.gpr .edx := by
    rw [BitVec.ushiftRight_zero, BitVec.ushiftRight_zero] at ores
    exact (append32_inj ores).symm
  have e₁ : (movedSt (slots sig) j wa s₁).gpr .esp = s₁.gpr .esp - BitVec.ofNat 32 (argDrop (slots sig)) := frameEntered_esp _ _
  have e₂ : (movedSt (slots sig) j wa s₂).gpr .esp = s₂.gpr .esp - BitVec.ofNat 32 (argDrop (slots sig)) := frameEntered_esp _ _
  have eax : (frameEntered (slots sig) s₁).gpr .eax = (frameEntered (slots sig) s₂).gpr .eax := by
    revert hargs hdr₁ hdr₂ hf₁ hf₂
    cases slots sig with
    | zero => intro _ _ _ _ _; exact hres.1
    | succ m =>
      intro hargs hf₁ hf₂ hdr₁ hdr₂
      rw [frameEntered_eax hdr₁ hf₁, frameEntered_eax hdr₂ hf₂]; exact hargs m (Nat.lt_succ_self m)
  have edx : (frameEntered (slots sig) s₁).gpr .edx = (frameEntered (slots sig) s₂).gpr .edx := by
    rw [frameEntered_gpr _ _ (by decide) (by decide) (by decide), frameEntered_gpr _ _ (by decide) (by decide) (by decide)]
    exact hres.2
  obtain ⟨-, -, c₁, z₁, f₁, o₁, x₁, a₁, b₁, d₁, g₁⟩ :=
    copiedState_keep (argDrop (slots sig)) (allocFrame (argFrame (slots sig)) (recorded s₁)) (slots sig)
  obtain ⟨-, -, c₂, z₂, f₂, o₂, x₂, a₂, b₂, d₂, g₂⟩ :=
    copiedState_keep (argDrop (slots sig)) (allocFrame (argFrame (slots sig)) (recorded s₂)) (slots sig)
  refine ⟨?_, ?_, fun r h0 h2 => ?_, ?_, c₁.trans c₂.symm, z₁.trans z₂.symm, f₁.trans f₂.symm, o₁.trans o₂.symm,
    x₁.trans (Eq.trans oxmm x₂.symm), a₁.trans (Eq.trans omm a₂.symm), b₁.trans (Eq.trans ommx b₂.symm),
    d₁.trans (Eq.trans omxcsr d₂.symm), g₁.trans (Eq.trans omcdt g₂.symm), fun x hx => ?_⟩
  · show movedRd _ _ _ _ _ = movedRd _ _ _ _ _; simp only [movedRd, ord, esp]
  · show movedWr _ _ _ _ = movedWr _ _ _ _; simp only [movedWr, owr, esp]
  · show (frameEntered _ s₁).gpr r = (frameEntered _ s₂).gpr r
    by_cases h3 : r = .esp
    · rw [h3, frameEntered_esp, frameEntered_esp, esp]
    by_cases h4 : r = .ebp
    · rw [h4, frameEntered_ebp, frameEntered_ebp, esp]
    rw [frameEntered_gpr _ _ h0 h3 h4, frameEntered_gpr _ _ h0 h3 h4]; exact oreg r h0 h2
  · show ((frameEntered _ s₁).gpr .edx ++ (frameEntered _ s₁).gpr .eax) >>> 0 = ((frameEntered _ s₂).gpr .edx ++ (frameEntered _ s₂).gpr .eax) >>> 0
    rw [eax, edx]
  · by_cases hc : slots sig ≠ 0 ∧ (argsAt ((movedSt (slots sig) j wa s₁).gpr .esp) (slots sig)).Contains x 1
    · exact argByte (m := slots sig) (by rw [e₁, e₂, esp]) (fun i hi => (m₁.st.args i hi).trans
        ((hargs i hi).trans (m₂.st.args i hi).symm)) (by rw [e₁, hn]; omega_using [hdr₁, hl, h1, h4]) hc.2
    · have hs : s₁.mem x = s₂.mem x := by
        by_cases hb : slots sig ≠ 0 ∧ (argsAt (s₁.gpr .esp) (slots sig)).Contains x 1
        · exact argByte esp hargs hf₁ hb.2
        · refine omem x fun r hr hx' => ?_
          rcases regions_cases h hs₁ hr with hr | ⟨h0, rfl⟩
          · exact hx r hr hx'
          · exact hb ⟨h0, hx'⟩
      have hcopy : ∀ {s : State}, s.gpr .esp = s₁.gpr .esp → (frameEntered (slots sig) s).mem x = (recorded s).mem x := by
        intro s hsp
        have he := entry_esp (slots sig) s
        obtain ⟨f, -⟩ := copiedState_mem (bytes := argDrop (slots sig))
          (u := allocFrame (argFrame (slots sig)) (recorded s)) (slots sig)
          (by rw [he, hsp, hn]; omega_using [hdr₁, hf₁, h4]) (by omega_using [h1, h4])
        refine f x fun r hr hx' => ?_
        rw [List.mem_singleton.mp hr, he, hsp] at hx'
        rw [copies_region hdr₁] at hx'
        by_cases h0 : slots sig = 0
        · rw [h0] at hx'; simp only [argsAt, Region.Contains] at hx'; omega_using [hx']
        · exact hc ⟨h0, by rw [e₁]; exact hx'⟩
      show (frameEntered _ s₁).mem x = (frameEntered _ s₂).mem x
      rw [hcopy rfl, hcopy esp.symm]
      show s₁.mem.writeW ((s₁.gpr .esp - 4).setWidth 64) (s₁.gpr .ebp) x =
        s₂.mem.writeW ((s₂.gpr .esp - 4).setWidth 64) (s₂.gpr .ebp) x
      rw [← esp, ← oreg .ebp (by decide) (by decide)]
      exact writeW_congr (.inr hs)

theorem frameEntered_unknowns (m : Nat) (s : State) : (frameEntered m s).unknowns = s.unknowns := (copiedState_keep _ _ _).2.1

/-- Code with a frame record returns without secret residue if the code in the frame does. -/
theorem framed_noResidue (h : MoveAbi A sig j) (hloc : EntryLocal A.ptrBits sig pre post leak) {c : Prog isa}
    {rb : Nat} (hv : Verified target c (K n)) (hr : NoResidue c (K n) rb) (hns : NoSp c) (hd : stackUse c ≤ n)
    (hM : argFrame (slots sig) ≤ frameMax)
    (hni : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, isa.fnAddr s₁ n = isa.fnAddr s₂ n) (hp : argsPublic sig = true) :
    NoResidue (framedThen (slots sig) (afterOf wa (slots sig)) c) (K (n + argDrop (slots sig))) rb := by
  intro s₁ s₂ T₁ T₂ v₁ v₂ hs₁ hs₂ hpub ho hu x₁ x₂
  obtain ⟨h1, h2, h3, h4⟩ := argFrame_ok (slots sig)
  obtain ⟨t₁, σ₁, u₁, e₁, p₁, y₁, d₁, -, -⟩ := framed_runs h hloc hv hns hd hM hs₁
  obtain ⟨t₂, σ₂, u₂, e₂, p₂, y₂, d₂, -, -⟩ := framed_runs h hloc hv hns hd hM hs₂
  obtain ⟨-, rfl⟩ := Exec.det x₁ y₁
  obtain ⟨-, rfl⟩ := Exec.det x₂ y₂
  have m₁ := movedTo_st _ rfl hs₁ h
  have m₂ := movedTo_st _ rfl hs₂ h
  have hd' : 4 + 4 * slots sig ≤ argDrop (slots sig) := by omega_using [h1, h4]
  have hpub' := contract_pub_moved h hloc hd' hs₁ hs₂ m₁.st m₂.st hpub
  have hargs := slots_pub hp (h.pub_iff.mp hpub).2.1
  have ho' := frameEntered_outside h hs₁ hs₂ ho hargs
  have hu' : (movedSt (slots sig) j wa s₁).unknowns = (movedSt (slots sig) j wa s₂).unknowns :=
    (frameEntered_unknowns _ _).trans (Eq.trans hu (frameEntered_unknowns _ _).symm)
  obtain ⟨hO, hF⟩ := hr _ _ _ _ _ _ p₁ p₂ hpub' ho' hu' e₁ e₂
  have hU : σ₁.unknowns = σ₂.unknowns :=
    (Exec.path e₁ (r₁ := []) (r₂ := []) e₂ hns (h.scr.pub _ _ (h.pub_iff.mp hpub').1.1)
      (hni _ _ (h.pub_iff.mp hpub').1.1) (by rw [hv.2.1 _ _ _ _ _ _ p₁ p₂ hpub' e₁ e₂]) hu').2
  have esp := ho.2.2.1 .esp (by decide) (by decide)
  obtain ⟨hr₁, hf₁⟩ := h.room hs₁
  obtain ⟨hr₂, hf₂⟩ := h.room hs₂
  have hdr₁ : argDrop (slots sig) ≤ (s₁.gpr .esp).toNat := by omega_using [hr₁]
  have hl := (s₁.gpr .esp).isLt
  have hn := sub_toNat hdr₁
  obtain ⟨qrd, qwr, qreg, qres, qc, qz, qs, qo, qx, qm, qmm, qmx, qmc, qmem⟩ := hO
  have ecx := qreg .ecx (by decide) (by decide)
  refine ⟨⟨by rw [d₁.rd, d₂.rd]; exact ho.1, by rw [d₁.wr, d₂.wr]; exact ho.2.1, fun r h0 h2 => ?_, ?_,
    by rw [d₁.cf, d₂.cf, qc], by rw [d₁.zf, d₂.zf, qz], by rw [d₁.sf, d₂.sf, qs], by rw [d₁.of, d₂.of, qo],
    by rw [d₁.xmm, d₂.xmm, qx], by rw [d₁.mm, d₂.mm, qm], by rw [d₁.mmx, d₂.mmx, qmm],
    by rw [d₁.mxcsr, d₂.mxcsr, qmx], by rw [d₁.mcdt, d₂.mcdt, qmc], fun x hx => ?_⟩, ?_⟩
  · by_cases h3 : r = .esp
    · rw [h3, d₁.esp, d₂.esp, esp]
    by_cases h4 : r = .ebp
    · rw [h4, d₁.ebp, d₂.ebp]; exact ho.2.2.1 .ebp (by decide) (by decide)
    rw [d₁.gpr r h3 h4, d₂.gpr r h3 h4]; exact qreg r h0 h2
  · rw [d₁.gpr .eax (by decide) (by decide), d₁.gpr .edx (by decide) (by decide),
      d₂.gpr .eax (by decide) (by decide), d₂.gpr .edx (by decide) (by decide)]; exact qres
  · rw [d₁.rd, d₁.wr] at hx
    rw [d₁.mem, d₂.mem, ← esp, ← hU, ← ecx]
    refine Scrub.lose_congr (Scrub.lose_congr ?_ _ _ _) _ _ _
    by_cases hc : slots sig ≠ 0 ∧ (argsAt (s₁.gpr .esp - BitVec.ofNat 32 (argDrop (slots sig))) (slots sig)).Contains x 1
    · have hc' := (argsAt_contains (by rw [hn]; omega_using [hdr₁, hl, h1, h4]) (Nat.pos_of_ne_zero hc.1)).mp hc.2
      cases hw : wa with
      | true => exact owMem_congr _ (by rw [hn]; omega_using [hdr₁, hl, h1, h4]) (.inl hc')
      | false =>
        -- The code in the frame cannot write the copies.
        have same : ∀ {s σ' : State} {t : List Leak}, s.gpr .esp = s₁.gpr .esp → (K (n + argDrop (slots sig))).pre s →
            Exec isa c (movedSt (slots sig) j wa s) t σ' → σ'.mem x = (movedSt (slots sig) j wa s).mem x := by
          intro s σ' t hsp hs he
          have hrs := (h.room hs).1
          have hbel := below_reserved (s := s) (n := n + argDrop (slots sig)) (by omega_using [h4]) hrs
          rw [← hsp] at hc hc' hn hdr₁
          refine inner_frame h hns hd hs he x fun r hr hx' => inner_keep
            (R := argsAt (s.gpr .esp - BitVec.ofNat 32 (argDrop (slots sig))) (slots sig)) (fun r hr => ?_)
            (fun _ hw' => absurd (hw'.symm.trans hw) (by decide)) (fun y hy hb => ?_) r hr x hc.2 hx'
          · exact ((wr_out h hs r hr _ hbel).sub_left (below_split hrs).1).sub_left
              (argsAt_sub_below hdr₁ hd' (Nat.pos_of_ne_zero hc.1))
          · rw [argsAt_contains (by rw [hn]; omega_using [hdr₁, hl, h1, h4, hsp, (s.gpr .esp).isLt]) (Nat.pos_of_ne_zero hc.1)] at hy
            rw [below_contains (by rw [hn]; omega_using [hrs])] at hb
            omega_using [hy, hb]
        show σ₁.mem x = σ₂.mem x
        rw [same rfl hs₁ e₁, same esp.symm hs₂ e₂]
        exact argByte (m := slots sig) (by rw [m₁.st.esp, m₂.st.esp, esp]) (fun i hi => (m₁.st.args i hi).trans
          ((hargs i hi).trans (m₂.st.args i hi).symm)) (by rw [m₁.st.esp, hn]; omega_using [hdr₁, hl, h1, h4])
          (by rw [m₁.st.esp]; exact hc.2)
    · have hq : σ₁.mem x = σ₂.mem x := by
        refine qmem x fun r hr hx' => ?_
        have hr : r ∈ (movedSt (slots sig) j wa s₁).rd ++ (movedSt (slots sig) j wa s₁).wr := by
          rw [← (Exec.rdwr e₁).1, ← (Exec.rdwr e₁).2]; exact hr
        rcases List.mem_append.mp hr with hr | hr
        · rcases mem_movedRd hr with hr | ⟨h0, -, rfl⟩
          · exact hx r (List.mem_append_left _ hr) hx'
          · exact hc ⟨h0, hx'⟩
        · rcases mem_movedWr hr with hr | ⟨h0, -, rfl⟩
          · exact hx r (List.mem_append_right _ hr) hx'
          · exact hc ⟨h0, hx'⟩
      cases wa with
      | false => exact hq
      | true => exact owMem_congr _ (by rw [hn]; omega_using [hdr₁, hl, h1, h4]) (.inr hq)
  · exact ⟨by rw [d₁.cf]; exact hF.1, by rw [d₁.zf]; exact hF.2.1, by rw [d₁.sf]; exact hF.2.2.1,
      by rw [d₁.of]; exact hF.2.2.2⟩

/-- Code that meets a contract meets it in a frame that holds its frame record and copies of its arguments,
with `argDrop (slots sig)` bytes of stack more. -/
theorem _root_.VG.Verified.framedX86 (h : MoveAbi A sig j) (hloc : EntryLocal A.ptrBits sig pre post leak)
    {c : Prog isa} (hv : Verified target c (K n)) (hns : NoSp c) (hd : stackUse c ≤ n)
    (hM : argFrame (slots sig) ≤ frameMax) (hsat : ∃ s, (K (n + argDrop (slots sig))).pre s) :
    Verified target (framedThen (slots sig) (afterOf wa (slots sig)) c) (K (n + argDrop (slots sig))) := by
  refine ⟨fun s hs => ?_, fun s₁ s₂ T₁ T₂ v₁ v₂ hs₁ hs₂ hpub x₁ x₂ => ?_, hsat⟩
  · obtain ⟨t, σ', u, -, -, hu, -, ha, hq⟩ := framed_runs h hloc hv hns hd hM hs
    exact ⟨_, u, hu, ha, hq⟩
  · obtain ⟨h1, -, -, h4⟩ := argFrame_ok (slots sig)
    obtain ⟨t₁, σ₁, u₁, e₁, p₁, y₁, -⟩ := framed_runs h hloc hv hns hd hM hs₁
    obtain ⟨t₂, σ₂, u₂, e₂, p₂, y₂, -⟩ := framed_runs h hloc hv hns hd hM hs₂
    have hpub' := contract_pub_moved h hloc (by omega_using [h1, h4]) hs₁ hs₂ (movedTo_st _ rfl hs₁ h).st
      (movedTo_st _ rfl hs₂ h).st hpub
    rw [(Exec.det x₁ y₁).1, (Exec.det x₂ y₂).1, hv.2.1 _ _ _ _ _ _ p₁ p₂ hpub' e₁ e₂,
      h.scr.pub _ _ (h.pub_iff.mp hpub).1.1]

theorem copyArgs_fpOk (m : Nat) : fpOk (.block (copyArgs m)) = true :=
  fpOk_block fun i hi => by
    simp only [copyArgs, Impl.StackScratch.X86.copyArg, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hi
    obtain ⟨_, -, rfl | rfl⟩ := hi <;> exact ⟨rfl, rfl⟩

theorem afterOf_fpOk (wa : Bool) (m : Nat) : fpOk (.block (afterOf wa m)) = true :=
  fpOk_block fun i hi => by
    cases wa with
    | false => cases hi
    | true =>
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hi
      exact ⟨rfl, rfl⟩

/-- The frame saves its record and sets `ebp` to it first, as `Code.fpSafe` asks, and nothing else writes `ebp`
unless the code in it does. -/
theorem framedThen_fpSafe {m : Nat} {after : List Instr} {c : Prog isa} (ha : fpOk (.block after) = true)
    (h : c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false) :
    (framedThen m after c).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false :=
  ⟨rfl, rfl, (fun h => nomatch h), ⟨rfl, (fun _ h => nomatch h)⟩, rfl, rfl, fun _ => ⟨keepsFp_of rfl, keepsFp_of rfl⟩,
    fpSafe_of_fpOk (copyArgs_fpOk m), h, fpSafe_of_fpOk ha⟩

/-- The same, as `fpOk`, for code that calls a function in a frame record. -/
theorem framedWiped_fpOk (m : Nat) {c : Prog isa} (h : fpOk c = true) : fpOk (framedWiped m c) = true := by
  have hb : fpOk (.frame (.alloc (argFrame m)) (.seq (.block (copyArgs m)) (.seq c (.block (overwriteArgs m))))
      (.free (argFrame m))) = true := fpOk_frame (by
    rw [fpOk_seq, copyArgs_fpOk, fpOk_seq, h, show overwriteArgs m = afterOf true m from rfl, afterOf_fpOk]; rfl)
  exact CodeWalk.fpWalk_record rfl rfl (fpOk_seq.trans ((congrArg (_ && ·) hb).trans rfl))

/-- `Verified.framedX86`, without secret residue. -/
theorem _root_.VG.VerifiedScrubbed.framedX86 (h : MoveAbi A sig j) (hloc : EntryLocal A.ptrBits sig pre post leak)
    {c : Prog isa} {rb : Nat} (hv : VerifiedScrubbed target c (K n) rb) (hns : NoSp c) (hd : stackUse c ≤ n)
    (hM : argFrame (slots sig) ≤ frameMax)
    (hni : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, isa.fnAddr s₁ n = isa.fnAddr s₂ n) (hp : argsPublic sig = true)
    (hsat : ∃ s, (K (n + argDrop (slots sig))).pre s) :
    VerifiedScrubbed target (framedThen (slots sig) (afterOf wa (slots sig)) c) (K (n + argDrop (slots sig))) rb :=
  ⟨hv.verified.framedX86 h hloc hns hd hM hsat, framed_noResidue h hloc hv.verified hv.noResidue hns hd hM hni hp,
    (fun ty _ h => by cases ty <;> cases h), fpSafe_of_verified (hv.verified.framedX86 h hloc hns hd hM hsat)
      (framedThen_fpSafe (afterOf_fpOk wa _) hv.fpSafe.sets)⟩

end

end VG.X86
