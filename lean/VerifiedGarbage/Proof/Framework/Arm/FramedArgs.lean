module

public import VerifiedGarbage.Proof.Framework.Arm.FramedRun
public import VerifiedGarbage.Proof.Framework.Arm.MovedContract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd

/-!
# A function with a frame record meets its contract (32-bit ARM)

`VerifiedScrubbed.framedArm`: code that meets a contract with `n` bytes of stack,
in constant time and without secret residue, does so in a frame that holds its
frame record and copies of its stack arguments (`Impl.Frame.Arm.framed`), with
`argDrop m` bytes of stack more for `m` argument slots. The contract must read the
memory only within the function's buffers (`EntryLocal`), and every argument on the
stack must be public (`slotsPublic`): the copies are left there.
-/

@[expose] public section

namespace VG.Arm.Rec

open VG.Impl.Frame.Arm
open VG.Arm.FrameStack
open Scrub (ScrubAbi)

/-! ## The arguments of two runs -/

theorem argByte_eq (p x : Addr) :
    p + BitVec.ofNat 64 (4 * ((x - p).toNat / 4)) + BitVec.ofNat 64 ((x - p).toNat % 4) = x := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.div_add_mod, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
    BitVec.sub_add_cancel]

/-- The bytes of the stack arguments are the same in states that have the same. -/
theorem argByte {m : Nat} {s₁ s₂ : State} (hs : s₁.sp = s₂.sp) (h : ∀ i < m, stackArg s₁ i = stackArg s₂ i)
    (hf : s₁.sp.toNat + 4 * m ≤ 2 ^ 32) {x : Addr} (hx : (argsAt s₁.sp m).Contains x 1) : s₁.mem x = s₂.mem x := by
  have hx : (x - State.addr s₁.sp).toNat + 1 ≤ 4 * m := hx
  have hd : (x - State.addr s₁.sp).toNat / 4 < m := Nat.div_lt_of_lt_mul (by omega_using [hx])
  have hr : (x - State.addr s₁.sp).toNat % 4 < 4 := Nat.mod_lt _ (by decide)
  have h := h _ hd
  have ha : ∀ i < m, stackArgAddr s₁ i = State.addr s₁.sp + BitVec.ofNat 64 (4 * i) := fun i hi =>
    addr_add (by omega_using [hf, hi])
  have ha₂ : ∀ i, stackArgAddr s₂ i = stackArgAddr s₁ i := fun i => by simp only [stackArgAddr, hs]
  rw [stackArg, stackArg, ha₂, ha _ hd] at h
  have h := congrArg (BitVec.extractLsb' (8 * ((x - State.addr s₁.sp).toNat % 4)) 8) h
  rw [← Mem.readW_byte _ _ hr, ← Mem.readW_byte _ _ hr, argByte_eq] at h
  exact h

theorem append32_inj {a b c d : BitVec 32} (h : a ++ b = c ++ d) : a = c ∧ b = d := by
  have h := congrArg BitVec.toNat h
  rw [BitVec.toNat_append, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_comm c.toNat,
    ← Nat.two_pow_add_eq_or_of_lt b.isLt, ← Nat.two_pow_add_eq_or_of_lt d.isLt] at h
  constructor <;> bv_omega

theorem writeW_congr {m₁ m₂ : Mem} {a x : Addr} {v : BitVec 32} (h : m₁ x = m₂ x) :
    m₁.writeW a v x = m₂.writeW a v x := by
  simp only [Mem.writeW, Mem.write, h]

theorem lose_congr {m₁ m₂ : Mem} {x : Addr} (h : m₁ x = m₂ x) (a : Addr) (k : Nat) (U : Nat → BitVec 32) :
    lose m₁ a k U x = lose m₂ a k U x := by simp only [lose, h]

/-- An argument of `w` bits at `l`, public if `p`, holds the whole slot `i` of the stack. -/
def coversSlot (i : Nat) : Loc × Bool × Nat → Bool
  | (.stack off b, p, w) => p && b == w && ((w == 32 && off / 4 == i) || (w == 64 && (off / 4 == i || off / 4 + 1 == i)))
  | _ => false

/-- Every slot of the stack arguments of `sig`, `m` of them, belongs to a public argument. -/
def slotsPublic (sig : Sig) (m : Nat) : Bool :=
  (List.range m).all fun i =>
    ((locs sig).zip ((sig.params.flatMap (·.2.pubs)).zip (widths sig))).any (coversSlot i)

/-- The slots of public arguments are the same in two runs. -/
theorem slots_pub {sig : Sig} {m : Nat} (hp : slotsPublic sig m = true) {s₁ s₂ : State}
    (h : ∀ i, (sig.params.flatMap (·.2.pubs)).getD i false = true →
      ((armArgs sig s₁).getD i 0).setWidth ((widths sig).getD i 64) =
        ((armArgs sig s₂).getD i 0).setWidth ((widths sig).getD i 64)) :
    ∀ i < m, stackArg s₁ i = stackArg s₂ i := by
  intro i hi
  obtain ⟨⟨l, p, w⟩, hm, hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hp i (List.mem_range.mpr hi))
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem hm
  rw [List.getElem_zip, List.getElem_zip, Prod.mk.injEq, Prod.mk.injEq] at he
  obtain ⟨el, ep, ew⟩ := he
  rw [List.length_zip, List.length_zip] at hk
  have hk₁ : k < (locs sig).length := by omega_using [hk]
  have hk₂ : k < (sig.params.flatMap (·.2.pubs)).length := by omega_using [hk]
  have hk₃ : k < (widths sig).length := by omega_using [hk]
  have ha : ∀ s, (armArgs sig s).getD k 0 = Loc.val s l := fun s => by
    rw [armArgs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk₁, el]; rfl
  have hw : (widths sig).getD k 64 = w := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₃, ew]; rfl
  have hq : (sig.params.flatMap (·.2.pubs)).getD k false = p := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂, ep]; rfl
  have h := h k
  rw [ha, ha, hw, hq] at h
  cases l with
  | reg r => cases hc
  | pair lo hi => cases hc
  | stack off b =>
    simp only [coversSlot, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hp', rfl⟩, hc⟩ := hc
    have h := h hp'
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, hc⟩
    · have h : ((stackArg s₁ (off / 4)).setWidth 64).setWidth 32 = ((stackArg s₂ (off / 4)).setWidth 64).setWidth 32 := h
      rwa [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq,
        BitVec.setWidth_eq] at h
    · have h : (stackArg s₁ (off / 4 + 1) ++ stackArg s₁ (off / 4)).setWidth 64 =
        (stackArg s₂ (off / 4 + 1) ++ stackArg s₂ (off / 4)).setWidth 64 := h
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq] at h
      obtain ⟨h1, h0⟩ := append32_inj h
      rcases hc with rfl | rfl
      · exact h0
      · exact h1

/-! ## The states the code runs from -/

section
variable {A : Abi isa} {sig : Sig} {j m : Nat} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
  {n : Nat}

/-- The contract the framed code meets. -/
local notation "K" => fun n => sig.contract A pre post wa n leak

theorem movedTo_st {s : State} (hs : (K (n + argDrop m)).pre s) (h : MoveAbi A sig j m) :
    MovedTo j (argDrop m) m s (movedSt m j s) := by
  have hr := h.room hs
  have hM := frameEntered_moved (m := m) (s := s) (by omega_using [hr.1]) hr.2
  exact ⟨⟨hM.sp, hM.room, hM.regs, hM.args, hM.mem, hM.syms⟩, rfl, rfl⟩

/-- The arguments of the caller are readable. -/
theorem args_mem (h : MoveAbi A sig j m) {s : State} (hs : (K n).pre s) (h0 : m ≠ 0) : argsAt s.sp m ∈ s.rd := by
  obtain ⟨-, hrd, -⟩ := h.pre_iff.mp hs
  refine List.mem_of_mem_take (hrd ▸ List.mem_map.mpr ⟨(argsAt s.sp m, false), List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩)
  rw [allRegionsL, argArea_slots h.slots]; simp only [h0, ite_false]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- The writable regions of the caller lie outside the stack that it lets the function use. -/
theorem wr_out (h : MoveAbi A sig j m) {s : State} (hs : (K n).pre s) : ∀ r ∈ s.wr, ∀ q ∈ abi.reserved n s, q.Disjoint r := by
  obtain ⟨-, -, hwr, -, hres, -⟩ := h.pre_iff.mp hs
  intro r hr q hq
  rw [hwr] at hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  exact hres q hq a (List.mem_filter.mp ha).1

/-- The code in the frame changes memory only within the caller's buffers and the stack below it. -/
theorem inner_frame (h : MoveAbi A sig j m) {c : Prog isa} (hd : armStack c ≤ n) {s σ' : State}
    {t : List Leak} (hs : (K (n + argDrop m)).pre s) (he : Exec isa c (movedSt m j s) t σ') :
    Frame (s.wr ++ [belowA (s.sp - BitVec.ofNat 32 (argDrop m)) n]) (movedSt m j s).mem σ'.mem := by
  have hr := (h.room hs).1
  have e : (movedSt m j s).sp = s.sp - BitVec.ofNat 32 (argDrop m) := frameEntered_sp _ _
  have hn : n ≤ (s.sp - BitVec.ofNat 32 (argDrop m)).toNat := by
    rw [sub_toNat' (by omega_using [hr])]; omega_using [hr]
  have f := Exec.frameSp he (by rw [e]; exact Nat.le_trans hd hn)
  rw [e] at f
  exact Frame.belowA_mono f hd hn

/-- A region that is apart from all that the code in the frame writes. -/
theorem inner_keep {s : State} {R : Region} (hw : ∀ r ∈ s.wr, R.Disjoint r)
    (hb : R.Disjoint (belowA (s.sp - BitVec.ofNat 32 (argDrop m)) n)) :
    ∀ r ∈ s.wr ++ [belowA (s.sp - BitVec.ofNat 32 (argDrop m)) n], R.Disjoint r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact hw r hr
  · rw [List.mem_singleton.mp hr]; exact hb

/-- The record survives the code in the frame. -/
theorem inner_record (h : MoveAbi A sig j m) {c : Prog isa} (hd : armStack c ≤ n) {s σ' : State}
    {t : List Leak} (hs : (K (n + argDrop m)).pre s) (he : Exec isa c (movedSt m j s) t σ') :
    σ'.mem.readW (State.addr (s.sp - BitVec.ofNat 32 8)) 32 = s.gpr .r11 := by
  obtain ⟨h1, h2, h3, h4⟩ := argFrame_ok m
  obtain ⟨hr, hf⟩ := h.room hs
  have hl := s.sp.isLt
  have hdr : argDrop m ≤ s.sp.toNat := by omega_using [hr]
  have h8 : 8 ≤ s.sp.toNat := by omega_using [hdr, h4]
  have hn := sub_toNat' hdr
  have hbel := below_reserved (s := s) (n := n + argDrop m) (by omega_using [h4]) hr
  have hc : (belowA s.sp 8).Contains (State.addr (s.sp - BitVec.ofNat 32 8)) (32 / 8) := by
    show (State.addr (s.sp - BitVec.ofNat 32 8) - State.addr (s.sp - BitVec.ofNat 32 8)).toNat + 4 ≤ 8
    rw [BitVec.sub_self]; decide
  refine ((inner_frame h hd hs he).readW (r := belowA s.sp 8) hc
    (inner_keep (fun r hr' => ?_) (fun x hx hc => ?_)) (by decide)).trans (frameEntered_record hdr hf)
  · exact Region.Disjoint.sub_left (wr_out h hs r hr' _ hbel) (belowA_sub (by omega_using [h4]) hr)
  · rw [below_contains h8] at hx
    rw [below_contains (by rw [hn]; omega_using [hr]), hn] at hc
    omega_using [hx, hc, h4, hdr]

/-- The memory `framed_run` ends with differs from the inner code's only in the frame. -/
theorem end_frame {m : Nat} {s σ' u : State} (hd : argDrop m ≤ s.sp.toNat) (e : FramedEnd m s σ' u) :
    Frame [belowA s.sp (argDrop m)] σ'.mem u.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := argFrame_ok m
  have hF : Region.Sub ⟨State.addr (s.sp - BitVec.ofNat 32 (argDrop m)), argFrame m⟩ (belowA s.sp (argDrop m)) :=
    Region.sub_prefix (by omega_using [h4])
  have hR : Region.Sub ⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩ (belowA s.sp (argDrop m)) :=
    belowA_sub (a := 8) (by omega_using [h4]) hd
  have one : ∀ {R : Region} {M M' : Mem}, Region.Sub R (belowA s.sp (argDrop m)) → Frame [R] M M' →
      Frame [belowA s.sp (argDrop m)] M M' := fun hR f =>
    Frame.sub f fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact hR⟩
  rw [e.mem]
  exact (one hF (lose_frame _ _ _ _)).trans (one hR (lose_frame _ _ _ _))

/-- The run of the framed code, from the caller's state, and what the contracts of the two say. -/
theorem framed_runs (h : MoveAbi A sig j m) (hloc : EntryLocal A.ptrBits sig pre post leak) {c : Prog isa}
    (hv : Verified target c (K n)) (hd : armStack c ≤ n) (hM : argFrame m < 256)
    {s : State} (hs : (K (n + argDrop m)).pre s) :
    ∃ t σ' u, Exec isa c (movedSt m j s) t σ' ∧ (K n).pre (movedSt m j s) ∧
      Exec isa (framed m c) s (framedTrace m s.sp t) u ∧
      FramedEnd m s σ' u ∧ abiPreserved s u ∧ (K (n + argDrop m)).post s u := by
  obtain ⟨h1, h2, h3, h4⟩ := argFrame_ok m
  obtain ⟨hr, hf⟩ := h.room hs
  have hdr : argDrop m ≤ s.sp.toNat := by omega_using [hr]
  have hm := movedTo_st hs h
  have hd0 : 0 < argDrop m := by omega_using [h4]
  have hd' : 4 * m ≤ argDrop m := by omega_using [h1, h4]
  have hσ := contract_pre_moved h hloc hd0 hd' hs hm
  obtain ⟨t, σ', he, habi, hpost⟩ := hv.1 _ hσ
  obtain ⟨u, hu, e⟩ := framed_run hM hdr hf (args_mem h hs) (inner_record h hd hs he) he
  have hEnd := end_frame hdr e
  refine ⟨t, σ', u, he, hσ, hu, e, ⟨fun r hr' => ?_, e.sp⟩, ?_⟩
  · by_cases h1 : r = .r11
    · rw [h1]; exact e.r11
    rw [e.gpr r h1, habi.1 r hr']
    exact frameEntered_gpr _ s h1 (by rintro rfl; revert hr'; decide)
  · refine contract_post_moved h hloc hd0 hd' hs hm hpost (e.gpr _ (by decide)) (e.gpr _ (by decide))
      fun b hb x hx => hEnd x fun r hr' hc => ?_
    rw [List.mem_singleton.mp hr'] at hc
    exact h.out hs hd0 b hb x ((below_split hr).1 x hc) hx

/-! ## No residue -/

/-- A region of the caller's is one of the inner code's, but for the caller's arguments. -/
theorem regions_cases (h : MoveAbi A sig j m) {s : State} (hs : (K (n + argDrop m)).pre s) {r : Region}
    (hr : r ∈ s.rd ++ s.wr) : r ∈ (movedSt m j s).rd ++ (movedSt m j s).wr ∨ (m ≠ 0 ∧ r = argsAt s.sp m) := by
  have hd0 : 0 < argDrop m := by have := (argFrame_ok m).2.2.2; omega_using [this]
  have hm := movedTo_st hs h
  obtain ⟨-, hrd, -⟩ := h.pre_iff.mp hs
  obtain ⟨-, hdrop, htake, -⟩ := moved_perms h hs hd0 hm
  have hall := (allRegions_moved h hs hd0 hm.st).2
  rcases List.mem_append.mp hr with hr | hr
  · rw [← List.take_append_drop (s.rd.length - j) s.rd, hrd, ← hdrop] at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      obtain ⟨ha, hp⟩ := List.mem_filter.mp ha
      rw [allRegionsL, argArea_slots h.slots] at ha
      rcases List.mem_append.mp ha with ha | ha
      · refine .inl (List.mem_append_left _ (List.mem_of_mem_take (i := (movedSt m j s).rd.length - j) ?_))
        rw [htake, hall]
        exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ ha, hp⟩, rfl⟩
      · right
        by_cases h0 : m = 0
        · simp only [h0, ite_true, List.not_mem_nil] at ha
        · simp only [h0, ite_false, List.mem_singleton] at ha; subst ha; exact ⟨h0, rfl⟩
    · exact .inl (List.mem_append_left _ (List.mem_of_mem_drop hr))
  · exact .inl (List.mem_append_right _ hr)

theorem recorded_congr {s₁ s₂ : State} (hsp : s₁.sp = s₂.sp) (h11 : s₁.gpr .r11 = s₂.gpr .r11)
    (hlr : s₁.gpr .lr = s₂.gpr .lr) {x : Addr} (h : s₁.mem x = s₂.mem x) : (recorded s₁).mem x = (recorded s₂).mem x := by
  show ((s₁.mem.writeW (State.addr (s₁.sp - BitVec.ofNat 32 8)) (s₁.gpr .r11)).writeW
    (State.addr (s₁.sp - BitVec.ofNat 32 8 + 4)) (s₁.gpr .lr)) x =
    ((s₂.mem.writeW (State.addr (s₂.sp - BitVec.ofNat 32 8)) (s₂.gpr .r11)).writeW
    (State.addr (s₂.sp - BitVec.ofNat 32 8 + 4)) (s₂.gpr .lr)) x
  rw [hsp, h11, hlr]
  exact writeW_congr (writeW_congr h)

/-- The states the code in the frame runs from agree outside its regions where the caller's do, if the
stack arguments are the same. -/
theorem frameEntered_outside (h : MoveAbi A sig j m) {s₁ s₂ : State} (hs₁ : (K (n + argDrop m)).pre s₁)
    (hs₂ : (K (n + argDrop m)).pre s₂) (ho : Outside 0 s₁ s₂) (hargs : ∀ i < m, stackArg s₁ i = stackArg s₂ i) :
    Outside 0 (movedSt m j s₁) (movedSt m j s₂) := by
  obtain ⟨h1, h2, h3, h4⟩ := argFrame_ok m
  obtain ⟨ord, owr, oreg, ores, osp, on, oz, oc, ov, omem⟩ := ho
  have m₁ := movedTo_st hs₁ h
  have m₂ := movedTo_st hs₂ h
  obtain ⟨hr₁, hf₁⟩ := h.room hs₁
  obtain ⟨hr₂, hf₂⟩ := h.room hs₂
  have hdr₁ : argDrop m ≤ s₁.sp.toNat := by omega_using [hr₁]
  have hdr₂ : argDrop m ≤ s₂.sp.toNat := by omega_using [hr₂]
  have hl := s₁.sp.isLt
  have hn := sub_toNat' hdr₁
  have e₁ : (movedSt m j s₁).sp = s₁.sp - BitVec.ofNat 32 (argDrop m) := frameEntered_sp _ _
  have e₂ : (movedSt m j s₂).sp = s₂.sp - BitVec.ofNat 32 (argDrop m) := frameEntered_sp _ _
  obtain ⟨-, -, -, n₁, z₁, c₁, v₁⟩ := frameEntered_keep m s₁
  obtain ⟨-, -, -, n₂, z₂, c₂, v₂⟩ := frameEntered_keep m s₂
  refine ⟨?_, owr, fun r h0 h1 => ?_, ?_, e₁.trans (Eq.trans (by rw [osp]) e₂.symm), n₁.trans (on.trans n₂.symm),
    z₁.trans (oz.trans z₂.symm), c₁.trans (oc.trans c₂.symm), v₁.trans (ov.trans v₂.symm), fun x hx => ?_⟩
  · show movedRd _ _ _ _ = movedRd _ _ _ _; simp only [movedRd, ord, osp]
  · show (frameEntered _ s₁).gpr r = (frameEntered _ s₂).gpr r
    by_cases h3 : r = .r11
    · rw [h3, frameEntered_r11, frameEntered_r11, osp]
    by_cases h4 : r = .r12
    · rw [h4, frameEntered_r12, frameEntered_r12, osp, oreg .r12 (by decide) (by decide)]
    rw [frameEntered_gpr _ _ h3 h4, frameEntered_gpr _ _ h3 h4]; exact oreg r h0 h1
  · show ((frameEntered _ s₁).gpr .r1 ++ (frameEntered _ s₁).gpr .r0) >>> 0 = ((frameEntered _ s₂).gpr .r1 ++ (frameEntered _ s₂).gpr .r0) >>> 0
    rw [frameEntered_gpr _ _ (by decide) (by decide), frameEntered_gpr _ _ (by decide) (by decide),
      frameEntered_gpr _ _ (by decide) (by decide), frameEntered_gpr _ _ (by decide) (by decide)]
    exact ores
  · by_cases hc : (argsAt (movedSt m j s₁).sp m).Contains x 1
    · exact argByte (m := m) (by rw [e₁, e₂, osp]) (fun i hi => (m₁.st.args i hi).trans
        ((hargs i hi).trans (m₂.st.args i hi).symm)) (by rw [e₁, hn]; omega_using [hdr₁, hl, h1, h4]) hc
    · have hs : s₁.mem x = s₂.mem x := by
        by_cases hb : (argsAt s₁.sp m).Contains x 1
        · exact argByte osp hargs hf₁ hb
        · refine omem x fun r hr hx' => ?_
          rcases regions_cases h hs₁ hr with hr | ⟨-, rfl⟩
          · exact hx r hr hx'
          · exact hb hx'
      show (frameEntered _ s₁).mem x = (frameEntered _ s₂).mem x
      rw [(frameEntered_mem hdr₁ hf₁).1 x fun r hr hx' => ?_, (frameEntered_mem hdr₂ hf₂).1 x fun r hr hx' => ?_]
      · exact recorded_congr osp (oreg _ (by decide) (by decide)) (oreg _ (by decide) (by decide)) hs
      · rw [List.mem_singleton.mp hr, ← osp, ← e₁] at hx'; exact hc hx'
      · rw [List.mem_singleton.mp hr, ← e₁] at hx'; exact hc hx'

/-- Code with a frame record returns without secret residue if the code in the frame does. -/
theorem framed_noResidue (h : MoveAbi A sig j m) (hloc : EntryLocal A.ptrBits sig pre post leak) {c : Prog isa}
    {rb : Nat} (hv : Verified target c (K n)) (hr : NoResidue c (K n) rb) (hd : armStack c ≤ n)
    (hM : argFrame m < 256)
    (hni : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, isa.fnAddr s₁ n = isa.fnAddr s₂ n) (hp : slotsPublic sig m = true) :
    NoResidue (framed m c) (K (n + argDrop m)) rb := by
  intro s₁ s₂ T₁ T₂ v₁ v₂ hs₁ hs₂ hpub ho hu x₁ x₂
  obtain ⟨h1, h2, h3, h4⟩ := argFrame_ok m
  obtain ⟨t₁, σ₁, u₁, e₁, p₁, y₁, d₁, -, -⟩ := framed_runs h hloc hv hd hM hs₁
  obtain ⟨t₂, σ₂, u₂, e₂, p₂, y₂, d₂, -, -⟩ := framed_runs h hloc hv hd hM hs₂
  obtain ⟨-, rfl⟩ := Exec.det x₁ y₁
  obtain ⟨-, rfl⟩ := Exec.det x₂ y₂
  have m₁ := movedTo_st hs₁ h
  have m₂ := movedTo_st hs₂ h
  have hpub' := contract_pub_moved h hloc (by omega_using [h4]) hs₁ hs₂ m₁.st m₂.st hpub
  have hargs := slots_pub hp (h.pub_iff.mp hpub).2.1
  have ho' := frameEntered_outside h hs₁ hs₂ ho hargs
  have hu' : (movedSt m j s₁).unknowns = (movedSt m j s₂).unknowns :=
    (frameEntered_keep _ _).2.2.1.trans (Eq.trans hu (frameEntered_keep _ _).2.2.1.symm)
  obtain ⟨qrd, qwr, qreg, qres, qsp, qn, qz, qc, qv, qmem⟩ := hr _ _ _ _ _ _ p₁ p₂ hpub' ho' hu' e₁ e₂
  have hU : σ₁.unknowns = σ₂.unknowns :=
    (Exec.pathS e₁ (r₁ := []) (r₂ := []) e₂ (hni _ _ (h.pub_iff.mp hpub').1.1)
      (by rw [hv.2.1 _ _ _ _ _ _ p₁ p₂ hpub' e₁ e₂]) (h.scr.pub _ _ (h.pub_iff.mp hpub').1.1) hu').2
  have osp := ho.2.2.2.2.1
  obtain ⟨hr₁, hf₁⟩ := h.room hs₁
  have hdr₁ : argDrop m ≤ s₁.sp.toNat := by omega_using [hr₁]
  have hl := s₁.sp.isLt
  have hn := sub_toNat' hdr₁
  refine ⟨by rw [d₁.rd, d₂.rd]; exact ho.1, by rw [d₁.wr, d₂.wr]; exact ho.2.1, fun r h0 h2 => ?_, ?_,
    by rw [d₁.sp, d₂.sp, osp], by rw [d₁.n, d₂.n, qn], by rw [d₁.z, d₂.z, qz], by rw [d₁.c, d₂.c, qc],
    by rw [d₁.v, d₂.v, qv], fun x hx => ?_⟩
  · by_cases h4 : r = .r11
    · rw [h4, d₁.r11, d₂.r11]; exact ho.2.2.1 .r11 (by decide) (by decide)
    rw [d₁.gpr r h4, d₂.gpr r h4]; exact qreg r h0 h2
  · rw [d₁.gpr .r0 (by decide), d₁.gpr .r1 (by decide), d₂.gpr .r0 (by decide), d₂.gpr .r1 (by decide)]; exact qres
  · rw [d₁.rd, d₁.wr] at hx
    rw [d₁.mem, d₂.mem, ← osp, ← hU]
    refine lose_congr (lose_congr ?_ _ _ _) _ _ _
    by_cases hc : (argsAt (s₁.sp - BitVec.ofNat 32 (argDrop m)) m).Contains x 1
    · -- The code in the frame cannot write the copies.
      have same : ∀ {s σ' : State} {t : List Leak}, s.sp = s₁.sp → (K (n + argDrop m)).pre s →
          Exec isa c (movedSt m j s) t σ' → σ'.mem x = (movedSt m j s).mem x := by
        intro s σ' t hsp hs he
        have hrs := (h.room hs).1
        have hbel := below_reserved (s := s) (n := n + argDrop m) (by omega_using [h4]) hrs
        rw [← hsp] at hc hn hdr₁ hl
        refine inner_frame h hd hs he x fun r hr hx' => inner_keep
          (R := argsAt (s.sp - BitVec.ofNat 32 (argDrop m)) m) (fun r hr => ?_) (fun y hy hb => ?_) r hr x hc hx'
        · exact ((wr_out h hs r hr _ hbel).sub_left (below_split hrs).1).sub_left
            (argsAt_sub_below hdr₁ (by omega_using [h1, h4]))
        · rw [argsAt_contains (by rw [hn]; omega_using [hdr₁, hl, h1, h4])] at hy
          rw [below_contains (by rw [hn]; omega_using [hrs])] at hb
          omega_using [hy, hb]
      show σ₁.mem x = σ₂.mem x
      rw [same rfl hs₁ e₁, same osp.symm hs₂ e₂]
      exact argByte (m := m) (by rw [m₁.st.sp, m₂.st.sp, osp]) (fun i hi => (m₁.st.args i hi).trans
        ((hargs i hi).trans (m₂.st.args i hi).symm)) (by rw [m₁.st.sp, hn]; omega_using [hdr₁, hl, h1, h4])
        (by rw [m₁.st.sp]; exact hc)
    · refine qmem x fun r hr hx' => ?_
      have hr : r ∈ (movedSt m j s₁).rd ++ (movedSt m j s₁).wr := by
        rw [← (Exec.rdwr e₁).1, ← (Exec.rdwr e₁).2.1]; exact hr
      rcases List.mem_append.mp hr with hr | hr
      · rcases mem_movedRd hr with hr | ⟨h0, rfl⟩
        · exact hx r (List.mem_append_left _ hr) hx'
        · exact hc hx'
      · exact hx r (List.mem_append_right _ hr) hx'

/-- Code that meets a contract meets it in a frame that holds its frame record and copies of its stack
arguments, with `argDrop m` bytes of stack more. -/
theorem _root_.VG.Verified.framedArm (h : MoveAbi A sig j m) (hloc : EntryLocal A.ptrBits sig pre post leak)
    {c : Prog isa} (hv : Verified target c (K n)) (hd : armStack c ≤ n)
    (hM : argFrame m < 256) (hsat : ∃ s, (K (n + argDrop m)).pre s) :
    Verified target (framed m c) (K (n + argDrop m)) := by
  refine ⟨fun s hs => ?_, fun s₁ s₂ T₁ T₂ v₁ v₂ hs₁ hs₂ hpub x₁ x₂ => ?_, hsat⟩
  · obtain ⟨t, σ', u, -, -, hu, -, ha, hq⟩ := framed_runs h hloc hv hd hM hs
    exact ⟨_, u, hu, ha, hq⟩
  · obtain ⟨-, -, -, h4⟩ := argFrame_ok m
    obtain ⟨t₁, σ₁, u₁, e₁, p₁, y₁, -⟩ := framed_runs h hloc hv hd hM hs₁
    obtain ⟨t₂, σ₂, u₂, e₂, p₂, y₂, -⟩ := framed_runs h hloc hv hd hM hs₂
    have hpub' := contract_pub_moved h hloc (by omega_using [h4]) hs₁ hs₂ (movedTo_st hs₁ h).st
      (movedTo_st hs₂ h).st hpub
    rw [(Exec.det x₁ y₁).1, (Exec.det x₂ y₂).1, hv.2.1 _ _ _ _ _ _ p₁ p₂ hpub' e₁ e₂,
      h.scr.pub _ _ (h.pub_iff.mp hpub).1.1]

theorem copyArgs_fpOk (m : Nat) : fpOk (.block (copyArgs m)) = true := fpOk_block fun i hi => by
  simp only [copyArgs, Impl.StackScratch.Arm.copyArg, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.not_mem_nil, or_false] at hi
  obtain rfl | ⟨_, -, rfl | rfl⟩ | rfl := hi <;> rfl

/-- The frame saves its record and sets `r11` to it first, as `Code.fpSafe` asks, and nothing else writes `r11`
unless the code in it does. -/
theorem framed_fpSafe {m : Nat} {c : Prog isa} (h : c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false) :
    (framed m c).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false := by
  refine ⟨rfl, rfl, (fun h => nomatch h), ⟨rfl, (fun _ h => nomatch h)⟩, ?_⟩
  cases m with
  | zero => exact h
  | succ m => exact ⟨rfl, rfl, fun _ => ⟨keepsFp_of rfl, keepsFp_of rfl⟩, fpSafe_of_fpOk (copyArgs_fpOk _), h⟩

/-- `Verified.framedArm`, without secret residue. -/
theorem _root_.VG.VerifiedScrubbed.framedArm (h : MoveAbi A sig j m) (hloc : EntryLocal A.ptrBits sig pre post leak)
    {c : Prog isa} {rb : Nat} (hv : VerifiedScrubbed target c (K n) rb) (hd : armStack c ≤ n)
    (hM : argFrame m < 256)
    (hni : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ n ∈ inames c, isa.fnAddr s₁ n = isa.fnAddr s₂ n) (hp : slotsPublic sig m = true)
    (hsat : ∃ s, (K (n + argDrop m)).pre s) :
    VerifiedScrubbed target (framed m c) (K (n + argDrop m)) rb :=
  ⟨hv.verified.framedArm h hloc hd hM hsat, framed_noResidue h hloc hv.verified hv.noResidue hd hM hni hp,
    (fun ty _ h => by cases ty <;> cases h), fpSafe_of_verified (hv.verified.framedArm h hloc hd hM hsat)
      (framed_fpSafe hv.fpSafe.sets)⟩

end

end VG.Arm.Rec
