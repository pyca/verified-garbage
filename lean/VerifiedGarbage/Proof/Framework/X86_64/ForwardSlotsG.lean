module

public import VerifiedGarbage.Proof.Framework.X86_64.ForwardSlots
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardCallG
public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
public import VerifiedGarbage.Proof.Framework.X86_64.GoForward
import VerifiedGarbage.Proof.Framework.X86_64.Call
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-!
# `forwardS` with the stack arguments `g` bytes higher (x86-64)

`ForwardSlots.lean` for `forwardSG` (`Impl/ForwardCall/X86_64Slots.lean`),
the call through slots of a function whose stack arguments sit `g` bytes
higher than `abi` has them (in Go's frame record, `goFramed`, 16): its
caller's contract is under `abiG g` (`AbiGap.lean`), and its callee's, as
`forwardS`'s, under `abi`. The copies read from `g` bytes higher
(`ForwardCallG.lean`); the rest is `ForwardSlots.lean`'s.
-/

@[expose] public section

namespace VG.X86_64

/-! ## The callee's entry -/

/-- The callee's entry: after the frame's push, the copies, the stores and
the call, with the caller's permissions and the frame's. -/
def calleeSG (g : Nat) (sig : Sig) (bytes : Nat) (fns : List String) (s : State) : State :=
  (storedS (fwdStateG g sig bytes s) (nStack sig) fns).callEntry

section
variable {g : Nat} {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64}
  {wa : Bool} {stack bytes : Nat} {leak : Option (Curry (sig.words 64) (Mem → List Nat))}
  {fns : List String}

/-- What the callee's entry keeps of `s`, and what it holds. -/
theorem calleeS_factsG (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * (nStack sig + fns.length) ≤ bytes) (hb1 : bytes < 4096) (hg : g < 4096) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    (calleeSG g sig bytes fns s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes - 8 ∧
      (∀ q, q ≠ .rax → q ≠ .rsp → (calleeSG g sig bytes fns s).gpr q = s.gpr q) ∧
      (calleeSG g sig bytes fns s).mxcsr = s.mxcsr ∧ (calleeSG g sig bytes fns s).syms = s.syms ∧
      (calleeSG g sig bytes fns s).rd = s.rd ∧
      (calleeSG g sig bytes fns s).wr = ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr ∧
      allArgs sig (calleeSG g sig bytes fns s) = allArgsG g sig s ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes - 8, bytes + 8⟩] s.mem (calleeSG g sig bytes fns s).mem ∧
      ∀ i (h : i < fns.length), (calleeSG g sig bytes fns s).mem.readW
        (s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * (nStack sig + i))) 64 = s.syms fns[i] := by
  have hb' : 8 * nStack sig ≤ bytes := by omega_using [hb]
  obtain ⟨-, hrd', hwr', hmx, -, hgw, hfw, hv⟩ := fwdState_runG hs hk hb' hb1 hg
  have hsb : stack + bytes + 8 ≤ (s.gpr .rsp).toNat := by
    rw [pre_argsG hk] at hs; rcases hs.1.1 with h | h <;> omega_using [h]
  let w := fwdStateG g sig bytes s
  have hwrsp : w.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes :=
    (hgw .rsp (by decide)).trans (allocState_rsp' _ _)
  obtain ⟨fz, hz⟩ := storedS_mem (u := w) (j := nStack sig) (fns := fns) (by omega_using [hb, hb1])
  rw [hwrsp] at fz hz
  have hF : s.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl
  have hA : s.gpr .rsp - BitVec.ofNat 64 bytes =
      s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) + BitVec.ofNat 64 8 := by
    rw [← hF, show BitVec.ofNat 64 8 = (8 : BitVec 64) from rfl, BitVec.sub_add_cancel]
  -- The words of the frame, as offsets of the return address's.
  have hW : ∀ d, s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 d =
      s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) + BitVec.ofNat 64 (8 + d) := fun d => by
    rw [hA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hcm : (calleeSG g sig bytes fns s).mem =
      (storedS w (nStack sig) fns).mem.writeW (s.gpr .rsp - BitVec.ofNat 64 bytes - 8)
        ((storedS w (nStack sig) fns).unknowns 0) := by
    simp only [calleeSG, State.callEntry_mem, storedS_rsp]
    rw [hwrsp]
  -- The return address's word lies below the frame.
  have hret : ∀ d k, d + k ≤ bytes → Mem.Sep (s.gpr .rsp - BitVec.ofNat 64 bytes - 8) 8
      (s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 d) k := fun d k hdk => by
    rw [hF, hW]
    exact Offset.sep_base _ (n := 8) (e := 8 + d) (k := k) (by omega_using []) (by omega_using [hdk, hb1])
  have hgq : ∀ q, q ≠ .rax → q ≠ .rsp → (calleeSG g sig bytes fns s).gpr q = s.gpr q := fun q h₁ h₂ => by
    rw [calleeSG, State.callEntry_gpr _ h₂, storedS_gpr _ h₁, hgw q h₁, allocState_gpr' _ _ h₂]
  refine ⟨by rw [calleeSG, State.callEntry_rsp, storedS_rsp, hwrsp], hgq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [calleeSG, State.callEntry_mxcsr, storedS_mxcsr]; exact hmx
  · show (storedS w (nStack sig) fns).syms = s.syms
    rw [storedS_syms]; exact fwdState_symsG g sig bytes s
  · rw [calleeSG, State.callEntry_rd, storedS_rd]; exact hrd'
  · rw [calleeSG, State.callEntry_wr, storedS_wr]; exact hwr'
  · -- The arguments: the registers, and the copies.
    rw [allArgs, allArgsG, argRegs_map_congr hgq]
    refine congrArg _ (List.map_congr_left fun j hj => ?_)
    have hj' : j < nStack sig := by simpa using hj
    show (calleeSG g sig bytes fns s).mem.readW
      ((calleeSG g sig bytes fns s).gpr .rsp + BitVec.ofNat 64 (8 * (j + 1))) 64 = _
    rw [show (calleeSG g sig bytes fns s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes - 8 by
      rw [calleeSG, State.callEntry_rsp, storedS_rsp, hwrsp], sub8_add_succ]
    rw [hcm]
    rw [Mem.readW_writeW_sep (fun x h₁ h₂ => hret (8 * j) 8 (by omega_using [hj', hb']) x h₂ h₁) (by decide)]
    rw [fz.readW (r := ⟨s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * j), 8⟩)
      (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint _ (d := 8 * j) (n := 8) (e := 8 * nStack sig) (k := 8 * fns.length)
          (.inl (by omega_using [hj'])) (by omega_using [hj', hb, hb1]) (by omega_using [hb, hb1])) (by decide)]
    rw [show s.gpr .rsp - BitVec.ofNat 64 bytes = (allocState bytes s).gpr .rsp from (allocState_rsp' _ _).symm]
    exact hv j hj'
  · -- The memory: the copies, the stores and the return address, all in the frame.
    have hfr : ∀ d k, d + k ≤ bytes → Region.Sub ⟨s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 d, k⟩
        ⟨s.gpr .rsp - BitVec.ofNat 64 bytes - 8, bytes + 8⟩ := fun d k hdk => by
      rw [hF, hW]
      exact Offset.sub_base _ (by omega_using [hdk])
    have f₁ : Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes - 8, bytes + 8⟩] s.mem w.mem :=
      Frame.sub hfw fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [allocState_rsp', hF, hA]
        exact Offset.sub_base _ (by omega_using [hb'])
    have f₂ : Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes - 8, bytes + 8⟩] w.mem (storedS w (nStack sig) fns).mem :=
      Frame.sub fz fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, hfr _ _ (by omega_using [hb])⟩
    rw [hcm]
    refine (f₁.trans f₂).writeW (List.mem_singleton_self _) _ ?_
    exact Offset.contains_base _ (d := 0) (n := 8) (k := bytes + 8) (by omega_using []) (by omega_using [])
      |> fun h => by simpa using h
  · intro i hi
    rw [hcm]
    rw [Mem.readW_writeW_sep (fun x h₁ h₂ => hret (8 * (nStack sig + i)) 8 (by omega_using [hi, hb]) x h₂ h₁)
      (by decide)]
    rw [hz i hi, fwdState_symsG]

/-- The callee's entry with the permissions of its contract without the
slots: its buffers and lists of slices, and the copies, read only. -/
def slotEntryKG (g : Nat) (sig : Sig) (bytes : Nat) (fns : List String) (s : State) : State :=
  (calleeSG g sig bytes fns s).withRegions
    (((allRegions sig (calleeSG g sig bytes fns s)).filter (!·.2)).map (·.1))
    (((allRegions sig (calleeSG g sig bytes fns s)).filter (·.2)).map (·.1))

/-- The state the callee runs from: `slotEntryKG`, with the slots read only. -/
def slotEntryG (g : Nat) (sig : Sig) (bytes : Nat) (fns : List String) (s : State) : State :=
  (calleeSG g sig bytes fns s).withRegions
    ((slotEntryKG g sig bytes fns s).rd ++ [slotRegion (nStack sig) fns.length (calleeSG g sig bytes fns s)])
    (slotEntryKG g sig bytes fns s).wr

theorem dropSlot_slotEntryG (g : Nat) (sig : Sig) (bytes : Nat) (fns : List String) (s : State) :
    dropSlot (slotEntryG g sig bytes fns s) = slotEntryKG g sig bytes fns s := by
  simp only [dropSlot, slotEntryG, State.withRegions_rd, State.withRegions_wr, List.dropLast_concat,
    State.withRegions_withRegions]
  rfl

/-- The buffers and the lists of slices lie apart from the frame and the
return address. -/
theorem calleeS_outG (hk : 6 ≤ (sig.words abi.ptrBits).length) {s : State} (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    ∀ a ∈ bufRegionsG g sig s, a.1.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 bytes - 8, bytes + 8⟩ := by
  have hF : s.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl
  intro a ha
  rw [hF]
  exact fwd_outG hk hs a ha (by omega_using []) (by omega_using [])

/-- The memory of the callee's entry is `s`'s in the buffers and the lists. -/
theorem calleeS_agreeLG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * (nStack sig + fns.length) ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s : State} (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    ∀ b ∈ bufRegionsG g sig s, ∀ x, b.1.Contains x 1 → (calleeSG g sig bytes fns s).mem x = s.mem x := by
  obtain ⟨-, -, -, -, -, -, -, hf, -⟩ := calleeS_factsG hk hb hb1 hg hs
  intro b hb' x hx
  refine hf x fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  exact calleeS_outG hk hs b hb' x hx hc

theorem calleeS_listsG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * (nStack sig + fns.length) ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s : State} (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    Sig.lists 64 (calleeSG g sig bytes fns s).mem sig.params (allArgsG g sig s) =
      Sig.lists 64 s.mem sig.params (allArgsG g sig s) :=
  (Sig.lists_eq_of_agree 64 fun r hr x hx => (calleeS_agreeLG hk hb hb1 hg hs (r, false)
    (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) x hx).symm).symm

theorem bufRegions_calleeSG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * (nStack sig + fns.length) ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s : State} (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    bufRegions sig (calleeSG g sig bytes fns s) = bufRegionsG g sig s := by
  obtain ⟨-, -, -, -, -, -, hargs, -, -⟩ := calleeS_factsG hk hb hb1 hg hs
  rw [bufRegions, bufRegionsG, hargs]
  exact congrArg (_ ++ ·) (congrArg _ (calleeS_listsG hk hb hb1 hg hs))

/-- The callee's argument area is the copies, if it has stack arguments. -/
theorem argArea_calleeSG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * (nStack sig + fns.length) ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s : State} (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    ∀ a ∈ argArea sig (calleeSG g sig bytes fns s), a = (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, 8 * nStack sig⟩, false) := by
  obtain ⟨hrsp, -⟩ := calleeS_factsG hk hb hb1 hg hs
  intro a ha
  simp only [argArea] at ha
  split at ha
  · simp at ha
  · simp only [List.mem_singleton] at ha
    subst ha
    simp only [stackArgAddr, hrsp]
    rw [sub8_add_succ]
    simp [nStack]

/-- The caller's precondition gives the callee's (without the slots), if the
precondition reads memory only within the buffers and the lists of slices. -/
theorem slotEntryK_preG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * (nStack sig + fns.length) ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s : State} (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    (sig.contract abi pre post wa stack leak).pre (slotEntryKG g sig bytes fns s) := by
  obtain ⟨hrsp, -, -, -, -, -, hargs, -⟩ := calleeS_factsG hk hb hb1 hg hs
  have hbuf := bufRegions_calleeSG hk hb hb1 hg hs
  have harea := argArea_calleeSG hk hb hb1 hg hs
  have hagB := calleeS_agreeLG hk hb hb1 hg hs
  have hout := fwd_outG hk hs
  have hall : allRegions sig (slotEntryKG g sig bytes fns s) = bufRegionsG g sig s ++ argArea sig (calleeSG g sig bytes fns s) := by
    show bufRegions sig (calleeSG g sig bytes fns s) ++ argArea sig (calleeSG g sig bytes fns s) = _
    rw [hbuf]
  rw [pre_argsG hk] at hs
  obtain ⟨⟨hst, -⟩, -, -, hpw, -, hnw, hpr⟩ := hs
  have hsb : stack + bytes + 8 ≤ (s.gpr .rsp).toNat := by rcases hst with h | h <;> omega_using [h]
  have hlen := allArgsG_length g sig s hk
  have hF : s.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl
  have hpwB : (bufRegionsG g sig s).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) :=
    List.Pairwise.sublist (List.sublist_append_left _ _) hpw
  have hareaD : ∀ a ∈ bufRegionsG g sig s, a.1.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, 8 * nStack sig⟩ :=
    fun a ha => hout a ha (by omega_using []) (by omega_using [hb])
  have hn : nStack sig = (sig.words abi.ptrBits).length - 6 := rfl
  have hrspN : (slotEntryKG g sig bytes fns s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [← hF]; exact hrsp
  refine (pre_args hk).mpr ⟨⟨.inr ?_, .inr ?_⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hrspN, toNat_sub_ofNat (by omega_using [hsb])]; omega_using [hsb]
  · rw [hrspN, toNat_sub_ofNat (by omega_using [hsb])]
    have := (s.gpr .rsp).isLt
    omega_using [hb, hsb, hn, this]
  · -- Pairwise disjoint.
    rw [hall]
    refine List.pairwise_append.mpr ⟨hpwB, ?_, fun a ha b hb' _ => by rw [harea b hb']; exact hareaD a ha⟩
    simp only [argArea]
    split <;> simp
  · -- The reserved stack: the return address and the stack below it.
    rw [hall, hrspN]
    intro r hr a ha
    have hr' : r = ⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), 8⟩ ∨
        (0 < stack ∧ r = below (s.gpr .rsp - BitVec.ofNat 64 (bytes + 8)) stack) := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl rfl
      · rcases Nat.eq_zero_or_pos stack with h0 | h0
        · subst h0; simp [stackBelow] at hr
        · rw [stackBelow_pos _ h0, List.mem_singleton] at hr; exact .inr ⟨h0, hr⟩
    rcases List.mem_append.mp ha with ha | ha
    · rcases hr' with rfl | ⟨-, rfl⟩
      · exact Region.Disjoint.symm (hout a ha (by omega_using []) (by omega_using []))
      · refine (Region.Disjoint.symm (hout a ha (x := stack + bytes + 8) (k := stack + bytes + 8)
          (by omega_using []) (by omega_using []))).sub_left ?_
        have := below_below (s.gpr .rsp) (bytes + 8) stack
        rwa [show stack + (bytes + 8) = stack + bytes + 8 by omega_using []] at this
    · rw [harea a ha]
      have hA : s.gpr .rsp - BitVec.ofNat 64 bytes =
          s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) + BitVec.ofNat 64 8 := by
        rw [← hF, show BitVec.ofNat 64 8 = (8 : BitVec 64) from rfl, BitVec.sub_add_cancel]
      rcases hr' with rfl | ⟨h0, rfl⟩
      · show Region.Disjoint ⟨_, 8⟩ ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, 8 * nStack sig⟩
        rw [hA]
        exact Offset.base_disjoint _ (e := 8) (k := 8) (Nat.le_refl _) (by omega_using [hb, hb1])
      · show Region.Disjoint (below _ stack) ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, 8 * nStack sig⟩
        rw [hA]
        exact Region.Disjoint.symm (Offset.disjoint_below _ (n := stack) (d := 8)
          (k := 8 * nStack sig) (by omega_using [hb, hb1, hsb]))
  · show ∀ a ∈ bufRegions sig (calleeSG g sig bytes fns s), _
    rw [hbuf]; exact hnw
  · -- The precondition, which reads only the buffers and the lists.
    show Curry.apply _ pre (allArgs sig (calleeSG g sig bytes fns s)) (calleeSG g sig bytes fns s).mem
    rw [hargs]
    exact hpre _ _ _ hlen (fun b hb' x hx => (hagB b (List.mem_append_left _ hb') x hx).symm)
      (fun r hr x hx => (hagB (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) x hx).symm) hpr

/-- The regions the callee may write: the caller's writable buffers. -/
theorem slotEntry_wrG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * (nStack sig + fns.length) ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s : State} (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s)
    {r : Region} (hr : r ∈ (slotEntryG g sig bytes fns s).wr) : ∃ a ∈ bufRegionsG g sig s, a.2 = true ∧ a.1 = r := by
  have hbuf := bufRegions_calleeSG hk hb hb1 hg hs
  have harea := argArea_calleeSG hk hb hb1 hg hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  obtain ⟨ha, hf⟩ := List.mem_filter.mp ha
  rcases List.mem_append.mp ha with ha | ha
  · rw [hbuf] at ha; exact ⟨a, ha, hf, rfl⟩
  · rw [harea a ha] at hf; simp at hf

/-- The regions the callee may read: the caller's read-only buffers and lists,
the copies and the slots. -/
theorem slotEntry_rdG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * (nStack sig + fns.length) ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s : State} (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s)
    {r : Region} (hr : r ∈ (slotEntryG g sig bytes fns s).rd) :
    (∃ a ∈ bufRegionsG g sig s, a.2 = false ∧ a.1 = r) ∨
      r = ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, 8 * nStack sig⟩ ∨
      r = ⟨s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * nStack sig), 8 * fns.length⟩ := by
  have hbuf := bufRegions_calleeSG hk hb hb1 hg hs
  have harea := argArea_calleeSG hk hb hb1 hg hs
  obtain ⟨hrsp, -⟩ := calleeS_factsG hk hb hb1 hg hs
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hf⟩ := List.mem_filter.mp ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [hbuf] at ha; exact .inl ⟨a, ha, by simpa using hf, rfl⟩
    · rw [harea a ha]; exact .inr (.inl rfl)
  · simp only [List.mem_singleton] at hr
    subst hr
    refine .inr (.inr ?_)
    simp only [slotRegion, hrsp]
    rw [show 8 * (nStack sig + 1) = 8 * (nStack sig + 0 + 1) by omega_using [], sub8_add_succ]

/-- The callee's precondition with the slots, in `slotEntryG`. -/
theorem slotEntry_preG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * (nStack sig + fns.length) ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s : State} (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    ((sig.contract abi pre post wa stack leak).withSlots (nStack sig) fns).pre (slotEntryG g sig bytes fns s) := by
  obtain ⟨hrsp, -, -, hsy, -, -, -, -, hslot⟩ := calleeS_factsG hk hb hb1 hg hs
  have hout := calleeS_outG hk hs
  refine ⟨by simp only [slotEntryG, State.withRegions_rd, List.getLast?_concat]; rfl, by rw [dropSlot_slotEntryG]; exact slotEntryK_preG hk hb hb1 hg hpre hs, ?_⟩
  intro p hp
  obtain ⟨⟨n, i⟩, hi, rfl⟩ := List.mem_map.mp hp
  have hil : i < fns.length := List.snd_lt_of_mem_zipIdx hi
  have hn : fns[i] = n := by
    have := List.mem_zipIdx_iff_getElem?.mp hi
    simp only at this
    rw [List.getElem?_eq_getElem hil] at this
    exact Option.some.inj this
  have hc : (slotEntryG g sig bytes fns s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes - 8 := hrsp
  -- The slot's address, as an offset of the frame's.
  have ha : (slotEntryG g sig bytes fns s).gpr .rsp + BitVec.ofInt 64 ((8 * (nStack sig + 1 + i) : Nat) : Int) =
      s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * (nStack sig + i)) := by
    rw [hc, ofInt_natCast, show 8 * (nStack sig + 1 + i) = 8 * (nStack sig + i + 1) by omega_using [],
      sub8_add_succ]
  have hF : s.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl
  have hA : s.gpr .rsp - BitVec.ofNat 64 bytes =
      s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) + BitVec.ofNat 64 8 := by
    rw [← hF, show BitVec.ofNat 64 8 = (8 : BitVec 64) from rfl, BitVec.sub_add_cancel]
  have hin : (⟨s.gpr .rsp - BitVec.ofNat 64 bytes - 8, bytes + 8⟩ : Region).Contains
      (s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * (nStack sig + i))) 8 := by
    rw [hF, hA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact Offset.contains_base _ (by omega_using [hb, hil]) (by omega_using [hb, hil, hb1])
  refine ⟨?_, fun r hr => ?_⟩
  · have hreg : InRegions ((slotEntryG g sig bytes fns s).rd ++ (slotEntryG g sig bytes fns s).wr)
        (s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * (nStack sig + i))) 8 := by
      refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), ?_⟩
      simp only [slotRegion, hrsp]
      rw [show 8 * (nStack sig + 1) = 8 * (nStack sig + 0 + 1) by omega_using [], sub8_add_succ]
      exact Offset.contains _ (by omega_using []) (by omega_using [hil]) (by omega_using [hb, hb1])
    simp only [State.load64, ha, hreg, ite_true]
    show some ((calleeSG g sig bytes fns s).mem.readW _ 64) = some ((calleeSG g sig bytes fns s).syms _)
    rw [hslot i hil, hsy, hn]
  · obtain ⟨a, ha', -, rfl⟩ := slotEntry_wrG hk hb hb1 hg hs hr
    simp only [ha]
    exact fun x hx hx' => hout a ha' x hx' (Region.Contains.byte hin (by
      simp only [Region.Contains] at hx; omega_using [hx]))

/-- The addresses `forwardS` accesses, from `rsp = sp`, around its callee's `t`. -/
def fwdTraceSG (bytes g m : Nat) (fns : List String) (sp : Addr) (t : List Leak) : List Leak :=
  copyDTrace (bytes + g) (sp - BitVec.ofNat 64 bytes) m ++ storeTrace (sp - BitVec.ofNat 64 bytes) m fns ++
    ([.addr (sp - BitVec.ofNat 64 bytes - 8)] ++ t ++ [.addr (sp - BitVec.ofNat 64 bytes - 8)])

open VG.Impl.ForwardCall.X86_64 in
/-- A run of the callee from `slotEntryG s` is a run of `forwardS` from `s`,
which keeps what the calling convention requires, whose memory is the
callee's with the frame's bytes lost, and whose `rax` is the callee's. -/
theorem forwardS_runG {name : String} {body : Prog isa} (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * (nStack sig + fns.length) ≤ bytes ∧ 0 < bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg : g < 4096)
    (hst : stack + bytes + 16 ≤ 2 ^ 64) (hsafe : SpSafe body) (hd : body.x86_64Depth ≤ stack) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) {t : List Leak} {s₃ : State}
    (he : Exec isa body (slotEntryG g sig bytes fns s) t s₃) (ha : abiPreserved (slotEntryG g sig bytes fns s) s₃) :
    Exec isa (forwardSG bytes g (nStack sig) fns name body) s (fwdTraceSG bytes g (nStack sig) fns (s.gpr .rsp) t)
        (fwdFinal bytes s s₃) ∧
      abiPreserved s (fwdFinal bytes s s₃) ∧
      (fwdFinal bytes s s₃).mem = lose s₃.mem (s.gpr .rsp - BitVec.ofNat 64 bytes) bytes s₃.unknowns ∧
      (fwdFinal bytes s s₃).gpr .rax = s₃.gpr .rax := by
  obtain ⟨hb, hb0, hb1, hb2⟩ := hb
  have hb' : 8 * nStack sig ≤ bytes := by omega_using [hb]
  obtain ⟨hrun, hrd', hwr', -, -, hgw, -, -⟩ := fwdState_runG hs hk hb' hb1 hg
  obtain ⟨hrsp, hgq, hmx, -, hcrd, hcwr, -, hf, -⟩ := calleeS_factsG hk hb hb1 hg hs
  have hout := fwd_outG hk hs
  obtain ⟨⟨hwf, -⟩, hrd, hwr, -, hres, -, -⟩ := (pre_argsG hk).mp hs
  have hsb : stack + bytes + 8 ≤ (s.gpr .rsp).toNat := by rcases hwf with h | h <;> omega_using [h]
  have hF : s.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl
  let w := fwdStateG g sig bytes s
  have hwrsp : w.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes :=
    (hgw .rsp (by decide)).trans (allocState_rsp' _ _)
  let z := storedS w (nStack sig) fns
  -- The frame's push.
  have hpush : isa.push (.subRsp bytes) s = some (allocState bytes s) := by
    simp only [isa, push, allocState]
    exact ite_eq_left ⟨hb0, (show bytes ≤ frameMax by unfold frameMax; omega_using [hb1]), hb2, by omega_using [hsb]⟩
  -- The copies, then the stores.
  have hframe : ∀ d k, d + k ≤ bytes → InRegions w.wr (s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 d) k :=
    fun d k hdk => ⟨_, by rw [hwr']; exact List.mem_cons_self .., Offset.contains_base _ hdk (by omega_using [hdk, hb1])⟩
  have hblock : execBlock isa (copies (bytes + g) (nStack sig) ++ storeAddrs (nStack sig) fns) (allocState bytes s) =
      some (z, copyDTrace (bytes + g) ((allocState bytes s).gpr .rsp) (nStack sig) ++
        storeTrace (s.gpr .rsp - BitVec.ofNat 64 bytes) (nStack sig) fns) := by
    rw [execBlock_append, hrun]
    simp only [Option.bind_some]
    rw [storesS_run (fun i hi => by rw [hwrsp]; exact hframe _ 8 (by omega_using [hb, hi])), hwrsp]
    rfl
  -- The callee's regions are within the caller's and the frame.
  have hbufR : ∀ a ∈ bufRegionsG g sig s, a.2 = false → a.1 ∈ s.rd := fun a ha h => by
    rw [hrd]
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ ha, by simp [h]⟩, rfl⟩
  have hbufW : ∀ a ∈ bufRegionsG g sig s, a.2 = true → a.1 ∈ s.wr := fun a ha h => by
    rw [hwr]
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ ha, h⟩, rfl⟩
  have hcovW : Covers (slotEntryG g sig bytes fns s).wr (calleeSG g sig bytes fns s).wr := by
    rw [hcwr]
    refine Covers.of_mem fun r hr => ?_
    obtain ⟨a, ha, h2, rfl⟩ := slotEntry_wrG hk hb hb1 hg hs hr
    exact List.mem_cons_of_mem _ (hbufW a ha h2)
  have hcovR : Covers (slotEntryG g sig bytes fns s).rd
      ((calleeSG g sig bytes fns s).rd ++ (calleeSG g sig bytes fns s).wr) := by
    rw [hcrd, hcwr]
    refine Covers.of_forall fun r hr => ?_
    rcases slotEntry_rdG hk hb hb1 hg hs hr with ⟨a, ha, h2, rfl⟩ | rfl | rfl
    · exact Covers.left (Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact hbufR a ha h2)
    · exact Covers.right (Covers.one (by
        have := hframe 0 (8 * nStack sig) (by omega_using [hb'])
        rw [hwr'] at this
        simpa [allocState] using this))
    · exact Covers.right (Covers.one (by
        have := hframe (8 * nStack sig) (8 * fns.length) (by omega_using [hb])
        rw [hwr'] at this
        exact this))
  have hw := Exec.widen he (rd := (calleeSG g sig bytes fns s).rd) (wr := (calleeSG g sig bytes fns s).wr)
    (Covers.append_left hcovR (Covers.right hcovW)) hcovW
  rw [show (slotEntryG g sig bytes fns s).withRegions (calleeSG g sig bytes fns s).rd (calleeSG g sig bytes fns s).wr =
      z.callEntry from rfl, hcrd, hcwr] at hw
  -- The return.
  have hrsp₃ : s₃.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes - 8 :=
    (ha.1 .rsp (by simp [calleeSaved])).trans hrsp
  have hzrsp : z.callEntry.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes - 8 := hrsp
  have hret : isa.ret z.callEntry (s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)) =
      some ((s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)).setReg .rsp (s₃.gpr .rsp + 8)) := by
    simp only [isa, ret, State.withRegions_gpr, State.withRegions_mem]
    refine ite_eq_left ⟨by rw [hrsp₃, hzrsp], ?_⟩
    have := ha.2.1
    rw [hrsp₃]
    simp only [slotEntryG, State.withRegions_gpr, State.withRegions_mem] at this
    rw [hzrsp]
    rw [show (calleeSG g sig bytes fns s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes - 8 from hrsp] at this
    exact this
  -- The pop.
  have hpop : isa.pop (.addRsp bytes) (allocState bytes s)
      (((s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)).setReg .rsp (s₃.gpr .rsp + 8))) = some (fwdFinal bytes s s₃) := by
    have h4 : ((s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)).setReg .rsp (s₃.gpr .rsp + 8)).gpr .rsp =
        (allocState bytes s).gpr .rsp := by
      simp only [State.setReg, ite_true, hrsp₃, allocState_rsp', BitVec.sub_add_cancel]
    have h5 : ((s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)).setReg .rsp (s₃.gpr .rsp + 8)).wr = (allocState bytes s).wr := by
      rfl
    have h6 : (allocState bytes s).wr.head? = some ⟨(allocState bytes s).gpr .rsp, bytes⟩ := by
      simp [allocState, State.setReg, State.setFlags]
    simp only [isa, pop]
    rw [ite_eq_left ⟨hb0, (show bytes ≤ frameMax by unfold frameMax; omega_using [hb1]), hb2, h4, h5, h6⟩]
    simp only [fwdFinal, State.setReg, addRspFlags_gpr, State.withRegions, ite_true]
    rfl
  have hex : Exec isa (forwardSG bytes g (nStack sig) fns name body) s _ _ :=
    Exec.frame hpush (Exec.seq (Exec.block hblock) (Exec.call (name := name) (call_callEntry z) hw hret)) hpop
  have hzrsp' : z.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes := by
    show (storedS w (nStack sig) fns).gpr .rsp = _
    rw [storedS_rsp, hwrsp]
  simp only [isa, reduceAddrs, List.map_nil, List.nil_append, List.append_nil, allocState_rsp',
    List.map_cons, State.withRegions_gpr, hrsp₃, hzrsp'] at hex
  have h8 : s₃.gpr .rsp + 8 = s.gpr .rsp - BitVec.ofNat 64 bytes := by
    rw [hrsp₃, BitVec.sub_add_cancel]
  refine ⟨?_, ⟨fun q hq => ?_, ?_, ?_⟩, by show lose _ (s₃.gpr .rsp + 8) _ _ = _; rw [h8], ?_⟩
  · simpa only [fwdTraceSG, List.append_assoc] using hex
  · -- The callee-saved registers.
    simp only [fwdFinal, State.setReg, addRspFlags_gpr, State.withRegions_gpr]
    by_cases hqs : q = .rsp
    · subst hqs; simp only [ite_true, hrsp₃]
      rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]
    · simp only [hqs, ite_false]
      have hqa : q ≠ .rax := fun h => by subst h; simp [calleeSaved] at hq
      rw [ha.1 q hq]
      exact hgq q hqa hqs
  · -- The return address: the callee writes only its regions and below its `rsp`.
    have hfs := Exec.stackFrame hsafe he (by omega_using [hd, hst])
    show (lose s₃.mem (s₃.gpr .rsp + 8) bytes s₃.unknowns).readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64
    have hR : ∀ {x k : Nat}, x ≤ stack + bytes + 8 → stack + bytes + 8 - x + k ≤ stack + bytes + 8 →
        (⟨s.gpr .rsp, 8⟩ : Region).Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 x, k⟩ := fun hx hk' =>
      (Offset.base_disjoint_below _ (n := stack + bytes + 8) (k := 8) (by omega_using [hst])).sub_right
        (Offset.sub_below _ hx hk')
    rw [(lose_frame _ _ _ _).readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [h8]
      exact hR (by omega_using []) (by omega_using [hb])) (by decide)]
    rw [hfs.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) ?_ (by decide)]
    · exact hf.readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [hF]
        exact hR (by omega_using []) (by omega_using [hb])) (by decide)
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨a, ha', -, rfl⟩ := slotEntry_wrG hk hb hb1 hg hs hr
        exact hres _ (List.mem_cons_self ..) a (List.mem_append_left _ ha')
      · simp only [List.mem_singleton] at hr; subst hr
        rw [show (slotEntryG g sig bytes fns s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes - 8 from hrsp, hF]
        show (⟨s.gpr .rsp, 8⟩ : Region).Disjoint
          ⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) - BitVec.ofNat 64 body.x86_64Depth, body.x86_64Depth⟩
        rw [BitVec.sub_sub, ← BitVec.ofNat_add]
        exact hR (by omega_using [hd]) (by omega_using [hd])
  · -- MXCSR.
    show s₃.mxcsr.extractLsb' 6 10 = s.mxcsr.extractLsb' 6 10
    rw [ha.2.2]
    show (calleeSG g sig bytes fns s).mxcsr.extractLsb' 6 10 = _
    rw [hmx]
  · simp [fwdFinal, State.setReg]

/-- The caller's public data is the callee's, in `slotEntryKG`. -/
theorem slotEntryK_pubG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * (nStack sig + fns.length) ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s₁ s₂ : State}
    (h₁ : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s₁)
    (h₂ : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s₂)
    (hp : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pub s₁ s₂)
    (hleak : LeakLocalP pre leak) :
    (sig.contract abi pre post wa stack leak).pub (slotEntryKG g sig bytes fns s₁) (slotEntryKG g sig bytes fns s₂) := by
  rw [pubL_argsG hk] at hp
  obtain ⟨⟨⟨hsp, hmx⟩, hlk⟩, hpa, hdesc⟩ := hp
  obtain ⟨e₁, -, m₁, -, -, -, a₁, -⟩ := calleeS_factsG hk hb hb1 hg h₁
  obtain ⟨e₂, -, m₂, -, -, -, a₂, f₂, -⟩ := calleeS_factsG hk hb hb1 hg h₂
  have l₁ := allArgsG_length g sig s₁ hk
  have hag₁ := calleeS_agreeLG hk hb hb1 hg h₁
  have hag₂ := calleeS_agreeLG hk hb hb1 hg h₂
  have ak₁ : allArgs sig (slotEntryKG g sig bytes fns s₁) = allArgsG g sig s₁ := a₁
  have ak₂ : allArgs sig (slotEntryKG g sig bytes fns s₂) = allArgsG g sig s₂ := a₂
  refine (pubL_args hk).mpr ?_
  rw [ak₁, ak₂]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hpa, fun r hr i hi => ?_⟩
  · show (calleeSG g sig bytes fns s₁).gpr .rsp = (calleeSG g sig bytes fns s₂).gpr .rsp
    rw [e₁, e₂, hsp]
  · show (calleeSG g sig bytes fns s₁).mxcsr = (calleeSG g sig bytes fns s₂).mxcsr
    rw [m₁, m₂, hmx]
  · cases leak with
    | none => trivial
    | some f =>
      have hL₁ : ∀ r ∈ Sig.lists abi.ptrBits (calleeSG g sig bytes fns s₁).mem sig.params (allArgsG g sig s₁),
          ∀ x, r.Contains x 1 → (calleeSG g sig bytes fns s₁).mem x = s₁.mem x := fun r hr =>
        hag₁ (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, (calleeS_listsG hk hb hb1 hg h₁) ▸ hr, rfl⟩))
      have hL₂ : ∀ r ∈ Sig.lists abi.ptrBits (calleeSG g sig bytes fns s₂).mem sig.params (allArgsG g sig s₂),
          ∀ x, r.Contains x 1 → (calleeSG g sig bytes fns s₂).mem x = s₂.mem x := fun r hr =>
        hag₂ (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, (calleeS_listsG hk hb hb1 hg h₂) ▸ hr, rfl⟩))
      show Curry.apply _ f (allArgsG g sig s₁) (calleeSG g sig bytes fns s₁).mem =
        Curry.apply _ f (allArgsG g sig s₂) (calleeSG g sig bytes fns s₂).mem
      exact (hleak f rfl _ _ _ l₁ ((pre_argsG hk).mp h₁).2.2.2.2.2.2 (fun b hb' => hag₁ b (List.mem_append_left _ hb')) hL₁).trans
        (hlk.trans (hleak f rfl _ _ _ (allArgsG_length g sig s₂ hk) ((pre_argsG hk).mp h₂).2.2.2.2.2.2
          (fun b hb' => hag₂ b (List.mem_append_left _ hb')) hL₂).symm)
  · have hx : r.Contains (r.base + BitVec.ofNat 64 i) 1 := Region.contains_ofNat r.base hi
    have hr₁ : r ∈ Sig.lists 64 s₁.mem sig.params (allArgsG g sig s₁) := Sig.descs_sub_lists 64 _ _ _ r hr
    show (calleeSG g sig bytes fns s₁).mem _ = (calleeSG g sig bytes fns s₂).mem _
    rw [hag₁ (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr₁, rfl⟩)) _ hx, hdesc r hr i hi]
    refine (f₂ _ fun q hq hc => ?_).symm
    simp only [List.mem_singleton] at hq; subst hq
    rw [← hsp] at hc
    exact calleeS_outG hk h₁ (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr₁, rfl⟩)) _ hx hc

open VG.Impl.ForwardCall.X86_64 in
/-- `Verified.forwardSG`, with the postcondition and the leak local under
the precondition. -/
theorem Verified.forwardSPG {name x : String} {xs : List String} {body : Prog isa}
    (h : SlotVerified body (sig.contract abi pre post wa stack leak) (nStack sig) (x :: xs))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * (nStack sig + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg : g < 4096)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : body.all (fun i => !isa.writesSp i) = true) (hd : body.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s)
    (hleak : LeakLocalP pre leak) :
    Verified target (forwardSG bytes g (nStack sig) (x :: xs) name body)
      (sig.contract ((abiG g).withFns (x :: xs)) pre post wa (stack + bytes + 8) leak) := by
  obtain ⟨hcor, hct⟩ := h
  have hsafe := SpSafe.of_all hsp
  obtain ⟨hb, hb1, hb2⟩ := hb
  have hb0 : 0 < bytes := by simp only [List.length_cons] at hb; omega_using [hb]
  -- The contract with the addresses public asks the same of a state.
  have hpreF : ∀ s, (sig.contract ((abiG g).withFns (x :: xs)) pre post wa (stack + bytes + 8) leak).pre s ↔
      (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s := fun _ => Iff.rfl
  have hpostF : ∀ s s', (sig.contract ((abiG g).withFns (x :: xs)) pre post wa (stack + bytes + 8) leak).post s s' ↔
      (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).post s s' := fun _ _ => Iff.rfl
  -- Every run is the copies and the stores, then the call of the callee's run from `slotEntryG`.
  have hrun : ∀ s, (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s → ∃ t s₃,
      Exec isa body (slotEntryG g sig bytes (x :: xs) s) t s₃ ∧
      ((sig.contract abi pre post wa stack leak).withSlots (nStack sig) (x :: xs)).post
        (slotEntryG g sig bytes (x :: xs) s) s₃ ∧
      Exec isa (Impl.ForwardCall.X86_64.forwardSG bytes g (nStack sig) (x :: xs) name body) s
        (fwdTraceSG bytes g (nStack sig) (x :: xs) (s.gpr .rsp) t) (fwdFinal bytes s s₃) ∧
      abiPreserved s (fwdFinal bytes s s₃) ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (fwdFinal bytes s s₃).mem ∧
      (fwdFinal bytes s s₃).gpr .rax = s₃.gpr .rax := by
    intro s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (slotEntry_preG hk hb hb1 hg hpre hs)
    obtain ⟨hex, ha', hm', hr⟩ := forwardS_runG hk ⟨hb, hb0, hb1, hb2⟩ hg hst hsafe hd hs he ha
    exact ⟨t, s₃, he, hq, hex, ha', by rw [hm']; exact lose_frame _ _ _ _, hr⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat.elim fun s hs => ⟨s, hs⟩⟩
  · rw [hpreF] at hs
    obtain ⟨t, s₃, -, hq, hex, ha, hmem, hrax⟩ := hrun s hs
    refine ⟨_, _, hex, ha, (hpostF _ _).mpr ?_⟩
    rw [post_argsG hk]
    change (sig.contract abi pre post wa stack leak).post (dropSlot (slotEntryG g sig bytes (x :: xs) s)) (dropSlot s₃) at hq
    rw [dropSlot_slotEntryG] at hq
    replace hq := (post_args (pre := pre) (post := post) (leak := leak) hk).mp hq
    obtain ⟨-, -, -, -, -, -, hargs, -, -⟩ := calleeS_factsG hk hb hb1 hg hs
    have hargs' : allArgs sig (slotEntryKG g sig bytes (x :: xs) s) = allArgsG g sig s := hargs
    rw [hargs'] at hq
    rw [hrax]
    have hag := calleeS_agreeLG hk hb hb1 hg hs
    have h₄ := hpost _ _ s.mem _ _ (allArgsG_length g sig s hk) ((pre_argsG hk).mp hs).2.2.2.2.2.2
      (fun b hb' a ha' => hag b (List.mem_append_left _ hb') a ha')
      (fun r hr a ha' => hag (r, false) (List.mem_append_right _ (List.mem_map.mpr
        ⟨r, (calleeS_listsG hk hb hb1 hg hs) ▸ hr, rfl⟩)) a ha') hq
    -- The memory on return: after the `addRsp`, which loses only the frame.
    have hF : ∀ a ∈ bufRegionsG g sig s, a.1.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :=
      fun a ha => fwd_outG hk hs a ha (by omega_using []) (by omega_using [])
    refine hpostOut _ _ _ _ _ (allArgsG_length g sig s hk) ((pre_argsG hk).mp hs).2.2.2.2.2.2
      (fun b hb' a ha' => ?_) (fun r hr a ha' => ?_) h₄
    · exact (hmem a fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact hF b (List.mem_append_left _ hb') a ha').symm
    · exact (hmem a fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact hF (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) a ha').symm
  · rw [hpreF] at h₁ h₂
    obtain ⟨hp, hfn⟩ := Abi.pub_withFns_iff.mp hp
    obtain ⟨u₁, r₁, f₁, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, x₂, -⟩ := hrun s₂ h₂
    obtain ⟨-, -, -, sy₁, -⟩ := calleeS_factsG (fns := x :: xs) hk hb hb1 hg h₁
    obtain ⟨-, -, -, sy₂, -⟩ := calleeS_factsG (fns := x :: xs) hk hb hb1 hg h₂
    have hpS : ((sig.contract abi pre post wa stack leak).withSlots (nStack sig) (x :: xs)).pub
        (slotEntryG g sig bytes (x :: xs) s₁) (slotEntryG g sig bytes (x :: xs) s₂) := by
      refine ⟨?_, fun n hn => ?_⟩
      · rw [dropSlot_slotEntryG, dropSlot_slotEntryG]
        exact slotEntryK_pubG hk hb hb1 hg h₁ h₂ hp hleak
      · show (calleeSG g sig bytes (x :: xs) s₁).syms n = (calleeSG g sig bytes (x :: xs) s₂).syms n
        rw [sy₁, sy₂]; exact hfn n hn
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, ((pubL_argsG hk).mp hp).1.1.1,
      hct _ _ _ _ _ _ (slotEntry_preG hk hb hb1 hg hpre h₁) (slotEntry_preG hk hb hb1 hg hpre h₂) hpS f₁ f₂]

open VG.Impl.ForwardCall.X86_64 in
/-- `Verified.forward` for `forwardS`: code verified against `sig.contract`,
for `stack` bytes of stack, with the addresses of `x :: xs` in slots above its
stack arguments (`SlotVerified`), is verified against the same contract with
those addresses public (`Abi.withFns`) and `stack + bytes + 8` bytes when
called by `forwardS`, which stores them there. -/
theorem Verified.forwardSG {name x : String} {xs : List String} {body : Prog isa}
    (h : SlotVerified body (sig.contract abi pre post wa stack leak) (nStack sig) (x :: xs))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * (nStack sig + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg : g < 4096)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : body.all (fun i => !isa.writesSp i) = true) (hd : body.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s)
    (hleak : Sig.LeakLocalL abi.ptrBits sig leak := by trivial) :
    Verified target (forwardSG bytes g (nStack sig) (x :: xs) name body)
      (sig.contract ((abiG g).withFns (x :: xs)) pre post wa (stack + bytes + 8) leak) :=
  Verified.forwardSPG h hk hb hg hst hsp hd hpre (fun vs m₁ m₂ m' r hl _ => hpost vs m₁ m₂ m' r hl) hpostOut hsat
    fun f hf vs m₁ m₂ hl _ => by subst hf; exact hleak vs m₁ m₂ hl

open VG.Impl.ForwardCall.X86_64 in
/-- `forwardS` writes `rsp` only in its frame and its call if its callee does
only in its frames. -/
theorem forwardS_spSafeG {bytes g m : Nat} {fns : List String} {name : String} {body : Prog isa}
    (h : body.all (fun i => !isa.writesSp i) = true) :
    (Impl.ForwardCall.X86_64.forwardSG bytes g m fns name body).all (fun i => !isa.writesSp i) = true := by
  have hc : (copies (bytes + g) m).all (fun i => !isa.writesSp i) = true :=
    List.all_eq_true.mpr fun i hi => by
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hi
      simp only [copyDown, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> rfl
  have hs : ∀ j, (storeAddrs j fns).all (fun i => !isa.writesSp i) = true := by
    induction fns with
    | nil => intro j; rfl
    | cons n ns ih => intro j; simp only [storeAddrs, List.all_append, ih, Bool.and_true]; rfl
  simp only [Impl.ForwardCall.X86_64.forwardSG, Code.all, List.all_append, hc, hs, h, Bool.and_true]
  rfl

end

open VG.Impl.ForwardCall.X86_64 in
/-- The blocks of `forwardSG` have no vector instruction and load no MXCSR. -/
theorem forwardS_sideG {k bytes g m : Nat} {fns : List String} {name : String} {c : Prog isa}
    (h : c.allInstrs (fun i => (decide (i.vecLevelR ≤ k) && !loadsMxcsr i) && !Taint.clobbers i .rbp) = true) :
    (forwardSG bytes g m fns name c).allInstrs (fun i => (decide (i.vecLevelR ≤ k) && !loadsMxcsr i) && !Taint.clobbers i .rbp) = true := by
  have hc : (copies (bytes + g) m).all (fun i => (decide (i.vecLevelR ≤ k) && !loadsMxcsr i) && !Taint.clobbers i .rbp) = true :=
    List.all_eq_true.mpr fun i hi => by
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hi
      simp only [copyDown, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> simp [Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers, reduceDstOf]
  have hs : ∀ j, (storeAddrs j fns).all (fun i => (decide (i.vecLevelR ≤ k) && !loadsMxcsr i) && !Taint.clobbers i .rbp) = true := by
    induction fns with
    | nil => intro j; rfl
    | cons n ns ih =>
      intro j
      simp only [storeAddrs, List.all_append, ih, Bool.and_true]
      simp [storeAddr, Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers, reduceDstOf]
  rw [Code.allInstrs_eq] at h ⊢
  simp only [forwardSG, instrs, List.all_append, List.all_cons, List.all_nil, hc, hs, h, Bool.and_true]
  simp [Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers]

section
variable {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64}
  {wa : Bool} {stack bytes : Nat} {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

open Scrub VG.Impl.Scrub.X86_64 VG.Impl.ForwardCall.X86_64 VG.Impl.Frame.X86_64 GoFramed in
/-- `verifiedScrubbedSlotted` in Go's frame record (`goFramed`): code that
calls through slots, forwarded with its stack arguments 16 bytes higher
(`forwardSG`), with its cleanup, meets its contract with 16 more bytes of
stack. -/
theorem goVerifiedScrubbedSlottedG {lm : Nat} {name x : String} {xs : List String} {c c' : Prog isa}
    (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hc : Slotted (slotOffs (nStack sig) (x :: xs)) 0 c c')
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hside : calleeSide c v.level stack = true)
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * (nStack sig + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hleak : LeakLocalP pre leak)
    (hrb : sig.retBits 64 = rb := by rfl) (hl : litSide (stack + bytes + 8) rb = true := by decide)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8) (forwardSG bytes 16 (nStack sig) (x :: xs) name c') (lm := lm)))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8 + 16) leak) rb := by
  subst hrb
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hside
  obtain ⟨⟨hd, hi⟩, hn⟩ := hside
  have hsp' : c'.all (fun i => !isa.writesSp i) = true := hc.all (fun _ => rfl) hsp
  have hslot : SlotVerified c' (sig.contract abi pre post wa stack leak) (nStack sig) (x :: xs) :=
    SlotVerified.of_slotted hc (SpSafe.of_all hsp) hn hd (by omega) h.1 h.2.1
      fun s₁ s₂ _ _ hp => ((pubL_args (pre := pre) (post := post) (leak := leak) hk).mp hp).1.1.1
  have hi' : c'.allInstrs (fun i => (decide (i.vecLevelR ≤ v.level) && !loadsMxcsr i) && !Taint.clobbers i .rbp) = true :=
    hc.allInstrs (fun _ => by simp [Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers, reduceDstOf]) hi
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (forwardS_sideG (bytes := bytes) (g := 16)
    (m := nStack sig) (fns := x :: xs) (name := name) hi')
  have hin : ∀ n ∈ UpperLock.inames (forwardSG bytes 16 (nStack sig) (x :: xs) name c'), n ∈ x :: xs := by
    intro n hn'
    have := hc.inames hn n (by simpa [forwardSG, UpperLock.inames] using hn')
    simpa [slotOffs, List.mem_map, Function.comp_def] using this
  have hdep : (forwardSG bytes 16 (nStack sig) (x :: xs) name c').x86_64Depth ≤ stack + bytes + 8 := by
    simp only [forwardSG, Code.x86_64Depth, hc.depth, Instr.frameBytes]
    omega
  have hsatG : ∃ s, (sig.contract (abiG 16) pre post wa (stack + bytes + 8) leak).pre s :=
    let ⟨s, hs⟩ := hsat
    ⟨goInner s, Abi.pre_withFns_iff.mp ((goPair_fnsG (stack := stack + bytes + 8) hk).pre s hs).2.2⟩
  have hV := Verified.forwardSPG (name := name) hslot hk hb (by decide) (by omega) hsp' (by rw [hc.depth]; exact hd) hpre hpost
    (fun vs m m₁ m₂ r hl hp hb _ => hpostOut vs m m₁ m₂ r hl hp hb) hsatG hleak
  have hS := verifiedScrubbedAllA (lm := lm) (scrubAbiCore_abiG_fns 16 x xs) v hV
    (postOut_of_local_preC (scrubAbiCore_abiG_fns 16 x xs) hpostOut) (forwardS_spSafeG hsp') hdep hlv
    (mxSame_of_noLoad hmx) (fun _ _ hp n hn => (Abi.pub_withFns_iff.mp hp).2 n (hin n hn)) hfp rfl hl
  exact goFramed_scrubKsSP (goPair_fnsG hk) hS (postOut_of_local_preC (scrubAbiCore_abiG_fns 16 x xs) hpostOut)
    (forwardS_spSafeG hsp') hdep (Nat.le_refl _) (fun _ _ hp n hn => fns_pub hp n (hin n hn)) hsat h64

end

end VG.X86_64
