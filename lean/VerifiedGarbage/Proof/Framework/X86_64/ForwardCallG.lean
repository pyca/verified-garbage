module

public import VerifiedGarbage.Proof.Framework.X86_64.ForwardCall
public import VerifiedGarbage.Proof.Framework.X86_64.AbiGap
import VerifiedGarbage.Proof.Framework.WithFns
import VerifiedGarbage.Proof.Framework.X86_64.Call
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# A call that forwards stack arguments from `g` bytes higher (x86-64)

`Verified.forwardG` is `Verified.forward` (`ForwardCall.lean`) for a caller
under `abiG g`, whose stack arguments sit `g` bytes higher than `abi` has
them: inside a frame record (`goFramed`, 16 bytes) that holds it. `forwardG`
copies them from there to the bottom of its frame, where the callee, under
`abi`, finds them, as `forward` does.
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.StackScratch.X86_64 VG.Impl.ForwardCall.X86_64

/-! ## The callee's entry -/

/-- The state after the frame's push and the copies. -/
def fwdStateG (g : Nat) (sig : Sig) (bytes : Nat) (s : State) : State :=
  copiedD (bytes + g) (allocState bytes s) (nStack sig)

/-- The regions of the callee's contract: the buffers and the lists of
slices, and the copies of the stack arguments, read only. -/
def fwdRegionsG (g : Nat) (sig : Sig) (bytes : Nat) (s : State) : List (Region × Bool) :=
  bufRegionsG g sig s ++ [(⟨s.gpr .rsp - BitVec.ofNat 64 bytes, 8 * nStack sig⟩, false)]

/-- The state the callee runs from, with the permissions of its contract. -/
def narrowFG (g : Nat) (sig : Sig) (bytes : Nat) (s : State) : State :=
  (fwdStateG g sig bytes s).callEntry.withRegions
    (((fwdRegionsG g sig bytes s).filter (!·.2)).map (·.1))
    (((fwdRegionsG g sig bytes s).filter (·.2)).map (·.1))

section
variable {g : Nat} {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64}
  {wa : Bool} {stack bytes : Nat} {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

/-- What the copies give, from a state satisfying the caller's contract. -/
theorem fwdState_runG {s : State} (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s)
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * nStack sig ≤ bytes) (hb1 : bytes < 4096) (hg : g < 4096) :
    let u := allocState bytes s
    execBlock isa (copies (bytes + g) (nStack sig)) u =
        some (fwdStateG g sig bytes s, copyDTrace (bytes + g) (u.gpr .rsp) (nStack sig)) ∧
      (fwdStateG g sig bytes s).rd = u.rd ∧ (fwdStateG g sig bytes s).wr = u.wr ∧
      (fwdStateG g sig bytes s).mxcsr = s.mxcsr ∧ (fwdStateG g sig bytes s).unknowns = s.unknowns ∧
      (∀ q, q ≠ .rax → (fwdStateG g sig bytes s).gpr q = u.gpr q) ∧
      Frame [⟨u.gpr .rsp, 8 * nStack sig⟩] s.mem (fwdStateG g sig bytes s).mem ∧
      (∀ j < nStack sig, (fwdStateG g sig bytes s).mem.readW (u.gpr .rsp + BitVec.ofNat 64 (8 * j)) 64 =
        stackArgG g s j) := by
  intro u
  rw [pre_argsG hk] at hs
  obtain ⟨⟨hst, hfit⟩, hrd, -, -, -, -, -⟩ := hs
  have hsb : stack + bytes + 8 ≤ (s.gpr .rsp).toNat := by rcases hst with h | h <;> omega_using [h]
  have hn : nStack sig = (sig.words abi.ptrBits).length - 6 := rfl
  have hesp : u.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes := allocState_rsp' _ _
  have hsrc : ∀ j, u.gpr .rsp + BitVec.ofNat 64 (bytes + g + 8 + 8 * j) = stackArgAddrG g s j := fun j => by
    rw [hesp, stackArgAddrG, show bytes + g + 8 + 8 * j = bytes + (8 * (j + 1) + g) by omega_using [],
      BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  -- The caller's stack arguments hold the sources.
  have hargs : ∀ j < nStack sig, InRegions (u.rd ++ u.wr) (stackArgAddrG g s j) 8 := fun j hj => by
    have h0 : ¬ (sig.words abi.ptrBits).length - 6 = 0 := by simp only [nStack] at hj; omega_using [hj]
    have hmem : (⟨stackArgAddrG g s 0, 8 * nStack sig⟩, false) ∈ allRegionsG g sig s := by
      simp [allRegionsG, argAreaG, h0]
    have hc : (⟨stackArgAddrG g s 0, 8 * nStack sig⟩ : Region).Contains (stackArgAddrG g s j) 8 := by
      simp only [stackArgAddrG]
      exact Offset.contains _ (d := 8 * (j + 1) + g) (n := 8) (e := 8 * (0 + 1) + g) (k := 8 * nStack sig)
        (by omega_using []) (by omega_using [hj]) (by rcases hfit with h | h <;> omega_using [h, hj, hn, hsb])
    refine ⟨_, List.mem_append_left _ ?_, hc⟩
    show _ ∈ s.rd
    rw [hrd]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
  have hframe : ∀ j < nStack sig, InRegions u.wr (u.gpr .rsp + BitVec.ofNat 64 (8 * j)) 8 :=
    fun j hj => ⟨_, List.mem_cons_self .., by
      rw [hesp]; exact Offset.contains_base _ (by omega_using [hb, hj]) (by omega_using [hb, hsb, hj])⟩
  have hrun := copiesD_run (bytes := bytes + g) (u := u) (nStack sig)
    (fun j hj => by rw [hsrc]; exact hargs j hj) hframe
  obtain ⟨hf, hv⟩ := copiedD_mem (bytes := bytes + g) (u := u) (nStack sig) (by omega_using [hb, hb1, hg])
    (by omega_using [hb])
  refine ⟨hrun, copiedD_rd .., copiedD_wr .., copiedD_mxcsr .., copiedD_unknowns .., fun q hq =>
    copiedD_gpr _ _ hq _, hf, fun j hj => ?_⟩
  rw [fwdStateG, hv j hj, hsrc]
  rfl

/-- What `narrowF` keeps of `s`, and what it holds. -/
theorem narrowF_factsG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * nStack sig ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    (narrowFG g sig bytes s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes - 8 ∧
      (∀ q, q ≠ .rax → q ≠ .rsp → (narrowFG g sig bytes s).gpr q = s.gpr q) ∧
      (narrowFG g sig bytes s).mxcsr = s.mxcsr ∧
      allArgs sig (narrowFG g sig bytes s) = allArgsG g sig s ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes - 8, 8 * nStack sig + 8⟩]
        s.mem (narrowFG g sig bytes s).mem := by
  obtain ⟨-, -, -, hmx, -, hg, hf, hv⟩ := fwdState_runG hs hk hb hb1 hg
  have hsb : stack + bytes + 8 ≤ (s.gpr .rsp).toNat := by
    rw [pre_argsG hk] at hs; rcases hs.1.1 with h | h <;> omega_using [h]
  have hrsp : (fwdStateG g sig bytes s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes :=
    (hg .rsp (by decide)).trans (allocState_rsp' _ _)
  have hg' : ∀ q, q ≠ .rax → q ≠ .rsp → (narrowFG g sig bytes s).gpr q = s.gpr q := fun q h₁ h₂ => by
    rw [narrowFG, State.withRegions_gpr, State.callEntry_gpr _ h₂, hg q h₁, allocState_gpr' _ _ h₂]
  have hF : s.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl
  -- The return address lies below the copies.
  have hsepR : ∀ j < nStack sig, Mem.Sep (s.gpr .rsp - BitVec.ofNat 64 bytes - 8) 8
      (s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * j)) 8 := fun j hj => by
    have := Offset.sep_base (s.gpr .rsp - BitVec.ofNat 64 bytes - 8) (n := 8) (e := 8 + 8 * j) (k := 8)
      (by omega_using []) (by omega_using [hj, hb, hb1])
    rwa [BitVec.ofNat_add, show BitVec.ofNat 64 8 = (8 : BitVec 64) from rfl, ← BitVec.add_assoc,
      BitVec.sub_add_cancel] at this
  refine ⟨by rw [narrowFG, State.withRegions_gpr, State.callEntry_rsp, hrsp], hg',
    by rw [narrowFG, State.withRegions]; exact hmx, ?_, ?_⟩
  · rw [allArgs, allArgsG, argRegs_map_congr hg']
    refine congrArg _ (List.map_congr_left fun j hj => ?_)
    have hj' : j < nStack sig := by simpa using hj
    show (narrowFG g sig bytes s).mem.readW
      ((narrowFG g sig bytes s).gpr .rsp + BitVec.ofNat 64 (8 * (j + 1))) 64 = _
    rw [narrowFG, State.withRegions_mem, State.withRegions_gpr, State.callEntry_rsp, State.callEntry_mem,
      hrsp, sub8_add_succ, Mem.readW_writeW_sep (fun x h₁ h₂ => hsepR j hj' x h₂ h₁) (by decide), ← allocState_rsp',
      hv j hj']
  · rw [narrowFG, State.withRegions_mem, State.callEntry_mem, hrsp]
    refine Frame.writeW (Frame.sub hf fun r hr => ?_) (List.mem_singleton_self _) _ ?_
    · simp only [List.mem_singleton] at hr; subst hr
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [allocState_rsp', hF]
      exact Offset.sub_below _ (a := bytes) (b := bytes + 8) (by omega_using []) (by omega_using [])
    · exact Offset.contains_base _ (d := 0) (n := 8) (k := 8 * nStack sig + 8) (by omega_using [])
        (by omega_using []) |> fun h => by simpa using h

/-- The buffers and the lists of slices lie apart from the caller's stack
below `rsp`, which its contract reserves. -/
theorem fwd_outG (hk : 6 ≤ (sig.words abi.ptrBits).length) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    ∀ a ∈ bufRegionsG g sig s, ∀ {x k : Nat}, x ≤ stack + bytes + 8 →
      stack + bytes + 8 - x + k ≤ stack + bytes + 8 →
      a.1.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 x, k⟩ := by
  rw [pre_argsG hk] at hs
  obtain ⟨-, -, -, -, hres, -, -⟩ := hs
  have hbelow : below (s.gpr .rsp) (stack + bytes + 8) ∈
      (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) (stack + bytes + 8) : List Region) := by
    rw [stackBelow_pos _ (by omega_using [])]; simp
  intro a ha _ _ hx hk'
  exact (Region.Disjoint.symm (hres _ hbelow a (List.mem_append_left _ ha))).sub_right
    (Offset.sub_below _ hx hk')

/-- The buffers and the lists of slices lie outside what the forwarding
writes: `narrowF`'s memory is `s`'s there. -/
theorem narrowF_agreeLG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * nStack sig ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    ∀ b ∈ bufRegionsG g sig s, ∀ x, b.1.Contains x 1 → (narrowFG g sig bytes s).mem x = s.mem x := by
  obtain ⟨-, -, -, -, hf⟩ := narrowF_factsG hk hb hb1 hg hs
  have hF : s.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl
  intro b hb' x hx
  refine hf x fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  rw [hF] at hc
  exact fwd_outG hk hs b hb' (x := bytes + 8) (k := 8 * nStack sig + 8) (by omega_using [])
    (by omega_using [hb]) x hx hc

theorem narrowF_agreeG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * nStack sig ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    ∀ b ∈ Sig.bufs sig.params (allArgsG g sig s), ∀ x, b.1.Contains x 1 →
      (narrowFG g sig bytes s).mem x = s.mem x :=
  fun b hb' => narrowF_agreeLG hk hb hb1 hg hs b (List.mem_append_left _ hb')

theorem narrowF_agreeListsG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * nStack sig ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    ∀ r ∈ Sig.lists 64 s.mem sig.params (allArgsG g sig s), ∀ x, r.Contains x 1 →
      (narrowFG g sig bytes s).mem x = s.mem x :=
  fun r hr => narrowF_agreeLG hk hb hb1 hg hs (r, false)
    (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))

theorem narrowF_listsG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * nStack sig ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    Sig.lists 64 (narrowFG g sig bytes s).mem sig.params (allArgsG g sig s) =
      Sig.lists 64 s.mem sig.params (allArgsG g sig s) :=
  (Sig.lists_eq_of_agree 64 fun r hr x hx => (narrowF_agreeListsG hk hb hb1 hg hs r hr x hx).symm).symm

theorem bufRegions_narrowFG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * nStack sig ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    bufRegions sig (narrowFG g sig bytes s) = bufRegionsG g sig s := by
  obtain ⟨-, -, -, hargs, -⟩ := narrowF_factsG hk hb hb1 hg hs
  rw [bufRegions, bufRegionsG, hargs]
  exact congrArg (_ ++ ·) (congrArg _ (narrowF_listsG hk hb hb1 hg hs))

/-- The regions of the callee's contract, in `narrowF`, are `fwdRegions`. -/
theorem allRegions_narrowFG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes) (hb1 : bytes < 4096) (hg : g < 4096) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    allRegions sig (narrowFG g sig bytes s) = fwdRegionsG g sig bytes s := by
  obtain ⟨hrsp, -, -, -, -⟩ := narrowF_factsG hk hb hb1 hg hs
  have h0 : (sig.words abi.ptrBits).length - 6 ≠ 0 := by simp only [nStack] at hm; omega_using [hm]
  rw [allRegions, bufRegions_narrowFG hk hb hb1 hg hs, argArea, ite_eq_right_of_eq_false _ _ (eq_false h0)]
  simp only [fwdRegionsG, stackArgAddr, hrsp]
  rw [sub8_add_succ]
  simp

/-- The caller's precondition gives the callee's in `narrowF`, if the
precondition reads memory only within the buffers and the lists of slices. -/
theorem narrowF_preG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes) (hb1 : bytes < 4096) (hg : g < 4096)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s : State} (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    (sig.contract abi pre post wa stack leak).pre (narrowFG g sig bytes s) := by
  obtain ⟨hrsp, -, -, hargs, -⟩ := narrowF_factsG hk hb hb1 hg hs
  have hall := allRegions_narrowFG hk hm hb hb1 hg hs
  have hbuf := bufRegions_narrowFG hk hb hb1 hg hs
  have hagB := narrowF_agreeG hk hb hb1 hg hs
  have hagL := narrowF_agreeListsG hk hb hb1 hg hs
  have hout := fwd_outG hk hs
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
  refine (pre_args hk).mpr ?_
  rw [hall, hbuf, hrsp, hargs, hF]
  refine ⟨⟨.inr ?_, .inr ?_⟩, rfl, rfl, ?_, ?_, hnw, ?_⟩
  · rw [toNat_sub_ofNat (by omega_using [hsb])]; omega_using [hsb]
  · have hn : nStack sig = (sig.words abi.ptrBits).length - 6 := rfl
    rw [toNat_sub_ofNat (by omega_using [hsb])]; omega_using [hb, hsb, hn]
  · -- Pairwise disjoint.
    simp only [fwdRegionsG, List.pairwise_append, List.pairwise_singleton, List.mem_singleton]
    exact ⟨hpwB, trivial, fun a ha b hb' _ => by subst hb'; exact hareaD a ha⟩
  · -- The reserved stack: the return address and the stack below it.
    intro r hr a ha
    have hr' : r = ⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), 8⟩ ∨
        (0 < stack ∧ r = below (s.gpr .rsp - BitVec.ofNat 64 (bytes + 8)) stack) := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl rfl
      · rcases Nat.eq_zero_or_pos stack with h0 | h0
        · subst h0; simp [stackBelow] at hr
        · rw [stackBelow_pos _ h0, List.mem_singleton] at hr; exact .inr ⟨h0, hr⟩
    simp only [fwdRegionsG, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · rcases hr' with rfl | ⟨-, rfl⟩
      · exact Region.Disjoint.symm (hout a ha (by omega_using []) (by omega_using []))
      · refine (Region.Disjoint.symm (hout a ha (x := stack + bytes + 8) (k := stack + bytes + 8)
          (by omega_using []) (by omega_using []))).sub_left ?_
        have := below_below (s.gpr .rsp) (bytes + 8) stack
        rwa [show stack + (bytes + 8) = stack + bytes + 8 by omega_using []] at this
    · have hA : s.gpr .rsp - BitVec.ofNat 64 bytes =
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
  · -- The precondition, which reads only the buffers and the lists.
    exact hpre _ _ _ hlen (fun b hb' x hx => (hagB b hb' x hx).symm)
      (fun r hr x hx => (hagL r hr x hx).symm) hpr

/-- The caller's public data is the callee's, in `narrowF`. -/
theorem narrowF_pubG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * nStack sig ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s₁ s₂ : State}
    (h₁ : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s₁)
    (h₂ : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s₂)
    (hp : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pub s₁ s₂)
    (hleak : Sig.LeakLocalL 64 sig leak := by trivial) :
    (sig.contract abi pre post wa stack leak).pub (narrowFG g sig bytes s₁) (narrowFG g sig bytes s₂) := by
  rw [pubL_argsG hk] at hp
  obtain ⟨⟨⟨hsp, hmx⟩, hlk⟩, hpa, hdesc⟩ := hp
  obtain ⟨e₁, -, m₁, a₁, -⟩ := narrowF_factsG hk hb hb1 hg h₁
  obtain ⟨e₂, -, m₂, a₂, f₂⟩ := narrowF_factsG hk hb hb1 hg h₂
  have l₁ := allArgsG_length g sig s₁ hk
  refine (pubL_args hk).mpr ?_
  rw [e₁, e₂, a₁, a₂, hsp]
  refine ⟨⟨⟨rfl, by rw [m₁, m₂, hmx]⟩, ?_⟩, hpa, fun r hr i hi => ?_⟩
  · cases leak with
    | none => trivial
    | some f =>
      have hL₁ : ∀ r ∈ Sig.lists abi.ptrBits (narrowFG g sig bytes s₁).mem sig.params (allArgsG g sig s₁),
          ∀ x, r.Contains x 1 → (narrowFG g sig bytes s₁).mem x = s₁.mem x := fun r hr =>
        narrowF_agreeListsG hk hb hb1 hg h₁ r ((narrowF_listsG hk hb hb1 hg h₁) ▸ hr)
      have hL₂ : ∀ r ∈ Sig.lists abi.ptrBits (narrowFG g sig bytes s₂).mem sig.params (allArgsG g sig s₂),
          ∀ x, r.Contains x 1 → (narrowFG g sig bytes s₂).mem x = s₂.mem x := fun r hr =>
        narrowF_agreeListsG hk hb hb1 hg h₂ r ((narrowF_listsG hk hb hb1 hg h₂) ▸ hr)
      show Curry.apply _ f (allArgsG g sig s₁) (narrowFG g sig bytes s₁).mem =
        Curry.apply _ f (allArgsG g sig s₂) (narrowFG g sig bytes s₂).mem
      rw [hleak _ _ _ l₁ (narrowF_agreeG hk hb hb1 hg h₁) hL₁,
        hleak _ _ _ (allArgsG_length g sig s₂ hk) (narrowF_agreeG hk hb hb1 hg h₂) hL₂]
      exact hlk
  · have hx : r.Contains (r.base + BitVec.ofNat 64 i) 1 := Region.contains_ofNat r.base hi
    have hr₁ : r ∈ Sig.lists 64 s₁.mem sig.params (allArgsG g sig s₁) := Sig.descs_sub_lists 64 _ _ _ r hr
    rw [narrowF_agreeListsG hk hb hb1 hg h₁ r hr₁ _ hx, hdesc r hr i hi]
    refine (f₂ _ fun q hq hc => ?_).symm
    simp only [List.mem_singleton] at hq; subst hq
    rw [← hsp, show s₁.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s₁.gpr .rsp - BitVec.ofNat 64 (bytes + 8) by
      rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl] at hc
    exact fwd_outG hk h₁ (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr₁, rfl⟩))
      (x := bytes + 8) (k := 8 * nStack sig + 8) (by omega_using []) (by omega_using [hb]) _ hx hc

/-- The leak reads memory on entry only within the buffers and the lists of
slices, where the precondition holds. -/
def LeakLocalPre (sig : Sig) (pre : Curry (sig.words 64) (Mem → Prop)) :
    Option (Curry (sig.words 64) (Mem → List Nat)) → Prop
  | none => True
  | some f => ∀ vs m₁ m₂, vs.length = (sig.words 64).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists 64 m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words 64) pre vs m₁ →
      Curry.apply (sig.words 64) f vs m₁ = Curry.apply (sig.words 64) f vs m₂

theorem LeakLocalPre.of_L (h : Sig.LeakLocalL 64 sig leak) : LeakLocalPre sig pre leak := by
  cases leak with
  | none => trivial
  | some f => exact fun vs m₁ m₂ hl hb hr _ => h vs m₁ m₂ hl hb hr

/-- `narrowF_pubG`, for a leak that reads memory only within the buffers and
the lists of slices where the precondition holds (`LeakLocalPre`). -/
theorem narrowF_pubGP (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb : 8 * nStack sig ≤ bytes)
    (hb1 : bytes < 4096) (hg : g < 4096) {s₁ s₂ : State}
    (h₁ : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s₁)
    (h₂ : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s₂)
    (hp : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pub s₁ s₂)
    (hleak : LeakLocalPre sig pre leak) :
    (sig.contract abi pre post wa stack leak).pub (narrowFG g sig bytes s₁) (narrowFG g sig bytes s₂) := by
  rw [pubL_argsG hk] at hp
  obtain ⟨⟨⟨hsp, hmx⟩, hlk⟩, hpa, hdesc⟩ := hp
  obtain ⟨e₁, -, m₁, a₁, -⟩ := narrowF_factsG hk hb hb1 hg h₁
  obtain ⟨e₂, -, m₂, a₂, f₂⟩ := narrowF_factsG hk hb hb1 hg h₂
  have l₁ := allArgsG_length g sig s₁ hk
  refine (pubL_args hk).mpr ?_
  rw [e₁, e₂, a₁, a₂, hsp]
  refine ⟨⟨⟨rfl, by rw [m₁, m₂, hmx]⟩, ?_⟩, hpa, fun r hr i hi => ?_⟩
  · cases leak with
    | none => trivial
    | some f =>
      show Curry.apply _ f (allArgsG g sig s₁) (narrowFG g sig bytes s₁).mem =
        Curry.apply _ f (allArgsG g sig s₂) (narrowFG g sig bytes s₂).mem
      have p₁ := ((pre_argsG hk).mp h₁).2.2.2.2.2.2
      have p₂ := ((pre_argsG hk).mp h₂).2.2.2.2.2.2
      rw [← hleak _ _ _ l₁ (fun b hb' x hx => (narrowF_agreeG hk hb hb1 hg h₁ b hb' x hx).symm)
          (fun r hr x hx => (narrowF_agreeListsG hk hb hb1 hg h₁ r hr x hx).symm) p₁,
        ← hleak _ _ _ (allArgsG_length g sig s₂ hk) (fun b hb' x hx => (narrowF_agreeG hk hb hb1 hg h₂ b hb' x hx).symm)
          (fun r hr x hx => (narrowF_agreeListsG hk hb hb1 hg h₂ r hr x hx).symm) p₂]
      exact hlk
  · have hx : r.Contains (r.base + BitVec.ofNat 64 i) 1 := Region.contains_ofNat r.base hi
    have hr₁ : r ∈ Sig.lists 64 s₁.mem sig.params (allArgsG g sig s₁) := Sig.descs_sub_lists 64 _ _ _ r hr
    rw [narrowF_agreeListsG hk hb hb1 hg h₁ r hr₁ _ hx, hdesc r hr i hi]
    refine (f₂ _ fun q hq hc => ?_).symm
    simp only [List.mem_singleton] at hq; subst hq
    rw [← hsp, show s₁.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s₁.gpr .rsp - BitVec.ofNat 64 (bytes + 8) by
      rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl] at hc
    exact fwd_outG hk h₁ (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr₁, rfl⟩))
      (x := bytes + 8) (k := 8 * nStack sig + 8) (by omega_using []) (by omega_using [hb]) _ hx hc

/-- The addresses `forward` accesses, from `rsp = sp`, around its callee's `t`. -/
def fwdTraceG (bytes g m : Nat) (sp : Addr) (t : List Leak) : List Leak :=
  copyDTrace (bytes + g) (sp - BitVec.ofNat 64 bytes) m ++
    ([.addr (sp - BitVec.ofNat 64 bytes - 8)] ++ t ++ [.addr (sp - BitVec.ofNat 64 bytes - 8)])

/-- A run of the callee from `narrowF s` is a run of `forward` from `s`,
which keeps what the calling convention requires, whose memory is the
callee's with the frame's bytes lost, and whose `rax` is the callee's. -/
theorem forward_runG {name : String} {body : Prog isa} (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hm : 0 < nStack sig) (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg : g < 4096)
    (hst : stack + bytes + 16 ≤ 2 ^ 64) (hsafe : SpSafe body) (hd : body.x86_64Depth ≤ stack) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) {t : List Leak} {s₃ : State}
    (he : Exec isa body (narrowFG g sig bytes s) t s₃) (ha : abiPreserved (narrowFG g sig bytes s) s₃) :
    Exec isa (forwardG bytes g (nStack sig) name body) s (fwdTraceG bytes g (nStack sig) (s.gpr .rsp) t)
        (fwdFinal bytes s s₃) ∧
      abiPreserved s (fwdFinal bytes s s₃) ∧
      (fwdFinal bytes s s₃).mem = lose s₃.mem (s.gpr .rsp - BitVec.ofNat 64 bytes) bytes s₃.unknowns ∧
      (fwdFinal bytes s s₃).gpr .rax = s₃.gpr .rax := by
  obtain ⟨hb, hb1, hb2⟩ := hb
  obtain ⟨hrun, hrd', hwr', -, -, hgw, hfw, -⟩ := fwdState_runG hs hk hb hb1 hg
  obtain ⟨hrsp, hg, hmx, -, hf⟩ := narrowF_factsG hk hb hb1 hg hs
  have hout := fwd_outG hk hs
  rw [pre_argsG hk] at hs
  obtain ⟨⟨hwf, -⟩, hrd, hwr, -, hres, -, -⟩ := hs
  have hsb : stack + bytes + 8 ≤ (s.gpr .rsp).toNat := by rcases hwf with h | h <;> omega_using [h]
  have hF : s.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl
  let w := fwdStateG g sig bytes s
  have hwrsp : w.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes :=
    (hgw .rsp (by decide)).trans (allocState_rsp' _ _)
  -- The frame's push.
  have hpush : isa.push (.subRsp bytes) s = some (allocState bytes s) := by
    simp only [isa, push, allocState]
    exact ite_eq_left ⟨by omega_using [hb, hm], (show bytes ≤ frameMax by unfold frameMax; omega_using [hb1]), hb2, by omega_using [hsb]⟩
  -- The callee's regions are within the caller's and the frame.
  have hbufR : ∀ a ∈ Sig.bufs sig.params (allArgsG g sig s), a.2 = false → a.1 ∈ s.rd := fun a ha h => by
    rw [hrd]
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ ha),
      by simp [h]⟩, rfl⟩
  have hlistR : ∀ a ∈ (Sig.lists 64 s.mem sig.params (allArgsG g sig s)).map (fun r => (r, false)),
      a.1 ∈ s.rd := fun a ha => by
    rw [hrd]
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _ ha),
      rfl⟩, rfl⟩
  have hbufW : ∀ a ∈ Sig.bufs sig.params (allArgsG g sig s), a.2 = true → a.1 ∈ s.wr := fun a ha h => by
    rw [hwr]
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ ha), h⟩,
      rfl⟩
  have hcovW : Covers (((fwdRegionsG g sig bytes s).filter (·.2)).map (·.1)) w.wr := by
    rw [hwr']
    refine Covers.of_forall fun r hr => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
    simp only [fwdRegionsG, bufRegionsG, List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | ha) | rfl
    · exact Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact List.mem_cons_of_mem _ (hbufW a ha hf')
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha; simp at hf'
    · simp at hf'
  have hcovR : Covers (((fwdRegionsG g sig bytes s).filter (!·.2)).map (·.1)) (w.rd ++ w.wr) := by
    rw [hrd', hwr']
    refine Covers.of_forall fun r hr => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
    simp only [fwdRegionsG, bufRegionsG, List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | ha) | rfl
    · exact Covers.left (Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact hbufR a ha (by simpa using hf'))
    · exact Covers.left (Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact hlistR a ha)
    · exact Covers.right (Covers.one ⟨_, List.mem_cons_self .., Offset.contains_below _ (a := bytes)
        (b := bytes) (Nat.le_refl _) (by omega_using [hb]) (by omega_using [hb1])⟩)
  have hw := Exec.widen he (rd := w.rd) (wr := w.wr) (Covers.append_left hcovR (Covers.right hcovW)) hcovW
  rw [show (narrowFG g sig bytes s).withRegions w.rd w.wr = w.callEntry from rfl,
    show w.rd = s.rd from hrd', show w.wr = (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) from hwr'] at hw
  -- The return.
  have hrsp₃ : s₃.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes - 8 :=
    (ha.1 .rsp (by simp [calleeSaved])).trans hrsp
  have hret : isa.ret w.callEntry (s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)) =
      some ((s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)).setReg .rsp (s₃.gpr .rsp + 8)) := by
    simp only [isa, ret, State.withRegions_gpr, State.withRegions_mem]
    refine ite_eq_left ⟨by rw [hrsp₃, State.callEntry_rsp, hwrsp], ?_⟩
    have := ha.2.1
    rw [hrsp₃]
    simp only [narrowFG, State.withRegions_gpr, State.withRegions_mem, State.callEntry_rsp] at this
    rw [State.callEntry_rsp, hwrsp]
    rw [hwrsp] at this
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
    rw [ite_eq_left ⟨by omega_using [hb, hm], (show bytes ≤ frameMax by unfold frameMax; omega_using [hb1]), hb2, h4, h5, h6⟩]
    simp only [fwdFinal, State.setReg, addRspFlags_gpr, State.withRegions, ite_true]
    rfl
  have hex : Exec isa (forwardG bytes g (nStack sig) name body) s _ _ :=
    Exec.frame hpush (Exec.seq (Exec.block hrun) (Exec.call (name := name) (call_callEntry w) hw hret)) hpop
  have hwrsp' : (fwdStateG g sig bytes s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes := hwrsp
  simp only [isa, reduceAddrs, List.map_nil, List.nil_append, List.append_nil, allocState_rsp',
    List.map_cons, State.withRegions_gpr, hrsp₃, hwrsp'] at hex
  have h8 : s₃.gpr .rsp + 8 = s.gpr .rsp - BitVec.ofNat 64 bytes := by
    rw [hrsp₃, BitVec.sub_add_cancel]
  refine ⟨hex, ⟨fun q hq => ?_, ?_, ?_⟩, by show lose _ (s₃.gpr .rsp + 8) _ _ = _; rw [h8], ?_⟩
  · -- The callee-saved registers.
    simp only [fwdFinal, State.setReg, addRspFlags_gpr, State.withRegions_gpr]
    by_cases hqs : q = .rsp
    · subst hqs; simp only [ite_true, hrsp₃]
      rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]
    · simp only [hqs, ite_false]
      have hqa : q ≠ .rax := fun h => by subst h; simp [calleeSaved] at hq
      rw [ha.1 q hq, hg q hqa hqs]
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
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
        simp only [fwdRegionsG, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hres _ (List.mem_cons_self ..) a (List.mem_append_left _ ha)
        · simp at hf'
      · simp only [List.mem_singleton] at hr; subst hr
        rw [hrsp, hF]
        show (⟨s.gpr .rsp, 8⟩ : Region).Disjoint
          ⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) - BitVec.ofNat 64 body.x86_64Depth, body.x86_64Depth⟩
        rw [BitVec.sub_sub, ← BitVec.ofNat_add]
        exact hR (by omega_using [hd]) (by omega_using [hd])
  · -- MXCSR.
    show s₃.mxcsr.extractLsb' 6 10 = s.mxcsr.extractLsb' 6 10
    rw [ha.2.2, hmx]
  · simp [fwdFinal, State.setReg]


/-- Code verified against `sig.contract` with `stack` bytes of stack, for a
function whose arguments fill the six argument registers and `nStack sig`
more on the stack, is verified against the same contract with
`stack + bytes + 8` bytes when called by `forward` with its stack arguments
forwarded, if its precondition, postcondition and leak read memory on entry
only within the function's buffers and its lists of slices, and its
postcondition reads the memory on return only within them (`hpostOut`): the
frame's `addRsp` loses only the frame's bytes. -/
theorem Verified.forwardG {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract abi pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg : g < 4096)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : body.all (fun i => !isa.writesSp i) = true) (hd : body.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s)
    (hleak : LeakLocalPre sig pre leak := by trivial) :
    Verified target (Impl.ForwardCall.X86_64.forwardG bytes g (nStack sig) name body)
      (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak) := by
  obtain ⟨hcor, hct, -⟩ := h
  have hsafe := SpSafe.of_all hsp
  have hb0 := hb.1
  have hb1 := hb.2.1
  -- Every run is the copies, then the call of the callee's run from `narrowF`.
  have hrun : ∀ s, (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s → ∃ t s₃,
      Exec isa body (narrowFG g sig bytes s) t s₃ ∧
      (sig.contract abi pre post wa stack leak).post (narrowFG g sig bytes s) s₃ ∧
      Exec isa (Impl.ForwardCall.X86_64.forwardG bytes g (nStack sig) name body) s (fwdTraceG bytes g (nStack sig) (s.gpr .rsp) t)
        (fwdFinal bytes s s₃) ∧
      abiPreserved s (fwdFinal bytes s s₃) ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (fwdFinal bytes s s₃).mem ∧
      (fwdFinal bytes s s₃).gpr .rax = s₃.gpr .rax := by
    intro s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (narrowF_preG hk hm hb0 hb1 hg hpre hs)
    obtain ⟨hex, ha', hm', hr⟩ := forward_runG hk hm hb hg hst hsafe hd hs he ha
    exact ⟨t, s₃, he, hq, hex, ha', by rw [hm']; exact lose_frame _ _ _ _, hr⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, s₃, -, hq, hex, ha, hmem, hrax⟩ := hrun s hs
    refine ⟨_, _, hex, ha, ?_⟩
    rw [post_argsG hk]
    replace hq := (post_args (pre := pre) (post := post) (leak := leak) hk).mp hq
    obtain ⟨-, -, -, hargs, -⟩ := narrowF_factsG hk hb0 hb1 hg hs
    rw [hargs] at hq
    rw [hrax]
    have hpn := ((pre_args (pre := pre) (post := post) (wa := wa) (stack := stack) (leak := leak) hk).mp
      (narrowF_preG hk hm hb0 hb1 hg hpre hs)).2.2.2.2.2.2
    rw [hargs] at hpn
    have h₄ := hpost _ _ _ _ _ (allArgsG_length g sig s hk) (narrowF_agreeG hk hb0 hb1 hg hs)
      (fun r hr x hx => narrowF_agreeListsG hk hb0 hb1 hg hs r ((narrowF_listsG hk hb0 hb1 hg hs) ▸ hr) x hx)
      hpn ((pre_argsG hk).mp hs).2.2.2.2.2.2 hq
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
  · obtain ⟨u₁, r₁, f₁, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, x₂, -⟩ := hrun s₂ h₂
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, ((pubL_argsG hk).mp hp).1.1.1,
      hct _ _ _ _ _ _ (narrowF_preG hk hm hb0 hb1 hg hpre h₁) (narrowF_preG hk hm hb0 hb1 hg hpre h₂)
        (narrowF_pubGP hk hb0 hb1 hg h₁ h₂ hp hleak) f₁ f₂]

theorem fwdState_symsG (g : Nat) (sig : Sig) (bytes : Nat) (s : State) :
    (fwdStateG g sig bytes s).syms = s.syms := by
  show (copiedD (bytes + g) (allocState bytes s) (nStack sig)).syms = s.syms
  rw [copiedD_syms]; rfl

theorem narrowF_symsG (g : Nat) (sig : Sig) (bytes : Nat) (s : State) :
    (narrowFG g sig bytes s).syms = s.syms :=
  fwdState_symsG g sig bytes s

/-- What is public under `Abi.withFns`: what is public under the convention,
and the addresses of its functions. Stated of any convention, so that the
elaborator does not unfold a target's own. -/
theorem _root_.VG.Abi.pub_withFns_iff {M : ISA} {A : Abi M} {x : String} {xs : List String} {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {s₁ s₂ : M.State} :
    (sig.contract (A.withFns (x :: xs)) pre post wa stack leak).pub s₁ s₂ ↔
      (sig.contract A pre post wa stack leak).pub s₁ s₂ ∧ ∀ f ∈ x :: xs, M.fnAddr s₁ f = M.fnAddr s₂ f := by
  simp only [Sig.contract, Abi.withFns]
  split
  · exact ⟨False.elim, fun h => h.1.elim⟩
  · cases leak with
    | none => exact ⟨fun ⟨⟨a, fa⟩, b, c⟩ => ⟨⟨a, b, c⟩, fa⟩, fun ⟨⟨a, b, c⟩, fa⟩ => ⟨⟨a, fa⟩, b, c⟩⟩
    | some f => exact ⟨fun ⟨⟨⟨a, fa⟩, l⟩, b, c⟩ => ⟨⟨⟨a, l⟩, b, c⟩, fa⟩,
        fun ⟨⟨⟨a, l⟩, b, c⟩, fa⟩ => ⟨⟨⟨a, fa⟩, l⟩, b, c⟩⟩

theorem _root_.VG.Abi.pre_withFns_iff {M : ISA} {A : Abi M} {x : String} {xs : List String} {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {s : M.State} :
    (sig.contract (A.withFns (x :: xs)) pre post wa stack leak).pre s ↔
      (sig.contract A pre post wa stack leak).pre s := Iff.rfl

theorem _root_.VG.Abi.post_withFns_iff {M : ISA} {A : Abi M} {x : String} {xs : List String} {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {s s' : M.State} :
    (sig.contract (A.withFns (x :: xs)) pre post wa stack leak).post s s' ↔
      (sig.contract A pre post wa stack leak).post s s' := Iff.rfl

/-- `Verified.forwardG`, for a callee that calls the functions `x :: xs` by
their addresses (`Abi.withFns`): the wrapper keeps the state's addresses of
functions (`narrowF_symsG`), so two runs of the callee agree on them. -/
theorem Verified.forwardFnsG {name x : String} {xs : List String} {body : Prog isa}
    (h : Verified target body (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg : g < 4096)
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
    (hleak : Sig.LeakLocalL 64 sig leak := by trivial) :
    Verified target (Impl.ForwardCall.X86_64.forwardG bytes g (nStack sig) name body)
      (sig.contract ((abiG g).withFns (x :: xs)) pre post wa (stack + bytes + 8) leak) := by
  obtain ⟨hcor, hct, -⟩ := h
  have hsafe := SpSafe.of_all hsp
  have hb0 := hb.1
  have hb1 := hb.2.1
  have hrun : ∀ s, (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s → ∃ t s₃,
      Exec isa body (narrowFG g sig bytes s) t s₃ ∧
      (sig.contract abi pre post wa stack leak).post (narrowFG g sig bytes s) s₃ ∧
      Exec isa (Impl.ForwardCall.X86_64.forwardG bytes g (nStack sig) name body) s (fwdTraceG bytes g (nStack sig) (s.gpr .rsp) t)
        (fwdFinal bytes s s₃) ∧
      abiPreserved s (fwdFinal bytes s s₃) ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (fwdFinal bytes s s₃).mem ∧
      (fwdFinal bytes s s₃).gpr .rax = s₃.gpr .rax := by
    intro s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (Abi.pre_withFns (narrowF_preG hk hm hb0 hb1 hg hpre hs))
    obtain ⟨hex, ha', hm', hr⟩ := forward_runG hk hm hb hg hst hsafe hd hs he ha
    exact ⟨t, s₃, he, Abi.post_of_withFns hq, hex, ha', by rw [hm']; exact lose_frame _ _ _ _, hr⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · replace hs := Abi.pre_withFns_iff.mp hs
    obtain ⟨t, s₃, -, hq, hex, ha, hmem, hrax⟩ := hrun s hs
    refine ⟨_, _, hex, ha, ?_⟩
    refine Abi.post_withFns_iff.mpr ?_
    rw [post_argsG hk]
    replace hq := (post_args (pre := pre) (post := post) (leak := leak) hk).mp hq
    obtain ⟨-, -, -, hargs, -⟩ := narrowF_factsG hk hb0 hb1 hg hs
    rw [hargs] at hq
    rw [hrax]
    have h₄ := hpost _ _ _ _ _ (allArgsG_length g sig s hk) (narrowF_agreeG hk hb0 hb1 hg hs)
      (fun r hr x hx => narrowF_agreeListsG hk hb0 hb1 hg hs r ((narrowF_listsG hk hb0 hb1 hg hs) ▸ hr) x hx) hq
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
  · replace h₁ := Abi.pre_withFns_iff.mp h₁
    replace h₂ := Abi.pre_withFns_iff.mp h₂
    obtain ⟨hp, hfn⟩ : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pub s₁ s₂ ∧
        ∀ f ∈ x :: xs, s₁.syms f = s₂.syms f := Abi.pub_withFns_iff.mp hp
    obtain ⟨u₁, r₁, f₁, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, x₂, -⟩ := hrun s₂ h₂
    have hp8 : (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak).pub
        (narrowFG g sig bytes s₁) (narrowFG g sig bytes s₂) := by
      have h0 := narrowF_pubG hk hb0 hb1 hg h₁ h₂ hp hleak
      have hf : ∀ f ∈ x :: xs, (narrowFG g sig bytes s₁).syms f = (narrowFG g sig bytes s₂).syms f := fun f hf => by
        rw [narrowF_symsG, narrowF_symsG]; exact hfn f hf
      exact Abi.pub_withFns_iff.mpr ⟨h0, hf⟩
    have q₁ : (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak).pre (narrowFG g sig bytes s₁) :=
      Abi.pre_withFns_iff.mpr (narrowF_preG hk hm hb0 hb1 hg hpre h₁)
    have q₂ : (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak).pre (narrowFG g sig bytes s₂) :=
      Abi.pre_withFns_iff.mpr (narrowF_preG hk hm hb0 hb1 hg hpre h₂)
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, ((pubL_argsG hk).mp hp).1.1.1, hct _ _ _ _ _ _ q₁ q₂ hp8 f₁ f₂]

/-- `forwardG` writes `rsp` only in its frame and its call if its callee does
only in its frames. -/
theorem forward_spSafeG {bytes g m : Nat} {name : String} {body : Prog isa}
    (h : body.all (fun i => !isa.writesSp i) = true) :
    (forwardG bytes g m name body).all (fun i => !isa.writesSp i) = true := by
  have hc : (copies (bytes + g) m).all (fun i => !isa.writesSp i) = true :=
    List.all_eq_true.mpr fun i hi => by
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hi
      simp only [copyDown, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> rfl
  simp only [forwardG, Code.all, hc, h, Bool.and_true]
  rfl

end

end VG.X86_64
