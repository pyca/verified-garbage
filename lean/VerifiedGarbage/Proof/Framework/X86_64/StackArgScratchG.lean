module

public import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
public import VerifiedGarbage.Proof.Framework.X86_64.AbiGap
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# A scratch buffer on the stack, after stack arguments `g` bytes higher (x86-64)

`StackArgScratch.lean` for `withStackArgScratchG` (`Impl/StackScratch/X86_64.lean`),
the frame of a function whose stack arguments sit `g` bytes higher than
`abi` has them (in Go's frame record, `goFramed`, 16): its contract is under
`abiG g` (`AbiGap.lean`), and its code's, with the buffer, as
`withStackArgScratch`'s, under `abi`. `setArgs` copies from `g` bytes higher
(`setArgs (bytes + g)`, whose run `setArgs_run` gives); the rest is
`StackArgScratch.lean`'s.
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.StackScratch.X86_64

/-- The regions of the contract with the buffer, from the state after
`setArgs`: the buffers, the buffer, the lists of slices, and the copied stack
arguments. -/
def oldRegionsG (g : Nat) (sig : Sig) (e : Elem) (n bytes : Nat) (s : State) : List (Region × Bool) :=
  (Sig.bufs sig.params (allArgsG g sig s) ++
    [(⟨s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (16 + 8 * nStack sig), n * e.size⟩,
        true)]) ++
    (Sig.lists 64 s.mem sig.params (allArgsG g sig s)).map (fun r => (r, false)) ++
    [(⟨s.gpr .rsp - BitVec.ofNat 64 bytes + 8, 8 * (nStack sig + 1)⟩, false)]

/-- The state the code runs from, with the permissions of the contract with
the buffer: the state after the frame's push and `setArgs`, which may read
and write what the contract with the buffer lets it. -/
def narrowSG (g : Nat) (sig : Sig) (e : Elem) (n bytes : Nat) (s : State) : State :=
  (setArgsState (bytes + g) (nStack sig) (allocState bytes s)).withRegions
    (((oldRegionsG g sig e n bytes s).filter (!·.2)).map (·.1))
    (((oldRegionsG g sig e n bytes s).filter (·.2)).map (·.1))

section
variable {sig : Sig} {nm : String} {e : Elem} {n : Nat}
  {g : Nat} {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64} {wa : Bool}
  {stack bytes : Nat} {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

/-- What `setArgs` gives, from a state satisfying the contract without the
buffer. -/
theorem argsState_runG {s : State} (hs : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s)
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes) (hb1 : bytes < 4096) (hg4 : g < 4096) :
    let u := allocState bytes s
    execBlock isa (setArgs (bytes + g) (nStack sig)) u =
        some (setArgsState (bytes + g) (nStack sig) u, setArgsTrace (bytes + g) (u.gpr .rsp) (nStack sig)) ∧
      (setArgsState (bytes + g) (nStack sig) u).rd = u.rd ∧ (setArgsState (bytes + g) (nStack sig) u).wr = u.wr ∧
      (setArgsState (bytes + g) (nStack sig) u).mxcsr = s.mxcsr ∧
      (∀ q, q ≠ .rax → (setArgsState (bytes + g) (nStack sig) u).gpr q = u.gpr q) ∧
      Frame [⟨u.gpr .rsp + 8, 8 * (nStack sig + 1)⟩] s.mem (setArgsState (bytes + g) (nStack sig) u).mem ∧
      (∀ j < nStack sig, stackArg (setArgsState (bytes + g) (nStack sig) u) j = stackArgG g s j) ∧
      stackArg (setArgsState (bytes + g) (nStack sig) u) (nStack sig) =
        s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (16 + 8 * nStack sig) := by
  intro u
  rw [pre_argsG hk] at hs
  obtain ⟨⟨hst, hfit⟩, hrd, -, -, -, -, -⟩ := hs
  have hsb : stack + bytes ≤ (s.gpr .rsp).toNat := by rcases hst with h | h <;> omega_using [h]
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
        (by omega_using []) (by omega_using [hj]) (by rcases hfit with h | h <;> omega_using [h, hj, hn, hsb, hb])
    refine ⟨_, List.mem_append_left _ ?_, hc⟩
    show _ ∈ s.rd
    rw [hrd]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
  have hframe : ∀ j ≤ nStack sig, InRegions u.wr (u.gpr .rsp + BitVec.ofNat 64 (8 + 8 * j)) 8 :=
    fun j hj => ⟨_, List.mem_cons_self .., by
      rw [hesp]; exact Offset.contains_base _ (by omega_using [hb, hj]) (by omega_using [hb, hsb, hj])⟩
  obtain ⟨hrun, hrd', hwr', hmx, hg, hf, hv, hlast⟩ := setArgs_run (bytes := bytes + g)
    (m := nStack sig) (u := u) (by omega_using [hb, hb1, hg4]) (by omega_using [hb]) (by omega_using [hb, hb1])
    (fun j hj => by rw [hsrc]; exact hargs j hj) hframe
  have hrsp₂ : (setArgsState (bytes + g) (nStack sig) u).gpr .rsp = u.gpr .rsp := hg _ (by decide)
  refine ⟨hrun, hrd', hwr', hmx, hg, hf, fun j hj => ?_, ?_⟩
  · show (setArgsState (bytes + g) (nStack sig) u).mem.readW
      ((setArgsState (bytes + g) (nStack sig) u).gpr .rsp + BitVec.ofNat 64 (8 * (j + 1))) 64 = _
    rw [hrsp₂, show 8 * (j + 1) = 8 + 8 * j by omega_using [], hv j hj, hsrc]
    rfl
  · show (setArgsState (bytes + g) (nStack sig) u).mem.readW
      ((setArgsState (bytes + g) (nStack sig) u).gpr .rsp + BitVec.ofNat 64 (8 * (nStack sig + 1))) 64 = _
    rw [hrsp₂, show 8 * (nStack sig + 1) = 8 + 8 * nStack sig by omega_using [], hlast, hesp]

theorem allArgs_withScratchG (sig : Sig) (nm : String) (e : Elem) (n : Nat)
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (s u : State)
    (hg : ∀ q, q ≠ .rax → q ≠ .rsp → u.gpr q = s.gpr q)
    (ha : ∀ j < nStack sig, stackArg u j = stackArgG g s j) :
    allArgs (sig.withScratch nm e n) u = allArgsG g sig s ++ [stackArg u (nStack sig)] := by
  have h := nStack_withScratch sig nm e n hk
  simp only [nStack] at h
  rw [allArgs, allArgsG, h, List.range_succ, List.map_append, ← List.append_assoc,
    argRegs_map_congr hg]
  refine congrArg (· ++ _) (congrArg _ (List.map_congr_left fun j hj => ha j ?_))
  simpa using hj

/-- What `narrowS` keeps of `s`, and what it holds. -/
theorem narrowS_factsG (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes) (hb1 : bytes < 4096) (hg4 : g < 4096) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s) :
    (narrowSG g sig e n bytes s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes ∧
      (∀ q, q ≠ .rax → q ≠ .rsp → (narrowSG g sig e n bytes s).gpr q = s.gpr q) ∧
      (narrowSG g sig e n bytes s).mxcsr = s.mxcsr ∧
      allArgs (sig.withScratch nm e n) (narrowSG g sig e n bytes s) =
        allArgsG g sig s ++ [s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (16 + 8 * nStack sig)] ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes + 8, 8 * (nStack sig + 1)⟩]
        s.mem (narrowSG g sig e n bytes s).mem := by
  obtain ⟨-, -, -, hmx, hg, hf, hargs, hlast⟩ := argsState_runG hs hk hb hb1 hg4
  have hg' : ∀ q, q ≠ .rax → q ≠ .rsp → (narrowSG g sig e n bytes s).gpr q = s.gpr q :=
    fun q h₁ h₂ => (hg q h₁).trans (allocState_gpr' _ _ h₂)
  refine ⟨(hg .rsp (by decide)).trans (allocState_rsp' _ _), hg', (by simpa only [narrowSG, State.withRegions] using hmx), ?_, ?_⟩
  · rw [allArgs_withScratchG sig nm e n hk s _ hg' fun j hj =>
      (stackArg_withRegions _ _ _ j).trans (hargs j hj)]
    exact congrArg (fun x => allArgsG g sig s ++ [x])
      ((stackArg_withRegions _ _ _ _).trans hlast)
  · rw [narrowSG, State.withRegions_mem, ← allocState_rsp']
    exact hf

/-- The buffers and the lists of slices lie outside the copies of the stack
arguments. -/
theorem area_disjG (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes) (hk : 6 ≤ (sig.words abi.ptrBits).length)
    {s : State} (hs : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s) :
    ∀ b ∈ bufRegionsG g sig s, ∀ x, b.1.Contains x 1 →
      ¬ (⟨s.gpr .rsp - BitVec.ofNat 64 bytes + 8, 8 * (nStack sig + 1)⟩ : Region).Contains x 1 := by
  rw [pre_argsG hk] at hs
  obtain ⟨⟨hst, -⟩, -, -, -, hres, -, -⟩ := hs
  have hsb : stack + bytes ≤ (s.gpr .rsp).toNat := by rcases hst with h | h <;> omega_using [h]
  have hbelow : below (s.gpr .rsp) (stack + bytes) ∈
      (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) (stack + bytes) : List Region) := by
    rw [stackBelow_pos _ (by omega_using [hb])]; simp
  intro b hb' x hx hc
  have harea : s.gpr .rsp - BitVec.ofNat 64 bytes + 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes - 8) :=
    sub_add_ofNat _ (d := 8) (by omega_using [hb])
  rw [harea] at hc
  exact (Region.Disjoint.symm (hres _ hbelow b (List.mem_append_left _ hb'))).sub_right
    (Offset.sub_below _ (a := bytes - 8) (n := 8 * (nStack sig + 1)) (by omega_using []) (by omega_using [hb])) x hx hc

/-- The buffers and the lists of slices lie outside the frame: `narrowS`'s
memory is `s`'s there. -/
theorem narrowS_agreeLG (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes) (hb1 : bytes < 4096) (hg4 : g < 4096) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s) :
    ∀ b ∈ bufRegionsG g sig s, ∀ x, b.1.Contains x 1 → (narrowSG g sig e n bytes s).mem x = s.mem x := by
  obtain ⟨-, -, -, -, hf⟩ := narrowS_factsG (nm := "") hk hb hb1 hg4 hs
  intro b hb' x hx
  refine hf x fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  exact area_disjG (n := n) (e := e) hb hk hs b hb' x hx hc

/-- The buffers lie outside the frame: `narrowS`'s memory is `s`'s there. -/
theorem narrowS_agreeG (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes) (hb1 : bytes < 4096) (hg4 : g < 4096) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s) :
    ∀ b ∈ Sig.bufs sig.params (allArgsG g sig s), ∀ x, b.1.Contains x 1 →
      (narrowSG g sig e n bytes s).mem x = s.mem x :=
  fun b hb' => narrowS_agreeLG hk hb hb1 hg4 hs b (List.mem_append_left _ hb')

/-- The lists of slices lie outside the frame: `narrowS`'s memory is `s`'s
there. -/
theorem narrowS_agreeListsG (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes) (hb1 : bytes < 4096) (hg4 : g < 4096) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s) :
    ∀ r ∈ Sig.lists 64 s.mem sig.params (allArgsG g sig s), ∀ x, r.Contains x 1 →
      (narrowSG g sig e n bytes s).mem x = s.mem x :=
  fun r hr => narrowS_agreeLG hk hb hb1 hg4 hs (r, false)
    (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))

/-- `narrowS`'s memory lists the same slices as `s`'s. -/
theorem narrowS_listsG (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes) (hb1 : bytes < 4096) (hg4 : g < 4096) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s) :
    Sig.lists 64 (narrowSG g sig e n bytes s).mem sig.params (allArgsG g sig s) =
      Sig.lists 64 s.mem sig.params (allArgsG g sig s) :=
  (Sig.lists_eq_of_agree 64 fun r hr x hx => (narrowS_agreeListsG hk hb hb1 hg4 hs r hr x hx).symm).symm

/-- The regions of the contract with the buffer, in `narrowS`, are
`oldRegions`. -/
theorem allRegions_narrowSG (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes) (hb1 : bytes < 4096) (hg4 : g < 4096) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s) :
    allRegions (sig.withScratch nm e n) (narrowSG g sig e n bytes s) = oldRegionsG g sig e n bytes s := by
  obtain ⟨hrsp, -, -, hargs, -⟩ := narrowS_factsG (nm := nm) hk hb hb1 hg4 hs
  have hlen := allArgsG_length g sig s hk
  have h0 : ((sig.withScratch nm e n).words abi.ptrBits).length - 6 ≠ 0 := by
    rw [Sig.words_withScratch, List.length_append, List.length_singleton]; omega_using [hk]
  have hm : ((sig.withScratch nm e n).words abi.ptrBits).length - 6 = nStack sig + 1 :=
    nStack_withScratch sig nm e n hk
  rw [allRegions, bufRegions, hargs, argArea, ite_eq_right_of_eq_false _ _ (eq_false h0), hm,
    show (sig.withScratch nm e n).params = sig.params ++ [((nm, .array true e n) : String × Param)]
      from rfl, Sig.bufs_append_array abi.ptrBits nm e n _ sig.params _ hlen,
    Sig.lists_append_array 64 _ nm e n _ sig.params _ hlen, narrowS_listsG hk hb hb1 hg4 hs]
  simp only [oldRegionsG, stackArgAddr, hrsp]
  rfl

/-- The precondition of the contract without the buffer gives the one with it
in `narrowS`, if the precondition reads memory only within the buffers and the
lists of slices. -/
theorem narrowS_preG (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes) (hb1 : bytes < 4096) (hg4 : g < 4096)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s : State} (hs : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s) :
    (Sig.scratchContract abi sig nm e n pre post wa stack leak).pre (narrowSG g sig e n bytes s) := by
  obtain ⟨hrsp, -, -, hargs, -⟩ := narrowS_factsG (nm := nm) hk hb hb1 hg4 hs
  have hall := allRegions_narrowSG (nm := nm) hk hb hb1 hg4 hs
  have hagB := narrowS_agreeG (e := e) (n := n) hk hb hb1 hg4 hs
  have hagL := narrowS_agreeListsG (e := e) (n := n) hk hb hb1 hg4 hs
  have hlists := narrowS_listsG (e := e) (n := n) hk hb hb1 hg4 hs
  have hk' : 6 ≤ ((sig.withScratch nm e n).words abi.ptrBits).length := by
    rw [Sig.words_withScratch, List.length_append, List.length_singleton]; omega_using [hk]
  rw [pre_argsG hk] at hs
  obtain ⟨⟨hst, -⟩, -, -, hpw, hres, hnw, hpr⟩ := hs
  have hsb : stack + bytes ≤ (s.gpr .rsp).toNat := by rcases hst with h | h <;> omega_using [h]
  have hlen := allArgsG_length g sig s hk
  -- Addresses as offsets below `E`.
  have hscr : s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (16 + 8 * nStack sig) =
      s.gpr .rsp - BitVec.ofNat 64 (bytes - (16 + 8 * nStack sig)) := sub_add_ofNat _ (by omega_using [hb])
  have harea : s.gpr .rsp - BitVec.ofNat 64 bytes + 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes - 8) :=
    sub_add_ofNat _ (d := 8) (by omega_using [hb])
  have hbelow : below (s.gpr .rsp) (stack + bytes) ∈
      (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) (stack + bytes) : List Region) := by
    rw [stackBelow_pos _ (by omega_using [hb])]; simp
  -- The buffers and the lists lie outside the frame.
  have hout : ∀ a ∈ bufRegionsG g sig s, ∀ {x k : Nat}, x ≤ stack + bytes →
      stack + bytes - x + k ≤ stack + bytes →
      a.1.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 x, k⟩ := fun a ha _ _ hx hk =>
    (Region.Disjoint.symm (hres _ hbelow a (List.mem_append_left _ ha))).sub_right
      (Offset.sub_below _ hx hk)
  have hB : ∀ a ∈ Sig.bufs sig.params (allArgsG g sig s), a ∈ bufRegionsG g sig s :=
    fun a ha => List.mem_append_left _ ha
  have hL : ∀ a ∈ (Sig.lists 64 s.mem sig.params (allArgsG g sig s)).map (fun r => (r, false)),
      a ∈ bufRegionsG g sig s := fun a ha => List.mem_append_right _ ha
  have hpwB : (bufRegionsG g sig s).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) :=
    List.Pairwise.sublist (List.sublist_append_left _ _) hpw
  have hscrD : ∀ a ∈ bufRegionsG g sig s, a.1.Disjoint
      ⟨s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (16 + 8 * nStack sig), n * e.size⟩ :=
    fun a ha => by rw [hscr]; exact hout a ha (by omega_using []) (by omega_using [hb])
  have hareaD : ∀ a ∈ bufRegionsG g sig s, a.1.Disjoint
      ⟨s.gpr .rsp - BitVec.ofNat 64 bytes + 8, 8 * (nStack sig + 1)⟩ :=
    fun a ha => by rw [harea]; exact hout a ha (by omega_using []) (by omega_using [hb])
  refine (pre_args (sig := sig.withScratch nm e n) (pre := Curry.withScratch abi.ptrBits nm e n sig.params pre)
    (post := Curry.withScratch abi.ptrBits nm e n sig.params post) hk').mpr ?_
  rw [hall, hrsp, hargs]
  refine ⟨⟨.inr ?_, .inr ?_⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [toNat_sub_ofNat (by omega_using [hsb])]; omega_using [hsb]
  · have hm := nStack_withScratch sig nm e n hk
    have hn : nStack sig = (sig.words abi.ptrBits).length - 6 := rfl
    simp only [nStack] at hm
    rw [toNat_sub_ofNat (by omega_using [hsb]), hm]; omega_using [hb, hsb, hn]
  · -- Pairwise disjoint.
    simp only [bufRegionsG, List.pairwise_append] at hpwB
    obtain ⟨pB, pL, pBL⟩ := hpwB
    have hsa : (⟨s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (16 + 8 * nStack sig), n * e.size⟩ :
        Region).Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 bytes + 8, 8 * (nStack sig + 1)⟩ := by
      rw [show s.gpr .rsp - BitVec.ofNat 64 bytes + 8 =
        s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 8 from rfl]
      exact Offset.disjoint _ (d := 16 + 8 * nStack sig) (n := n * e.size) (e := 8)
        (k := 8 * (nStack sig + 1)) (.inr (by omega_using [])) (by omega_using [hb, hsb]) (by omega_using [hb, hsb])
    simp only [oldRegionsG, List.pairwise_append, List.pairwise_singleton, List.mem_append,
      List.mem_singleton]
    refine ⟨⟨⟨pB, trivial, fun a ha b hb _ => ?_⟩, pL, fun a ha b hb hab => ?_⟩, trivial,
      fun a ha b hb _ => ?_⟩
    · subst hb; exact hscrD a (hB a ha)
    · rcases ha with ha | rfl
      · exact pBL a ha b hb hab
      · exact (hscrD b (hL b hb)).symm
    · subst hb
      rcases ha with (ha | rfl) | ha
      · exact hareaD a (hB a ha)
      · exact hsa
      · exact hareaD a (hL a ha)
  · -- The reserved stack: the frame's first quadword and the stack below it.
    intro r hr a ha
    have hr' : r = ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, 8⟩ ∨
        (0 < stack ∧ r = below (s.gpr .rsp - BitVec.ofNat 64 bytes) stack) := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl rfl
      · rcases Nat.eq_zero_or_pos stack with h0 | h0
        · subst h0; simp [stackBelow] at hr
        · rw [stackBelow_pos _ h0, List.mem_singleton] at hr; exact .inr ⟨h0, hr⟩
    have hold : ∀ a ∈ bufRegionsG g sig s, r.Disjoint a.1 := fun a ha => by
      rcases hr' with rfl | ⟨-, rfl⟩
      · exact Region.Disjoint.symm (hout a ha (by omega_using []) (by omega_using [hb]))
      · exact (Region.Disjoint.symm (hout a ha (x := stack + bytes) (k := stack + bytes)
          (by omega_using []) (by omega_using []))).sub_left (below_below _ bytes stack)
    simp only [oldRegionsG, List.mem_append, List.mem_singleton] at ha
    rcases ha with ((ha | rfl) | ha) | rfl
    · exact hold a (hB a ha)
    · rcases hr' with rfl | ⟨h0, rfl⟩
      · exact Offset.base_disjoint _ (e := 16 + 8 * nStack sig) (k := 8) (by omega_using []) (by omega_using [hb, hsb])
      · exact Region.Disjoint.symm (Offset.disjoint_below _ (n := stack) (d := 16 + 8 * nStack sig)
          (k := n * e.size) (by omega_using [hb, hsb]))
    · exact hold a (hL a ha)
    · rw [show s.gpr .rsp - BitVec.ofNat 64 bytes + 8 =
        s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 8 from rfl]
      rcases hr' with rfl | ⟨h0, rfl⟩
      · exact Offset.base_disjoint _ (e := 8) (k := 8) (Nat.le_refl _) (by omega_using [hb, hsb])
      · exact Region.Disjoint.symm (Offset.disjoint_below _ (n := stack) (d := 8)
          (k := 8 * (nStack sig + 1)) (by omega_using [hb, hsb]))
  · -- No buffer or list wraps around.
    intro a ha
    rw [bufRegions, hargs, show (sig.withScratch nm e n).params = sig.params ++ [((nm, .array true e n) : String × Param)]
      from rfl, Sig.bufs_append_array abi.ptrBits nm e n _ sig.params _ hlen,
      Sig.lists_append_array 64 _ nm e n _ sig.params _ hlen, hlists] at ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact hnw a (hB a ha)
      · simp only [List.mem_singleton] at ha; subst ha
        show (s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (16 + 8 * nStack sig)).toNat +
          n * e.size ≤ 2 ^ 64
        rw [hscr, toNat_sub_ofNat (by omega_using [hsb])]
        have := (s.gpr .rsp).isLt
        omega_using [hb, hsb]
    · exact hnw a (hL a ha)
  · -- The precondition, which reads only the buffers and the lists.
    refine Eq.mpr (congrFun (Curry.apply_withScratch abi.ptrBits nm e n sig.params pre _ _ hlen) _) ?_
    exact hpre _ _ _ hlen (fun b hb x hx => (hagB b hb x hx).symm)
      (fun r hr x hx => (hagL r hr x hx).symm) hpr

/-- The public data of the contract without the buffer is public in
`narrowS` for the contract with it. -/
theorem narrowS_pubG (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes) (hb1 : bytes < 4096) (hg4 : g < 4096) {s₁ s₂ : State}
    (h₁ : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s₁)
    (h₂ : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s₂)
    (hp : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pub s₁ s₂)
    (hleak : Sig.LeakLocalL abi.ptrBits sig leak := by trivial) :
    (Sig.scratchContract abi sig nm e n pre post wa stack leak).pub (narrowSG g sig e n bytes s₁)
      (narrowSG g sig e n bytes s₂) := by
  have hk' : 6 ≤ ((sig.withScratch nm e n).words abi.ptrBits).length := by
    rw [Sig.words_withScratch, List.length_append, List.length_singleton]; omega_using [hk]
  rw [pubL_argsG hk] at hp
  obtain ⟨⟨⟨hsp, hmx⟩, hlk⟩, hpa, hdesc⟩ := hp
  obtain ⟨e₁, -, m₁, a₁, -⟩ := narrowS_factsG (nm := nm) (e := e) (n := n) hk hb hb1 hg4 h₁
  obtain ⟨e₂, -, m₂, a₂, f₂⟩ := narrowS_factsG (nm := nm) (e := e) (n := n) hk hb hb1 hg4 h₂
  have l₁ := allArgsG_length g sig s₁ hk
  have l₂ := allArgsG_length g sig s₂ hk
  have hL₁ : ∀ r ∈ Sig.lists abi.ptrBits (narrowSG g sig e n bytes s₁).mem sig.params (allArgsG g sig s₁),
      ∀ x, r.Contains x 1 → (narrowSG g sig e n bytes s₁).mem x = s₁.mem x := fun r hr =>
    narrowS_agreeListsG hk hb hb1 hg4 h₁ r ((narrowS_listsG hk hb hb1 hg4 h₁) ▸ hr)
  have hL₂ : ∀ r ∈ Sig.lists abi.ptrBits (narrowSG g sig e n bytes s₂).mem sig.params (allArgsG g sig s₂),
      ∀ x, r.Contains x 1 → (narrowSG g sig e n bytes s₂).mem x = s₂.mem x := fun r hr =>
    narrowS_agreeListsG hk hb hb1 hg4 h₂ r ((narrowS_listsG hk hb hb1 hg4 h₂) ▸ hr)
  refine (pubL_args (sig := sig.withScratch nm e n)
    (pre := Curry.withScratch abi.ptrBits nm e n sig.params pre)
    (post := Curry.withScratch abi.ptrBits nm e n sig.params post) hk').mpr ?_
  rw [e₁, e₂, a₁, a₂, hsp,
    show (sig.withScratch nm e n).params = sig.params ++ [((nm, .array true e n) : String × Param)]
      from rfl, Sig.descs_append_array 64 nm e n _ sig.params _ l₁]
  refine ⟨⟨⟨rfl, by rw [m₁, m₂, hmx]⟩, leakAgree_withScratchL hleak _ _ l₁ l₂ (narrowS_agreeG hk hb hb1 hg4 h₁) hL₁
    (narrowS_agreeG hk hb hb1 hg4 h₂) hL₂ hlk⟩, fun i hi => ?_, fun r hr i hi => ?_⟩
  rotate_left
  · have hx : r.Contains (r.base + BitVec.ofNat 64 i) 1 := Region.contains_ofNat r.base hi
    have hr' : r ∈ Sig.lists 64 s₁.mem sig.params (allArgsG g sig s₁) := Sig.descs_sub_lists 64 _ _ _ r hr
    rw [narrowS_agreeListsG hk hb hb1 hg4 h₁ r hr' _ hx, hdesc r hr i hi]
    refine (f₂ _ fun q hq hc => ?_).symm
    simp only [List.mem_singleton] at hq; subst hq
    rw [← hsp] at hc
    exact area_disjG (n := n) (e := e) hb hk h₁ (r, false)
      (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr', rfl⟩)) _ hx hc
  have lp := Sig.pubs_length sig.params abi.ptrBits
  have hps : ((sig.params ++ [((nm, .array true e n) : String × Param)]).flatMap (·.2.pubs)) =
      sig.params.flatMap (·.2.pubs) ++ [true] := by
    simp [Param.pubs]
  rw [hps] at hi
  by_cases hik : i < (sig.words abi.ptrBits).length
  · have hW : (((sig.withScratch nm e n).words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64 =
        ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64 := by
      rw [Sig.words_withScratch, List.map_append]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [List.length_map]; exact hik)]
    rw [hW]
    simp only [List.getD_eq_getElem?_getD] at hi hpa ⊢
    rw [List.getElem?_append_left (by rw [l₁]; exact hik),
      List.getElem?_append_left (by rw [l₂]; exact hik)]
    rw [List.getElem?_append_left (by rw [lp]; exact hik)] at hi
    exact hpa i hi
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega_using [l₁, hik]), List.getElem?_append_right (by omega_using [l₂, hik]), l₁, l₂]

/-- A run of the code from `narrowS s` is a run of `withStackArgScratch`
from `s`, after `setArgs`'s accesses, which keeps what the calling convention
requires, and whose memory and `rax` are those of the code's run. The
`addRsp` leaves memory alone in the model as it is; only residue lemmas,
which say what each run leaves in the frame, rely on that (correctness
proofs use `withStackArgScratch_runG`). -/
theorem withStackArgScratch_runMemG {c : Prog isa} (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg4 : g < 4096)
    (hst : stack + bytes + 8 ≤ 2 ^ 64) (hsafe : SpSafe c) (hd : c.x86_64Depth ≤ stack) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s) {t : List Leak} {s₃ : State}
    (he : Exec isa c (narrowSG g sig e n bytes s) t s₃) (ha : abiPreserved (narrowSG g sig e n bytes s) s₃) :
    Exec isa (withStackArgScratchG bytes g (nStack sig) c) s
        (setArgsTrace (bytes + g) (s.gpr .rsp - BitVec.ofNat 64 bytes) (nStack sig) ++ t)
        (popState bytes s s₃) ∧
      abiPreserved s (popState bytes s s₃) ∧
      (popState bytes s s₃).mem = lose s₃.mem (s.gpr .rsp - BitVec.ofNat 64 bytes) bytes s₃.unknowns ∧
      (popState bytes s s₃).gpr .rax = s₃.gpr .rax := by
  obtain ⟨hb, hb1, hb2⟩ := hb
  obtain ⟨hrun, hrd', hwr', -, -, -, -, -⟩ := argsState_runG hs hk hb hb1 hg4
  obtain ⟨hrsp, hg, hmx, -, hf⟩ := narrowS_factsG (nm := "") hk hb hb1 hg4 hs
  rw [pre_argsG hk] at hs
  obtain ⟨⟨hwf, -⟩, hrd, hwr, -, hres, -, -⟩ := hs
  have hsb : stack + bytes ≤ (s.gpr .rsp).toNat := by rcases hwf with h | h <;> omega_using [h]
  -- The frame's push and `setArgs`.
  have hbM : bytes ≤ frameMax := by unfold frameMax; omega_using [hb1]
  have hpush : isa.push (.subRsp bytes) s = some (allocState bytes s) := by
    simp only [isa, push, allocState]
    exact ite_eq_left ⟨by omega_using [hb], hbM, hb2, by omega_using [hsb]⟩
  -- The regions of `narrowS`: the buffers, and the frame's buffer and copies.
  have hF : ∀ {a k : Nat}, a ≤ bytes → bytes - a + k ≤ bytes →
      Covers [⟨s.gpr .rsp - BitVec.ofNat 64 a, k⟩] (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) :=
    fun ha hk => Covers.one ⟨_, List.mem_cons_self .., Offset.contains_below _ ha hk (by omega_using [hsb])⟩
  have hscr : s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (16 + 8 * nStack sig) =
      s.gpr .rsp - BitVec.ofNat 64 (bytes - (16 + 8 * nStack sig)) := sub_add_ofNat _ (by omega_using [hb])
  have harea : s.gpr .rsp - BitVec.ofNat 64 bytes + 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes - 8) :=
    sub_add_ofNat _ (d := 8) (by omega_using [hb])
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
  have hcovW : Covers (((oldRegionsG g sig e n bytes s).filter (·.2)).map (·.1))
      (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) := by
    refine Covers.of_forall fun r hr => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
    simp only [oldRegionsG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ((ha | rfl) | ha) | rfl
    · exact Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact List.mem_cons_of_mem _ (hbufW a ha hf')
    · rw [hscr]; exact hF (by omega_using []) (by omega_using [hb])
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha; simp at hf'
    · simp at hf'
  have hcovR : Covers (((oldRegionsG g sig e n bytes s).filter (!·.2)).map (·.1))
      (s.rd ++ ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) := by
    refine Covers.of_forall fun r hr => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
    simp only [oldRegionsG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ((ha | rfl) | ha) | rfl
    · exact Covers.left (Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact hbufR a ha (by simpa using hf'))
    · simp at hf'
    · exact Covers.left (Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact hlistR a ha)
    · exact Covers.right (by rw [harea]; exact hF (by omega_using []) (by omega_using [hb]))
  have hw := Exec.widen he (rd := s.rd) (wr := ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)
    (Covers.append_left hcovR (Covers.right hcovW)) hcovW
  rw [show (narrowSG g sig e n bytes s).withRegions s.rd
      (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) =
      setArgsState (bytes + g) (nStack sig) (allocState bytes s) by
    rw [narrowSG, State.withRegions_withRegions,
      show s.rd = (allocState bytes s).rd from rfl, ← hrd',
      show ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr = (allocState bytes s).wr from rfl,
      ← hwr', State.withRegions_self]] at hw
  -- The pop.
  have hrsp₃ : s₃.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes :=
    (ha.1 .rsp (by simp [calleeSaved])).trans hrsp
  have hpop : isa.pop (.addRsp bytes) (allocState bytes s)
      (s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)) =
      some (popState bytes s s₃) := by
    simp only [isa, pop, State.withRegions_gpr, State.withRegions_wr]
    refine ite_eq_left ⟨by omega_using [hb], hbM, hb2, ?_, rfl, ?_⟩
    · rw [hrsp₃]; simp [allocState, State.setReg, State.setFlags]
    · simp [allocState, State.setReg, State.setFlags]
  have hex := Exec.frame hpush (Exec.seq (Exec.block hrun) hw) hpop
  simp only [isa, reduceAddrs, List.map_nil, List.nil_append, List.append_nil, allocState_rsp'] at hex
  refine ⟨hex, ⟨fun q hq => ?_, ?_, ?_⟩, by show lose _ (s₃.gpr .rsp) _ _ = _; rw [hrsp₃], ?_⟩
  · -- The callee-saved registers.
    simp only [popState, State.setReg, addRspFlags_gpr, State.withRegions_gpr]
    by_cases hqs : q = .rsp
    · subst hqs; simp only [ite_true, hrsp₃, BitVec.sub_add_cancel]
    · simp only [hqs, ite_false]
      have hqa : q ≠ .rax := fun h => by subst h; simp [calleeSaved] at hq
      rw [ha.1 q hq, hg q hqa hqs]
  · -- The return address: the code writes only its regions and below `rsp`.
    have hfs := Exec.stackFrame hsafe he (by omega_using [hd, hsb])
    show (lose s₃.mem (s₃.gpr .rsp) bytes s₃.unknowns).readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64
    have hR : ∀ {x k : Nat}, x ≤ stack + bytes → stack + bytes - x + k ≤ stack + bytes →
        (⟨s.gpr .rsp, 8⟩ : Region).Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 x, k⟩ := fun hx hk =>
      (Offset.base_disjoint_below _ (n := stack + bytes) (k := 8) (by omega_using [hst])).sub_right
        (Offset.sub_below _ hx hk)
    rw [(lose_frame _ _ _ _).readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hrsp₃]
      exact hR (by omega_using []) (by omega_using [hb])) (by decide)]
    rw [hfs.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) ?_ (by decide)]
    · exact hf.readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [harea]; exact hR (by omega_using []) (by omega_using [hb]))
        (by decide)
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
        simp only [oldRegionsG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with ((ha | rfl) | ha) | rfl
        · exact hres _ (List.mem_cons_self ..) a (List.mem_append_left _ (List.mem_append_left _ ha))
        · rw [hscr]; exact hR (by omega_using []) (by omega_using [hb])
        · exact hres _ (List.mem_cons_self ..) a (List.mem_append_left _ (List.mem_append_right _ ha))
        · rw [harea]; exact hR (by omega_using []) (by omega_using [hb])
      · simp only [List.mem_singleton] at hr; subst hr
        rw [hrsp]
        show (⟨s.gpr .rsp, 8⟩ : Region).Disjoint
          ⟨s.gpr .rsp - BitVec.ofNat 64 bytes - BitVec.ofNat 64 c.x86_64Depth, c.x86_64Depth⟩
        rw [BitVec.sub_sub, ← BitVec.ofNat_add]
        exact hR (by omega_using [hd]) (by omega_using [hd])
  · -- MXCSR.
    show s₃.mxcsr.extractLsb' 6 10 = s.mxcsr.extractLsb' 6 10
    rw [ha.2.2, hmx]
  · simp [popState, State.setReg]

/-- A run of the code from `narrowS s` is a run of `withStackArgScratch`
from `s`, after `setArgs`'s accesses, which keeps what the calling convention
requires, whose memory is that of the code's run but in the frame, whose
bytes the `addRsp` loses, and whose `rax` is that of the code's run. -/
theorem withStackArgScratch_runG {c : Prog isa} (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg4 : g < 4096)
    (hst : stack + bytes + 8 ≤ 2 ^ 64) (hsafe : SpSafe c) (hd : c.x86_64Depth ≤ stack) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s) {t : List Leak} {s₃ : State}
    (he : Exec isa c (narrowSG g sig e n bytes s) t s₃) (ha : abiPreserved (narrowSG g sig e n bytes s) s₃) :
    Exec isa (withStackArgScratchG bytes g (nStack sig) c) s
        (setArgsTrace (bytes + g) (s.gpr .rsp - BitVec.ofNat 64 bytes) (nStack sig) ++ t)
        (popState bytes s s₃) ∧
      abiPreserved s (popState bytes s s₃) ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (popState bytes s s₃).mem ∧
      (popState bytes s s₃).gpr .rax = s₃.gpr .rax := by
  obtain ⟨hex, ha', hm, hr⟩ := withStackArgScratch_runMemG hk hb hg4 hst hsafe hd hs he ha
  exact ⟨hex, ha', by rw [hm]; exact lose_frame _ _ _ _, hr⟩

/-- The frame is apart from the function's buffers and its lists of slices:
it is in the stack below `rsp` that the contract without the buffer
reserves. -/
theorem frameArg_disjointG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hb0 : 0 < bytes) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s) :
    ∀ b ∈ bufRegionsG g sig s, b.1.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ := by
  intro b hb'
  rw [pre_argsG hk] at hs
  obtain ⟨-, -, -, -, hres, -, -⟩ := hs
  have hbelow : below (s.gpr .rsp) (stack + bytes) ∈
      (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) (stack + bytes) : List Region) := by
    rw [stackBelow_pos _ (by omega_using [hb0])]; simp
  exact (Region.Disjoint.symm (hres _ hbelow b (List.mem_append_left _ hb'))).sub_right
    (Offset.sub_below _ (by omega_using []) (by omega_using []))

/-- Code verified for a function whose last argument, a scratch buffer of `n`
elements `e`, is passed on the stack after the six argument registers and
`nStack sig` other stack arguments, with `stack` bytes of stack, is verified
for the function without it, which allocates the buffer in a frame of
`bytes` more bytes of stack (`withStackArgScratch`), if its precondition,
postcondition and leak read memory on entry only within the function's
buffers and its lists of slices (`hpre`, `hpost`, `hleak`, which holds of no
leak), and its postcondition reads the memory on return only within them
(`hpostOut`): the frame's `addRsp` loses only the frame's bytes. -/
theorem Verified.stackArgScratchLG {c : Prog isa}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg4 : g < 4096)
    (hst : stack + bytes + 8 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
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
    (hsat : ∃ s, (sig.contract (abiG g) pre post wa (stack + bytes)).pre s)
    (hleak : Sig.LeakLocalL abi.ptrBits sig leak := by trivial) :
    Verified target (withStackArgScratchG bytes g (nStack sig) c)
      (sig.contract (abiG g) pre post wa (stack + bytes) leak) := by
  obtain ⟨hcor, hct, -⟩ := h
  have hsafe := SpSafe.of_all hsp
  have hk' : 6 ≤ ((sig.withScratch nm e n).words abi.ptrBits).length := by
    rw [Sig.words_withScratch, List.length_append, List.length_singleton]; omega_using [hk]
  -- Every run is `setArgs`, then the code's run from `narrowS`.
  have hrun : ∀ s, (sig.contract (abiG g) pre post wa (stack + bytes) leak).pre s → ∃ t s₃,
      Exec isa c (narrowSG g sig e n bytes s) t s₃ ∧
      (Sig.scratchContract abi sig nm e n pre post wa stack leak).post (narrowSG g sig e n bytes s) s₃ ∧
      Exec isa (withStackArgScratchG bytes g (nStack sig) c) s
        (setArgsTrace (bytes + g) (s.gpr .rsp - BitVec.ofNat 64 bytes) (nStack sig) ++ t)
        (popState bytes s s₃) ∧
      abiPreserved s (popState bytes s s₃) ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (popState bytes s s₃).mem ∧
      (popState bytes s s₃).gpr .rax = s₃.gpr .rax := by
    intro s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (narrowS_preG hk hb.1 hb.2.1 hg4 hpre hs)
    exact ⟨t, s₃, he, hq, withStackArgScratch_runG hk hb hg4 hst hsafe hd hs he ha⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, s₃, -, hq, hex, ha, hm, hrax⟩ := hrun s hs
    refine ⟨_, _, hex, ha, ?_⟩
    rw [post_argsG hk]
    have hq' := (post_args (sig := sig.withScratch nm e n)
      (pre := Curry.withScratch abi.ptrBits nm e n sig.params pre)
      (post := Curry.withScratch abi.ptrBits nm e n sig.params post) hk').mp hq
    obtain ⟨-, -, -, hargs, -⟩ := narrowS_factsG (nm := nm) hk hb.1 hb.2.1 hg4 hs
    rw [hargs] at hq'
    rw [hrax]
    have hq'' := Eq.mp (congrFun (congrFun (congrFun (Curry.apply_withScratch abi.ptrBits nm e n
      sig.params post _ _ (allArgsG_length g sig s hk)) _) s₃.mem) _) hq'
    have h₄ := hpost _ _ _ _ _ (allArgsG_length g sig s hk) (narrowS_agreeG hk hb.1 hb.2.1 hg4 hs)
      (fun r hr x hx => narrowS_agreeListsG hk hb.1 hb.2.1 hg4 hs r ((narrowS_listsG hk hb.1 hb.2.1 hg4 hs) ▸ hr) x hx) hq''
    -- The memory on return: after the `addRsp`, which loses only the frame.
    have hF := frameArg_disjointG hk (by omega_using [hb]) hs
    refine hpostOut _ _ _ _ _ (allArgsG_length g sig s hk) ((pre_argsG hk).mp hs).2.2.2.2.2.2
      (fun b hb' a ha' => ?_) (fun r hr a ha' => ?_) h₄
    · exact (hm a fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact hF b (List.mem_append_left _ hb') a ha').symm
    · exact (hm a fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact hF (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) a ha').symm
  · obtain ⟨u₁, r₁, f₁, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, x₂, -⟩ := hrun s₂ h₂
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, ((pubL_argsG hk).mp hp).1.1.1,
      hct _ _ _ _ _ _ (narrowS_preG hk hb.1 hb.2.1 hg4 hpre h₁) (narrowS_preG hk hb.1 hb.2.1 hg4 hpre h₂)
        (narrowS_pubG hk hb.1 hb.2.1 hg4 h₁ h₂ hp hleak) f₁ f₂]

/-- `Verified.stackArgScratchLG`, for a precondition, postcondition and leak
that read memory only within the function's buffers. -/
theorem Verified.stackArgScratchPreG {c : Prog isa}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg4 : g < 4096)
    (hst : stack + bytes + 8 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract (abiG g) pre post wa (stack + bytes)).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial) :
    Verified target (withStackArgScratchG bytes g (nStack sig) c)
      (sig.contract (abiG g) pre post wa (stack + bytes) leak) :=
  Verified.stackArgScratchLG h hk hb hg4 hst hsp hd (fun vs m₁ m₂ hl hb _ => hpre vs m₁ m₂ hl hb)
    (fun vs m₁ m₂ m' r hl hb _ => hpost vs m₁ m₂ m' r hl hb)
    (fun vs m m₁ m₂ r hl hp hb _ => hpostOut vs m m₁ m₂ r hl hp hb) hsat hleak.toL

/-- `Verified.stackArgScratchLG`, for a precondition, postcondition and leak
that read memory only within the function's buffers, the postcondition the
memory on return whatever the precondition. -/
theorem Verified.stackArgScratchG {c : Prog isa}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 16 + 8 * nStack sig + n * e.size ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg4 : g < 4096)
    (hst : stack + bytes + 8 ≤ 2 ^ 64)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract (abiG g) pre post wa (stack + bytes)).pre s)
    (hleak : Sig.LeakLocal abi.ptrBits sig leak := by trivial) :
    Verified target (withStackArgScratchG bytes g (nStack sig) c)
      (sig.contract (abiG g) pre post wa (stack + bytes) leak) :=
  Verified.stackArgScratchLG h hk hb hg4 hst hsp hd (fun vs m₁ m₂ hl hb _ => hpre vs m₁ m₂ hl hb)
    (fun vs m₁ m₂ m' r hl hb _ => hpost vs m₁ m₂ m' r hl hb)
    (fun vs m m₁ m₂ r hl _ hb _ => hpostOut vs m m₁ m₂ r hl hb) hsat hleak.toL


/-- `withStackArgScratchG` writes `rsp` only in its frame if its code does. -/
theorem withStackArgScratchG_spSafe {bytes g m : Nat} {c : Prog isa}
    (h : c.all (fun i => !isa.writesSp i) = true) :
    (withStackArgScratchG bytes g m c).all (fun i => !isa.writesSp i) = true :=
  withStackArgScratch_spSafe (bytes := bytes + g) (m := m) h

end

end VG.X86_64
