module

public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.RelCT

/-!
# A scratch buffer on the stack (AArch64)

`Verified.stackScratch`: code verified for a function whose last argument,
passed in a register, is a scratch buffer (its contract
`Sig.scratchContract`), runs as a function without that argument when
`withStackScratch` allocates the buffer in a frame on the stack, with
`bytes` more bytes of stack. The code runs from the state after the frame's
push with the permissions of the contract with the argument (`narrow`), and
its run there is its run from that state (`Exec.widen`). The return address
is in `x30`, which the code keeps, so the buffer can start at the stack
pointer. The frame keeps the memory as it is, so the function may take lists
of slices (`Sig.lists`): the code reads the same descriptors and slices.
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.StackScratch.AArch64

/-- The arguments of a function with signature `sig`, all in registers. -/
abbrev regArgs (sig : Sig) (s : State) : List (BitVec 64) :=
  (argRegs.take (sig.words abi.ptrBits).length).map s.gpr

theorem stackBelow_pos (sp : Addr) {n : Nat} (h : 0 < n) : stackBelow sp n = [below sp n] := by
  cases n with
  | zero => omega_using [h]
  | succ n => rfl

theorem Region.contains_self' {a : Addr} {n k : Nat} (h : n ≤ k) :
    (⟨a, k⟩ : Region).Contains a n := by
  simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega_using [h]

theorem toNat_sub_ofNat' {a : Addr} {k : Nat} (h : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega_using [h]),
    show 2 ^ 64 - k + a.toNat = (a.toNat - k) + 2 ^ 64 by omega_using [h], Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega_using [])]

/-- The stack below `sp - a`, within the stack below `sp`. -/
theorem below_below (sp : Addr) (a n : Nat) :
    Region.Sub (below (sp - BitVec.ofNat 64 a) n) (below sp (n + a)) := by
  intro x hx
  simp only [Region.Contains] at hx ⊢
  rw [show x - (sp - BitVec.ofNat 64 (n + a)) = x - (sp - BitVec.ofNat 64 a - BitVec.ofNat 64 n) by
    rw [BitVec.sub_sub sp, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 n)]]
  omega_using [hx]

theorem argRegs_take_succ (g : Reg → BitVec 64) :
    ∀ k < 8, (argRegs.take (k + 1)).map g = (argRegs.take k).map g ++ [g (argRegs.getD k .x0)]
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
  | 6, _ => rfl | 7, _ => rfl
  | _ + 8, h => absurd h (by omega_using [])

theorem argRegs_scratch :
    ∀ k < 8, argRegs.getD k .x0 ∉ preserved ∧ ∀ q ∈ argRegs.take k, q ≠ argRegs.getD k .x0 := by
  decide

theorem regArgs_length (sig : Sig) (s : State) (hk : (sig.words abi.ptrBits).length ≤ 8) :
    (regArgs sig s).length = (sig.words abi.ptrBits).length := by
  simp only [regArgs, List.length_map, List.length_take, argRegs, List.length_cons, List.length_nil]
  omega_using [hk]

/-- The memory of a function whose arguments are all in registers, and
whether it may write each: its buffers, then its lists of slices, read
only. -/
abbrev regRegions (sig : Sig) (s : State) : List (Region × Bool) :=
  Sig.bufs sig.params (regArgs sig s) ++
    (Sig.lists 64 s.mem sig.params (regArgs sig s)).map fun r => (r, false)

/-- The precondition of a contract whose arguments are all in registers. -/
theorem pre_regs {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {s : State}
    (hk : (sig.words abi.ptrBits).length ≤ 8) :
    (sig.contract abi pre post wa stack leak).pre s ↔
      (stack = 0 ∨ stack ≤ s.sp.toNat) ∧
      s.rd = ((regRegions sig s).filter (!·.2)).map (·.1) ∧
      s.wr = ((regRegions sig s).filter (·.2)).map (·.1) ∧
      (regRegions sig s).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) ∧
      (∀ r ∈ stackBelow s.sp stack, ∀ a ∈ regRegions sig s, r.Disjoint a.1) ∧
      (∀ a ∈ regRegions sig s, a.1.base.toNat + a.1.len ≤ 2 ^ 64) ∧
      Curry.apply (sig.words abi.ptrBits) pre (regArgs sig s) s.mem := by
  have hk' : (sig.words 64).length ≤ argRegs.length := by
    have : (sig.words 64).length ≤ 8 := hk
    simpa [argRegs] using this
  have h0 : (sig.words 64).length - argRegs.length = 0 := by omega_using [hk']
  have hwf : (match stack with | 0 => True | n => n ≤ s.sp.toNat) ↔
      (stack = 0 ∨ stack ≤ s.sp.toNat) := by
    cases stack <;> simp
  simp only [Sig.contract, abi, List.length_map, hk', h0, ite_true, List.map_nil, List.append_nil]
  exact and_congr hwf Iff.rfl

/-- The postcondition of a contract whose arguments are all in registers. -/
theorem post_regs {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {s s' : State}
    (hk : (sig.words abi.ptrBits).length ≤ 8) :
    (sig.contract abi pre post wa stack leak).post s s' ↔
      Curry.apply (sig.words abi.ptrBits) post (regArgs sig s) s.mem s'.mem
        ((s'.gpr .x0).setWidth _) := by
  have hk' : (sig.words 64).length ≤ argRegs.length := by
    have : (sig.words 64).length ≤ 8 := hk
    simpa [argRegs] using this
  simp only [Sig.contract, abi, List.length_map, hk', ite_true]
  exact Iff.rfl

/-- The public data of a contract whose arguments are all in registers, and
what it may leak. -/
theorem pub_regs {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat} {s₁ s₂ : State}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hk : (sig.words abi.ptrBits).length ≤ 8) :
    (sig.contract abi pre post wa stack leak).pub s₁ s₂ ↔
      ((s₁.sp = s₂.sp ∧ s₁.dit = s₂.dit) ∧ leakAgree leak (regArgs sig s₁) s₁.mem (regArgs sig s₂) s₂.mem) ∧
      (∀ i, (sig.params.flatMap (·.2.pubs)).getD i false = true →
        ((regArgs sig s₁).getD i 0).setWidth
            (((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64) =
          ((regArgs sig s₂).getD i 0).setWidth
            (((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64)) ∧
      ∀ r ∈ Sig.descs 64 sig.params (regArgs sig s₁), ∀ i < r.len,
        s₁.mem (r.base + BitVec.ofNat 64 i) = s₂.mem (r.base + BitVec.ofNat 64 i) := by
  have hk' : (sig.words 64).length ≤ argRegs.length := by
    have : (sig.words 64).length ≤ 8 := hk
    simpa [argRegs] using this
  simp only [Sig.contract, abi, List.length_map, hk', ite_true]
  cases leak with
  | none => simp only [leakAgree, and_true]; exact Iff.rfl
  | some f => exact Iff.rfl

/-- The value of argument word `i` of `sig` in `satRegs`: `2⁴⁰ (i + 1)` for a
pointer, 0 for an integer. -/
def satArg (sig : Sig) (i : Nat) : BitVec 64 :=
  match (sig.words abi.ptrBits)[i]? with
  | some .addr => BitVec.ofNat 64 (2 ^ 40 * (i + 1))
  | _ => 0

/-- A state for the satisfiability of a contract whose arguments are all in
registers: each pointer `2⁴⁰ (i + 1)`, each integer 0 (so each slice is
empty), `sp` `2⁶³`, and permissions exactly for the buffers. -/
def satRegs (sig : Sig) : State :=
  let g : Reg → BitVec 64 := fun r => match r with
    | .x0 => satArg sig 0 | .x1 => satArg sig 1 | .x2 => satArg sig 2 | .x3 => satArg sig 3
    | .x4 => satArg sig 4 | .x5 => satArg sig 5 | .x6 => satArg sig 6 | .x7 => satArg sig 7
    | _ => 0
  let bufs := Sig.bufs sig.params ((argRegs.take (sig.words abi.ptrBits).length).map g)
  { gpr := g, sp := BitVec.ofNat 64 (2 ^ 63), mem := fun _ => 0,
    rd := (bufs.filter (!·.2)).map (·.1), wr := (bufs.filter (·.2)).map (·.1) }

/-- A contract whose arguments are all in registers is satisfiable if
`satRegs` satisfies what `Sig.check` evaluates and its further
precondition. -/
theorem sat_regs {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    (hk : (sig.words abi.ptrBits).length ≤ 8) (hs : stack ≤ 2 ^ 63)
    (hc : Sig.check abi sig wa stack (satRegs sig) = true)
    (hp : Curry.apply (sig.words abi.ptrBits) pre (regArgs sig (satRegs sig)) (fun _ => 0)) :
    ∃ s, (sig.contract abi pre post wa stack).pre s := by
  have hk' : (sig.words 64).length ≤ argRegs.length := by
    have : (sig.words 64).length ≤ 8 := hk
    simpa [argRegs] using this
  refine ⟨satRegs sig, Sig.contract_pre_of_check hc ?_⟩
  simp only [Sig.wfPre, abi, List.length_map, hk', ite_true]
  refine ⟨?_, hp⟩
  cases stack with
  | zero => trivial
  | succ m => simp only [satRegs, BitVec.toNat_ofNat]; omega_using [hs]

section
variable {sig : Sig} {nm : String} {e : Elem} {n n' : Nat}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
  {stack bytes : Nat}

/-- The state after the push of the frame and passing the buffer's address
in the register of the last argument. -/
def scratchState (sig : Sig) (bytes : Nat) (s : State) : State :=
  (allocated bytes s).write .x (argRegs.getD (sig.words abi.ptrBits).length .x0)
    ((allocated bytes s).sp + BitVec.ofNat 64 0)

/-- The state the code runs from, with the permissions of the contract with
the buffer: `scratchState`, which may read `s.rd` and write `s.wr` and the
buffer. -/
def narrow (sig : Sig) (e : Elem) (n bytes : Nat) (s : State) : State :=
  (scratchState sig bytes s).withRegions s.rd (s.wr ++ [⟨s.sp - BitVec.ofNat 64 bytes, n * e.size⟩])

theorem narrow_gpr (s : State) (q : Reg) :
    (narrow sig e n bytes s).gpr q =
      if q = argRegs.getD (sig.words abi.ptrBits).length .x0 then s.sp - BitVec.ofNat 64 bytes
      else s.gpr q := by
  simp only [narrow, scratchState, State.withRegions, allocated, State.write, BitVec.add_zero,
    BitVec.setWidth_eq]

@[simp] theorem narrow_mem (s : State) : (narrow sig e n bytes s).mem = s.mem := rfl
@[simp] theorem narrow_rd (s : State) : (narrow sig e n bytes s).rd = s.rd := rfl
@[simp] theorem narrow_wr (s : State) :
    (narrow sig e n bytes s).wr = s.wr ++ [⟨s.sp - BitVec.ofNat 64 bytes, n * e.size⟩] := rfl
@[simp] theorem narrow_v (s : State) : (narrow sig e n bytes s).v = s.v := rfl
@[simp] theorem narrow_sp (s : State) : (narrow sig e n bytes s).sp = s.sp - BitVec.ofNat 64 bytes :=
  rfl

theorem narrow_regArgs (hk : (sig.words abi.ptrBits).length < 8) (s : State) :
    regArgs (sig.withScratch nm e n) (narrow sig e n' bytes s) =
      regArgs sig s ++ [s.sp - BitVec.ofNat 64 bytes] := by
  obtain ⟨-, hr3⟩ := argRegs_scratch _ hk
  simp only [regArgs, Sig.words_withScratch, List.length_append, List.length_singleton]
  rw [argRegs_take_succ _ _ hk]
  congr 1
  · refine List.map_congr_left fun q hq => ?_
    simp only [narrow_gpr, hr3 q hq, ↓reduceIte]
  · simp only [narrow_gpr, ↓reduceIte]

/-- The precondition of the contract without the buffer gives the one with it
in `narrow`. -/
theorem narrow_pre (hk : (sig.words abi.ptrBits).length < 8)
    (hb : 0 < bytes ∧ bytes < 4096 ∧ bytes % 16 = 0 ∧ n * e.size ≤ bytes) {s : State}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hs : (sig.contract abi pre post wa (stack + bytes) leak).pre s) :
    (Sig.scratchContract abi sig nm e n pre post wa stack leak).pre (narrow sig e n bytes s) := by
  obtain ⟨hb0, -, -, hb3⟩ := hb
  rw [pre_regs (by omega_using [hk])] at hs
  obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpr⟩ := hs
  have hsb : stack + bytes ≤ s.sp.toNat := by rcases hwf with h | h <;> omega_using [h]
  have hlen := regArgs_length sig s (by omega_using [hk])
  have hbufs : Sig.bufs (sig.withScratch nm e n).params (regArgs sig s ++ [s.sp - BitVec.ofNat 64 bytes]) =
      Sig.bufs sig.params (regArgs sig s) ++ [(⟨s.sp - BitVec.ofNat 64 bytes, n * e.size⟩, true)] :=
    Sig.bufs_append_array abi.ptrBits nm e n _ sig.params _ hlen
  have hlists : Sig.lists 64 s.mem (sig.withScratch nm e n).params
      (regArgs sig s ++ [s.sp - BitVec.ofNat 64 bytes]) = Sig.lists 64 s.mem sig.params (regArgs sig s) :=
    Sig.lists_append_array abi.ptrBits s.mem nm e n _ sig.params _ hlen
  have hbelow : below s.sp (stack + bytes) ∈ stackBelow s.sp (stack + bytes) := by
    rw [stackBelow_pos _ (by omega_using [hb0])]; simp
  have hscrSub : Region.Sub ⟨s.sp - BitVec.ofNat 64 bytes, n * e.size⟩ (below s.sp (stack + bytes)) :=
    Offset.sub_below _ (by omega_using []) (by omega_using [hb3])
  have hscrD : ∀ a ∈ regRegions sig s, a.1.Disjoint ⟨s.sp - BitVec.ofNat 64 bytes, n * e.size⟩ :=
    fun a ha => (Region.Disjoint.symm (hres _ hbelow a ha)).sub_right hscrSub
  have hscrW : (s.sp - BitVec.ofNat 64 bytes).toNat + n * e.size ≤ 2 ^ 64 := by
    rw [toNat_sub_ofNat' (by omega_using [hsb])]; omega_using [hb3, hsb]
  have hscrR : ∀ x ∈ stackBelow (s.sp - BitVec.ofNat 64 bytes) stack,
      x.Disjoint ⟨s.sp - BitVec.ofNat 64 bytes, n * e.size⟩ := fun x hx => by
    rcases Nat.eq_zero_or_pos stack with h0 | h0
    · subst h0; simp [stackBelow] at hx
    rw [stackBelow_pos _ h0, List.mem_singleton] at hx; subst hx
    exact Region.Disjoint.symm (Offset.base_disjoint_below _ (n := stack) (k := n * e.size) (by omega_using [hb3, hsb]))
  have hresN : ∀ x ∈ stackBelow (s.sp - BitVec.ofNat 64 bytes) stack, ∀ a ∈ regRegions sig s,
      x.Disjoint a.1 := fun x hx a ha => by
    rcases Nat.eq_zero_or_pos stack with h0 | h0
    · subst h0; simp [stackBelow] at hx
    rw [stackBelow_pos _ h0, List.mem_singleton] at hx; subst hx
    exact (hres _ hbelow a ha).sub_left (below_below _ bytes stack)
  refine (pre_regs (sig := sig.withScratch nm e n)
    (pre := Curry.withScratch abi.ptrBits nm e n sig.params pre)
    (post := Curry.withScratch abi.ptrBits nm e n sig.params post)
    (by rw [Sig.words_withScratch, List.length_append, List.length_singleton]; omega_using [hk])).mpr ?_
  simp only [regRegions] at hrd hwr hpw hres hnw hscrD hresN ⊢
  rw [narrow_regArgs hk, hbufs, narrow_mem, hlists, narrow_sp]
  refine ⟨.inr ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [toNat_sub_ofNat' (by omega_using [hsb])]; omega_using [hsb]
  · simp only [narrow_rd, hrd, List.filter_append, List.map_append]; simp
  · simp only [narrow_wr, hwr, List.filter_append, List.map_append, List.filter_map, Function.comp_def,
      filter_fun_false, List.map_nil, List.append_nil]
    rfl
  · rw [List.append_assoc]
    rw [List.pairwise_append] at hpw ⊢
    obtain ⟨p₁, p₂, p₃⟩ := hpw
    refine ⟨p₁, List.pairwise_cons.mpr ⟨fun b hb _ => (hscrD b (List.mem_append_right _ hb)).symm, p₂⟩,
      fun a ha b hb hab => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hscrD a (List.mem_append_left _ ha)
    · exact p₃ a ha b hb hab
  · intro x hx a ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact hresN x hx a (List.mem_append_left _ ha)
      · simp only [List.mem_singleton] at ha; subst ha
        exact hscrR x hx
    · exact hresN x hx a (List.mem_append_right _ ha)
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact hnw a (List.mem_append_left _ ha)
      · simp only [List.mem_singleton] at ha; subst ha; exact hscrW
    · exact hnw a (List.mem_append_right _ ha)
  · exact Eq.mpr (congrFun (Curry.apply_withScratch abi.ptrBits nm e n sig.params pre _ _ hlen) s.mem) hpr

/-- The public data of the contract without the buffer is public in
`narrow` for the contract with it. -/
theorem narrow_pub (hk : (sig.words abi.ptrBits).length < 8) {s₁ s₂ : State}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hp : (sig.contract abi pre post wa (stack + bytes) leak).pub s₁ s₂) :
    (Sig.scratchContract abi sig nm e n pre post wa stack leak).pub (narrow sig e n bytes s₁)
      (narrow sig e n bytes s₂) := by
  rw [pub_regs (by omega_using [hk])] at hp
  obtain ⟨⟨⟨hsp, hdit⟩, hlk⟩, hpa, hd⟩ := hp
  refine (pub_regs (sig := sig.withScratch nm e n)
    (pre := Curry.withScratch abi.ptrBits nm e n sig.params pre)
    (post := Curry.withScratch abi.ptrBits nm e n sig.params post)
    (by rw [Sig.words_withScratch, List.length_append, List.length_singleton]; omega_using [hk])).mpr ?_
  have l₁ := regArgs_length sig s₁ (by omega_using [hk])
  have l₂ := regArgs_length sig s₂ (by omega_using [hk])
  rw [narrow_regArgs hk, narrow_regArgs hk, narrow_sp, narrow_sp, hsp, narrow_mem, narrow_mem,
    show (sig.withScratch nm e n).params = sig.params ++ [((nm, .array true e n) : String × Param)]
      from rfl, Sig.descs_append_array 64 nm e n _ sig.params _ l₁]
  refine ⟨⟨⟨rfl, hdit⟩, leakAgree_withScratch_same _ _ l₁ l₂ hlk⟩, fun i hi => ?_, hd⟩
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

/-- The frame is within the stack below the stack pointer that the contract
without the buffer gives. -/
theorem frame_sub (s : State) :
    Region.Sub ⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ (below s.sp (stack + bytes)) :=
  Offset.sub_below _ (by omega_using []) (by omega_using [])

/-- The state after the pop of `withStackScratch`'s frame, from the state
`s₃` its code ends in (with the permissions of `narrow`) when it starts in
`s`. -/
def popState (bytes : Nat) (s s₃ : State) : State :=
  { s₃.withRegions s.rd (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) with
    sp := s.sp, wr := s.wr, mem := lose s₃.mem (s.sp - BitVec.ofNat 64 bytes) bytes s₃.unknowns,
    unknowns := fun k => s₃.unknowns (k + bytes / 4) }

/-- A run of the code from `narrow s` is a run of `withStackScratch` from
`s`, with the same trace, which keeps what the calling convention requires,
and whose memory and registers are those of the code's run but in the
frame, whose bytes the `free` loses. -/
theorem withStackScratch_run {c : Prog isa} (hk : (sig.words abi.ptrBits).length < 8)
    (hb : 0 < bytes ∧ bytes < 4096 ∧ bytes % 16 = 0 ∧ n * e.size ≤ bytes) {s : State}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hs : (sig.contract abi pre post wa (stack + bytes) leak).pre s) {t : List Leak} {s₃ : State}
    (he : Exec isa c (narrow sig e n bytes s) t s₃) (ha : abiPreserved (narrow sig e n bytes s) s₃) :
    Exec isa (withStackScratch bytes (argRegs.getD (sig.words abi.ptrBits).length .x0) c) s t
        (popState bytes s s₃) ∧
      abiPreserved s (popState bytes s s₃) ∧
      Frame [⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (popState bytes s s₃).mem ∧
      (popState bytes s s₃).gpr = s₃.gpr := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
  obtain ⟨hr2, -⟩ := argRegs_scratch _ hk
  rw [pre_regs (by omega_using [hk])] at hs
  obtain ⟨hwf, -, -, -, -, -, -⟩ := hs
  have hsb : stack + bytes ≤ s.sp.toNat := by rcases hwf with h | h <;> omega_using [h]
  have hbM : bytes ≤ frameMax := by unfold frameMax; omega_using [hb1]
  have hpush : isa.push (.alloc bytes) s = some (allocated bytes s) := by
    simp only [isa, push, allocated]
    exact ite_eq_left ⟨hb0, hbM, hb2, by omega_using [hsb]⟩
  have hblk : Exec isa (.block [.addSp (argRegs.getD (sig.words abi.ptrBits).length .x0) 0])
      (allocated bytes s) [] (scratchState sig bytes s) :=
    .block (by simp only [execBlock, isa, reduceExec, show (0 : Nat) < 4096 by decide, ite_true,
      Option.map_some, addrs, List.map_nil, List.append_nil, scratchState])
  have hcov : Covers (s.wr ++ [⟨s.sp - BitVec.ofNat 64 bytes, n * e.size⟩])
      (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) :=
    Covers.append_left (Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr)
      (Covers.one ⟨_, List.mem_cons_self .., Region.contains_self' (by omega_using [hb3])⟩)
  have hw := Exec.widen he (rd := s.rd) (wr := ⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)
    (by simpa using Covers.append (Covers.refl s.rd) hcov) (by simpa using hcov)
  rw [show (narrow sig e n bytes s).withRegions s.rd (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) =
      scratchState sig bytes s from rfl] at hw
  have hsp₃ : s₃.sp = s.sp - BitVec.ofNat 64 bytes := ha.2.1.trans (narrow_sp s)
  have hpop : isa.pop (.free bytes) (allocated bytes s)
      (s₃.withRegions s.rd (⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)) =
      some (popState bytes s s₃) := by
    simp only [isa, pop, State.withRegions, allocated, hsp₃, List.head?_cons, List.tail_cons, hb0,
      hbM, hb2, and_self, ite_true, BitVec.sub_add_cancel]
    rfl
  have hex := Exec.frame hpush (Exec.seq hblk hw) hpop
  simp only [isa, addrs, List.map_nil, List.nil_append, List.append_nil] at hex
  refine ⟨hex, ⟨fun q hq => ?_, ?_, fun q hq => ?_⟩, lose_frame _ _ _ _, rfl⟩
  · have hqr : q ≠ argRegs.getD (sig.words abi.ptrBits).length .x0 := fun h => hr2 (h ▸ hq)
    show s₃.gpr q = s.gpr q
    rw [ha.1 q hq, narrow_gpr]
    simp only [hqr, ↓reduceIte]
  · rfl
  · show (s₃.v q).extractLsb' 0 64 = (s.v q).extractLsb' 0 64
    exact ha.2.2 q hq

/-- Code verified for a function whose last argument, in a register, is a
scratch buffer of `n` elements `e`, with `stack` bytes of stack, is verified
for the function without it, which allocates the buffer in a frame of
`bytes` more bytes of stack (`withStackScratch`), with any leak, if its
postcondition reads the memory on return only within the function's buffers
(`hpostOut`): the frame's `alloc` writes no memory, so the precondition, leak
and lists of slices see the memory they do without it, and its `free` loses
only the frame's bytes. -/
theorem Verified.stackScratch {c : Prog isa}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (h : Verified target c (Sig.scratchContract abi sig nm e n pre post wa stack leak))
    (hk : (sig.words abi.ptrBits).length < 8)
    (hb : 0 < bytes ∧ bytes < 4096 ∧ bytes % 16 = 0 ∧ n * e.size ≤ bytes)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes) leak).pre s) :
    Verified target (withStackScratch bytes (argRegs.getD (sig.words abi.ptrBits).length .x0) c)
      (sig.contract abi pre post wa (stack + bytes) leak) := by
  obtain ⟨hcor, hct, -⟩ := h
  have hlen := regArgs_length sig
  -- The frame, below the stack the contract without it reserves, so apart
  -- from the function's buffers.
  have hdisjF : ∀ s, (sig.contract abi pre post wa (stack + bytes) leak).pre s →
      ∀ b ∈ Sig.bufs sig.params (regArgs sig s),
        b.1.Disjoint ⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩ := by
    intro s hs b hb'
    rw [pre_regs (by omega_using [hk])] at hs
    obtain ⟨-, -, -, -, hres, -, -⟩ := hs
    have hbelow : below s.sp (stack + bytes) ∈ stackBelow s.sp (stack + bytes) := by
      rw [stackBelow_pos _ (by omega_using [hb])]; simp
    exact (Region.Disjoint.symm (hres _ hbelow b (List.mem_append_left _ hb'))).sub_right
      (frame_sub (stack := stack) s)
  have hrun : ∀ s, (sig.contract abi pre post wa (stack + bytes) leak).pre s → ∃ t s₃,
      Exec isa c (narrow sig e n bytes s) t s₃ ∧
      (Sig.scratchContract abi sig nm e n pre post wa stack leak).post (narrow sig e n bytes s) s₃ ∧
      Exec isa (withStackScratch bytes (argRegs.getD (sig.words abi.ptrBits).length .x0) c) s t
        (popState bytes s s₃) ∧
      abiPreserved s (popState bytes s s₃) ∧
      Frame [⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (popState bytes s s₃).mem ∧
      (popState bytes s s₃).gpr = s₃.gpr := by
    intro s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (narrow_pre hk hb hs)
    exact ⟨t, s₃, he, hq, withStackScratch_run hk hb hs he ha⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, s₃, -, hq, hex, ha, hm, hg⟩ := hrun s hs
    refine ⟨t, _, hex, ha, ?_⟩
    rw [post_regs (by omega_using [hk])]
    have hq' := (post_regs (sig := sig.withScratch nm e n)
      (pre := Curry.withScratch abi.ptrBits nm e n sig.params pre)
      (post := Curry.withScratch abi.ptrBits nm e n sig.params post)
      (by rw [Sig.words_withScratch, List.length_append, List.length_singleton]; omega_using [hk])).mp hq
    rw [narrow_regArgs hk] at hq'
    rw [hg]
    have h₃ := Eq.mp (congrFun (congrFun (congrFun (Curry.apply_withScratch abi.ptrBits nm e n sig.params post
      _ _ (hlen s (by omega_using [hk]))) s.mem) s₃.mem) _) hq'
    -- The memory on return: after the `free`, which loses only the frame.
    have hpr : Curry.apply (sig.words abi.ptrBits) pre (regArgs sig s) s.mem :=
      ((pre_regs (by omega_using [hk])).mp hs).2.2.2.2.2.2
    refine hpostOut _ _ _ _ _ (hlen s (by omega_using [hk])) hpr (fun b hb' a ha' => ?_) h₃
    exact (hm a fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hdisjF s hs b hb' a ha').symm
  · obtain ⟨u₁, r₁, f₁, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, x₂, -⟩ := hrun s₂ h₂
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1]
    exact hct _ _ _ _ _ _ (narrow_pre hk hb h₁) (narrow_pre hk hb h₂) (narrow_pub hk hp) f₁ f₂


/-! ## Saving a register in a frame of 16 bytes -/

/-- `saving r main`, as `WP.frameReg` for `.frame (.push r) main (.pop r)`:
`main` runs from `s₀` with the stack pointer moved down by 16 and `r` stored
there, in the permissions of `s₀`, and the reload and `free` restore `r` and
the stack pointer. -/
theorem WP.saving {r : Reg} {main : Prog isa} {s₀ : State} {Q : State → Prop}
    (hsp : 16 ≤ s₀.sp.toNat) (hd : ∀ R ∈ s₀.wr, Region.Disjoint ⟨s₀.sp - 16, 16⟩ R)
    (hmain : WP isa main { s₀ with sp := s₀.sp - 16, mem := s₀.mem.write (s₀.sp - 16) 8 (s₀.gpr r) }
      fun s₂ => ∀ m u, Frame [⟨s₀.sp - 16, 16⟩] s₂.mem m →
        Q { s₂.write .x r (s₀.gpr r) with sp := s₀.sp, mem := m, unknowns := u })
    (hn : 16 * main.aarch64Depth + 16 < 2 ^ 64 := by decide +kernel) :
    WP isa (saving r main) s₀ Q := by
  unfold VG.Impl.StackScratch.AArch64.saving
  refine WP.alloc (by decide) hsp ?_
  have hslot : InRegions (allocated 16 s₀).wr ((allocated 16 s₀).sp + BitVec.ofNat 64 0) 8 :=
    ⟨_, List.mem_cons_self .., by simp [allocated, Region.Contains]⟩
  have hst : exec (.strSp r 0) (allocated 16 s₀) =
      some { allocated 16 s₀ with mem := s₀.mem.write (s₀.sp - 16) 8 (s₀.gpr r) } := by
    simp only [reduceExec, State.store, hslot, State.read, BitVec.setWidth_eq]
    simp [allocated]
  rw [WP.seq_iff]
  refine WP.block_cons_iff.mpr ⟨_, hst, WP.block_nil_iff.mpr ?_⟩
  rw [WP.seq_iff]
  refine WP.narrowF (rd := s₀.rd) (wr := s₀.wr) hmain ?_ ?_ ?_ (by omega_using [hn])
  · intro a n hi
    exact InRegions_append_cons.mpr (.inr hi)
  · intro a n hi
    exact InRegions_append_cons (xs := []).mpr (.inr hi)
  · intro s' hrd hwr hsp' hf hq
    have hsp'' : s'.sp = s₀.sp - 16 := hsp'
    have hread : s'.mem.read s'.sp 8 = s₀.gpr r := by
      rw [hsp'', hf.read (r := ⟨s₀.sp - 16, 16⟩) (by simp [Region.Contains]) (fun R hR => ?_) (by decide)]
      · exact read_write_self _ _ _
      · rcases List.mem_append.mp hR with hR | hR
        · exact hd R hR
        · simp only [List.mem_singleton] at hR; subst hR
          exact frame_not_below s₀.sp hn
    have hin : InRegions (s'.rd ++ s'.wr) s'.sp 8 := by
      rw [hsp'']
      refine ⟨⟨s₀.sp - BitVec.ofNat 64 16, 16⟩, ?_, by simp [Region.Contains]⟩
      rw [hwr]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    have hld : exec (.ldrSp r 0) s' = some (s'.write .x r (s₀.gpr r)) := by
      simp only [reduceExec, State.load, BitVec.add_zero, hin, BitVec.setWidth_eq, hread]
      simp
    refine WP.block_cons_iff.mpr ⟨_, hld, WP.block_nil_iff.mpr fun m u f => ?_⟩
    have e : { freed 16 (s'.write .x r (s₀.gpr r)) with mem := m, unknowns := u } =
        { (s'.withRegions s₀.rd s₀.wr).write .x r (s₀.gpr r) with sp := s₀.sp, mem := m, unknowns := u } := by
      cases s'
      simp only [allocated] at hrd hwr hsp''
      subst hrd hwr hsp''
      simp [freed, State.write, State.withRegions, BitVec.sub_add_cancel]
    rw [e]
    exact hq m u f


/-- The run of `saving r`'s store, from the frame `alloc 16` opened: the state
`push r` would have left, and the slot's address. -/
theorem saving_store {r : Reg} {a b : State} {t : List Leak}
    (h : execBlock isa [.strSp r 0] (allocated 16 a) = some (b, t)) :
    b = pushed r a ∧ t = [.addr (a.sp - 16)] := by
  have hin : InRegions (allocated 16 a).wr ((allocated 16 a).sp + BitVec.ofNat 64 0) 8 :=
    ⟨_, List.mem_cons_self .., by simp [allocated, Region.Contains]⟩
  have he : exec (.strSp r 0) (allocated 16 a) = some (pushed r a) := by
    simp only [reduceExec, State.store, hin, State.read, BitVec.setWidth_eq]
    simp [allocated, pushed]
  simp only [execBlock, isa, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  simp [addrs, allocated]

/-- The run of `saving r`'s reload: its leak is the slot's address. -/
theorem saving_load {r : Reg} {a b : State} {t : List Leak}
    (h : execBlock isa [.ldrSp r 0] a = some (b, t)) : t = [.addr a.sp] := by
  simp only [execBlock, isa] at h
  split at h
  · cases h
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp [addrs]

/-- `saving r body` leaks only `sp` (as `RelCT.pushFrame` for
`.frame (.push r) body (.pop r)`): `body` runs from the states `push r` would
have left. -/
theorem RelCT.saving {r : Reg} {body : Prog isa} {P R : State → State → Prop}
    (hsp : ∀ a b, P a b → a.sp = b.sp)
    (hb : RelCT isa (fun a b => ∃ s t, P s t ∧ a = pushed r s ∧ b = pushed r t) body R) :
    RelCT isa P (VG.Impl.StackScratch.AArch64.saving r body) fun _ _ => True := by
  intro s t ts tt s' t' hp es et
  have alloc_eq : ∀ {a b : State}, isa.push (.alloc 16) a = some b → b = allocated 16 a := by
    intro a b h
    simp only [isa, push] at h
    split at h <;> cases h
    rfl
  cases es with
  | frame ps bs qs =>
    cases et with
    | frame pt bt qt =>
      have ea := alloc_eq ps
      have eb := alloc_eq pt
      subst ea eb
      cases bs with
      | seq b₁ b₂ =>
        cases bt with
        | seq c₁ c₂ =>
          cases b₁ with
          | block h₁ =>
            cases c₁ with
            | block k₁ =>
              obtain ⟨rfl, rfl⟩ := saving_store h₁
              obtain ⟨rfl, rfl⟩ := saving_store k₁
              cases b₂ with
              | seq b₃ b₄ =>
                cases c₂ with
                | seq c₃ c₄ =>
                  cases b₄ with
                  | block h₄ =>
                    cases c₄ with
                    | block k₄ =>
                      obtain ⟨ht, _⟩ := hb _ _ _ _ _ _ ⟨s, t, hp, rfl, rfl⟩ b₃ c₃
                      have hs := hsp s t hp
                      rw [saving_load h₄, saving_load k₄, (Exec.rdwr b₃).2.2, (Exec.rdwr c₃).2.2, ht]
                      refine ⟨?_, trivial⟩
                      simp [addrs, pushed, hs]


/-! ## Saving registers in one frame -/

/-- The memory after `saveStores k rs` from the stack pointer `a`: each
register `r` of `rs`, its value read in `g`, written at `a + 16 k`, `k`
counting from `k`. -/
def saveAllMem (g : Reg → BitVec 64) (a : Addr) : Nat → List Reg → Mem → Mem
  | _, [], m => m
  | k, r :: rs, m => saveAllMem g a (k + 1) rs (m.write (a + BitVec.ofNat 64 (16 * k)) 8 (g r))

/-- The addresses `saveStores k rs` and `saveLoads k rs` leak from the stack
pointer `a`. -/
def saveAllTrace (a : Addr) : Nat → List Reg → List Leak
  | _, [] => []
  | k, _ :: rs => .addr (a + BitVec.ofNat 64 (16 * k)) :: saveAllTrace a (k + 1) rs

/-- The state `savingAll rs` runs its body from, in the permissions of `s`:
the stack pointer `16 n` bytes lower and the registers stored above it. -/
def saveAllState (rs : List Reg) (s : State) : State :=
  { s with sp := s.sp - BitVec.ofNat 64 (16 * rs.length),
           mem := saveAllMem s.gpr (s.sp - BitVec.ofNat 64 (16 * rs.length)) 0 rs s.mem }

/-- That state with the permissions the frame gives the body. -/
def saveAllT (rs : List Reg) (s : State) : State :=
  { saveAllState rs s with wr := below s.sp (16 * rs.length) :: s.wr }

/-- The registers `rs` set to their values in `g`, as `saveLoads` sets them. -/
def saveAllRestore (g : Reg → BitVec 64) : List Reg → State → State
  | [], s => s
  | r :: rs, s => saveAllRestore g rs (s.write .x r (g r))

theorem saveAllState_sp (rs : List Reg) (s : State) :
    (saveAllState rs s).sp = s.sp - BitVec.ofNat 64 (16 * rs.length) := rfl

theorem saveAllT_sp (rs : List Reg) (s : State) :
    (saveAllT rs s).sp = s.sp - BitVec.ofNat 64 (16 * rs.length) := rfl

theorem saveAllMem_frame (g : Reg → BitVec 64) (a : Addr) {k : Nat} {rs : List Reg} (m : Mem)
    (h : 16 * (k + rs.length) < 2 ^ 64) :
    Frame [⟨a + BitVec.ofNat 64 (16 * k), 16 * rs.length⟩] m (saveAllMem g a k rs m) := by
  induction rs generalizing k m with
  | nil => exact Frame.refl _ _
  | cons r rs ih =>
    simp only [List.length_cons] at h
    have h1 : Frame [⟨a + BitVec.ofNat 64 (16 * k), 16 * (rs.length + 1)⟩] m
        (m.write (a + BitVec.ofNat 64 (16 * k)) 8 (g r)) :=
      Frame.write (Frame.refl _ _) (List.mem_singleton_self _) _
        (Offset.contains a (Nat.le_refl _) (by omega) (by omega))
    have h2 := (ih (k := k + 1) (m.write (a + BitVec.ofNat 64 (16 * k)) 8 (g r)) (by omega)).sub
      (rs' := [⟨a + BitVec.ofNat 64 (16 * k), 16 * (rs.length + 1)⟩]) (fun R hR => by
        simp only [List.mem_singleton] at hR; subst hR
        exact ⟨_, List.mem_singleton_self _, Offset.sub a (by omega) (by omega)⟩)
    exact h1.trans h2

/-- `saveAllState rs s` differs from `s` in memory only in the frame. -/
theorem saveAllState_frame (rs : List Reg) (s : State) (h : 16 * rs.length < 2 ^ 64) :
    Frame [below s.sp (16 * rs.length)] s.mem (saveAllState rs s).mem := by
  have := saveAllMem_frame s.gpr (s.sp - BitVec.ofNat 64 (16 * rs.length)) (k := 0) (rs := rs) s.mem
    (by omega)
  rwa [Nat.mul_zero, BitVec.add_zero] at this

theorem saveAllMem_read (g : Reg → BitVec 64) (a : Addr) {k : Nat} {rs : List Reg} (m : Mem)
    (h : 16 * (k + rs.length) < 2 ^ 64) {j : Nat} (hj : j < rs.length) :
    (saveAllMem g a k rs m).read (a + BitVec.ofNat 64 (16 * (k + j))) 8 = g rs[j] := by
  induction rs generalizing k m j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons r rs ih =>
    simp only [List.length_cons] at h hj
    simp only [saveAllMem]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      rw [(saveAllMem_frame g a (k := k + 1) (rs := rs) _ (by omega)).read
        (r := ⟨a + BitVec.ofNat 64 (16 * k), 8⟩) (Region.contains_self _ _) (fun R hR => by
          simp only [List.mem_singleton] at hR; subst hR
          exact Offset.disjoint a (Or.inl (by omega)) (by omega) (by omega)) (by decide)]
      exact read_write_self _ _ _
    | succ j =>
      rw [List.getElem_cons_succ, show k + (j + 1) = k + 1 + j by omega]
      exact ih _ (by omega) (by omega)

theorem saveStores_exec {k : Nat} {rs : List Reg} {t : State}
    (hin : ∀ j, j < rs.length → InRegions t.wr (t.sp + BitVec.ofNat 64 (16 * (k + j))) 8)
    (hk : 16 * (k + rs.length) ≤ 32768) :
    execBlock isa (saveStores k rs) t =
      some ({ t with mem := saveAllMem t.gpr t.sp k rs t.mem }, saveAllTrace t.sp k rs) := by
  induction rs generalizing k t with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons] at hk
    have hc : 16 * k % 8 = 0 ∧ 16 * k < 32768 := ⟨by omega, by omega⟩
    have hs := hin 0 (by simp)
    rw [Nat.add_zero] at hs
    have he : exec (.strSp r (16 * k)) t =
        some { t with mem := t.mem.write (t.sp + BitVec.ofNat 64 (16 * k)) 8 (t.gpr r) } := by
      simp only [reduceExec, hc, and_self, ite_true, State.store, hs, State.read, BitVec.setWidth_eq]
    have ih' := ih (k := k + 1)
      (t := { t with mem := t.mem.write (t.sp + BitVec.ofNat 64 (16 * k)) 8 (t.gpr r) })
      (fun j hj => by
        have := hin (j + 1) (by simp only [List.length_cons]; omega)
        rw [show k + (j + 1) = k + 1 + j by omega] at this
        exact this) (by omega)
    simp only [saveStores, execBlock, isa, he, ih', Option.map_some]
    rfl

theorem saveLoads_exec {g : Reg → BitVec 64} {k : Nat} {rs : List Reg} {t : State}
    (hin : ∀ j, j < rs.length → InRegions (t.rd ++ t.wr) (t.sp + BitVec.ofNat 64 (16 * (k + j))) 8)
    (hv : ∀ j (hj : j < rs.length), t.mem.read (t.sp + BitVec.ofNat 64 (16 * (k + j))) 8 = g rs[j])
    (hk : 16 * (k + rs.length) ≤ 32768) :
    execBlock isa (saveLoads k rs) t = some (saveAllRestore g rs t, saveAllTrace t.sp k rs) := by
  induction rs generalizing k t with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons] at hk
    have hc : 16 * k % 8 = 0 ∧ 16 * k < 32768 := ⟨by omega, by omega⟩
    have hs := hin 0 (by simp)
    have hr := hv 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hs hr
    have he : exec (.ldrSp r (16 * k)) t = some (t.write .x r (g r)) := by
      simp only [reduceExec, hc, and_self, ite_true, State.load, hs, hr, BitVec.setWidth_eq, Option.map_some]
    have ih' := ih (k := k + 1) (t := t.write .x r (g r))
      (fun j hj => by
        have := hin (j + 1) (by simp only [List.length_cons]; omega)
        rw [show k + (j + 1) = k + 1 + j by omega] at this
        exact this)
      (fun j hj => by
        have := hv (j + 1) (by simp only [List.length_cons]; omega)
        rw [show k + (j + 1) = k + 1 + j by omega, List.getElem_cons_succ] at this
        exact this) (by omega)
    simp only [saveLoads, execBlock, isa, he, ih', Option.map_some]
    rfl

theorem saveLoads_trace {k : Nat} {rs : List Reg} {t b : State} {tr : List Leak}
    (h : execBlock isa (saveLoads k rs) t = some (b, tr)) : tr = saveAllTrace t.sp k rs := by
  induction rs generalizing k t b tr with
  | nil =>
    simp only [saveLoads, execBlock, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  | cons r rs ih =>
    simp only [saveLoads, execBlock] at h
    split at h
    · cases h
    · rename_i s₁ he
      have hs₁ : s₁.sp = t.sp := by
        simp only [isa, reduceExec] at he
        split at he
        · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp he
          rfl
        · cases he
      simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨b', tr', h', -, rfl⟩ := h
      rw [ih h', hs₁]
      rfl

/-- `saveAllRestore` changes only registers. -/
theorem saveAllRestore_gpr_only (g : Reg → BitVec 64) (rs : List Reg) (s : State) :
    saveAllRestore g rs s = { s with gpr := (saveAllRestore g rs s).gpr } := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    exact ih _

/-- The registers `saveAllRestore` leaves depend only on the registers. -/
theorem saveAllRestore_gpr_congr (g : Reg → BitVec 64) (rs : List Reg) {s t : State} (h : s.gpr = t.gpr) :
    (saveAllRestore g rs s).gpr = (saveAllRestore g rs t).gpr := by
  induction rs generalizing s t with
  | nil => exact h
  | cons r rs ih =>
    simp only [saveAllRestore]
    exact ih (by simp only [State.write, h])

theorem saveAll_alloc {n : Nat} {a b : State} (h : isa.push (.alloc n) a = some b) :
    b = allocated n a ∧ n ≤ frameMax := by
  simp only [isa, push] at h
  split at h
  · rename_i hc
    cases h
    exact ⟨rfl, hc.2.1⟩
  · cases h

/-- `savingAll rs main`: `main` runs from `saveAllState rs s₀`, in the
permissions of `s₀`, and the reloads and `free` restore the registers and
the stack pointer. As `WP.alloc`'s, the postcondition holds whatever memory
`m` that differs from `main`'s only in the frame, and whatever unknowns. -/
theorem WP.savingAll {rs : List Reg} {main : Prog isa} {s₀ : State} {Q : State → Prop}
    (hl : 0 < rs.length) (hl' : 16 * rs.length < 4096)
    (hsp : 16 * rs.length ≤ s₀.sp.toNat)
    (hd : ∀ R ∈ s₀.wr, Region.Disjoint (below s₀.sp (16 * rs.length)) R)
    (hmain : WP isa main (saveAllState rs s₀) fun s₂ => ∀ m u,
      Frame [below s₀.sp (16 * rs.length)] s₂.mem m →
        Q { saveAllRestore s₀.gpr rs s₂ with sp := s₀.sp, mem := m, unknowns := u })
    (hn : 16 * main.aarch64Depth + 16 * rs.length < 2 ^ 64) :
    WP isa (savingAll rs main) s₀ Q := by
  unfold VG.Impl.StackScratch.AArch64.savingAll
  refine WP.alloc ⟨by omega, hl', by omega⟩ hsp ?_
  have hslot : ∀ j, j < rs.length → (below s₀.sp (16 * rs.length)).Contains
      (s₀.sp - BitVec.ofNat 64 (16 * rs.length) + BitVec.ofNat 64 (16 * (0 + j))) 8 :=
    fun j hj => Offset.contains_base _ (by omega) (by omega)
  have hst := saveStores_exec (k := 0) (rs := rs) (t := allocated (16 * rs.length) s₀)
    (fun j hj => ⟨_, List.mem_cons_self .., hslot j hj⟩) (by omega)
  rw [WP.seq_iff]
  refine ⟨_, _, Exec.block hst, ?_⟩
  dsimp only
  rw [WP.seq_iff]
  refine WP.narrowF (rd := s₀.rd) (wr := s₀.wr) hmain ?_ ?_ ?_ (by omega_using [hn])
  · intro a n hi
    exact InRegions_append_cons.mpr (.inr hi)
  · intro a n hi
    exact InRegions_append_cons (xs := []).mpr (.inr hi)
  · intro s' hrd hwr hsp' hf hq
    have hsp'' : s'.sp = s₀.sp - BitVec.ofNat 64 (16 * rs.length) := hsp'
    have hld := saveLoads_exec (g := s₀.gpr) (k := 0) (rs := rs) (t := s')
      (fun j hj => ⟨below s₀.sp (16 * rs.length), by
          rw [hwr]; exact List.mem_append_right _ (List.mem_cons_self ..), by
          rw [hsp'']; exact hslot j hj⟩)
      (fun j hj => by
        rw [hsp'', hf.read (r := ⟨s₀.sp - BitVec.ofNat 64 (16 * rs.length) + BitVec.ofNat 64 (16 * (0 + j)), 8⟩)
          (Region.contains_self _ _) (fun R hR => ?_) (by decide)]
        · exact saveAllMem_read _ _ _ (by omega) hj
        · rcases List.mem_append.mp hR with hR | hR
          · exact (hd R hR).sub_left (Offset.sub_base _ (by omega))
          · simp only [List.mem_singleton] at hR; subst hR
            exact Offset.disjoint_below _ (by omega_using [hn, hj]))
      (by omega)
    refine ⟨_, _, Exec.block hld, fun m u f => ?_⟩
    have hm : (saveAllRestore s₀.gpr rs s').mem = s'.mem :=
      (congrArg State.mem (saveAllRestore_gpr_only s₀.gpr rs s')).trans rfl
    have e : { freed (16 * rs.length) (saveAllRestore s₀.gpr rs s') with mem := m, unknowns := u } =
        { saveAllRestore s₀.gpr rs (s'.withRegions s₀.rd s₀.wr) with sp := s₀.sp, mem := m, unknowns := u } := by
      have hG : (saveAllRestore s₀.gpr rs (s'.withRegions s₀.rd s₀.wr)).gpr = (saveAllRestore s₀.gpr rs s').gpr :=
        saveAllRestore_gpr_congr _ _ rfl
      rw [saveAllRestore_gpr_only _ _ s', saveAllRestore_gpr_only _ _ (s'.withRegions s₀.rd s₀.wr), hG]
      generalize (saveAllRestore s₀.gpr rs s').gpr = G
      cases s'
      simp only [allocated] at hrd hwr hsp''
      subst hrd hwr hsp''
      simp [freed, State.withRegions, BitVec.sub_add_cancel]
    rw [e]
    exact hq m u (by rw [hm] at f; exact f)

/-- `savingAll rs body` leaks only `sp` (as `RelCT.saving`): `body` runs
from the states `saveAllT rs` gives. -/
theorem RelCT.savingAll {rs : List Reg} {body : Prog isa} {P R : State → State → Prop}
    (hsp : ∀ a b, P a b → a.sp = b.sp)
    (hb : RelCT isa (fun a b => ∃ s t, P s t ∧ a = saveAllT rs s ∧ b = saveAllT rs t) body R) :
    RelCT isa P (VG.Impl.StackScratch.AArch64.savingAll rs body) fun _ _ => True := by
  intro s t ts tt s' t' hp es et
  cases es with
  | frame ps bs qs =>
    cases et with
    | frame pt bt qt =>
      obtain ⟨rfl, hn⟩ := saveAll_alloc ps
      unfold frameMax at hn
      obtain ⟨rfl, -⟩ := saveAll_alloc pt
      cases bs with
      | seq b₁ b₂ =>
        cases bt with
        | seq c₁ c₂ =>
          cases b₁ with
          | block h₁ =>
            cases c₁ with
            | block k₁ =>
              rw [saveStores_exec (fun j hj => ⟨_, List.mem_cons_self .., Offset.contains_base _
                (by omega) (by omega)⟩) (by omega)] at h₁ k₁
              simp only [Option.some.injEq, Prod.mk.injEq] at h₁ k₁
              obtain ⟨rfl, rfl⟩ := h₁
              obtain ⟨rfl, rfl⟩ := k₁
              cases b₂ with
              | seq b₃ b₄ =>
                cases c₂ with
                | seq c₃ c₄ =>
                  cases b₄ with
                  | block h₄ =>
                    cases c₄ with
                    | block k₄ =>
                      obtain ⟨ht, _⟩ := hb _ _ _ _ _ _ ⟨s, t, hp, rfl, rfl⟩ b₃ c₃
                      have hs := hsp s t hp
                      rw [saveLoads_trace h₄, saveLoads_trace k₄, (Exec.rdwr b₃).2.2, (Exec.rdwr c₃).2.2, ht]
                      refine ⟨?_, trivial⟩
                      simp [addrs, allocated, hs]

end

end VG.AArch64
