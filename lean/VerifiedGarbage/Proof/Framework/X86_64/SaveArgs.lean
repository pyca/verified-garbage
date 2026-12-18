module

public import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratchWipe
public import VerifiedGarbage.Proof.Framework.X86_64.Save
public import VerifiedGarbage.Impl.Save.X86_64Args
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.Frame

/-!
# Saving `rbp` in a function with stack arguments (x86-64)

`withSaveArgs b m c` runs the code `c` of a function with `m` arguments on
the stack in a frame that saves `rbp` (`withSave`), and below it a frame of
`b` bytes that holds a copy of the stack arguments where `c` reads them, 8
bytes above its stack pointer, the frame's first quadword standing for its
return address. `c` runs from the state after the copies with the
permissions of its own contract (`narrowA`): the copies take the place of
the argument area, which `c` no longer reaches. After `c` the copies are
zeroed, so that two runs that agree on what is public leave the same bytes
in the frame.

The copies are memory the code reads on entry that the caller's state does
not have there: as for `Verified.stackArgScratchL`, the precondition,
postcondition and leak must read memory only within the function's buffers
and its lists of slices (`hpre`, `hpost`, `hleak`), and the postcondition
the memory on return only within them (`PostOut`).
-/

@[expose] public section

namespace VG.X86_64

/-- `Sig.LeakLocalL`, where the precondition holds of the first memory: a
leak may read a region whose length the precondition fixes. -/
def _root_.VG.Sig.LeakLocalLP (pb : Nat) (sig : Sig) (pre : Curry (sig.words pb) (Mem → Prop)) :
    Option (Curry (sig.words pb) (Mem → List Nat)) → Prop
  | none => True
  | some f => ∀ vs m₁ m₂, vs.length = (sig.words pb).length → Curry.apply _ pre vs m₁ →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists pb m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply _ f vs m₁ = Curry.apply _ f vs m₂

/-- A leak local within the buffers and the lists is so under any
precondition. -/
theorem _root_.VG.Sig.LeakLocalL.toP {pb : Nat} {sig : Sig} {pre : Curry (sig.words pb) (Mem → Prop)}
    {leak : Option (Curry (sig.words pb) (Mem → List Nat))}
    (h : Sig.LeakLocalL pb sig leak) : Sig.LeakLocalLP pb sig pre leak := by
  cases leak with
  | none => trivial
  | some f => exact fun vs m₁ m₂ hl _ hb hr => h vs m₁ m₂ hl hb hr



variable {cs : List (String × List (BitVec 64))}

/-! ## Tables of constants

A function may read tables of constants (`Abi.withConsts`), whose regions are
the last of the readable regions, after its argument area. `abiC cs` is
`abi.withConsts cs` without its match on `cs` (`withConsts_eq`), so that its
pointer width is `abi`'s by definition: the frame's theorems are stated of
it, and of `abi` as `abiC []` (`contract_abiC_nil`). -/

/-- The regions of the tables of constants `cs` in `s`. -/
abbrev constRegsA (cs : List (String × List (BitVec 64))) (s : State) : List Region :=
  Abi.constRegions (fun name => s.syms name) cs

/-- `abi.withConsts cs`, for every `cs`. -/
def abiC (cs : List (String × List (BitVec 64))) : Abi isa :=
  { abi with
    rd s := (abi.rd s).take ((abi.rd s).length - cs.length)
    wf ws n s := abi.wf ws n s ∧
      (abi.rd s).drop ((abi.rd s).length - cs.length) = Abi.constRegions (fun name => s.syms name) cs ∧
      Abi.constsHeld (abi.mem s) (fun name => s.syms name) cs ∧
      (∀ t ∈ Abi.constRegions (fun name => s.syms name) cs, t.base.toNat + t.len ≤ 2 ^ abi.ptrBits ∧
        (∀ r ∈ abi.wr s, t.Disjoint r) ∧ ∀ r ∈ abi.reserved n s, t.Disjoint r) ∧
      ∀ t ∈ Abi.constRegions (fun name => s.syms name) cs, t.base.toNat % 64 = 0
    pub s₁ s₂ := abi.pub s₁ s₂ ∧ ∀ c ∈ cs, s₁.syms c.1 = s₂.syms c.1 }

/-- What `abiC cs` requires of the tables of constants on entry. -/
def ConstsOkA (cs : List (String × List (BitVec 64))) (stack : Nat) (s : State) : Prop :=
  s.rd.drop (s.rd.length - cs.length) = constRegsA cs s ∧ Abi.constsHeld s.mem (fun name => s.syms name) cs ∧
    (∀ t ∈ constRegsA cs s, t.base.toNat + t.len ≤ 2 ^ 64 ∧ (∀ r ∈ s.wr, t.Disjoint r) ∧
      ∀ r ∈ abi.reserved stack s, t.Disjoint r) ∧
    ∀ t ∈ constRegsA cs s, t.base.toNat % 64 = 0

theorem ScrubAbi.abiC (cs : List (String × List (BitVec 64))) : Scrub.ScrubAbi (abiC cs) := by
  refine ⟨rfl, rfl, fun _ => rfl, fun ws n s h => ?_, fun _ _ h => h.1.1, fun _ => rfl, fun _ => rfl,
    fun _ _ h => List.mem_of_mem_take h, Scrub.abi_args_len, fun _ => rfl, Scrub.abi_argRo, fun _ _ => rfl,
    fun _ _ _ h => h.1⟩
  obtain ⟨hw, hdrop, -, hdis, -⟩ := h
  refine ⟨Scrub.abi_wf_stack hw, fun r hr hn q hq => ?_⟩
  have hr' : r ∈ (abi.rd s).drop ((abi.rd s).length - cs.length) := by
    change r ∈ abi.rd s at hr
    rw [← List.take_append_drop ((abi.rd s).length - cs.length) (abi.rd s)] at hr
    rcases List.mem_append.mp hr with h | h
    · exact absurd h hn
    · exact h
  rw [hdrop] at hr'
  exact ((hdis r hr').2.2 q hq).symm

theorem withConsts_cons (c : String × List (BitVec 64)) (cs : List (String × List (BitVec 64))) :
    abi.withConsts (c :: cs) = abiC (c :: cs) := rfl

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- `pre_args` under `abiC cs`: the readable regions are the contract's, then
the tables of constants (`ConstsOkA`). -/
theorem pre_argsC {s : State} (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    (sig.contract (abiC cs) pre post wa stack leak).pre s ↔
      ((stack = 0 ∨ stack ≤ (s.gpr .rsp).toNat) ∧
        ((sig.words abi.ptrBits).length = 6 ∨
          (s.gpr .rsp).toNat + 8 * ((sig.words abi.ptrBits).length - 6 + 1) ≤ 2 ^ 64)) ∧
      s.rd.take (s.rd.length - cs.length) = ((allRegions sig s).filter (!·.2)).map (·.1) ∧
      s.wr = ((allRegions sig s).filter (·.2)).map (·.1) ∧
      (allRegions sig s).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) ∧
      (∀ r ∈ (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) stack : List Region),
        ∀ a ∈ allRegions sig s, r.Disjoint a.1) ∧
      (∀ a ∈ bufRegions sig s, a.1.base.toNat + a.1.len ≤ 2 ^ 64) ∧
      (Curry.apply (sig.words abi.ptrBits) pre (allArgs sig s) s.mem ∧ ConstsOkA cs stack s) := by
  have e := pre_args (pre := pre) (post := post) (wa := wa) (stack := stack) (leak := leak)
    (s := s.withRegions (s.rd.take (s.rd.length - cs.length)) s.wr) hk
  simp only [Sig.contract] at e
  simp only [Sig.contract, abiC]
  rw [args_some sig hk] at *
  simp only [State.withRegions_gpr, State.withRegions_mem, State.withRegions_rd, State.withRegions_wr] at e
  constructor
  · rintro ⟨⟨hw, hc⟩, hrd, hrest⟩
    obtain ⟨a, b, c, d, f, g, h⟩ := e.mp ⟨hw, hrd, hrest⟩
    exact ⟨a, b, c, d, f, g, h, hc⟩
  · rintro ⟨a, b, c, d, f, g, h, hc⟩
    obtain ⟨hw, hrd, hrest⟩ := e.mpr ⟨a, b, c, d, f, g, h⟩
    exact ⟨⟨hw, hc⟩, hrd, hrest⟩

theorem post_argsC {s s' : State} (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    (sig.contract (abiC cs) pre post wa stack leak).post s s' ↔
      Curry.apply (sig.words abi.ptrBits) post (allArgs sig s) s.mem s'.mem ((s'.gpr .rax).setWidth _) :=
  post_args (pre := pre) (wa := wa) (stack := stack) (leak := leak) hk

/-- `pubL_args` under `abiC cs`: the addresses of the tables of constants are
public too. -/
theorem pubL_argsC {s₁ s₂ : State} (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    (sig.contract (abiC cs) pre post wa stack leak).pub s₁ s₂ ↔
      (((s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.mxcsr = s₂.mxcsr) ∧
          leakAgree leak (allArgs sig s₁) s₁.mem (allArgs sig s₂) s₂.mem) ∧
        (∀ i, (sig.params.flatMap (·.2.pubs)).getD i false = true →
          ((allArgs sig s₁).getD i 0).setWidth (((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64) =
            ((allArgs sig s₂).getD i 0).setWidth (((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64)) ∧
        ∀ r ∈ Sig.descs 64 sig.params (allArgs sig s₁), ∀ i < r.len,
          s₁.mem (r.base + BitVec.ofNat 64 i) = s₂.mem (r.base + BitVec.ofNat 64 i)) ∧
      ∀ c ∈ cs, s₁.syms c.1 = s₂.syms c.1 := by
  have e := pubL_args (pre := pre) (post := post) (wa := wa) (stack := stack) (leak := leak)
    (s₁ := s₁) (s₂ := s₂) hk
  simp only [Sig.contract] at e
  simp only [Sig.contract, abiC]
  rw [args_some sig hk] at *
  cases leak with
  | none =>
    simp only at e ⊢
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨e.mp ⟨a, c, d⟩, b⟩, fun ⟨h, b⟩ => let ⟨a, c, d⟩ := e.mpr h; ⟨⟨a, b⟩, c, d⟩⟩
  | some f =>
    simp only at e ⊢
    exact ⟨fun ⟨⟨⟨a, b⟩, l⟩, c, d⟩ => ⟨e.mp ⟨⟨a, l⟩, c, d⟩, b⟩,
      fun ⟨h, b⟩ => let ⟨⟨a, l⟩, c, d⟩ := e.mpr h; ⟨⟨⟨a, b⟩, l⟩, c, d⟩⟩

/-- The contract under `abiC []` is the one under `abi`. -/
theorem contract_abiC_nil :
    sig.contract (abiC []) pre post wa stack leak = sig.contract abi pre post wa stack leak := by
  have e : ∀ k₁ k₂ : Contract isa, k₁.pre = k₂.pre → k₁.post = k₂.post → k₁.pub = k₂.pub →
      k₁.retExt = k₂.retExt → k₁ = k₂ := by
    intro k₁ k₂ h₁ h₂ h₃ h₄; cases k₁; cases k₂; cases h₁; cases h₂; cases h₃; cases h₄; rfl
  refine e _ _ ?_ rfl ?_ rfl
  · funext s
    simp only [Sig.contract, abiC, List.length_nil, Nat.sub_zero, List.take_length, List.drop_length,
      Abi.constRegions, Abi.constsHeld, List.map_nil, List.not_mem_nil, false_implies, implies_true, and_true]
  · funext s₁ s₂
    simp only [Sig.contract, abiC]
    generalize abi.args (List.map (fun x => ArgWord.bits abi.ptrBits x) (sig.words abi.ptrBits)) = o
    cases o <;> cases leak <;> simp only [List.not_mem_nil, false_implies, implies_true, and_true]

end

open VG.Impl.StackScratch.X86_64 VG.Impl.Save.X86_64

/-! ## The wipe and the flags -/

/-- The memory after `wipeStoresAt off words` stores `v` from a state whose
`rsp` is `sp`. -/
def wipeMem (m : Mem) (sp : Addr) (off : Nat) (v : BitVec 64) : Nat → Mem
  | 0 => m
  | w + 1 => (wipeMem m sp off v w).writeW (sp + BitVec.ofNat 64 (off + 8 * w)) v

theorem wipeStoresAt_runE (u : State) (off : Nat) : ∀ words,
    (∀ k < words, InRegions u.wr (u.gpr .rsp + BitVec.ofNat 64 (off + 8 * k)) 8) →
    execBlock isa (wipeStoresAt off words) u =
      some ({ u with mem := wipeMem u.mem (u.gpr .rsp) off (u.gpr .r11) words },
        wipeAtTrace (u.gpr .rsp) off words)
  | 0, _ => rfl
  | w + 1, hc => by
    have he := wipeStoresAt_runE u off w fun k hk => hc k (by omega_using [hk])
    have hin : InRegions u.wr (u.gpr .rsp + BitVec.ofNat 64 (off + 8 * w)) 8 := hc w (by omega_using [])
    rw [wipeStoresAt_succ, execBlock_append, he]
    simp only [Option.bind_some, execBlock, isa, reduceExec, State.store64, State.ea, BitVec.ofInt_natCast,
      hin, ↓reduceIte, Option.map_some, addrs, List.map_cons, List.map_nil, List.append_nil,
      wipeAtTrace, List.range_succ, List.map_append, wipeMem]

/-- `wipeAt off words` from `u`: `r11` zero, and the quadwords at
`rsp + off` zeroed. -/
theorem wipeAt_runE (u : State) (off words : Nat)
    (hc : ∀ k < words, InRegions u.wr (u.gpr .rsp + BitVec.ofNat 64 (off + 8 * k)) 8) :
    execBlock isa (wipeAt off words) u =
      some ({ u.setReg32 .r11 0 with mem := wipeMem u.mem (u.gpr .rsp) off 0 words },
        wipeAtTrace (u.gpr .rsp) off words) := by
  have he := wipeStoresAt_runE (u.setReg32 .r11 0) off words (by simpa [State.setReg32, State.setReg] using hc)
  simp only [wipeAt, execBlock, isa, reduceExec, readSrc32, Option.map_some]
  rw [he]
  simp [addrs, srcAddrs, State.setReg32, State.setReg]

/-- Outside the stores, the wipe leaves memory as it was. -/
theorem wipeMem_out (m : Mem) (sp : Addr) (off : Nat) (v : BitVec 64) : ∀ w x,
    (∀ k < w, ¬ (⟨sp + BitVec.ofNat 64 (off + 8 * k), 8⟩ : Region).Contains x 1) →
    wipeMem m sp off v w x = m x
  | 0, _, _ => rfl
  | w + 1, x, h => by
    have hw := h w (by omega_using [])
    simp only [Region.Contains] at hw
    simp only [wipeMem, Mem.writeW, Mem.write]
    split
    · rename_i hx; omega_using [hw, hx]
    · exact wipeMem_out m sp off v w x fun k hk => h k (by omega_using [hk])

/-- In the stores, the wipe of zeros leaves zero. -/
theorem wipeMem_in (m : Mem) (sp : Addr) (off : Nat) : ∀ w x,
    (∃ k < w, (⟨sp + BitVec.ofNat 64 (off + 8 * k), 8⟩ : Region).Contains x 1) →
    wipeMem m sp off 0 w x = 0
  | 0, _, ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)
  | w + 1, x, ⟨k, hk, hc⟩ => by
    simp only [wipeMem, Mem.writeW, Mem.write]
    split
    · simp
    · rename_i hn
      rcases Nat.lt_or_ge k w with hkw | hkw
      · exact wipeMem_in m sp off w x ⟨k, hkw, hc⟩
      · obtain rfl : k = w := by omega_using [hk, hkw]
        simp only [Region.Contains] at hc
        exact absurd (by omega_using [hc]) hn

/-- `xor r11d, r11d`: `r11` zero, and the flags those of a zero result. -/
def zeroR11 (p : State) : State := (arithFlags p (0 : BitVec 32) false false).setReg32 .r11 0

theorem zeroR11_run (p : State) :
    execBlock isa [.alu32 .xor .r11 (.reg .r11)] p = some (zeroR11 p, []) := by
  simp [execBlock, isa, reduceExec, execAlu32, readSrc32, zeroR11, addrs, srcAddrs]

theorem zeroR11_flags (p : State) : FlagsDefined (zeroR11 p) := by
  simp [FlagsDefined, zeroR11, arithFlags, State.setFlags, State.setReg32, State.setReg]

/-- `xor eax, eax`, after the copies: the last copy no longer in `rax`. -/
def zeroRax (p : State) : State := (arithFlags p (0 : BitVec 32) false false).setReg32 .rax 0

theorem zeroRax_run (p : State) :
    execBlock isa [.alu32 .xor .rax (.reg .rax)] p = some (zeroRax p, []) := by
  simp [execBlock, isa, reduceExec, execAlu32, readSrc32, zeroRax, addrs, srcAddrs]

theorem zeroRax_gpr (p : State) {q : Reg} (h : q ≠ .rax) : (zeroRax p).gpr q = p.gpr q := by
  simp [zeroRax, arithFlags, State.setFlags, State.setReg32, State.setReg, h]

theorem zeroRax_rax (p : State) : (zeroRax p).gpr .rax = 0 := by
  simp [zeroRax, arithFlags, State.setFlags, State.setReg32, State.setReg]

theorem zeroRax_mem (p : State) : (zeroRax p).mem = p.mem := rfl
theorem zeroRax_rd (p : State) : (zeroRax p).rd = p.rd := rfl
theorem zeroRax_wr (p : State) : (zeroRax p).wr = p.wr := rfl
theorem zeroRax_mxcsr (p : State) : (zeroRax p).mxcsr = p.mxcsr := rfl
theorem zeroRax_unknowns (p : State) : (zeroRax p).unknowns = p.unknowns := rfl

/-! ## The states of the frame -/

/-- The stack pointer after the push of `rbp` and the frame of `b` bytes. -/
theorem rbp_sub (p : Addr) (b : Nat) :
    p - BitVec.ofNat 64 (8 * [Reg.rbp].length) - BitVec.ofNat 64 b = p - BitVec.ofNat 64 (b + 8) := by
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one, Nat.add_comm 8 b]

theorem sub_add_add (p : Addr) (a d : Nat) :
    p - BitVec.ofNat 64 a + BitVec.ofNat 64 (a + d) = p + BitVec.ofNat 64 d := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- The state the frame of the copies starts from: after the push of `rbp`
(with the memory before it, `saveIn0`) and the frame's `subRsp b`. -/
def argsIn (b : Nat) (s : State) : State := allocState b (saveIn0 [.rbp] s)

theorem argsIn_rsp (b : Nat) (s : State) :
    (argsIn b s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (b + 8) := by
  rw [argsIn, allocState_rsp', saveIn0_gpr, saveIn_rsp, rbp_sub]

theorem argsIn_gpr (b : Nat) (s : State) {q : Reg} (h : q ≠ .rsp) : (argsIn b s).gpr q = s.gpr q := by
  rw [argsIn, allocState_gpr' _ _ h, saveIn0_gpr, saveIn_gpr _ h]

theorem argsIn_rd (b : Nat) (s : State) : (argsIn b s).rd = s.rd := saveIn0_rd _ _

theorem argsIn_wr (b : Nat) (s : State) :
    (argsIn b s).wr = ⟨s.gpr .rsp - BitVec.ofNat 64 (b + 8), b⟩ :: s.wr := by
  show ⟨(saveIn0 [.rbp] s).gpr .rsp - BitVec.ofNat 64 b, b⟩ :: (saveIn0 [.rbp] s).wr = _
  rw [saveIn0_wr, saveIn0_gpr, saveIn_rsp, rbp_sub]

theorem argsIn_mem (b : Nat) (s : State) : (argsIn b s).mem = s.mem := rfl

theorem argsIn_mxcsr (b : Nat) (s : State) : (argsIn b s).mxcsr = s.mxcsr := saveIn0_mxcsr _ _

theorem argsIn_unknowns (b : Nat) (s : State) : (argsIn b s).unknowns = s.unknowns :=
  saveIn0_unknowns _ _

theorem argsIn_syms (b : Nat) (s : State) : (argsIn b s).syms = s.syms := saveIn0_syms _ _

/-- Where the copies of the stack arguments are: the argument area as `c`
sees it. -/
def argsCopy (sig : Sig) (b : Nat) (s : State) : Region :=
  ⟨stackArgAddr (argsIn b s) 0, 8 * nStack sig⟩

/-- The state after the copies. -/
def argsCopied (sig : Sig) (b : Nat) (s : State) : State :=
  copiedState (b + 8) (argsIn b s) (nStack sig)

/-- The state `c` runs from: after the copies, with the permissions of its
contract, whose argument area is the copies. -/
def narrowA (cs : List (String × List (BitVec 64))) (sig : Sig) (b : Nat) (s : State) : State :=
  (zeroRax (argsCopied sig b s)).withRegions
    ((s.rd.take (s.rd.length - cs.length)).dropLast ++ [argsCopy sig b s] ++ s.rd.drop (s.rd.length - cs.length)) s.wr

/-- The copies, from the state after the frame's push. -/
def argsCopies (b m : Nat) : List Instr := (List.range m).flatMap (copyArg (b + 8))

/-- The code in the frame that saves `rbp`: the frame of the copies, then
the flags defined. -/
def argsFrame (b m : Nat) (c : Prog isa) : Prog isa :=
  .seq (.frame (.subRsp b) (.seq (.block (argsCopies b m ++ [.alu32 .xor .rax (.reg .rax)]))
    (.seq c (.block (wipeAt 8 m)))) (.addRsp b))
    (.block [.alu32 .xor .r11 (.reg .r11)])

theorem withSaveArgs_eq (b m : Nat) (c : Prog isa) :
    withSaveArgs b m c = withSave [.rbp] (argsFrame b m c) := rfl

/-- The state after the wipe, from the state `c` leaves. -/
def argsWiped (sig : Sig) (b : Nat) (s s₃ : State) : State :=
  { (s₃.withRegions (argsIn b s).rd (argsIn b s).wr).setReg32 .r11 0 with
    mem := wipeMem s₃.mem (s₃.gpr .rsp) 8 0 (nStack sig) }

/-- The state the code in the frame that saves `rbp` ends in. -/
def argsEnd (sig : Sig) (b : Nat) (s s₃ : State) : State :=
  zeroR11 (popState b (saveIn0 [.rbp] s) (argsWiped sig b s s₃))

/-- The trace of the code in the frame that saves `rbp`, around `c`'s `t`. -/
def argsTrace (sig : Sig) (b : Nat) (sp : Addr) (t : List Leak) : List Leak :=
  copyTrace (b + 8) (sp - BitVec.ofNat 64 (b + 8)) (nStack sig) ++
    (t ++ wipeAtTrace (sp - BitVec.ofNat 64 (b + 8)) 8 (nStack sig))

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack b : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- What the precondition with the frames' `b + 8` bytes gives of the
stack. -/
theorem argsRoom (hk : 6 ≤ (sig.words abi.ptrBits).length) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) :
    stack + b + 8 ≤ (s.gpr .rsp).toNat := by
  rw [pre_argsC hk] at hs
  obtain ⟨⟨hst, -⟩, -⟩ := hs
  rcases hst with h | h <;> omega_using [h]

/-- The copies run from `argsIn`: each stack argument is in the caller's
argument area, which the state may read, and each copy in the frame. -/
theorem argsCopies_run (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * nStack sig + 8 ≤ b) (hb1 : b < 4096) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) :
    execBlock isa (argsCopies b (nStack sig)) (argsIn b s) =
        some (argsCopied sig b s, copyTrace (b + 8) ((argsIn b s).gpr .rsp) (nStack sig)) ∧
      Frame [argsCopy sig b s] s.mem (argsCopied sig b s).mem ∧
      ∀ j < nStack sig, stackArg (argsCopied sig b s) j = stackArg s j := by
  have hsb := argsRoom hk hs
  rw [pre_argsC hk] at hs
  obtain ⟨-, hrd, -, -, -, -, -⟩ := hs
  have hesp := argsIn_rsp b s
  have hsrc : ∀ j, (argsIn b s).gpr .rsp + BitVec.ofNat 64 (b + 8 + 8 + 8 * j) = stackArgAddr s j := fun j => by
    rw [hesp, stackArgAddr, show b + 8 + 8 + 8 * j = (b + 8) + 8 * (j + 1) by omega_using [],
      sub_add_add]
  have hargs : ∀ j < nStack sig, InRegions ((argsIn b s).rd ++ (argsIn b s).wr) (stackArgAddr s j) 8 :=
    fun j hj => by
      have h0 : ¬ (sig.words abi.ptrBits).length - 6 = 0 := by simp only [nStack] at hj; omega_using [hj]
      have hmem : (⟨stackArgAddr s 0, 8 * nStack sig⟩, false) ∈ allRegions sig s := by
        simp [allRegions, argArea, h0]
      have hc : (⟨stackArgAddr s 0, 8 * nStack sig⟩ : Region).Contains (stackArgAddr s j) 8 := by
        simp only [stackArgAddr]
        exact Offset.contains _ (d := 8 * (j + 1)) (n := 8) (e := 8 * (0 + 1)) (k := 8 * nStack sig)
          (by omega_using []) (by omega_using [hj]) (by omega_using [hb, hsb])
      refine ⟨_, List.mem_append_left _ ?_, hc⟩
      rw [argsIn_rd]
      refine List.mem_of_mem_take (i := s.rd.length - cs.length) ?_
      rw [hrd]
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
  have hframe : ∀ j < nStack sig, InRegions (argsIn b s).wr ((argsIn b s).gpr .rsp + BitVec.ofNat 64 (8 + 8 * j)) 8 :=
    fun j hj => ⟨_, by rw [argsIn_wr]; exact List.mem_cons_self .., by
      rw [hesp]; exact Offset.contains_base _ (by omega_using [hb, hj]) (by omega_using [hb, hb1, hj])⟩
  have hc := copies_run (bytes := b + 8) (u := argsIn b s) (nStack sig)
    (fun j hj => by rw [hsrc]; exact hargs j hj) hframe
  obtain ⟨f, hv⟩ := copiedState_mem (bytes := b + 8) (u := argsIn b s) (nStack sig)
    (by omega_using [hb, hb1]) (by omega_using [hb])
  refine ⟨hc, ?_, fun j hj => ?_⟩
  · exact f
  · show (argsCopied sig b s).mem.readW ((argsCopied sig b s).gpr .rsp + BitVec.ofNat 64 (8 * (j + 1))) 64 = _
    rw [argsCopied, copiedState_rsp, show 8 * (j + 1) = 8 + 8 * j by omega_using [], hv j hj,
      show b + 8 + 8 + 8 * j = b + 8 + 8 + 8 * j from rfl, hsrc]
    rfl

theorem argsCopy_eq (sig : Sig) (b : Nat) (s : State) :
    argsCopy sig b s = ⟨s.gpr .rsp - BitVec.ofNat 64 b, 8 * nStack sig⟩ := by
  simp only [argsCopy, stackArgAddr, argsIn_rsp]
  rw [sub_add_ofNat _ (by omega_using [] : 8 * (0 + 1) ≤ b + 8),
    show b + 8 - 8 * (0 + 1) = b by omega_using []]

theorem narrowA_rsp (sig : Sig) (b : Nat) (s : State) :
    (narrowA cs sig b s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (b + 8) := by
  rw [narrowA, State.withRegions_gpr, zeroRax_gpr _ (by decide), argsCopied, copiedState_rsp, argsIn_rsp]

theorem narrowA_gpr (sig : Sig) (b : Nat) (s : State) {q : Reg} (h₁ : q ≠ .rax) (h₂ : q ≠ .rsp) :
    (narrowA cs sig b s).gpr q = s.gpr q := by
  rw [narrowA, State.withRegions_gpr, zeroRax_gpr _ h₁, argsCopied, copiedState_gpr _ _ h₁, argsIn_gpr _ _ h₂]

theorem narrowA_mxcsr (sig : Sig) (b : Nat) (s : State) : (narrowA cs sig b s).mxcsr = s.mxcsr := by
  rw [narrowA, State.withRegions_mxcsr, zeroRax_mxcsr, argsCopied, copiedState_mxcsr, argsIn_mxcsr]

/-- The stack below `rsp` that the contract with the frames reserves holds
the copies and the frames. -/
theorem argsOut (hk : 6 ≤ (sig.words abi.ptrBits).length) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) :
    ∀ a ∈ bufRegions sig s, ∀ {x k : Nat}, x ≤ stack + b + 8 → stack + b + 8 - x + k ≤ stack + b + 8 →
      a.1.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 x, k⟩ := by
  rw [pre_argsC hk] at hs
  obtain ⟨-, -, -, -, hres, -, -⟩ := hs
  have hbelow : below (s.gpr .rsp) (stack + b + 8) ∈
      (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) (stack + b + 8) : List Region) := by
    rw [stackBelow_pos _ (by omega_using [])]; simp
  intro a ha _ _ hx hk
  exact (Region.Disjoint.symm (hres _ hbelow a (List.mem_append_left _ ha))).sub_right
    (Offset.sub_below _ hx hk)

/-- What `narrowA` keeps of `s`. -/
theorem narrowA_facts (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * nStack sig + 8 ≤ b) (hb1 : b < 4096) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) :
    allArgs sig (narrowA cs sig b s) = allArgs sig s ∧
      Frame [argsCopy sig b s] s.mem (narrowA cs sig b s).mem := by
  obtain ⟨-, hf, hargs⟩ := argsCopies_run hk hb hb1 hs
  refine ⟨?_, hf⟩
  rw [allArgs, allArgs, argRegs_map_congr (g := (narrowA cs sig b s).gpr) (g' := s.gpr)
    fun q h₁ h₂ => narrowA_gpr (cs := cs) sig b s h₁ h₂]
  exact congrArg _ (List.map_congr_left fun j hj => hargs j (by simpa using hj))

/-- The buffers and the lists of slices lie outside the copies: `narrowA`'s
memory is `s`'s there. -/
theorem narrowA_agreeL (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * nStack sig + 8 ≤ b) (hb1 : b < 4096) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) :
    ∀ a ∈ bufRegions sig s, ∀ x, a.1.Contains x 1 → (narrowA cs sig b s).mem x = s.mem x := by
  obtain ⟨-, hf⟩ := narrowA_facts hk hb hb1 hs
  intro a ha x hx
  refine hf x fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  rw [argsCopy_eq] at hc
  exact argsOut hk hs a ha (by omega_using []) (by omega_using [hb]) x hx hc

theorem narrowA_agree (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * nStack sig + 8 ≤ b) (hb1 : b < 4096) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) :
    ∀ a ∈ Sig.bufs sig.params (allArgs sig s), ∀ x, a.1.Contains x 1 →
      (narrowA cs sig b s).mem x = s.mem x :=
  fun a ha => narrowA_agreeL hk hb hb1 hs a (List.mem_append_left _ ha)

theorem narrowA_agreeLists (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * nStack sig + 8 ≤ b) (hb1 : b < 4096) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) :
    ∀ r ∈ Sig.lists 64 s.mem sig.params (allArgs sig s), ∀ x, r.Contains x 1 →
      (narrowA cs sig b s).mem x = s.mem x :=
  fun r hr => narrowA_agreeL hk hb hb1 hs (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))

theorem narrowA_lists (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * nStack sig + 8 ≤ b) (hb1 : b < 4096) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) :
    Sig.lists 64 (narrowA cs sig b s).mem sig.params (allArgs sig s) =
      Sig.lists 64 s.mem sig.params (allArgs sig s) :=
  (Sig.lists_eq_of_agree 64 fun r hr x hx => (narrowA_agreeLists hk hb hb1 hs r hr x hx).symm).symm

theorem bufRegions_narrowA (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * nStack sig + 8 ≤ b) (hb1 : b < 4096) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) :
    bufRegions sig (narrowA cs sig b s) = bufRegions sig s := by
  rw [bufRegions, bufRegions, (narrowA_facts hk hb hb1 hs).1, narrowA_lists hk hb hb1 hs]

/-- The regions of the contract in `narrowA`: the buffers, the lists of
slices and the copies. -/
theorem allRegions_narrowA (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig + 8 ≤ b) (hb1 : b < 4096) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) :
    allRegions sig (narrowA cs sig b s) = bufRegions sig s ++ [(argsCopy sig b s, false)] := by
  have h0 : ¬ (sig.words abi.ptrBits).length - 6 = 0 := by simp only [nStack] at hm; omega_using [hm]
  rw [allRegions, bufRegions_narrowA hk hb hb1 hs, argArea, ite_eq_right_of_eq_false _ _ (eq_false h0)]
  simp only [argsCopy, stackArgAddr, narrowA_rsp, argsIn_rsp]

theorem allRegions_eq (hm : 0 < nStack sig) (s : State) :
    allRegions sig s = bufRegions sig s ++ [(⟨stackArgAddr s 0, 8 * nStack sig⟩, false)] := by
  have h0 : ¬ (sig.words abi.ptrBits).length - 6 = 0 := by simp only [nStack] at hm; omega_using [hm]
  rw [allRegions, argArea, ite_eq_right_of_eq_false _ _ (eq_false h0)]

theorem copiedState_syms (bytes : Nat) (u : State) : ∀ m, (copiedState bytes u m).syms = u.syms
  | 0 => rfl
  | m + 1 => copiedState_syms bytes u m

theorem narrowA_syms (sig : Sig) (b : Nat) (s : State) : (narrowA cs sig b s).syms = s.syms := by
  rw [← argsIn_syms b s]
  exact copiedState_syms (b + 8) (argsIn b s) (nStack sig)

theorem narrowA_rd (sig : Sig) (b : Nat) (s : State) :
    (narrowA cs sig b s).rd = (s.rd.take (s.rd.length - cs.length)).dropLast ++ [argsCopy sig b s] ++
      s.rd.drop (s.rd.length - cs.length) := rfl

theorem narrowA_wr (sig : Sig) (b : Nat) (s : State) : (narrowA cs sig b s).wr = s.wr := rfl

/-- The readable regions with the last before the tables of constants
replaced: those before it, the new one, then the tables'. -/
theorem rd_mid {L X : List Region} {k : Nat} {y : Region} (z : Region)
    (hT : L.take (L.length - k) = X ++ [y]) :
    ((L.take (L.length - k)).dropLast ++ [z] ++ L.drop (L.length - k)).take
        (((L.take (L.length - k)).dropLast ++ [z] ++ L.drop (L.length - k)).length - k) = X ++ [z] ∧
      ((L.take (L.length - k)).dropLast ++ [z] ++ L.drop (L.length - k)).drop
        (((L.take (L.length - k)).dropLast ++ [z] ++ L.drop (L.length - k)).length - k) =
        L.drop (L.length - k) := by
  have hl : (L.take (L.length - k)).length = X.length + 1 := by rw [hT]; simp
  rw [List.length_take] at hl
  have hd : (L.drop (L.length - k)).length = k := by rw [List.length_drop]; omega
  rw [hT, List.dropLast_concat]
  have he : (X ++ [z] ++ L.drop (L.length - k)).length - k = (X ++ [z]).length := by
    simp only [List.length_append, List.length_singleton, hd]; omega
  rw [he]
  exact ⟨List.take_left' rfl, List.drop_left' rfl⟩

/-- Tables of constants held in memory are held after a change outside
them. -/
theorem constsHeld_frame {m m' : Mem} {f : String → BitVec 64} {R : List Region}
    (h : Abi.constsHeld m f cs) (hb : ∀ t ∈ Abi.constRegions f cs, t.base.toNat + t.len ≤ 2 ^ 64)
    (hd : ∀ t ∈ Abi.constRegions f cs, ∀ r ∈ R, t.Disjoint r) (hf : Frame R m m') :
    Abi.constsHeld m' f cs := by
  intro c hc i hi
  have ht : (⟨f c.1, 8 * c.2.length⟩ : Region) ∈ Abi.constRegions f cs :=
    List.mem_map.mpr ⟨c, hc, rfl⟩
  have hbd := hb _ ht
  simp only at hbd
  rw [hf.readW (r := ⟨f c.1, 8 * c.2.length⟩)
    (Offset.contains_base _ (d := 8 * i) (n := 64 / 8) (by omega) (by omega)) (hd _ ht) (by decide)]
  exact h c hc i hi

/-- `ConstsOkA` holds of `narrowA` for the stack without the frames. -/
theorem narrowA_consts (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig + 8 ≤ b) (hb1 : b < 4096) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) :
    ConstsOkA cs stack (narrowA cs sig b s) := by
  have hsb := argsRoom hk hs
  obtain ⟨-, hf⟩ := narrowA_facts hk hb hb1 hs
  have hrsp := narrowA_rsp (cs := cs) sig b s
  rw [pre_argsC hk] at hs
  obtain ⟨-, hrd, -, -, -, -, -, hdrop, hheld, hdis, hal⟩ := hs
  rw [allRegions_eq hm, List.filter_append, List.map_append] at hrd
  have hmid := rd_mid (argsCopy sig b s) hrd
  have hsy : constRegsA cs (narrowA cs sig b s) = constRegsA cs s := by simp only [constRegsA, narrowA_syms]
  have hlt := (s.gpr .rsp).isLt
  have hbelow : below (s.gpr .rsp) (stack + b + 8) ∈ abi.reserved (stack + b + 8) s := by
    show _ ∈ (⟨s.gpr .rsp, 8⟩ :: stackBelow (s.gpr .rsp) (stack + b + 8) : List Region)
    rw [stackBelow_pos _ (by omega_using [])]; simp
  refine ⟨?_, ?_, fun t ht => ?_, ?_⟩
  · rw [hsy, ← hdrop]; exact hmid.2
  · show Abi.constsHeld (narrowA cs sig b s).mem (fun name => (narrowA cs sig b s).syms name) cs
    simp only [narrowA_syms]
    refine constsHeld_frame hheld (fun t ht => (hdis t ht).1) (fun t ht r hr => ?_) hf
    simp only [List.mem_singleton] at hr; subst hr
    rw [argsCopy_eq]
    exact ((hdis t ht).2.2 _ hbelow).sub_right (Offset.sub_below _ (by omega_using []) (by omega_using [hb]))
  · rw [hsy] at ht
    obtain ⟨h1, h2, h3⟩ := hdis t ht
    refine ⟨h1, h2, fun r hr => ?_⟩
    have hR := h3 _ hbelow
    have hr' : r = ⟨(narrowA cs sig b s).gpr .rsp, 8⟩ ∨
        (0 < stack ∧ r = below ((narrowA cs sig b s).gpr .rsp) stack) := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl rfl
      · rcases Nat.eq_zero_or_pos stack with h0 | h0
        · subst h0; simp [stackBelow] at hr
        · rw [stackBelow_pos _ h0, List.mem_singleton] at hr; exact .inr ⟨h0, hr⟩
    rcases hr' with rfl | ⟨-, rfl⟩
    · rw [hrsp]; exact hR.sub_right (Offset.sub_below _ (by omega_using []) (by omega_using []))
    · rw [hrsp]
      exact hR.sub_right
        (by rw [show stack + b + 8 = stack + (b + 8) by omega_using []]; exact below_below _ (b + 8) stack)
  · rw [hsy]; exact hal

/-- The precondition with the frames' `b + 8` bytes gives `c`'s in
`narrowA`, if the precondition reads memory only within the buffers and the
lists of slices. -/
theorem narrowA_pre (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig + 8 ≤ b) (hb1 : b < 4096)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s : State} (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) :
    (sig.contract (abiC cs) pre post wa stack leak).pre (narrowA cs sig b s) := by
  have hsb := argsRoom hk hs
  have hall := allRegions_narrowA hk hm hb hb1 hs
  have hbuf := bufRegions_narrowA hk hb hb1 hs
  obtain ⟨hargs, -⟩ := narrowA_facts hk hb hb1 hs
  have hagB := narrowA_agree hk hb hb1 hs
  have hagL := narrowA_agreeLists hk hb hb1 hs
  have hout := argsOut hk hs
  have hrsp := narrowA_rsp (cs := cs) sig b s
  have hcon := narrowA_consts hk hm hb hb1 hs
  rw [pre_argsC hk] at hs
  obtain ⟨-, hrd, hwr, hpw, -, hnw, hpr⟩ := hs
  have hlen := allArgs_length sig s hk
  have hpwB : (bufRegions sig s).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) :=
    List.Pairwise.sublist (List.sublist_append_left _ _) hpw
  have hcopy : ∀ a ∈ bufRegions sig s, a.1.Disjoint (argsCopy sig b s) := fun a ha => by
    rw [argsCopy_eq]; exact hout a ha (by omega_using []) (by omega_using [hb])
  have hq : (narrowA cs sig b s).gpr .rsp = (argsIn b s).gpr .rsp := by rw [hrsp, argsIn_rsp]
  have hcp : argsCopy sig b s = ⟨(narrowA cs sig b s).gpr .rsp + BitVec.ofNat 64 8, 8 * nStack sig⟩ := by
    rw [hq]; rfl
  refine (pre_argsC hk).mpr ?_
  rw [hall, hbuf, hrsp, hargs]
  refine ⟨⟨.inr ?_, .inr ?_⟩, ?_, ?_, ?_, ?_, hnw, ?_⟩
  · rw [toNat_sub_ofNat (by omega_using [hsb])]; omega_using [hsb]
  · have hn : nStack sig = (sig.words abi.ptrBits).length - 6 := rfl
    rw [toNat_sub_ofNat (by omega_using [hsb])]; have := (s.gpr .rsp).isLt; omega_using [hb, hsb, hn, this]
  · -- The readable regions: the caller's, the argument area replaced by the copies.
    rw [allRegions_eq hm, List.filter_append, List.map_append] at hrd
    rw [narrowA_rd, (rd_mid (argsCopy sig b s) hrd).1, List.filter_append, List.map_append]
    simp
  · show s.wr = _
    rw [hwr, allRegions_eq hm, List.filter_append, List.filter_append]
    simp
  · simp only [List.pairwise_append, List.pairwise_singleton, List.mem_singleton]
    exact ⟨hpwB, trivial, fun a ha c hc _ => by subst hc; exact hcopy a ha⟩
  · -- The reserved stack: the frame's first quadword and the stack below it.
    intro r hr a ha
    rw [← hrsp] at hr
    have hr' : r = ⟨(narrowA cs sig b s).gpr .rsp, 8⟩ ∨
        (0 < stack ∧ r = below ((narrowA cs sig b s).gpr .rsp) stack) := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl rfl
      · rcases Nat.eq_zero_or_pos stack with h0 | h0
        · subst h0; simp [stackBelow] at hr
        · rw [stackBelow_pos _ h0, List.mem_singleton] at hr; exact .inr ⟨h0, hr⟩
    rcases List.mem_append.mp ha with ha | ha
    · rcases hr' with rfl | ⟨-, rfl⟩
      · rw [hrsp]; exact Region.Disjoint.symm (hout a ha (by omega_using []) (by omega_using []))
      · rw [hrsp]
        exact (Region.Disjoint.symm (hout a ha (x := stack + b + 8) (k := stack + b + 8)
          (by omega_using []) (by omega_using []))).sub_left
          (by rw [show stack + b + 8 = stack + (b + 8) by omega_using []]; exact below_below _ (b + 8) stack)
    · simp only [List.mem_singleton] at ha; subst ha
      show r.Disjoint (argsCopy sig b s)
      rw [hcp]
      rcases hr' with rfl | ⟨h0, rfl⟩
      · exact Offset.base_disjoint _ (e := 8) (k := 8) (Nat.le_refl _) (by omega_using [hb, hsb])
      · rw [hrsp]
        have := (s.gpr .rsp).isLt
        exact Region.Disjoint.symm (by
          rw [← hrsp]
          exact Offset.disjoint_below _ (n := stack) (d := 8) (k := 8 * nStack sig)
            (by omega_using [hb, hsb, this]))
  · exact ⟨hpre _ _ _ hlen (fun b' hb' x hx => (hagB b' hb' x hx).symm)
      (fun r hr x hx => (hagL r hr x hx).symm) hpr.1, hcon⟩


/-- What `narrowA`'s run makes public: the public data of the contract with
the frames' `b + 8` bytes are public in `narrowA` for `c`'s. -/
theorem narrowA_pub (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * nStack sig + 8 ≤ b) (hb1 : b < 4096) {s₁ s₂ : State}
    (h₁ : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s₁)
    (h₂ : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s₂)
    (hp : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pub s₁ s₂)
    (hleak : Sig.LeakLocalLP abi.ptrBits sig pre leak := by trivial) :
    (sig.contract (abiC cs) pre post wa stack leak).pub (narrowA cs sig b s₁) (narrowA cs sig b s₂) := by
  rw [pubL_argsC hk] at hp
  obtain ⟨⟨⟨⟨hsp, hmx⟩, hlk⟩, hpa, hdesc⟩, hcs⟩ := hp
  obtain ⟨a₁, -⟩ := narrowA_facts hk hb hb1 h₁
  obtain ⟨a₂, f₂⟩ := narrowA_facts hk hb hb1 h₂
  refine (pubL_argsC hk).mpr ⟨?_, fun c hc => by rw [narrowA_syms, narrowA_syms]; exact hcs c hc⟩
  rw [a₁, a₂, narrowA_rsp, narrowA_rsp, hsp, narrowA_mxcsr, narrowA_mxcsr, hmx]
  refine ⟨⟨⟨rfl, rfl⟩, ?_⟩, hpa, fun r hr i hi => ?_⟩
  · cases leak with
    | none => trivial
    | some f =>
      have l₁ := allArgs_length sig s₁ hk
      have l₂ := allArgs_length sig s₂ hk
      show Curry.apply _ f _ _ = Curry.apply _ f _ _
      rw [← hleak _ _ _ l₁ ((pre_argsC hk).mp h₁).2.2.2.2.2.2.1
          (fun b' hb' x hx => (narrowA_agree hk hb hb1 h₁ b' hb' x hx).symm)
          (fun r hr x hx => (narrowA_agreeLists hk hb hb1 h₁ r hr x hx).symm),
        ← hleak _ _ _ l₂ ((pre_argsC hk).mp h₂).2.2.2.2.2.2.1
          (fun b' hb' x hx => (narrowA_agree hk hb hb1 h₂ b' hb' x hx).symm)
          (fun r hr x hx => (narrowA_agreeLists hk hb hb1 h₂ r hr x hx).symm)]
      exact hlk
  · have hx : r.Contains (r.base + BitVec.ofNat 64 i) 1 := Region.contains_ofNat r.base hi
    have hr' : r ∈ Sig.lists 64 s₁.mem sig.params (allArgs sig s₁) := Sig.descs_sub_lists 64 _ _ _ r hr
    rw [narrowA_agreeLists hk hb hb1 h₁ r hr' _ hx, hdesc r hr i hi]
    refine (f₂ _ fun q hq hc => ?_).symm
    simp only [List.mem_singleton] at hq; subst hq
    rw [argsCopy_eq, ← hsp] at hc
    exact argsOut hk h₁ (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr', rfl⟩))
      (by omega_using []) (by omega_using [hb]) _ hx hc


/-- A run of `c` from `narrowA` is a run of the code in the frame that saves
`rbp`, from the state after the push of `rbp` with the memory before it. -/
theorem argsFrame_run {c : Prog isa} (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * nStack sig + 8 ≤ b ∧ b < 4096 ∧ b % 8 = 0) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) {t : List Leak} {s₃ : State}
    (he : Exec isa c (narrowA cs sig b s) t s₃) (ha : abiPreserved (narrowA cs sig b s) s₃) :
    Exec isa (argsFrame b (nStack sig) c) (saveIn0 [.rbp] s) (argsTrace sig b (s.gpr .rsp) t)
      (argsEnd sig b s s₃) := by
  obtain ⟨hb, hb1, hb2⟩ := hb
  have hsb := argsRoom hk hs
  obtain ⟨hcop, -, -⟩ := argsCopies_run hk hb hb1 hs
  have hrsp := narrowA_rsp (cs := cs) sig b s
  have hrsp₃ : s₃.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (b + 8) :=
    (ha.1 .rsp (by simp [calleeSaved])).trans hrsp
  have hfr : ∀ {d n : Nat}, d + n ≤ b →
      Covers [⟨s.gpr .rsp - BitVec.ofNat 64 (b + 8) + BitVec.ofNat 64 d, n⟩] (argsIn b s).wr := fun h =>
    Covers.one ⟨_, by rw [argsIn_wr]; exact List.mem_cons_self .., Offset.contains_base _ h (by omega_using [h, hb1])⟩
  -- `c`'s run, with the permissions of the frame.
  have hcovW : Covers (narrowA cs sig b s).wr (argsIn b s).wr := Covers.of_mem fun r hr => by
    rw [argsIn_wr]; exact List.mem_cons_of_mem _ hr
  have hcov : Covers ((narrowA cs sig b s).rd ++ (narrowA cs sig b s).wr) ((argsIn b s).rd ++ (argsIn b s).wr) := by
    refine Covers.append_left (Covers.append_left (Covers.append_left ?_ ?_) ?_) (Covers.right hcovW)
    · exact Covers.left (Covers.of_mem fun r hr => by
        rw [argsIn_rd]; exact List.mem_of_mem_take (List.dropLast_subset _ hr))
    · refine Covers.right ?_
      rw [show [argsCopy sig b s] = [⟨s.gpr .rsp - BitVec.ofNat 64 (b + 8) + BitVec.ofNat 64 8, 8 * nStack sig⟩] by
        rw [argsCopy, stackArgAddr, argsIn_rsp]]
      exact hfr (by omega_using [hb])
    · exact Covers.left (Covers.of_mem fun r hr => by rw [argsIn_rd]; exact List.mem_of_mem_drop hr)
  have hw := Exec.widen he hcov hcovW
  have hN : (narrowA cs sig b s).withRegions (argsIn b s).rd (argsIn b s).wr = zeroRax (argsCopied sig b s) := by
    rw [narrowA, State.withRegions_withRegions, ← copiedState_rd (b + 8) (argsIn b s) (nStack sig),
      ← copiedState_wr (b + 8) (argsIn b s) (nStack sig)]
    exact State.withRegions_self _
  have hcop' : execBlock isa (argsCopies b (nStack sig) ++ [.alu32 .xor .rax (.reg .rax)]) (argsIn b s) =
      some (zeroRax (argsCopied sig b s), copyTrace (b + 8) ((argsIn b s).gpr .rsp) (nStack sig)) := by
    rw [execBlock_append, hcop]
    simp only [Option.bind_some]
    rw [zeroRax_run, Option.map_some, List.append_nil]
  rw [hN] at hw
  -- The wipe.
  have hwipe := wipeAt_runE (s₃.withRegions (argsIn b s).rd (argsIn b s).wr) 8 (nStack sig) fun k hk => by
    obtain ⟨r, hr, hc⟩ := hfr (d := 8 + 8 * k) (n := 8) (by omega_using [hb, hk]) _ _
      ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
    exact ⟨r, hr, by rw [State.withRegions_gpr, hrsp₃]; exact hc⟩
  -- The frame's push and pop.
  have hpush : isa.push (.subRsp b) (saveIn0 [.rbp] s) = some (argsIn b s) := by
    simp only [isa, push, argsIn, allocState]
    refine ite_eq_left ⟨by omega_using [hb], by unfold frameMax; omega_using [hb1], hb2, ?_⟩
    rw [saveIn0_gpr, saveIn_rsp, toNat_sub_ofNat (by simp; omega_using [hsb])]
    simp; omega_using [hsb]
  have hpop : isa.pop (.addRsp b) (argsIn b s) (argsWiped sig b s s₃) =
      some (popState b (saveIn0 [.rbp] s) (argsWiped sig b s s₃)) := by
    simp only [isa, pop]
    refine ite_eq_left ⟨by omega_using [hb], by unfold frameMax; omega_using [hb1], hb2, ?_, rfl, ?_⟩
    · simp [argsWiped, State.setReg32, State.setReg, hrsp₃, argsIn_rsp]
    · rfl
  have hex := Exec.seq (Exec.frame hpush (Exec.seq (Exec.block hcop') (Exec.seq hw (Exec.block hwipe))) hpop)
    (Exec.block (zeroR11_run _))
  simp only [isa, addrs, List.map_nil, List.nil_append, List.append_nil, State.withRegions_gpr, hrsp₃,
    argsIn_rsp] at hex
  exact hex

end


/-! ## What the code in the frame leaves -/

theorem argsEnd_gpr (sig : Sig) (b : Nat) (s s₃ : State) {q : Reg} (h₁ : q ≠ .r11) (h₂ : q ≠ .rsp) :
    (argsEnd sig b s s₃).gpr q = s₃.gpr q := by
  simp [argsEnd, zeroR11, arithFlags, popState, argsWiped, State.setReg32, State.setReg, State.setFlags, h₁, h₂]

theorem argsEnd_rsp (sig : Sig) (b : Nat) (s : State) {s₃ : State}
    (h : s₃.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (b + 8)) :
    (argsEnd sig b s s₃).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (8 * [Reg.rbp].length) := by
  have : (argsEnd sig b s s₃).gpr .rsp = s₃.gpr .rsp + BitVec.ofNat 64 b := by
    simp [argsEnd, zeroR11, arithFlags, popState, argsWiped, State.setReg32, State.setReg, State.setFlags]
  rw [this, h, ← rbp_sub, BitVec.sub_add_cancel]

theorem argsEnd_mxcsr (sig : Sig) (b : Nat) (s s₃ : State) : (argsEnd sig b s s₃).mxcsr = s₃.mxcsr := by
  simp [argsEnd, zeroR11, arithFlags, popState, argsWiped, State.setReg32, State.setReg, State.setFlags]

/-- Outside the frame of the copies, memory is as `c` left it. -/
theorem argsEnd_mem (sig : Sig) (b : Nat) (s : State) {s₃ : State}
    (h : s₃.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (b + 8)) (hb : 8 * nStack sig + 8 ≤ b) :
    Frame [⟨s.gpr .rsp - BitVec.ofNat 64 (b + 8), b⟩] s₃.mem (argsEnd sig b s s₃).mem := by
  intro x hx
  have hx' := hx _ (List.mem_singleton_self _)
  simp only [Region.Contains] at hx'
  show lose (wipeMem s₃.mem (s₃.gpr .rsp) 8 0 (nStack sig)) (s₃.gpr .rsp) b _ x = s₃.mem x
  simp only [lose]
  rw [h]
  split
  · rename_i hc; omega_using [hx', hc]
  refine wipeMem_out _ _ _ _ _ _ fun k hk hc => hx' ?_
  have := Offset.sub_base (s.gpr .rsp - BitVec.ofNat 64 (b + 8)) (d := 8 + 8 * k) (n := 8) (k := b)
    (by omega_using [hk, hb]) x hc
  simp only [Region.Contains] at this
  omega_using [this]

/-- The contract the code in the frame that saves `rbp` meets, from the
state after the push with the memory before it: the function's, of the
state before the push. -/
def argsKin (k : Contract isa) : Contract isa where
  pre u := ∃ s, k.pre s ∧ saveIn0 [.rbp] s = u
  post u r := ∀ s, saveIn0 [.rbp] s = u → k.pre s → k.post s r
  pub u₁ u₂ := ∃ s₁ s₂, saveIn0 [.rbp] s₁ = u₁ ∧ saveIn0 [.rbp] s₂ = u₂ ∧ k.pre s₁ ∧ k.pre s₂ ∧ k.pub s₁ s₂
  retExt := k.retExt

theorem argsFrame_depth {b m : Nat} {c : Prog isa} {stack : Nat} (hd : c.x86_64Depth ≤ stack) :
    (argsFrame b m c).x86_64Depth ≤ stack + b := by
  simp only [argsFrame, Code.x86_64Depth, Instr.frameBytes]
  omega_using [hd]

theorem argsFrame_spSafe {b m : Nat} {c : Prog isa} (h : c.all (fun i => !isa.writesSp i) = true) :
    (argsFrame b m c).all (fun i => !isa.writesSp i) = true := by
  have hc : (argsCopies b m ++ [Instr.alu32 .xor .rax (.reg .rax)]).all (fun i => !isa.writesSp i) = true :=
    List.all_eq_true.mpr fun i hi => by
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hi
        simp only [copyArg, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> rfl
      · simp only [List.mem_singleton] at hi; subst hi; rfl
  simp only [argsFrame, Code.all, h, hc, wipeAt_spSafe, Bool.and_true]
  rfl

theorem argsFrame_inames (b m : Nat) (c : Prog isa) :
    UpperLock.inames (argsFrame b m c) = UpperLock.inames c := by
  simp [argsFrame, UpperLock.inames]

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack b : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}


/-- `k`, with `Q` of two states public as well: a calling convention that
makes more public (`Abi.withFns`) gives its contract (`contract_withFns`). -/
def _root_.VG.Contract.andPub (k : Contract isa) (Q : State → State → Prop) : Contract isa :=
  { k with pub := fun s₁ s₂ => k.pub s₁ s₂ ∧ Q s₁ s₂ }

/-- `Q` of two states is of their symbols alone. -/
def SymsOnly (Q : State → State → Prop) : Prop :=
  ∀ s₁ s₂ s₁' s₂' : State, s₁'.syms = s₁.syms → s₂'.syms = s₂.syms → Q s₁ s₂ → Q s₁' s₂'

theorem _root_.VG.Contract.andPub_true (k : Contract isa) : k.andPub (fun _ _ => True) = k := by
  cases k; simp only [Contract.andPub, and_true]

/-- `k`, with `P` of the state on entry required as well and `Q` of two
states public: a calling convention with tables of functions
(`Abi.withTables`) gives its contract (`contract_withTables`). -/
def _root_.VG.Contract.andPQ (k : Contract isa) (P : State → Prop) (Q : State → State → Prop) : Contract isa :=
  { k with pre := fun s => k.pre s ∧ P s, pub := fun s₁ s₂ => k.pub s₁ s₂ ∧ Q s₁ s₂ }

theorem _root_.VG.Contract.andPQ_true (k : Contract isa) (Q : State → State → Prop) :
    k.andPQ (fun _ => True) Q = k.andPub Q := by
  cases k; simp only [Contract.andPQ, Contract.andPub, and_true]

/-- `s'` has the symbols and arguments of `s`, and its bytes in `s`'s lists
of slices. -/
def ArgsSame (sig : Sig) (s s' : State) : Prop :=
  s'.syms = s.syms ∧ allArgs sig s' = allArgs sig s ∧
    ∀ r ∈ Sig.lists 64 s.mem sig.params (allArgs sig s), ∀ x, r.Contains x 1 → s'.mem x = s.mem x

theorem ArgsSame.refl (sig : Sig) (s : State) : ArgsSame sig s s :=
  ⟨rfl, rfl, fun _ _ _ _ => rfl⟩

theorem ArgsSame.trans {sig : Sig} {s s' s'' : State} (h₁ : ArgsSame sig s s') (h₂ : ArgsSame sig s' s'') :
    ArgsSame sig s s'' := by
  refine ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, fun r hr x hx => (h₂.2.2 r ?_ x hx).trans (h₁.2.2 r hr x hx)⟩
  have e : Sig.lists 64 s.mem sig.params (allArgs sig s) = Sig.lists 64 s'.mem sig.params (allArgs sig s) :=
    Sig.lists_eq_of_agree 64 fun r hr a ha => (h₁.2.2 r hr a ha).symm
  rw [h₁.2.1, ← e]; exact hr

/-- `P` of a state, and `Q` of two, are of their symbols, arguments and
bytes in their lists of slices alone. -/
def ArgsOnly (sig : Sig) (P : State → Prop) (Q : State → State → Prop) : Prop :=
  (∀ s s', ArgsSame sig s s' → P s → P s') ∧
    ∀ s₁ s₂ s₁' s₂', ArgsSame sig s₁ s₁' → ArgsSame sig s₂ s₂' → Q s₁ s₂ → Q s₁' s₂'

theorem SymsOnly.argsOnly {Q : State → State → Prop} (hQ : SymsOnly Q) (sig : Sig) :
    ArgsOnly sig (fun _ => True) Q :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ _ h₁ h₂ hq => hQ _ _ _ _ h₁.1 h₂.1 hq⟩

theorem narrowA_same (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hb : 8 * nStack sig + 8 ≤ b) (hb1 : b < 4096) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) : ArgsSame sig s (narrowA cs sig b s) :=
  ⟨narrowA_syms (cs := cs) sig b s, (narrowA_facts hk hb hb1 hs).1, narrowA_agreeLists hk hb hb1 hs⟩

/-- `c`'s run from `narrowA`, and the run of the code in the frame that
saves `rbp` it gives, which keeps what the calling convention requires and
meets the function's postcondition. -/
theorem argsCorrect {c : Prog isa} {P : State → Prop} {Q : State → State → Prop} (hPQ : ArgsOnly sig P Q)
    (h : Verified target c ((sig.contract (abiC cs) pre post wa stack leak).andPQ P Q))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig + 8 ≤ b ∧ b < 4096 ∧ b % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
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
    {rb' : Nat} (hpostOut : Scrub.PostOut ((sig.contract (abiC cs) pre post wa (stack + b + 8) leak).andPQ P Q) rb')
    {s : State} (hs : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s) (hP : P s) :
    ∃ t s₃, Exec isa c (narrowA cs sig b s) t s₃ ∧
      Exec isa (argsFrame b (nStack sig) c) (saveIn0 [.rbp] s) (argsTrace sig b (s.gpr .rsp) t)
        (argsEnd sig b s s₃) ∧
      abiPreserved (saveIn0 [.rbp] s) (argsEnd sig b s s₃) ∧
      (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).post s (argsEnd sig b s s₃) := by
  obtain ⟨hcor, -, -⟩ := h
  have hsafe := SpSafe.of_all hsp
  have hsb := argsRoom hk hs
  obtain ⟨t, s₃, he, ha, hq⟩ := hcor _
    ⟨narrowA_pre hk hm hb.1 hb.2.1 hpre hs, hPQ.1 _ _ (narrowA_same hk hb.1 hb.2.1 hs) hP⟩
  have hx := argsFrame_run hk hb hs he ha
  have hrsp := narrowA_rsp (cs := cs) sig b s
  have hrsp₃ : s₃.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (b + 8) :=
    (ha.1 .rsp (by simp [calleeSaved])).trans hrsp
  obtain ⟨hargs, hfN⟩ := narrowA_facts hk hb.1 hb.2.1 hs
  have hfE := argsEnd_mem sig b s hrsp₃ hb.1
  have hfS := Exec.stackFrame hsafe he (by omega_using [hd, hsb])
  obtain ⟨-, hdis⟩ := Scrub.contract_pre_scrub (ScrubAbi.abiC cs) hs
  have hlt := (s.gpr .rsp).isLt
  refine ⟨t, s₃, he, hx, ⟨fun q hq => ?_, ?_, ?_⟩, ?_⟩
  · by_cases h₁ : q = .rsp
    · subst h₁; rw [argsEnd_rsp sig b s hrsp₃, saveIn0_gpr, saveIn_rsp]
    have h₂ : q ≠ .r11 := fun h => by subst h; simp [calleeSaved] at hq
    have h₃ : q ≠ .rax := fun h => by subst h; simp [calleeSaved] at hq
    rw [argsEnd_gpr sig b s s₃ h₂ h₁, ha.1 q hq, narrowA_gpr (cs := cs) sig b s h₃ h₁, saveIn0_gpr, saveIn_gpr _ h₁]
  · -- The saved `rbp`: neither the frame of the copies nor `c` reaches it.
    show (argsEnd sig b s s₃).mem.readW ((saveIn0 [.rbp] s).gpr .rsp) 64 =
      (saveIn0 [.rbp] s).mem.readW ((saveIn0 [.rbp] s).gpr .rsp) 64
    rw [saveIn0_mem, saveIn0_gpr, saveIn_rsp]
    have hR : s.gpr .rsp - BitVec.ofNat 64 (8 * [Reg.rbp].length) =
        s.gpr .rsp - BitVec.ofNat 64 (b + 8) + BitVec.ofNat 64 b := by
      rw [← rbp_sub, BitVec.sub_add_cancel]
    have hbig : ∀ r ∈ s.wr,
        (⟨s.gpr .rsp - BitVec.ofNat 64 (b + 8) + BitVec.ofNat 64 b, 8⟩ : Region).Disjoint r := fun r hr => by
      rw [← hR]
      exact ((hdis r (List.mem_append_right _ hr)).2 (by omega_using [])).sub_left
        (Offset.sub_below _ (a := 8 * [Reg.rbp].length) (n := 8) (b := stack + b + 8) (m := stack + b + 8)
          (by simp only [List.length_cons, List.length_nil]; omega_using [])
          (by simp only [List.length_cons, List.length_nil]; omega_using []))
    rw [hR, hfE.readW (r := ⟨_, 8⟩) (Region.contains_self _ _) (fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact Offset.disjoint_base _ (Nat.le_refl _) (by omega_using [hb.2.1])) (by decide),
      hfS.readW (r := ⟨_, 8⟩) (Region.contains_self _ _) (fun r' hr' => ?_) (by decide)]
    · refine hfN.readW (Region.contains_self _ _) (fun r' hr' => ?_) (by decide)
      simp only [List.mem_singleton] at hr'; subst hr'
      show Region.Disjoint _ ⟨(argsIn b s).gpr .rsp + BitVec.ofNat 64 (8 * (0 + 1)), 8 * nStack sig⟩
      rw [argsIn_rsp]
      exact Offset.disjoint _ (d := b) (n := 8) (e := 8 * (0 + 1)) (k := 8 * nStack sig)
        (.inr (by omega_using [hb.1])) (by omega_using [hb.2.1]) (by omega_using [hb.1, hb.2.1])
    · rcases List.mem_append.mp hr' with hr' | hr'
      · exact hbig r' hr'
      · simp only [List.mem_singleton] at hr'; subst hr'
        rw [hrsp]
        exact Offset.disjoint_below _ (n := c.x86_64Depth) (d := b) (k := 8) (by omega_using [hd, hsb, hlt])
  · rw [argsEnd_mxcsr, ha.2.2, narrowA_mxcsr, saveIn0_mxcsr]
  · -- The postcondition, of `c`'s exit state, then of the frame's.
    have hq' : (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).post s s₃ := by
      rw [post_argsC hk]
      change (sig.contract (abiC cs) pre post wa stack leak).post _ _ at hq
      rw [post_argsC hk, hargs] at hq
      exact hpost _ _ _ _ _ (allArgs_length sig s hk) ((pre_argsC hk).mp hs).2.2.2.2.2.2.1
        (narrowA_agree hk hb.1 hb.2.1 hs)
        (fun r hr x hx => narrowA_agreeLists hk hb.1 hb.2.1 hs r ((narrowA_lists hk hb.1 hb.2.1 hs) ▸ hr) x hx) hq
    refine hpostOut s s₃ _ ⟨hs, hP⟩ hq' (fun x ⟨r, hr, hc⟩ => hfE x fun f hf hc' => ?_) ?_
    · simp only [List.mem_singleton] at hf; subst hf
      exact ((hdis r hr).2 (by omega_using [])) x (Offset.sub_below _ (a := b + 8) (n := b) (b := stack + b + 8)
        (by omega_using []) (by omega_using []) x hc') hc
    · rw [argsEnd_gpr sig b s s₃ (by decide) (by decide)]


/-- The code in the frame that saves `rbp` is verified with `argsKin` of the
function's contract with the frames' `b + 8` bytes more stack. -/
theorem argsVerified {c : Prog isa} {P : State → Prop} {Q : State → State → Prop} (hPQ : ArgsOnly sig P Q)
    (h : Verified target c ((sig.contract (abiC cs) pre post wa stack leak).andPQ P Q))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig + 8 ≤ b ∧ b < 4096 ∧ b % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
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
    {rb' : Nat} (hpostOut : Scrub.PostOut ((sig.contract (abiC cs) pre post wa (stack + b + 8) leak).andPQ P Q) rb')
    (hleak : Sig.LeakLocalLP abi.ptrBits sig pre leak)
    (hsat : ∃ s, ((sig.contract (abiC cs) pre post wa (stack + b + 8) leak).andPQ P Q).pre s) :
    Verified target (argsFrame b (nStack sig) c) (argsKin ((sig.contract (abiC cs) pre post wa (stack + b + 8) leak).andPQ P Q)) := by
  have hct := h.2.1
  refine ⟨fun u ⟨s, ⟨hs, hP⟩, hu⟩ => ?_, fun u₁ u₂ t₁ t₂ r₁ r₂ _ _ hp e₁ e₂ => ?_, ?_⟩
  · subst hu
    obtain ⟨t, s₃, -, hx, ha, -⟩ := argsCorrect hPQ h hk hm hb hsp hd hpre hpost hpostOut hs hP
    refine ⟨_, _, hx, ha, fun s' hs' hp' => ?_⟩
    obtain ⟨t', s₃', -, hx', -, hq'⟩ := argsCorrect hPQ h hk hm hb hsp hd hpre hpost hpostOut hp'.1 hp'.2
    rw [hs'] at hx'
    rw [(Exec.det hx hx').2]; exact hq'
  · obtain ⟨s₁, s₂, rfl, rfl, ⟨h₁, hP₁⟩, ⟨h₂, hP₂⟩, hp, hq⟩ := hp
    change (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s₁ at h₁
    change (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s₂ at h₂
    obtain ⟨t, s₃, he, hx, -⟩ := argsCorrect hPQ h hk hm hb hsp hd hpre hpost hpostOut h₁ hP₁
    obtain ⟨t', s₃', he', hx', -⟩ := argsCorrect hPQ h hk hm hb hsp hd hpre hpost hpostOut h₂ hP₂
    rw [(Exec.det e₁ hx).1, (Exec.det e₂ hx').1, Scrub.contract_pub_rsp (ScrubAbi.abiC cs) hp,
      hct _ _ _ _ _ _ ⟨narrowA_pre hk hm hb.1 hb.2.1 hpre h₁, hPQ.1 _ _ (narrowA_same hk hb.1 hb.2.1 h₁) hP₁⟩
        ⟨narrowA_pre hk hm hb.1 hb.2.1 hpre h₂, hPQ.1 _ _ (narrowA_same hk hb.1 hb.2.1 h₂) hP₂⟩
        ⟨narrowA_pub hk hb.1 hb.2.1 h₁ h₂ hp hleak,
          hPQ.2 _ _ _ _ (narrowA_same hk hb.1 hb.2.1 h₁) (narrowA_same hk hb.1 hb.2.1 h₂) hq⟩
        he he']
  · obtain ⟨s, hs⟩ := hsat
    exact ⟨_, s, hs, rfl⟩

end

/-! ## Bytes no region covers

Two runs of the frame may differ in the bytes of the caller's argument area
that no buffer of the function covers: `c` reads the copies instead, so they
are no longer among its regions. Its run from a state with those bytes
overlaid one by one (`State.ovs`) is the same run (`Exec.ovs`). -/

/-- `m`, but the bytes at the addresses `xs` from `hv`. -/
def ovsMem (xs : List Addr) (hv m : Mem) : Mem := xs.foldr (fun x m => overlay ⟨x, 1⟩ hv m) m

/-- `s`, but the bytes at the addresses `xs` from `hv`. -/
def State.ovs (xs : List Addr) (hv : Mem) (s : State) : State := xs.foldr (fun x p => p.ov ⟨x, 1⟩ hv) s

theorem State.ovs_eq (hv : Mem) (s : State) : ∀ xs, s.ovs xs hv = { s with mem := ovsMem xs hv s.mem }
  | [] => rfl
  | x :: xs => by
    show (s.ovs xs hv).ov ⟨x, 1⟩ hv = _
    rw [State.ovs_eq hv s xs]; rfl

theorem one_contains {x y : Addr} : (⟨x, 1⟩ : Region).Contains y 1 ↔ y = x := by
  simp only [Region.Contains]
  constructor
  · intro h
    have h0 : (y - x).toNat = 0 := by omega_using [h]
    have : y - x = 0 := BitVec.eq_of_toNat_eq (by simpa using h0)
    rw [← BitVec.sub_add_cancel y x, this]; exact BitVec.zero_add x
  · rintro rfl; simp

theorem ovsMem_in (hv m : Mem) {x : Addr} : ∀ {xs : List Addr}, x ∈ xs → ovsMem xs hv m x = hv x
  | y :: xs, h => by
    simp only [ovsMem, List.foldr_cons, overlay]
    split
    · rfl
    · rename_i hn
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd (one_contains.mpr rfl) hn
      · exact ovsMem_in hv m h

theorem ovsMem_out (hv m : Mem) {x : Addr} : ∀ {xs : List Addr}, x ∉ xs → ovsMem xs hv m x = m x
  | [], _ => rfl
  | y :: xs, h => by
    simp only [ovsMem, List.foldr_cons, overlay]
    split
    · rename_i hc; exact absurd (List.mem_cons.mpr (.inl (one_contains.mp hc))) h
    · exact ovsMem_out hv m fun h' => h (List.mem_cons_of_mem _ h')

/-- A run from a state whose bytes `xs`, which no region covers and which lie
above the stack the code uses, are overlaid. -/
theorem Exec.ovs {hv : Mem} {c : Prog isa} {s s' : State} {t : List Leak}
    (h : Exec isa c s t s') (hsp : SpSafe c) (hd : c.x86_64Depth ≤ 2 ^ 64) : ∀ xs : List Addr,
    (∀ x ∈ xs, Clear ⟨x, 1⟩ s ∧ Miss ⟨x, 1⟩ (s.gpr .rsp - BitVec.ofNat 64 c.x86_64Depth) c.x86_64Depth) →
    Exec isa c (s.ovs xs hv) t (s'.ovs xs hv)
  | [], _ => h
  | x :: xs, hx => by
    have ih := Exec.ovs (hv := hv) h hsp hd xs fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hc := hx x (List.mem_cons_self ..)
    have hc₁ : Clear ⟨x, 1⟩ (s.ovs xs hv) := by rw [State.ovs_eq]; exact hc.1
    have hc₂ : Miss ⟨x, 1⟩ ((s.ovs xs hv).gpr .rsp - BitVec.ofNat 64 c.x86_64Depth) c.x86_64Depth := by
      rw [State.ovs_eq]; exact hc.2
    exact Exec.ov ih hsp hd hc₁ hc₂

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- Every region of the contract is the state's. -/
theorem allRegions_mem (hk : 6 ≤ (sig.words abi.ptrBits).length) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa stack leak).pre s) :
    ∀ a ∈ allRegions sig s, a.1 ∈ s.rd ++ s.wr := by
  rw [pre_argsC hk] at hs
  obtain ⟨-, hrd, hwr, -⟩ := hs
  intro a ha
  rw [hwr]
  cases hb : a.2
  · refine List.mem_append_left _ (List.mem_of_mem_take (i := s.rd.length - cs.length) ?_)
    rw [hrd]
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [hb]⟩, rfl⟩
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, hb⟩, rfl⟩)

/-- Two states with the same registers and the same bytes in the regions of
the first have the same arguments. -/
theorem agree_allArgs (hk : 6 ≤ (sig.words abi.ptrBits).length) {s s' : State}
    (hs : (sig.contract (abiC cs) pre post wa stack leak).pre s) (hg : s'.gpr = s.gpr)
    (hm : ∀ x, (∃ r ∈ s.rd ++ s.wr, r.Contains x 1) → s'.mem x = s.mem x) :
    allArgs sig s' = allArgs sig s := by
  have hall := allRegions_mem hk hs
  simp only [allArgs, hg]
  refine congrArg _ (List.map_congr_left fun j hj => ?_)
  have hj' : j < (sig.words abi.ptrBits).length - 6 := List.mem_range.mp hj
  have h0 : ¬ (sig.words abi.ptrBits).length - 6 = 0 := by omega_using [hj']
  have harea : (⟨stackArgAddr s 0, 8 * ((sig.words abi.ptrBits).length - 6)⟩, false) ∈ allRegions sig s := by
    simp [allRegions, argArea, h0]
  have hbound : 8 * ((sig.words abi.ptrBits).length - 6 + 1) ≤ 2 ^ 64 := by
    rw [pre_argsC hk] at hs
    rcases hs.1.2 with h | h
    · omega_using [h, h0]
    · omega_using [h]
  have hc : (⟨stackArgAddr s 0, 8 * ((sig.words abi.ptrBits).length - 6)⟩ : Region).Contains
      (stackArgAddr s 0 + BitVec.ofNat 64 (8 * j)) 8 :=
    Offset.contains_base _ (by omega_using [hj']) (by omega_using [hj', hbound])
  have he : stackArgAddr s j = stackArgAddr s 0 + BitVec.ofNat 64 (8 * j) := by
    simp only [stackArgAddr]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (0 + 1) + 8 * j = 8 * (j + 1) by omega_using []]
  show (s'.mem).readW (stackArgAddr s' j) 64 = (s.mem).readW (stackArgAddr s j) 64
  rw [show stackArgAddr s' j = stackArgAddr s j by simp only [stackArgAddr, hg]]
  refine Mem.readW_congr fun i hi => hm _ ⟨_, hall _ harea, hc.byte ?_⟩
  rw [he, Mem.sub_ofNat_toNat _ (by omega_using [hi])]
  omega_using [hi]

/-- The precondition holds of a state with the same registers and regions
and the same bytes in the regions, if it reads memory only within the
buffers and the lists of slices. -/
theorem pre_agree (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s s' : State} (hs : (sig.contract (abiC cs) pre post wa stack leak).pre s) (hg : s'.gpr = s.gpr)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hsy : s'.syms = s.syms)
    (hm : ∀ x, (∃ r ∈ s.rd ++ s.wr, r.Contains x 1) → s'.mem x = s.mem x) :
    (sig.contract (abiC cs) pre post wa stack leak).pre s' := by
  have hall := allRegions_mem hk hs
  have hA := agree_allArgs hk hs hg hm
  have hL : Sig.lists 64 s'.mem sig.params (allArgs sig s) = Sig.lists 64 s.mem sig.params (allArgs sig s) :=
    (Sig.lists_eq_of_agree 64 fun r hr x hx => (hm x ⟨r, hall (r, false) (by
      simp only [allRegions, bufRegions, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨r, hr, rfl⟩)), hx⟩).symm).symm
  have hB : bufRegions sig s' = bufRegions sig s := by simp only [bufRegions, hA, hL]
  have hR : allRegions sig s' = allRegions sig s := by
    simp only [allRegions, hB, argArea, stackArgAddr, hg]
  have hlen := allArgs_length sig s hk
  rw [pre_argsC hk] at hs ⊢
  rw [hR, hB, hrd, hwr, hA, hg]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, hpre _ _ _ hlen (fun b hb x hx => (hm x ⟨b.1, hall b (by
      simp only [allRegions, bufRegions, List.mem_append]; exact .inl (.inl hb)), hx⟩).symm)
    (fun r hr x hx => (hm x ⟨r, hall (r, false) (by
      simp only [allRegions, bufRegions, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨r, hr, rfl⟩)), hx⟩).symm) h7, ?_⟩
  -- The tables of constants: the same regions, readable, so the same bytes.
  obtain ⟨hdrop, hheld, hdis, hal⟩ := h8
  have hres : abi.reserved stack s' = abi.reserved stack s := by
    show (⟨s'.gpr .rsp, 8⟩ :: stackBelow (s'.gpr .rsp) stack : List Region) = _
    rw [hg]; rfl
  have hc : constRegsA cs s' = constRegsA cs s := by simp only [constRegsA, hsy]
  refine ⟨by rw [hrd, hc]; exact hdrop, ?_, by rw [hc, hwr, hres]; exact hdis, by rw [hc]; exact hal⟩
  show Abi.constsHeld s'.mem (fun name => s'.syms name) cs
  intro c hc' i hi
  rw [hsy, ← hheld c hc' i hi]
  have ht : (⟨s.syms c.1, 8 * c.2.length⟩ : Region) ∈ s.rd := by
    rw [← List.take_append_drop (s.rd.length - cs.length) s.rd, hdrop]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hc', rfl⟩)
  have hbd := (hdis _ (List.mem_map.mpr ⟨c, hc', rfl⟩)).1
  simp only at hbd
  have h8 : (⟨s.syms c.1, 8 * c.2.length⟩ : Region).Contains (s.syms c.1 + BitVec.ofNat 64 (8 * i)) 8 :=
    Offset.contains_base _ (by omega) (by omega)
  refine Mem.readW_congr fun j hj => hm _ ⟨_, List.mem_append_left _ ht, h8.byte ?_⟩
  have : j < 8 := hj
  rw [Mem.sub_ofNat_toNat _ (by omega)]
  exact this

/-- What is public of two states holds of the first and a state with the
second's registers, regions, MXCSR and bytes in the regions, if the leak
reads memory only within the buffers and the lists of slices. -/
theorem pub_agree (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hleak : Sig.LeakLocalLP abi.ptrBits sig pre leak)
    {s₁ s s' : State} (hs₁ : (sig.contract (abiC cs) pre post wa stack leak).pre s₁)
    (hs : (sig.contract (abiC cs) pre post wa stack leak).pre s) (hreg : s₁.rd ++ s₁.wr = s.rd ++ s.wr)
    (hg : s'.gpr = s.gpr) (hmx : s'.mxcsr = s.mxcsr) (hsy : s'.syms = s.syms)
    (hm : ∀ x, (∃ r ∈ s.rd ++ s.wr, r.Contains x 1) → s'.mem x = s.mem x)
    (hp : (sig.contract (abiC cs) pre post wa stack leak).pub s₁ s) :
    (sig.contract (abiC cs) pre post wa stack leak).pub s₁ s' := by
  have hall := allRegions_mem hk hs
  have hA := agree_allArgs hk hs hg hm
  have hlen := allArgs_length sig s hk
  have hLm : ∀ r ∈ Sig.lists 64 s.mem sig.params (allArgs sig s), ∀ x, r.Contains x 1 → s'.mem x = s.mem x :=
    fun r hr x hx => hm x ⟨r, hall (r, false) (by
      simp only [allRegions, bufRegions, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨r, hr, rfl⟩)), hx⟩
  rw [pubL_argsC hk] at hp ⊢
  rw [hA, hg, hmx]
  obtain ⟨⟨⟨hr, hl⟩, hpa, hd⟩, hcs⟩ := hp
  refine ⟨⟨⟨hr, ?_⟩, hpa, fun r hr' i hi => ?_⟩, fun c hc => by rw [hsy]; exact hcs c hc⟩
  · cases leak with
    | none => trivial
    | some f =>
      show Curry.apply _ f _ _ = Curry.apply _ f _ _
      rw [← hleak _ _ _ hlen ((pre_argsC hk).mp hs).2.2.2.2.2.2.1 (fun b hb x hx => (hm x ⟨b.1, hall b (by
          simp only [allRegions, bufRegions, List.mem_append]; exact .inl (.inl hb)), hx⟩).symm)
        (fun r hr x hx => (hLm r hr x hx).symm)]
      exact hl
  · rw [hd r hr' i hi]
    have hr₁ : (r, false) ∈ allRegions sig s₁ := by
      simp only [allRegions, bufRegions, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨r, Sig.descs_sub_lists 64 _ _ _ r hr', rfl⟩)
    have hin := allRegions_mem hk hs₁ _ hr₁
    rw [hreg] at hin
    exact (hm _ ⟨r, hin, Region.contains_ofNat r.base hi⟩).symm

end

/-! ## What two runs of the frame share -/

theorem sub_off_add (x sp : Addr) (off k : Nat) :
    x - (sp + BitVec.ofNat 64 (off + k)) = (x - (sp + BitVec.ofNat 64 off)) - BitVec.ofNat 64 k := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_sub]

/-- The wipe of zeros leaves zero in its `8 * w` bytes. -/
theorem wipeMem_zone (m : Mem) (sp : Addr) (off w : Nat) {x : Addr}
    (hx : (x - (sp + BitVec.ofNat 64 off)).toNat < 8 * w) : wipeMem m sp off 0 w x = 0 := by
  refine wipeMem_in m sp off w x ⟨(x - (sp + BitVec.ofNat 64 off)).toNat / 8, by omega_using [hx], ?_⟩
  simp only [Region.Contains]
  rw [sub_off_add, toNat_sub_ofNat (by omega_using [])]
  omega_using []

/-- Outside its `8 * w` bytes, the wipe leaves memory as it was. -/
theorem wipeMem_zone_out (m : Mem) (sp : Addr) (off : Nat) (v : BitVec 64) (w : Nat) {x : Addr}
    (hx : ¬ (x - (sp + BitVec.ofNat 64 off)).toNat < 8 * w) : wipeMem m sp off v w x = m x := by
  refine wipeMem_out m sp off v w x fun k hk hc => ?_
  simp only [Region.Contains] at hc
  rw [sub_off_add, toNat_sub_ofNat (by omega_using [hx, hk])] at hc
  omega_using [hx, hk, hc]

/-- The registers and state but the general-purpose registers, the flags,
the memory and the regions. -/
def restOf (p : State) :=
  (p.xmm, p.ymmHi, p.zmmHi, p.ymmH, p.zmmHiH, p.mxcsr, p.kreg)

theorem copiedState_rest (bytes : Nat) (u : State) : ∀ m, restOf (copiedState bytes u m) = restOf u
  | 0 => rfl
  | m + 1 => copiedState_rest bytes u m

theorem copiedState_unknowns (bytes : Nat) (u : State) : ∀ m, (copiedState bytes u m).unknowns = u.unknowns
  | 0 => rfl
  | m + 1 => copiedState_unknowns bytes u m

theorem narrowA_rest (sig : Sig) (b : Nat) (s : State) : restOf (narrowA cs sig b s) = restOf (saveIn0 [.rbp] s) :=
  copiedState_rest (b + 8) (argsIn b s) (nStack sig)

theorem narrowA_unknowns (sig : Sig) (b : Nat) (s : State) : (narrowA cs sig b s).unknowns = s.unknowns := by
  rw [← argsIn_unknowns b s]
  exact copiedState_unknowns (b + 8) (argsIn b s) (nStack sig)



theorem narrowA_flags (sig : Sig) (b : Nat) (s : State) :
    (narrowA cs sig b s).cf = some false ∧ (narrowA cs sig b s).zf = some true ∧
      (narrowA cs sig b s).sf = some false ∧ (narrowA cs sig b s).of = some false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem narrowA_gpr_eq {sig : Sig} {b : Nat} {s₁ s₂ : State} (hsp : s₁.gpr .rsp = s₂.gpr .rsp)
    (hg : ∀ q, q ≠ .rax → q ≠ .rsp → s₁.gpr q = s₂.gpr q) :
    (narrowA cs sig b s₁).gpr = (narrowA cs sig b s₂).gpr := by
  funext q
  by_cases h₁ : q = .rax
  · subst h₁
    show (zeroRax (argsCopied sig b s₁)).gpr .rax = (zeroRax (argsCopied sig b s₂)).gpr .rax
    rw [zeroRax_rax, zeroRax_rax]
  by_cases h₂ : q = .rsp
  · subst h₂; rw [narrowA_rsp, narrowA_rsp, hsp]
  rw [narrowA_gpr _ _ _ h₁ h₂, narrowA_gpr _ _ _ h₁ h₂]; exact hg q h₁ h₂

theorem argsEnd_rd (sig : Sig) (b : Nat) (s s₃ : State) : (argsEnd sig b s s₃).rd = s.rd := saveIn0_rd _ _
theorem argsEnd_wr (sig : Sig) (b : Nat) (s s₃ : State) : (argsEnd sig b s s₃).wr = s.wr := saveIn0_wr _ _

theorem argsEnd_rest (sig : Sig) (b : Nat) (s s₃ : State) : restOf (argsEnd sig b s s₃) = restOf s₃ := rfl

theorem argsEnd_flags (sig : Sig) (b : Nat) (s s₃ : State) :
    (argsEnd sig b s s₃).cf = some false ∧ (argsEnd sig b s s₃).zf = some true ∧
      (argsEnd sig b s s₃).sf = some false ∧ (argsEnd sig b s s₃).of = some false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem argsEnd_r11 (sig : Sig) (b : Nat) (s s₃ : State) : (argsEnd sig b s s₃).gpr .r11 = 0 := by
  simp [argsEnd, zeroR11, arithFlags, State.setFlags, State.setReg32, State.setReg]

theorem argsEnd_mem_eq (sig : Sig) (b : Nat) (s s₃ : State) :
    (argsEnd sig b s s₃).mem = lose (wipeMem s₃.mem (s₃.gpr .rsp) 8 0 (nStack sig))
      (s₃.gpr .rsp) b s₃.unknowns := by
  simp [argsEnd, zeroR11, arithFlags, popState, argsWiped, State.setFlags, State.setReg32, State.setReg,
    State.withRegions]

/-- The bytes of the caller's argument area that `c`'s regions do not
cover: those two runs may differ in. -/
def argsHole (cs : List (String × List (BitVec 64))) (sig : Sig) (b : Nat) (s : State) : List Addr :=
  ((List.range (8 * nStack sig)).map fun i => stackArgAddr s 0 + BitVec.ofNat 64 i).filter
    fun x => ((narrowA cs sig b s).rd ++ (narrowA cs sig b s).wr).all fun r => !decide ((x - r.base).toNat + 1 ≤ r.len)

theorem mem_argsHole {sig : Sig} {b : Nat} {s : State} (h8 : 8 * nStack sig < 2 ^ 64) {x : Addr} :
    x ∈ argsHole cs sig b s ↔ (⟨stackArgAddr s 0, 8 * nStack sig⟩ : Region).Contains x 1 ∧
      ∀ r ∈ (narrowA cs sig b s).rd ++ (narrowA cs sig b s).wr, ¬ r.Contains x 1 := by
  simp only [argsHole, List.mem_filter, List.mem_map, List.mem_range, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    exact ⟨Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi, h8]), h⟩
  · rintro ⟨hc, h⟩
    refine ⟨⟨(x - stackArgAddr s 0).toNat, by simp only [Region.Contains] at hc; omega_using [hc], ?_⟩, h⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
    exact BitVec.sub_add_cancel x _

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack b : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- The caller's argument area is the last readable region before the
tables of constants. -/
theorem rd_split (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa stack leak).pre s) :
    s.rd = (s.rd.take (s.rd.length - cs.length)).dropLast ++ [⟨stackArgAddr s 0, 8 * nStack sig⟩] ++
      s.rd.drop (s.rd.length - cs.length) := by
  rw [pre_argsC hk] at hs
  obtain ⟨-, hrd, -⟩ := hs
  have e := (List.take_append_drop (s.rd.length - cs.length) s.rd).symm
  rw [hrd, allRegions_eq hm, List.filter_append, List.map_append] at e ⊢
  simpa using e

theorem args_bound (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig) {s : State}
    (hs : (sig.contract (abiC cs) pre post wa stack leak).pre s) : 8 * nStack sig < 2 ^ 64 := by
  rw [pre_argsC hk] at hs
  have hn : nStack sig = (sig.words abi.ptrBits).length - 6 := rfl
  rcases hs.1.2 with h | h
  · omega_using [h, hm, hn]
  · omega_using [h, hm, hn]

/-- The code in the frame that saves `rbp` returns without secret residue
if `c` does. -/
theorem argsNoResidue {c : Prog isa} {rb : Nat} {P : State → Prop} {Q : State → State → Prop}
    (hPQ : ArgsOnly sig P Q)
    (h : Verified target c ((sig.contract (abiC cs) pre post wa stack leak).andPQ P Q))
    (hr : NoResidue c ((sig.contract (abiC cs) pre post wa stack leak).andPQ P Q) rb)
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig + 8 ≤ b ∧ b < 4096 ∧ b % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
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
    {rb' : Nat} (hpostOut : Scrub.PostOut ((sig.contract (abiC cs) pre post wa (stack + b + 8) leak).andPQ P Q) rb')
    (hleak : Sig.LeakLocalLP abi.ptrBits sig pre leak)
    (hsy : ∀ s₁ s₂, (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s₁ →
      (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s₂ →
      ((sig.contract (abiC cs) pre post wa (stack + b + 8) leak).andPQ P Q).pub s₁ s₂ →
      ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n) :
    NoResidue (argsFrame b (nStack sig) c) (argsKin ((sig.contract (abiC cs) pre post wa (stack + b + 8) leak).andPQ P Q)) rb := by
  intro u₁ u₂ t₁ t₂ r₁ r₂ _ _ hp ho hu e₁ e₂
  obtain ⟨s₁, s₂, rfl, rfl, ⟨h₁, hP₁⟩, ⟨h₂, hP₂⟩, hpq⟩ := hp
  have hp := hpq.1
  change (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s₁ at h₁
  change (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s₂ at h₂
  obtain ⟨t, s₃, f₁, x₁, -, -⟩ := argsCorrect hPQ h hk hm hb hsp hd hpre hpost hpostOut h₁ hP₁
  obtain ⟨t', s₃', f₂, x₂, -, -⟩ := argsCorrect hPQ h hk hm hb hsp hd hpre hpost hpostOut h₂ hP₂
  obtain rfl := (Exec.det e₁ x₁).2
  obtain rfl := (Exec.det e₂ x₂).2
  have hsafe := SpSafe.of_all hsp
  have hsb := argsRoom hk h₂
  have hlt := (s₂.gpr .rsp).isLt
  have hsp' : s₁.gpr .rsp = s₂.gpr .rsp := Scrub.contract_pub_rsp (ScrubAbi.abiC cs) hp
  obtain ⟨hrd, hwr, hg, -, -, -, -, -, hx, hy, hz, hyH, hzH, hmx, hkr, hmo⟩ := ho
  rw [saveIn0_rd, saveIn0_rd] at hrd
  rw [saveIn0_wr, saveIn0_wr] at hwr
  have hg' : ∀ q, q ≠ .rax → q ≠ .rsp → s₁.gpr q = s₂.gpr q := fun q q₁ q₂ => by
    have := hg q q₁
    rwa [saveIn0_gpr, saveIn0_gpr, saveIn_gpr _ q₂, saveIn_gpr _ q₂] at this
  have hrest : restOf (saveIn0 [.rbp] s₁) = restOf (saveIn0 [.rbp] s₂) := by
    simp only [restOf, hx, hy, hz, hyH, hzH, hmx, hkr]
  -- `c`'s runs, the second from its state with the hole overlaid.
  have p₁ := narrowA_pre hk hm hb.1 hb.2.1 hpre h₁
  have p₂ := narrowA_pre hk hm hb.1 hb.2.1 hpre h₂
  have q₁ := hPQ.1 _ _ (narrowA_same hk hb.1 hb.2.1 h₁) hP₁
  have q₂ := hPQ.1 _ _ (narrowA_same hk hb.1 hb.2.1 h₂) hP₂
  obtain ⟨_, _, g₁, ga₁, -⟩ := h.1 _ ⟨p₁, q₁⟩
  obtain ⟨_, rfl⟩ := Exec.det f₁ g₁
  obtain ⟨_, _, g₂, ga₂, -⟩ := h.1 _ ⟨p₂, q₂⟩
  obtain ⟨_, rfl⟩ := Exec.det f₂ g₂
  have hrsp₃ : s₃.gpr .rsp = s₂.gpr .rsp - BitVec.ofNat 64 (b + 8) := by
    rw [ga₁.1 .rsp (by simp [calleeSaved]), narrowA_rsp, hsp']
  have hrsp₃' : s₃'.gpr .rsp = s₂.gpr .rsp - BitVec.ofNat 64 (b + 8) := by
    rw [ga₂.1 .rsp (by simp [calleeSaved]), narrowA_rsp]
  have hcopy : argsCopy sig b s₁ = argsCopy sig b s₂ := by rw [argsCopy_eq, argsCopy_eq, hsp']
  have hH : (⟨stackArgAddr s₁ 0, 8 * nStack sig⟩ : Region) = ⟨stackArgAddr s₂ 0, 8 * nStack sig⟩ := by
    simp only [stackArgAddr, hsp']
  have hNrd : (narrowA cs sig b s₁).rd = (narrowA cs sig b s₂).rd := by rw [narrowA_rd, narrowA_rd, hrd, hcopy]
  have hNwr : (narrowA cs sig b s₁).wr = (narrowA cs sig b s₂).wr := by rw [narrowA_wr, narrowA_wr, hwr]
  have hNg := narrowA_gpr_eq (cs := cs) (sig := sig) (b := b) hsp' hg'
  have h8 := args_bound hk hm h₂
  have hxs : ∀ x, x ∈ argsHole cs sig b s₂ ↔ _ := fun x => mem_argsHole (cs := cs) (b := b) (s := s₂) (x := x) h8
  have hHin : (⟨stackArgAddr s₂ 0, 8 * nStack sig⟩ : Region) ∈ s₂.rd ++ s₂.wr := by
    rw [rd_split hk hm h₂]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  obtain ⟨-, hdis⟩ := Scrub.contract_pre_scrub (ScrubAbi.abiC cs) h₂
  have hHdis := (hdis _ hHin).2 (by omega_using [])
  let hv := (narrowA cs sig b s₁).mem
  have f₂' : Exec isa c ((narrowA cs sig b s₂).ovs (argsHole cs sig b s₂) hv) t' (s₃'.ovs (argsHole cs sig b s₂) hv) := by
    refine Exec.ovs f₂ hsafe (by omega_using [hd, hsb, hlt]) _ fun x hx => ⟨fun r hr y hy hy' => ?_, ?_⟩
    · rw [one_contains.mp hy'] at hy
      exact ((hxs x).mp hx).2 r hr hy
    · intro y hy hc
      obtain rfl := one_contains.mp hc
      refine hHdis y ?_ (((hxs y).mp hx).1)
      rw [narrowA_rsp, BitVec.sub_sub, ← BitVec.ofNat_add] at hy
      exact Offset.sub_below _ (a := b + 8 + c.x86_64Depth) (n := c.x86_64Depth) (b := stack + b + 8)
        (by omega_using [hd]) (by omega_using [hd]) y (by simp only [Region.Contains]; omega_using [hy])
  have hag : ∀ x, (∃ r ∈ (narrowA cs sig b s₂).rd ++ (narrowA cs sig b s₂).wr, r.Contains x 1) →
      ((narrowA cs sig b s₂).ovs (argsHole cs sig b s₂) hv).mem x = (narrowA cs sig b s₂).mem x := by
    rintro x ⟨r, hr, hc⟩
    rw [State.ovs_eq]
    exact ovsMem_out _ _ fun hx => ((hxs x).mp hx).2 r hr hc
  have p₂' := pre_agree (stack := stack) (post := post) (wa := wa) (leak := leak) hk hpre p₂
    (by rw [State.ovs_eq]) (by rw [State.ovs_eq]) (by rw [State.ovs_eq]) (by rw [State.ovs_eq]) hag
  have hS₂ : ArgsSame sig (narrowA cs sig b s₂) ((narrowA cs sig b s₂).ovs (argsHole cs sig b s₂) hv) := by
    refine ⟨by rw [State.ovs_eq], agree_allArgs hk p₂ (by rw [State.ovs_eq]) hag, fun r hr x hx => hag x ⟨r, ?_, hx⟩⟩
    exact allRegions_mem hk p₂ (r, false) (by
      simp only [allRegions, bufRegions, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨r, hr, rfl⟩))
  have pub' := pub_agree hk hleak p₁ p₂ (by rw [hNrd, hNwr]) (by rw [State.ovs_eq]) (by rw [State.ovs_eq])
    (by rw [State.ovs_eq]) hag (narrowA_pub hk hb.1 hb.2.1 h₁ h₂ hp hleak)
  have pubQ : ((sig.contract (abiC cs) pre post wa stack leak).andPQ P Q).pub (narrowA cs sig b s₁)
      ((narrowA cs sig b s₂).ovs (argsHole cs sig b s₂) hv) :=
    ⟨pub', hPQ.2 _ _ _ _ (narrowA_same hk hb.1 hb.2.1 h₁) ((narrowA_same hk hb.1 hb.2.1 h₂).trans hS₂) hpq.2⟩
  have hout : Outside 0 (narrowA cs sig b s₁) ((narrowA cs sig b s₂).ovs (argsHole cs sig b s₂) hv) := by
    rw [State.ovs_eq]
    obtain ⟨c₁, z₁, s₁f, o₁⟩ := narrowA_flags (cs := cs) sig b s₁
    obtain ⟨c₂, z₂, s₂f, o₂⟩ := narrowA_flags (cs := cs) sig b s₂
    have hR : restOf (narrowA cs sig b s₁) = restOf (narrowA cs sig b s₂) := by
      rw [narrowA_rest, narrowA_rest, hrest]
    simp only [restOf, Prod.mk.injEq] at hR
    obtain ⟨R₁, R₂, R₃, R₄, R₅, R₆, R₇⟩ := hR
    refine ⟨hNrd, hNwr, fun q _ => congrFun hNg q, by rw [hNg], c₁.trans c₂.symm, z₁.trans z₂.symm,
      s₁f.trans s₂f.symm, o₁.trans o₂.symm, R₁, R₂, R₃, R₄, R₅, R₆, R₇, fun x hx' => ?_⟩
    show (narrowA cs sig b s₁).mem x = ovsMem (argsHole cs sig b s₂) hv (narrowA cs sig b s₂).mem x
    by_cases hxx : x ∈ argsHole cs sig b s₂
    · rw [ovsMem_in _ _ hxx]
    rw [ovsMem_out _ _ hxx]
    have hnH : ¬ (⟨stackArgAddr s₂ 0, 8 * nStack sig⟩ : Region).Contains x 1 := fun hc =>
      hxx ((hxs x).mpr ⟨hc, fun r hr => hx' r (by rw [hNrd, hNwr]; exact hr)⟩)
    have hnC : ∀ r ∈ [argsCopy sig b s₁], ¬ r.Contains x 1 := fun r hr hc => by
      rw [List.mem_singleton] at hr; subst hr
      exact hx' _ (List.mem_append_left _ (by
        rw [narrowA_rd]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))) hc
    obtain ⟨-, F₁⟩ := narrowA_facts hk hb.1 hb.2.1 h₁
    obtain ⟨-, F₂⟩ := narrowA_facts hk hb.1 hb.2.1 h₂
    rw [F₁ x hnC, F₂ x (by rw [← hcopy]; exact hnC)]
    refine hmo x fun r hr hc => ?_
    rw [saveIn0_rd, saveIn0_wr] at hr
    rcases List.mem_append.mp hr with hr | hr
    · rw [rd_split hk hm h₁] at hr
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact hx' r (List.mem_append_left _ (by
            rw [narrowA_rd]; exact List.mem_append_left _ (List.mem_append_left _ hr))) hc
        · rw [List.mem_singleton] at hr; subst hr; rw [hH] at hc; exact hnH hc
      · exact hx' r (List.mem_append_left _ (by rw [narrowA_rd]; exact List.mem_append_right _ hr)) hc
    · exact hx' r (List.mem_append_right _ (by rw [narrowA_wr]; exact hr)) hc
  have hun : (narrowA cs sig b s₁).unknowns = ((narrowA cs sig b s₂).ovs (argsHole cs sig b s₂) hv).unknowns := by
    rw [State.ovs_eq]
    show (narrowA cs sig b s₁).unknowns = (narrowA cs sig b s₂).unknowns
    rw [narrowA_unknowns, narrowA_unknowns]
    rwa [saveIn0_unknowns, saveIn0_unknowns] at hu
  have q₂' := hPQ.1 _ _ hS₂ q₂
  obtain ⟨hO, -⟩ := hr _ _ _ _ _ _ ⟨p₁, q₁⟩ ⟨p₂', q₂'⟩ pubQ hout hun f₁ f₂'
  have hct := h.2.1 _ _ _ _ _ _ ⟨p₁, q₁⟩ ⟨p₂', q₂'⟩ pubQ f₁ f₂'
  obtain ⟨-, hU⟩ := Scrub.Exec.unknowns_agree f₁ [] [] f₂' hsafe (fun n hn => by
      rw [State.ovs_eq]
      show (narrowA cs sig b s₁).syms n = (narrowA cs sig b s₂).syms n
      rw [narrowA_syms, narrowA_syms]; exact hsy s₁ s₂ h₁ h₂ hpq n hn)
    (by rw [State.ovs_eq]; show (narrowA cs sig b s₁).gpr .rsp = (narrowA cs sig b s₂).gpr .rsp
        rw [narrowA_rsp, narrowA_rsp, hsp']) hun
    (by rw [List.append_nil, List.append_nil]; exact hct)
  rw [State.ovs_eq] at hU hO
  obtain ⟨-, -, hOg, hOa, -, -, -, -, O₁, O₂, O₃, O₄, O₅, O₆, O₇, hOm⟩ := hO
  obtain ⟨c₁, z₁, s₁f, o₁⟩ := argsEnd_flags sig b s₁ s₃
  obtain ⟨c₂, z₂, s₂f, o₂⟩ := argsEnd_flags sig b s₂ s₃'
  have hR₁ := argsEnd_rest sig b s₁ s₃
  have hR₂ := argsEnd_rest sig b s₂ s₃'
  simp only [restOf, Prod.mk.injEq] at hR₁ hR₂
  refine ⟨⟨by rw [argsEnd_rd, argsEnd_rd, hrd], by rw [argsEnd_wr, argsEnd_wr, hwr], fun q hq => ?_, ?_,
    c₁.trans c₂.symm, z₁.trans z₂.symm, s₁f.trans s₂f.symm, o₁.trans o₂.symm,
    by rw [hR₁.1, hR₂.1]; exact O₁, by rw [hR₁.2.1, hR₂.2.1]; exact O₂,
    by rw [hR₁.2.2.1, hR₂.2.2.1]; exact O₃, by rw [hR₁.2.2.2.1, hR₂.2.2.2.1]; exact O₄,
    by rw [hR₁.2.2.2.2.1, hR₂.2.2.2.2.1]; exact O₅, by rw [hR₁.2.2.2.2.2.1, hR₂.2.2.2.2.2.1]; exact O₆,
    by rw [hR₁.2.2.2.2.2.2, hR₂.2.2.2.2.2.2]; exact O₇, fun x hx' => ?_⟩, zeroR11_flags _⟩
  · by_cases q₁ : q = .rsp
    · subst q₁
      rw [argsEnd_rsp sig b s₁ (by rw [hrsp₃, hsp']), argsEnd_rsp sig b s₂ hrsp₃', hsp']
    by_cases q₂ : q = .r11
    · subst q₂; rw [argsEnd_r11, argsEnd_r11]
    rw [argsEnd_gpr sig b s₁ s₃ q₂ q₁, argsEnd_gpr sig b s₂ s₃' q₂ q₁]
    exact hOg q hq
  · rw [argsEnd_gpr sig b s₁ s₃ (by decide) (by decide), argsEnd_gpr sig b s₂ s₃' (by decide) (by decide)]
    exact hOa
  · rw [argsEnd_rd] at hx'
    rw [argsEnd_wr] at hx'
    rw [argsEnd_mem_eq, argsEnd_mem_eq, hrsp₃, hrsp₃']
    rw [show s₃.unknowns = s₃'.unknowns from hU]
    refine lose_congr _ _ _ ?_
    by_cases hzn : (x - (s₂.gpr .rsp - BitVec.ofNat 64 (b + 8) + BitVec.ofNat 64 8)).toNat < 8 * nStack sig
    · rw [wipeMem_zone _ _ _ _ hzn, wipeMem_zone _ _ _ _ hzn]
    rw [wipeMem_zone_out _ _ _ _ _ hzn, wipeMem_zone_out _ _ _ _ _ hzn]
    obtain ⟨rd₃, wr₃⟩ := Exec.rdwr f₁
    have hxn : x ∉ argsHole cs sig b s₂ := fun hxx =>
      hx' _ (by rw [hrd, hwr]; exact hHin) ((hxs x).mp hxx).1
    rw [hOm x fun r hr hc => ?_]
    · exact ovsMem_out _ _ hxn
    rw [rd₃, wr₃, narrowA_rd, narrowA_wr] at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact hx' r (List.mem_append_left _ (List.mem_of_mem_take (List.dropLast_subset _ hr))) hc
        · rw [List.mem_singleton] at hr; subst hr
          rw [hcopy, argsCopy_eq] at hc
          refine hzn ?_
          simp only [Region.Contains] at hc
          rw [sub_add_ofNat _ (by omega_using [] : 8 ≤ b + 8), show b + 8 - 8 = b by omega_using []]
          omega_using [hc]
      · exact hx' r (List.mem_append_left _ (List.mem_of_mem_drop hr)) hc
    · exact hx' r (List.mem_append_right _ hr) hc

end

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack b : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- `PostOut` of a contract holds of it with more required on entry. -/
theorem postOut_andPQ {k : Contract isa} {rb : Nat} {P : State → Prop} {Q : State → State → Prop}
    (h : Scrub.PostOut k rb) : Scrub.PostOut (k.andPQ P Q) rb :=
  fun s u u' hs hp => h s u u' hs.1 hp

/-- A function with stack arguments, `c`, in a frame that saves `rbp` and
copies its stack arguments below it (`withSaveArgs`), so that a walk of the
stack goes on to its caller wherever `c` and the functions it calls write
`rbp` (`TCB/Unwind.lean`). Its contract is `c`'s with the frames' `b + 8`
bytes more stack. The precondition, postcondition and leak read memory only
within the function's buffers and lists of slices (`hpre`, `hpost`,
`hleak`), and the postcondition the memory on return only within them
(`hpostOut`). `P` and `Q`, which a calling convention with tables of functions
adds (`contract_withTables`), are of the symbols, arguments and lists of
slices alone (`ArgsOnly`). -/
theorem VerifiedScrubbed.saveArgsPQC {c : Prog isa} {rb : Nat} {P : State → Prop} {Q : State → State → Prop}
    (hPQ : ArgsOnly sig P Q)
    (h : VerifiedScrubbed target c ((sig.contract (abiC cs) pre post wa stack leak).andPQ P Q) rb)
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig + 8 ≤ b ∧ b < 4096 ∧ b % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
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
    {rb' : Nat} (hpostOut : Scrub.PostOut ((sig.contract (abiC cs) pre post wa (stack + b + 8) leak).andPQ P Q) rb')
    (hleak : Sig.LeakLocalLP abi.ptrBits sig pre leak)
    (hsy : ∀ s₁ s₂, (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s₁ →
      (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s₂ →
      ((sig.contract (abiC cs) pre post wa (stack + b + 8) leak).andPQ P Q).pub s₁ s₂ →
      ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (hsat : ∃ s, ((sig.contract (abiC cs) pre post wa (stack + b + 8) leak).andPQ P Q).pre s)
    (hst : stack + b + 16 ≤ 2 ^ 64) :
    VerifiedScrubbed target (withSaveArgs b (nStack sig) c)
      ((sig.contract (abiC cs) pre post wa (stack + b + 8) leak).andPQ P Q) rb := by
  have hin : VerifiedScrubbed target (argsFrame b (nStack sig) c)
      (argsKin ((sig.contract (abiC cs) pre post wa (stack + b + 8) leak).andPQ P Q)) rb :=
    ⟨argsVerified hPQ h.verified hk hm hb hsp hd hpre hpost hpostOut hleak hsat,
      argsNoResidue hPQ h.verified h.noResidue hk hm hb hsp hd hpre hpost hpostOut hleak hsy,
      RetAbi.x86_64 _ _, Code.fpSafe_of_forall (fun _ => rfl) _⟩
  have hroom : ∀ s, ((sig.contract (abiC cs) pre post wa (stack + b + 8) leak).andPQ P Q).pre s →
      SaveRoom [.rbp] (stack + b) s := by
    intro s hs
    obtain ⟨hst', hdis⟩ := Scrub.contract_pre_scrub (ScrubAbi.abiC cs) hs.1
    refine ⟨?_, fun r hr => ⟨((hdis r hr).2 (by omega_using [])).symm, ((hdis r hr).1).symm⟩⟩
    rcases hst' with h0 | h0
    · omega_using [h0]
    · exact h0
  have hD : 8 * [Reg.rbp].length + (stack + b) + 8 ≤ 2 ^ 64 := by
    simp only [List.length_cons, List.length_nil]
    omega_using [hst]
  rw [withSaveArgs_eq]
  refine VerifiedScrubbed.withSave saveRegs_rbp hin (argsFrame_spSafe hsp) (argsFrame_depth hd) hD hroom
    (fun s hs => ⟨s, hs, rfl⟩) (fun s r hs hr hq => ?_) (fun s₁ s₂ h₁ h₂ hp => ?_)
    (fun s₁ s₂ h₁ h₂ hp n hn => hsy s₁ s₂ h₁.1 h₂.1 hp n (by rwa [argsFrame_inames] at hn)) hsat
  · have hq' := hq s rfl hs
    refine hpostOut s r (saveEnd [.rbp] s r) hs hq' (fun a ⟨q, hq₁, ha⟩ => ?_) ?_
    · have hns : ¬ (saveSlots [.rbp] s).Contains a 1 := slots_disjoint ((hroom s hs).2 q hq₁).1 a ha
      show lose (overlay (saveSlots [.rbp] s) (saveIn [.rbp] s).mem r.mem) (r.gpr .rsp) _ _ a = r.mem a
      simp only [lose, overlay, hns, ite_false]
      rw [hr]
      have : ¬ (a - (s.gpr .rsp - BitVec.ofNat 64 (8 * [Reg.rbp].length))).toNat < 8 * [Reg.rbp].length :=
        fun h' => hns (by simp only [saveSlots, Region.Contains]; omega_using [h'])
      simp only [this, ite_false]
    · have hx : (saveEnd [.rbp] s r).gpr .rax = r.gpr .rax :=
        (popRegs_eq _ [Reg.rbp].reverse).2.2.2 .rax (by decide) fun hm => saveRegs_rbp.rax (List.mem_reverse.mp hm)
      rw [hx]
  · exact ⟨Scrub.contract_pub_rsp (ScrubAbi.abiC cs) hp.1, s₁, s₂, rfl, rfl, h₁, h₂, hp⟩


/-- `VerifiedScrubbed.saveArgsPQC` of a contract that makes nothing more
public: a function with tables of constants (`abiC cs`) in the frame. -/
theorem VerifiedScrubbed.saveArgsC {c : Prog isa} {rb : Nat}
    (h : VerifiedScrubbed target c (sig.contract (abiC cs) pre post wa stack leak) rb)
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig + 8 ≤ b ∧ b < 4096 ∧ b % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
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
    {rb' : Nat} (hpostOut : Scrub.PostOut (sig.contract (abiC cs) pre post wa (stack + b + 8) leak) rb')
    (hleak : Sig.LeakLocalLP abi.ptrBits sig pre leak)
    (hsy : ∀ s₁ s₂, (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s₁ →
      (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s₂ →
      (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pub s₁ s₂ →
      ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (hsat : ∃ s, (sig.contract (abiC cs) pre post wa (stack + b + 8) leak).pre s)
    (hst : stack + b + 16 ≤ 2 ^ 64) :
    VerifiedScrubbed target (withSaveArgs b (nStack sig) c)
      (sig.contract (abiC cs) pre post wa (stack + b + 8) leak) rb := by
  rw [← Contract.andPub_true (sig.contract (abiC cs) pre post wa stack leak), ← Contract.andPQ_true] at h
  have r := VerifiedScrubbed.saveArgsPQC (SymsOnly.argsOnly (Q := fun _ _ => True) (fun _ _ _ _ _ _ _ => trivial) sig)
    h hk hm hb hsp hd hpre hpost (postOut_andPQ hpostOut) hleak
    (fun s₁ s₂ h₁ h₂ hp => hsy s₁ s₂ h₁ h₂ hp.1) (let ⟨s, hs⟩ := hsat; ⟨s, hs, trivial⟩) hst
  rwa [Contract.andPQ_true, Contract.andPub_true] at r

/-- `VerifiedScrubbed.saveArgsPQC` of a function with no tables of constants. -/
theorem VerifiedScrubbed.saveArgsPQ {c : Prog isa} {rb : Nat} {P : State → Prop} {Q : State → State → Prop}
    (hPQ : ArgsOnly sig P Q)
    (h : VerifiedScrubbed target c ((sig.contract abi pre post wa stack leak).andPQ P Q) rb)
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig + 8 ≤ b ∧ b < 4096 ∧ b % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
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
    {rb' : Nat} (hpostOut : Scrub.PostOut ((sig.contract abi pre post wa (stack + b + 8) leak).andPQ P Q) rb')
    (hleak : Sig.LeakLocalLP abi.ptrBits sig pre leak)
    (hsy : ∀ s₁ s₂, (sig.contract abi pre post wa (stack + b + 8) leak).pre s₁ →
      (sig.contract abi pre post wa (stack + b + 8) leak).pre s₂ →
      ((sig.contract abi pre post wa (stack + b + 8) leak).andPQ P Q).pub s₁ s₂ →
      ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (hsat : ∃ s, ((sig.contract abi pre post wa (stack + b + 8) leak).andPQ P Q).pre s)
    (hst : stack + b + 16 ≤ 2 ^ 64) :
    VerifiedScrubbed target (withSaveArgs b (nStack sig) c)
      ((sig.contract abi pre post wa (stack + b + 8) leak).andPQ P Q) rb := by
  have r := VerifiedScrubbed.saveArgsPQC (cs := []) hPQ (by simpa only [contract_abiC_nil] using h) hk hm hb hsp hd
    hpre hpost (by simpa only [contract_abiC_nil] using hpostOut) hleak
    (by simpa only [contract_abiC_nil] using hsy) (by simpa only [contract_abiC_nil] using hsat) hst
  simpa only [contract_abiC_nil] using r

/-- A function with stack arguments, `c`, in a frame that saves `rbp` and
copies its stack arguments below it (`withSaveArgs`), so that a walk of the
stack goes on to its caller wherever `c` and the functions it calls write
`rbp` (`TCB/Unwind.lean`). Its contract is `c`'s with the frames' `b + 8`
bytes more stack. The precondition, postcondition and leak read memory only
within the function's buffers and lists of slices (`hpre`, `hpost`,
`hleak`), and the postcondition the memory on return only within them
(`hpostOut`). -/
theorem VerifiedScrubbed.saveArgsQ {c : Prog isa} {rb : Nat} {Q : State → State → Prop} (hQ : SymsOnly Q)
    (h : VerifiedScrubbed target c ((sig.contract abi pre post wa stack leak).andPub Q) rb)
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig + 8 ≤ b ∧ b < 4096 ∧ b % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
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
    {rb' : Nat} (hpostOut : Scrub.PostOut (sig.contract abi pre post wa (stack + b + 8) leak) rb')
    (hleak : Sig.LeakLocalLP abi.ptrBits sig pre leak)
    (hsy : ∀ s₁ s₂, (sig.contract abi pre post wa (stack + b + 8) leak).pre s₁ →
      (sig.contract abi pre post wa (stack + b + 8) leak).pre s₂ →
      ((sig.contract abi pre post wa (stack + b + 8) leak).andPub Q).pub s₁ s₂ →
      ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + b + 8) leak).pre s)
    (hst : stack + b + 16 ≤ 2 ^ 64) :
    VerifiedScrubbed target (withSaveArgs b (nStack sig) c)
      ((sig.contract abi pre post wa (stack + b + 8) leak).andPub Q) rb := by
  rw [← Contract.andPQ_true] at h ⊢
  exact VerifiedScrubbed.saveArgsPQ (hQ.argsOnly sig) h hk hm hb hsp hd hpre hpost (postOut_andPQ hpostOut) hleak hsy
    (let ⟨s, hs⟩ := hsat; ⟨s, hs, trivial⟩) hst

/-- `VerifiedScrubbed.saveArgsQ` of a contract that makes nothing more public. -/
theorem VerifiedScrubbed.saveArgs {c : Prog isa} {rb : Nat}
    (h : VerifiedScrubbed target c (sig.contract abi pre post wa stack leak) rb)
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig + 8 ≤ b ∧ b < 4096 ∧ b % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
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
    {rb' : Nat} (hpostOut : Scrub.PostOut (sig.contract abi pre post wa (stack + b + 8) leak) rb')
    (hleak : Sig.LeakLocalLP abi.ptrBits sig pre leak)
    (hsy : ∀ s₁ s₂, (sig.contract abi pre post wa (stack + b + 8) leak).pre s₁ →
      (sig.contract abi pre post wa (stack + b + 8) leak).pre s₂ →
      (sig.contract abi pre post wa (stack + b + 8) leak).pub s₁ s₂ →
      ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + b + 8) leak).pre s)
    (hst : stack + b + 16 ≤ 2 ^ 64) :
    VerifiedScrubbed target (withSaveArgs b (nStack sig) c)
      (sig.contract abi pre post wa (stack + b + 8) leak) rb := by
  rw [← Contract.andPub_true (sig.contract abi pre post wa stack leak)] at h
  have r := VerifiedScrubbed.saveArgsQ (fun _ _ _ _ _ _ _ => trivial) h hk hm hb hsp hd hpre hpost hpostOut hleak
    (fun s₁ s₂ h₁ h₂ hp => hsy s₁ s₂ h₁ h₂ hp.1) hsat hst
  rwa [Contract.andPub_true] at r
end

end VG.X86_64
