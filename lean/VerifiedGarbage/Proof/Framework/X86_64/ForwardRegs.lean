module

public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
public import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
import VerifiedGarbage.Proof.Framework.X86_64.FrameAlloc
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.X86_64.CallFrame
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# A function of register arguments that calls its callees through slots (x86-64)

`Verified.forwardS` (`ForwardSlots.lean`) and `verifiedScrubbedSlotted`
(`SlotCalls.lean`) are about functions with at least six argument words, whose
stack arguments a caller copies. These are theirs for a function whose
arguments are all in registers: its caller (`forwardAt`) only stores the addresses of its callees (`Verified.forwardR`,
`verifiedScrubbedSlottedR`).
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.ForwardCall.X86_64 (forwardAt storeAddrs)

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack bytes j : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
  {fns : List String}

/-- The state of the call: after the frame's push and the stores. -/
def storedR (bytes j : Nat) (fns : List String) (s : State) : State := storedS (allocState bytes s) j fns

/-- The callee's entry, with the permissions of its contract and the slots
read only. -/
def entryR (bytes j : Nat) (fns : List String) (s : State) : State :=
  (storedR bytes j fns s).callEntry.withRegions (s.rd ++ [⟨s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * j), 8 * fns.length⟩]) s.wr

/-- What the callee's entry keeps of `s`, and what it holds. -/
structure EntryR (bytes j : Nat) (fns : List String) (s e : State) : Prop where
  rsp : e.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes - 8
  gpr : ∀ q, q ≠ .rax → q ≠ .rsp → e.gpr q = s.gpr q
  mxcsr : e.mxcsr = s.mxcsr
  syms : e.syms = s.syms
  mem : Frame [below (s.gpr .rsp) (bytes + 8)] s.mem e.mem
  slots : ∀ i (h : i < fns.length),
    e.mem.readW (s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * (j + i))) 64 = s.syms fns[i]

theorem entryR_ok (hb : 8 * (j + fns.length) ≤ bytes) (hb1 : bytes < 4096) (s : State) :
    EntryR bytes j fns s (entryR bytes j fns s) := by
  obtain ⟨fz, hz⟩ := storedS_mem (u := allocState bytes s) (j := j) (fns := fns) (by omega)
  simp only [allocState_rsp'] at fz hz
  have hF : s.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl
  have hW : ∀ d, s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 d =
      s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) + BitVec.ofNat 64 (8 + d) := fun d => by
    rw [← hF, BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 8 = (8 : BitVec 64) from rfl,
      BitVec.sub_add_cancel]
  have hm : (entryR bytes j fns s).mem = (storedR bytes j fns s).mem.writeW (s.gpr .rsp - BitVec.ofNat 64 bytes - 8)
      ((storedR bytes j fns s).unknowns 0) := by
    simp only [entryR, State.withRegions_mem, State.callEntry_mem, storedR, storedS_rsp, allocState_rsp']
  refine ⟨?_, fun q h₁ h₂ => ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · simp only [entryR, State.withRegions_gpr, State.callEntry_rsp, storedR, storedS_rsp, allocState_rsp']
  · simp only [entryR, State.withRegions_gpr, State.callEntry_gpr _ h₂, storedR, storedS_gpr _ h₁,
      allocState_gpr' _ _ h₂]
  · show (storedS (allocState bytes s) j fns).mxcsr = _
    rw [storedS_mxcsr]; rfl
  · show (storedS (allocState bytes s) j fns).syms = _
    rw [storedS_syms]; rfl
  · rw [hm]
    refine (Frame.sub fz fun r hr => ?_).writeW (List.mem_singleton_self _) _ ?_
    · rw [List.mem_singleton.mp hr]
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [hW]
      exact Offset.sub_base _ (by omega)
    · rw [hF]
      simpa using Offset.contains_base (s.gpr .rsp - BitVec.ofNat 64 (bytes + 8)) (d := 0) (n := 8) (k := bytes + 8)
        (by omega) (by omega)
  · rw [hm, Mem.readW_writeW_sep (fun x h₁ h₂ => ?_) (by decide)]
    · exact hz i hi
    · rw [hW] at h₁
      rw [hF] at h₂
      exact Offset.sep_base _ (n := 8) (e := 8 + 8 * (j + i)) (k := 8) (by omega) (by omega) x h₂ h₁

theorem EntryR.args {s e : State} (h : EntryR bytes j fns s e) (sig : Sig) : regArgs sig e = regArgs sig s :=
  List.map_congr_left fun q hq => by
    have hq' := List.mem_of_mem_take hq
    exact h.gpr q (by rintro rfl; simp [argRegs] at hq') (by rintro rfl; simp [argRegs] at hq')

variable {name : String} {body : Prog isa}

/-- What `forwardAt`'s caller gives: room for its frame, and buffers apart from
the stack. -/
theorem room (hk : (sig.words abi.ptrBits).length ≤ 6) (hl : Sig.noLists sig.params = true) {s : State}
    (hs : (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s) :
    stack + bytes + 8 ≤ (s.gpr .rsp).toNat ∧
      ∀ a ∈ Sig.bufs sig.params (regArgs sig s), (below (s.gpr .rsp) (stack + bytes + 8)).Disjoint a.1 := by
  obtain ⟨hw, -, -, -, hd, -, -⟩ := (pre_regs hk hl).mp hs
  refine ⟨by rcases hw with h | h <;> omega, fun a ha => hd _ ?_ a ha⟩
  rw [stackBelow_pos _ (by omega)]
  simp

/-- The bytes below the frame, and the frame, are in the stack the caller gives. -/
theorem sub_room {s : State} {n x : Nat} (hx : x + n ≤ stack + bytes + 8) (hr : stack + bytes + 8 ≤ (s.gpr .rsp).toNat) :
    Region.Sub (below (s.gpr .rsp - BitVec.ofNat 64 x) n) (below (s.gpr .rsp) (stack + bytes + 8)) := fun y hy =>
  below_sub (sp := s.gpr .rsp) (a := n + x) (b := stack + bytes + 8) (by omega)
    (by have := (s.gpr .rsp).isLt; omega) y (below_below _ x n y hy)

/-- The callee's contract with its slots, at its entry. -/
theorem entryR_pre (hk : (sig.words abi.ptrBits).length ≤ 6) (hl : Sig.noLists sig.params = true)
    (hb : 8 * (j + fns.length) ≤ bytes) (hb1 : bytes < 4096)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂) {s : State}
    (hs : (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s) :
    ((sig.contract abi pre post wa stack leak).withSlots j fns).pre (entryR bytes j fns s) := by
  have E := entryR_ok hb hb1 s
  obtain ⟨hr, hd⟩ := room hk hl hs
  obtain ⟨-, hrd, hwr, hpw, -, hfit, hp⟩ := (pre_regs hk hl).mp hs
  have hrsp := E.rsp
  have h8 : (entryR bytes j fns s).gpr .rsp + BitVec.ofNat 64 8 = s.gpr .rsp - BitVec.ofNat 64 bytes := by
    rw [hrsp, show BitVec.ofNat 64 8 = (8 : BitVec 64) from rfl, BitVec.sub_add_cancel]
  have hF : s.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl
  have hFn : (s.gpr .rsp - BitVec.ofNat 64 (bytes + 8)).toNat = (s.gpr .rsp).toNat - (bytes + 8) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    omega
  refine ⟨?_, (pre_regs hk hl).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show (s.rd ++ [_]).getLast? = some _
    rw [List.getLast?_concat, slotRegion, show 8 * (j + 1) = 8 + 8 * j by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, h8]
  · right
    show stack ≤ ((entryR bytes j fns s).gpr .rsp).toNat
    rw [hrsp, hF, hFn]; omega
  · show (s.rd ++ [_]).dropLast = _
    rw [List.dropLast_concat, show regArgs sig (dropSlot (entryR bytes j fns s)) = regArgs sig s from E.args sig]
    exact hrd
  · show s.wr = _
    rw [show regArgs sig (dropSlot (entryR bytes j fns s)) = regArgs sig s from E.args sig]
    exact hwr
  · rw [show regArgs sig (dropSlot (entryR bytes j fns s)) = regArgs sig s from E.args sig]
    exact hpw
  · rw [show regArgs sig (dropSlot (entryR bytes j fns s)) = regArgs sig s from E.args sig]
    intro r hr' a ha
    rw [dropSlot_gpr, hrsp] at hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · refine (hd a ha).sub_left fun y hy => sub_room (x := bytes) (n := 8) (by omega) hr y ?_
      exact hy
    · rcases Nat.eq_zero_or_pos stack with h0 | h0
      · subst h0; simp [stackBelow] at hr'
      · rw [stackBelow_pos _ h0, List.mem_singleton] at hr'
        subst hr'
        rw [hF]
        exact (hd a ha).sub_left (sub_room (x := bytes + 8) (by omega) hr)
  · rw [show regArgs sig (dropSlot (entryR bytes j fns s)) = regArgs sig s from E.args sig]
    exact hfit
  · rw [show regArgs sig (dropSlot (entryR bytes j fns s)) = regArgs sig s from E.args sig]
    refine hpre _ _ _ (regArgs_length sig s hk) (fun b hb' a ha => ?_) hp
    refine (E.mem a fun r hr' hc => ?_).symm
    rw [List.mem_singleton.mp hr'] at hc
    exact hd b hb' a (below_sub (by omega) (by have := (s.gpr .rsp).isLt; omega) a hc) ha
  · intro p hp'
    obtain ⟨⟨n, i⟩, hi, rfl⟩ := List.mem_map.mp hp'
    have hi' := List.mem_zipIdx hi
    have hlt : i < fns.length := by omega
    have hn : n = fns[i] := by simpa using hi'.2.2
    have ha : (entryR bytes j fns s).gpr .rsp + BitVec.ofInt 64 ((8 * (j + 1 + i) : Nat) : Int) =
        s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * (j + i)) := by
      rw [ofInt_natCast, show 8 * (j + 1 + i) = 8 + 8 * (j + i) by omega, BitVec.ofNat_add, ← BitVec.add_assoc, h8]
    refine ⟨?_, fun r hr' => ?_⟩
    · dsimp only
      rw [ha]
      have hin : InRegions ((entryR bytes j fns s).rd ++ (entryR bytes j fns s).wr)
          (s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * (j + i))) 8 :=
        ⟨⟨s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * j), 8 * fns.length⟩, List.mem_append_left _
          (List.mem_append_right _ (List.mem_singleton_self _)), by
          rw [show 8 * (j + i) = 8 * j + 8 * i by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
          exact Offset.contains_base _ (by omega) (by omega)⟩
      simp only [State.load64, hin, ite_true, E.slots i hlt, E.syms, hn]
    · dsimp only
      rw [ha]
      rw [show (entryR bytes j fns s).wr = s.wr from rfl, hwr] at hr'
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hr'
      refine (hd a (List.mem_filter.mp ha').1).sub_left fun y hy => ?_
      refine sub_room (x := 0) (n := bytes) (by omega) hr y ?_
      rw [show s.gpr .rsp - BitVec.ofNat 64 0 = s.gpr .rsp from BitVec.sub_zero _]
      exact Offset.sub_base _ (d := 8 * (j + i)) (n := 8) (k := bytes) (by omega) y hy

/-- The regions of the call. -/
theorem entryR_covers (hb : 8 * (j + fns.length) ≤ bytes) (hb1 : bytes < 4096) (s : State) :
    Covers ((s.rd ++ [⟨s.gpr .rsp - BitVec.ofNat 64 bytes + BitVec.ofNat 64 (8 * j), 8 * fns.length⟩]) ++ s.wr)
      ((storedR bytes j fns s).rd ++ (storedR bytes j fns s).wr) ∧ Covers s.wr (storedR bytes j fns s).wr := by
  have e₁ : (storedR bytes j fns s).rd = s.rd := by rw [storedR, storedS_rd]; rfl
  have e₂ : (storedR bytes j fns s).wr = ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr := by
    rw [storedR, storedS_wr]; rfl
  rw [e₁, e₂]
  refine ⟨Covers.append_left (Covers.append_left (Covers.of_mem fun r hr => List.mem_append_left _ hr) ?_)
    (Covers.of_mem fun r hr => List.mem_append_right _ (List.mem_cons_of_mem _ hr)),
    Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr⟩
  refine Covers.one ⟨⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩, List.mem_append_right _ (List.mem_cons_self ..), ?_⟩
  exact Offset.contains_base (s.gpr .rsp - BitVec.ofNat 64 bytes) (d := 8 * j) (n := 8 * fns.length) (k := bytes)
    (by omega) (by omega)

theorem dropSlot_entryR (s : State) : dropSlot (entryR bytes j fns s) =
    (storedR bytes j fns s).callEntry.withRegions s.rd s.wr := by
  simp only [dropSlot, entryR, State.withRegions_rd, List.dropLast_concat]
  rfl

theorem regArgs_dropR (s : State) : regArgs sig (dropSlot (entryR bytes j fns s)) =
    regArgs sig (entryR bytes j fns s) := rfl

/-- The public data of a contract whose arguments are all in registers. -/
private theorem pubL_regs {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {s₁ s₂ : State}
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hl : Sig.noLists sig.params = true) :
    (sig.contract abi pre post wa stack leak).pub s₁ s₂ ↔
      ((s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.mxcsr = s₂.mxcsr) ∧
        (∀ f, leak = some f → Curry.apply (sig.words abi.ptrBits) f (regArgs sig s₁) s₁.mem =
          Curry.apply (sig.words abi.ptrBits) f (regArgs sig s₂) s₂.mem)) ∧
      ∀ i, (sig.params.flatMap (·.2.pubs)).getD i false = true →
        ((regArgs sig s₁).getD i 0).setWidth (((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64) =
          ((regArgs sig s₂).getD i 0).setWidth (((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).getD i 64) := by
  have hk' : (sig.words 64).length ≤ argRegs.length := by
    have : (sig.words 64).length ≤ 6 := hk
    simpa [argRegs] using this
  have hD := fun vs => Sig.descs_of_noLists 64 sig.params vs hl
  cases leak with
  | none =>
    simp only [Sig.contract, abi, List.length_map, hk', ite_true, hD, List.not_mem_nil, false_implies,
      implies_true, and_true, reduceCtorEq]
    exact Iff.rfl
  | some f =>
    simp only [Sig.contract, abi, List.length_map, hk', ite_true, hD, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact and_congr (and_congr Iff.rfl ⟨fun h g hg => Option.some.inj hg ▸ h, fun h => h f rfl⟩) Iff.rfl

/-- The addresses `forwardAt` accesses, from `rsp = sp`, around its callee's `t`. -/
def fwdTraceR (bytes j : Nat) (fns : List String) (sp : Addr) (t : List Leak) : List Leak :=
  storeTrace (sp - BitVec.ofNat 64 bytes) j fns ++
    ([.addr (sp - BitVec.ofNat 64 bytes - 8)] ++ t ++ [.addr (sp - BitVec.ofNat 64 bytes - 8)])

open VG.Impl.ForwardCall.X86_64 in
/-- `forwardAt` writes `rsp` only in its frame and its call if its callee does
only in its frames. -/
theorem forwardAt_spSafe {bytes j : Nat} {fns : List String} {name : String} {body : Prog isa}
    (h : body.all (fun i => !isa.writesSp i) = true) :
    (forwardAt bytes j fns name body).all (fun i => !isa.writesSp i) = true := by
  have hs : ∀ j, (storeAddrs j fns).all (fun i => !isa.writesSp i) = true := by
    induction fns with
    | nil => intro j; rfl
    | cons n ns ih => intro j; simp only [storeAddrs, List.all_append, ih, Bool.and_true]; rfl
  simp only [forwardAt, Code.all, hs, h, Bool.and_true]
  rfl

open VG.Impl.ForwardCall.X86_64 in
/-- The blocks of `forwardAt` have no vector instruction and load no MXCSR. -/
theorem forwardAt_side {k bytes j : Nat} {fns : List String} {name : String} {c : Prog isa}
    (h : c.allInstrs (fun i => decide (i.vecLevelR ≤ k) && !loadsMxcsr i) = true) :
    (forwardAt bytes j fns name c).allInstrs (fun i => decide (i.vecLevelR ≤ k) && !loadsMxcsr i) = true := by
  have hs : ∀ j, (storeAddrs j fns).all (fun i => decide (i.vecLevelR ≤ k) && !loadsMxcsr i) = true := by
    induction fns with
    | nil => intro j; rfl
    | cons n ns ih =>
      intro j
      simp only [storeAddrs, List.all_append, ih, Bool.and_true]
      simp [storeAddr, Instr.vecLevelR, Instr.vecLevel, loadsMxcsr]
  rw [Code.allInstrs_eq] at h ⊢
  simp only [forwardAt, instrs, List.all_append, List.all_cons, List.all_nil, hs, h, Bool.and_true]
  simp [Instr.vecLevelR, Instr.vecLevel, loadsMxcsr]

/-- A run of the callee is a run of `forwardAt`. -/
theorem forwardR_run {name : String} {body : Prog isa} (hk : (sig.words abi.ptrBits).length ≤ 6)
    (hl : Sig.noLists sig.params = true)
    (hb : 8 * (j + fns.length) ≤ bytes ∧ 0 < bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 16 ≤ 2 ^ 64) (hsafe : SpSafe body) (hd : body.x86_64Depth ≤ stack) {s : State}
    (hs : (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s) {t : List Leak} {s₃ : State}
    (he : Exec isa body (entryR bytes j fns s) t s₃) (ha : abiPreserved (entryR bytes j fns s) s₃) :
    Exec isa (forwardAt bytes j fns name body) s (fwdTraceR bytes j fns (s.gpr .rsp) t) (fwdFinal bytes s s₃) ∧
      abiPreserved s (fwdFinal bytes s s₃) ∧
      (fwdFinal bytes s s₃).mem = lose s₃.mem (s.gpr .rsp - BitVec.ofNat 64 bytes) bytes s₃.unknowns ∧
      (fwdFinal bytes s s₃).gpr .rax = s₃.gpr .rax := by
  obtain ⟨hb, hb0, hb1, hb2⟩ := hb
  have E := entryR_ok hb hb1 s
  obtain ⟨hsb, hbd⟩ := room hk hl hs
  obtain ⟨-, -, hwr, -, hres, -, -⟩ := (pre_regs hk hl).mp hs
  have hF : s.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl
  let z := storedR bytes j fns s
  have hzrsp' : z.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes := by
    show (storedS (allocState bytes s) j fns).gpr .rsp = _
    rw [storedS_rsp, allocState_rsp']
  have hpush : isa.push (.subRsp bytes) s = some (allocState bytes s) := by
    simp only [isa, push, allocState]
    exact ite_eq_left ⟨hb0, hb1, hb2, by omega_using [hsb]⟩
  have hblock : execBlock isa (storeAddrs j fns) (allocState bytes s) =
      some (z, storeTrace (s.gpr .rsp - BitVec.ofNat 64 bytes) j fns) := by
    rw [storesS_run (fun i hi => ?_), allocState_rsp']
    · rfl
    · rw [allocState_rsp']
      exact ⟨_, List.mem_cons_self .., Offset.contains_base _ (by omega_using [hb, hi]) (by omega_using [hb, hb1, hi])⟩
  have hzrd : z.rd = s.rd := by show (storedS (allocState bytes s) j fns).rd = _; rw [storedS_rd]; rfl
  have hzwr : z.wr = ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr := by
    show (storedS (allocState bytes s) j fns).wr = _; rw [storedS_wr]; rfl
  obtain ⟨c₁, c₂⟩ := entryR_covers hb hb1 s
  have hw := Exec.widen he (rd := z.rd) (wr := z.wr) c₁ c₂
  rw [show (entryR bytes j fns s).withRegions z.rd z.wr = z.callEntry from rfl, hzrd, hzwr] at hw
  have hrsp₃ : s₃.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes - 8 :=
    (ha.1 .rsp (by simp [calleeSaved])).trans E.rsp
  have hzrsp : z.callEntry.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes - 8 := E.rsp
  have hret : isa.ret z.callEntry (s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)) =
      some ((s₃.withRegions s.rd (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)).setReg .rsp (s₃.gpr .rsp + 8)) := by
    simp only [isa, ret, State.withRegions_gpr, State.withRegions_mem]
    refine ite_eq_left ⟨by rw [hrsp₃, hzrsp], ?_⟩
    have := ha.2.1
    rw [hrsp₃]
    rw [E.rsp] at this
    rw [hzrsp]
    exact this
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
    rw [ite_eq_left ⟨hb0, hb1, hb2, h4, h5, h6⟩]
    simp only [fwdFinal, State.setReg, State.setFlags, State.withRegions, ite_true]
    rfl
  have hex : Exec isa (forwardAt bytes j fns name body) s _ _ :=
    Exec.frame hpush (Exec.seq (Exec.block hblock) (Exec.call (name := name) (call_callEntry z) hw hret)) hpop
  simp only [isa, addrs, List.map_nil, List.nil_append, List.append_nil,
    List.map_cons, State.withRegions_gpr, hrsp₃, hzrsp'] at hex
  have h8 : s₃.gpr .rsp + 8 = s.gpr .rsp - BitVec.ofNat 64 bytes := by
    rw [hrsp₃, BitVec.sub_add_cancel]
  refine ⟨?_, ⟨fun q hq => ?_, ?_, ?_⟩, by show lose _ (s₃.gpr .rsp + 8) _ _ = _; rw [h8], ?_⟩
  · simpa only [fwdTraceR, List.append_assoc] using hex
  · simp only [fwdFinal, State.setReg, State.setFlags, State.withRegions_gpr]
    by_cases hqs : q = .rsp
    · subst hqs; simp only [ite_true, hrsp₃]
      rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]
    · simp only [hqs, ite_false]
      have hqa : q ≠ .rax := fun h => by subst h; simp [calleeSaved] at hq
      rw [ha.1 q hq]
      exact E.gpr q hqa hqs
  · have hfs := Exec.stackFrame hsafe he (by omega_using [hd, hst])
    show (lose s₃.mem (s₃.gpr .rsp + 8) bytes s₃.unknowns).readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64
    have hR : ∀ {x k : Nat}, x ≤ stack + bytes + 8 → stack + bytes + 8 - x + k ≤ stack + bytes + 8 →
        (⟨s.gpr .rsp, 8⟩ : Region).Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 x, k⟩ := fun hx hk' =>
      (Offset.base_disjoint_below _ (n := stack + bytes + 8) (k := 8) (by omega_using [hst])).sub_right
        (Offset.sub_below _ hx hk')
    rw [(VG.X86_64.lose_frame _ _ _ _).readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [h8]
      exact hR (by omega_using []) (by omega_using [hb])) (by decide)]
    rw [hfs.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) ?_ (by decide)]
    · exact E.mem.readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hR (by omega_using []) (by omega_using [hb])) (by decide)
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · rw [show (entryR bytes j fns s).wr = s.wr from rfl, hwr] at hr
        obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hr
        exact hres _ (List.mem_cons_self ..) a (List.mem_filter.mp ha').1
      · simp only [List.mem_singleton] at hr; subst hr
        rw [E.rsp, hF]
        show (⟨s.gpr .rsp, 8⟩ : Region).Disjoint
          ⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) - BitVec.ofNat 64 body.x86_64Depth, body.x86_64Depth⟩
        rw [BitVec.sub_sub, ← BitVec.ofNat_add]
        exact hR (by omega_using [hd]) (by omega_using [hd])
  · show s₃.mxcsr.extractLsb' 6 10 = s.mxcsr.extractLsb' 6 10
    rw [ha.2.2, E.mxcsr]
  · simp [fwdFinal, State.setReg, State.setFlags]

/-- What the entry holds of a buffer is what the caller's memory does. -/
theorem entryR_buf (hk : (sig.words abi.ptrBits).length ≤ 6) (hl : Sig.noLists sig.params = true)
    (hb : 8 * (j + fns.length) ≤ bytes) (hb1 : bytes < 4096) {s : State}
    (hs : (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s) :
    ∀ b ∈ Sig.bufs sig.params (regArgs sig s), ∀ a, b.1.Contains a 1 → (entryR bytes j fns s).mem a = s.mem a := by
  intro b hb' a ha
  obtain ⟨hr, hd⟩ := room hk hl hs
  refine (entryR_ok hb hb1 s).mem a fun r hr' hc => ?_
  rw [List.mem_singleton.mp hr'] at hc
  exact hd b hb' a (below_sub (by omega) (by have := (s.gpr .rsp).isLt; omega) a hc) ha

/-- `Verified.forwardSP` for a function whose arguments are all in registers. -/
theorem Verified.forwardR {name x : String} {xs : List String} {body : Prog isa}
    (h : SlotVerified body (sig.contract abi pre post wa stack leak) j (x :: xs))
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hl : Sig.noLists sig.params = true)
    (hb : 8 * (j + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : body.all (fun i => !isa.writesSp i) = true) (hd : body.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s)
    (hleak : LeakLocalP pre leak) :
    Verified target (Impl.ForwardCall.X86_64.forwardAt bytes j (x :: xs) name body)
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8) leak) := by
  obtain ⟨hcor, hct⟩ := h
  have hsafe := SpSafe.of_all hsp
  obtain ⟨hb, hb1, hb2⟩ := hb
  have hb0 : 0 < bytes := by simp only [List.length_cons] at hb; omega_using [hb]
  have hpreF : ∀ s, (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8) leak).pre s ↔
      (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s := fun _ => Iff.rfl
  have hpostF : ∀ s s', (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8) leak).post s s' ↔
      (sig.contract abi pre post wa (stack + bytes + 8) leak).post s s' := fun _ _ => Iff.rfl
  have hrun : ∀ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s → ∃ t s₃,
      Exec isa body (entryR bytes j (x :: xs) s) t s₃ ∧
      ((sig.contract abi pre post wa stack leak).withSlots j (x :: xs)).post (entryR bytes j (x :: xs) s) s₃ ∧
      Exec isa (Impl.ForwardCall.X86_64.forwardAt bytes j (x :: xs) name body) s
        (fwdTraceR bytes j (x :: xs) (s.gpr .rsp) t) (fwdFinal bytes s s₃) ∧
      abiPreserved s (fwdFinal bytes s s₃) ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (fwdFinal bytes s s₃).mem ∧
      (fwdFinal bytes s s₃).gpr .rax = s₃.gpr .rax := by
    intro s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (entryR_pre hk hl hb hb1 hpre hs)
    obtain ⟨hex, ha', hm', hr⟩ := forwardR_run hk hl ⟨hb, hb0, hb1, hb2⟩ hst hsafe hd hs he ha
    exact ⟨t, s₃, he, hq, hex, ha', by rw [hm']; exact VG.X86_64.lose_frame _ _ _ _, hr⟩
  have hP : ∀ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s →
      Curry.apply (sig.words abi.ptrBits) pre (regArgs sig s) s.mem := fun s hs =>
    ((pre_regs hk hl).mp hs).2.2.2.2.2.2
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat.elim fun s hs => ⟨s, hs⟩⟩
  · rw [hpreF] at hs
    obtain ⟨t, s₃, -, hq, hex, ha, hmem, hrax⟩ := hrun s hs
    refine ⟨_, _, hex, ha, (hpostF _ _).mpr ?_⟩
    rw [post_regs hk]
    change (sig.contract abi pre post wa stack leak).post (dropSlot (entryR bytes j (x :: xs) s)) (dropSlot s₃) at hq
    rw [post_regs hk, regArgs_dropR, (entryR_ok hb hb1 s).args sig] at hq
    rw [hrax]
    have hl' := regArgs_length sig s hk
    have h₄ := hpost _ _ s.mem _ _ hl' (hP s hs) (entryR_buf hk hl hb hb1 hs) hq
    refine hpostOut _ _ _ _ _ hl' (hP s hs) (fun b hb' a ha' => ?_) h₄
    obtain ⟨hr, hd'⟩ := room hk hl hs
    refine (hmem a fun r' hr' hc => ?_).symm
    simp only [List.mem_singleton] at hr'; subst hr'
    exact hd' b hb' a (below_sub (a := bytes) (by omega_using []) (by have := (s.gpr .rsp).isLt; omega_using [this, hr]) a hc) ha'
  · rw [hpreF] at h₁ h₂
    obtain ⟨hp, hfn⟩ := pub_withFns.mp hp
    obtain ⟨u₁, r₁, f₁, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, x₂, -⟩ := hrun s₂ h₂
    have E₁ := entryR_ok hb hb1 s₁
    have E₂ := entryR_ok hb hb1 s₂
    obtain ⟨⟨⟨psp, pmx⟩, plk⟩, pargs⟩ := (pubL_regs hk hl).mp hp
    have hpS : ((sig.contract abi pre post wa stack leak).withSlots j (x :: xs)).pub
        (entryR bytes j (x :: xs) s₁) (entryR bytes j (x :: xs) s₂) := by
      refine ⟨(pubL_regs hk hl).mpr ⟨⟨⟨?_, ?_⟩, fun f hf => ?_⟩, ?_⟩, fun n hn => ?_⟩
      · rw [dropSlot_gpr, dropSlot_gpr, E₁.rsp, E₂.rsp, psp]
      · rw [dropSlot_mxcsr, dropSlot_mxcsr, E₁.mxcsr, E₂.mxcsr, pmx]
      · have L : ∀ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s →
            Curry.apply (sig.words abi.ptrBits) f (regArgs sig s) (entryR bytes j (x :: xs) s).mem =
              Curry.apply (sig.words abi.ptrBits) f (regArgs sig s) s.mem := fun s hs =>
          hleak f hf _ _ _ (regArgs_length sig s hk) (hP s hs) (entryR_buf hk hl hb hb1 hs)
            (fun r hr => by rw [Sig.lists_of_noLists _ _ _ _ hl] at hr; simp at hr)
        rw [regArgs_dropR, regArgs_dropR, E₁.args sig, E₂.args sig]
        exact (L s₁ h₁).trans ((plk f hf).trans (L s₂ h₂).symm)
      · rw [regArgs_dropR, regArgs_dropR, E₁.args sig, E₂.args sig]; exact pargs
      · rw [E₁.syms, E₂.syms]; exact hfn n hn
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, psp,
      hct _ _ _ _ _ _ (entryR_pre hk hl hb hb1 hpre h₁) (entryR_pre hk hl hb hb1 hpre h₂) hpS f₁ f₂]

/-- `K` on the states where `P` holds. -/
def _root_.VG.Contract.restrict (K : Contract isa) (P : State → Prop) : Contract isa :=
  { K with pre := fun s => K.pre s ∧ P s }

/-- `Verified.forwardR`, for a body verified (with the slots) on the states
where `Dist` holds of the functions' addresses, as it does of the states of
`K'`: a body that calls through selectors, whose candidates `K'` says are at
distinct addresses. -/
theorem Verified.forwardRSel {name x : String} {xs : List String} {body : Prog isa}
    {Dist : (String → BitVec 64) → Prop} {K' : Contract isa}
    (h : SlotVerified body ((sig.contract abi pre post wa stack leak).restrict fun s => Dist s.syms) j (x :: xs))
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hl : Sig.noLists sig.params = true)
    (hb : 8 * (j + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : body.all (fun i => !isa.writesSp i) = true) (hd : body.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hleak : LeakLocalP pre leak)
    (hK'pre : ∀ s, K'.pre s → (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s ∧ Dist s.syms)
    (hK'post : ∀ s s', (sig.contract abi pre post wa (stack + bytes + 8) leak).post s s' → K'.post s s')
    (hK'pub : ∀ s₁ s₂, K'.pub s₁ s₂ →
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8) leak).pub s₁ s₂)
    (hsat : ∃ s, K'.pre s) :
    Verified target (Impl.ForwardCall.X86_64.forwardAt bytes j (x :: xs) name body) K' := by
  obtain ⟨hcor, hct⟩ := h
  have hsafe := SpSafe.of_all hsp
  obtain ⟨hb, hb1, hb2⟩ := hb
  have hb0 : 0 < bytes := by simp only [List.length_cons] at hb; omega_using [hb]
  have hE : ∀ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s → Dist s.syms →
      (((sig.contract abi pre post wa stack leak).restrict fun s => Dist s.syms).withSlots j (x :: xs)).pre
        (entryR bytes j (x :: xs) s) := fun s hs hD => by
    obtain ⟨a, b, c⟩ := entryR_pre hk hl hb hb1 hpre hs
    exact ⟨a, ⟨b, by show Dist (dropSlot _).syms; rw [dropSlot_syms, (entryR_ok hb hb1 s).syms]; exact hD⟩, c⟩
  have hrun : ∀ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s → Dist s.syms → ∃ t s₃,
      Exec isa body (entryR bytes j (x :: xs) s) t s₃ ∧
      ((sig.contract abi pre post wa stack leak).withSlots j (x :: xs)).post (entryR bytes j (x :: xs) s) s₃ ∧
      Exec isa (Impl.ForwardCall.X86_64.forwardAt bytes j (x :: xs) name body) s
        (fwdTraceR bytes j (x :: xs) (s.gpr .rsp) t) (fwdFinal bytes s s₃) ∧
      abiPreserved s (fwdFinal bytes s s₃) ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (fwdFinal bytes s s₃).mem ∧
      (fwdFinal bytes s s₃).gpr .rax = s₃.gpr .rax := by
    intro s hs hD
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (hE s hs hD)
    obtain ⟨hex, ha', hm', hr⟩ := forwardR_run hk hl ⟨hb, hb0, hb1, hb2⟩ hst hsafe hd hs he ha
    exact ⟨t, s₃, he, hq, hex, ha', by rw [hm']; exact VG.X86_64.lose_frame _ _ _ _, hr⟩
  have hP : ∀ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s →
      Curry.apply (sig.words abi.ptrBits) pre (regArgs sig s) s.mem := fun s hs =>
    ((pre_regs hk hl).mp hs).2.2.2.2.2.2
  refine ⟨fun s hs' => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁' h₂' hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨hs, hD⟩ := hK'pre s hs'
    obtain ⟨t, s₃, -, hq, hex, ha, hmem, hrax⟩ := hrun s hs hD
    refine ⟨_, _, hex, ha, hK'post _ _ ?_⟩
    rw [post_regs hk]
    change (sig.contract abi pre post wa stack leak).post (dropSlot (entryR bytes j (x :: xs) s)) (dropSlot s₃) at hq
    rw [post_regs hk, regArgs_dropR, (entryR_ok hb hb1 s).args sig] at hq
    rw [hrax]
    have hl' := regArgs_length sig s hk
    have h₄ := hpost _ _ s.mem _ _ hl' (hP s hs) (entryR_buf hk hl hb hb1 hs) hq
    refine hpostOut _ _ _ _ _ hl' (hP s hs) (fun b hb' a ha' => ?_) h₄
    obtain ⟨hr, hd'⟩ := room hk hl hs
    refine (hmem a fun r' hr' hc => ?_).symm
    simp only [List.mem_singleton] at hr'; subst hr'
    exact hd' b hb' a (below_sub (a := bytes) (by omega_using []) (by have := (s.gpr .rsp).isLt; omega_using [this, hr]) a hc) ha'
  · obtain ⟨h₁, d₁⟩ := hK'pre s₁ h₁'
    obtain ⟨h₂, d₂⟩ := hK'pre s₂ h₂'
    obtain ⟨hp, hfn⟩ := pub_withFns.mp (hK'pub _ _ hp)
    obtain ⟨u₁, r₁, f₁, -, x₁, -⟩ := hrun s₁ h₁ d₁
    obtain ⟨u₂, r₂, f₂, -, x₂, -⟩ := hrun s₂ h₂ d₂
    have E₁ := entryR_ok hb hb1 s₁
    have E₂ := entryR_ok hb hb1 s₂
    obtain ⟨⟨⟨psp, pmx⟩, plk⟩, pargs⟩ := (pubL_regs hk hl).mp hp
    have hpS : ((sig.contract abi pre post wa stack leak).withSlots j (x :: xs)).pub
        (entryR bytes j (x :: xs) s₁) (entryR bytes j (x :: xs) s₂) := by
      refine ⟨(pubL_regs hk hl).mpr ⟨⟨⟨?_, ?_⟩, fun f hf => ?_⟩, ?_⟩, fun n hn => ?_⟩
      · rw [dropSlot_gpr, dropSlot_gpr, E₁.rsp, E₂.rsp, psp]
      · rw [dropSlot_mxcsr, dropSlot_mxcsr, E₁.mxcsr, E₂.mxcsr, pmx]
      · have L : ∀ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s →
            Curry.apply (sig.words abi.ptrBits) f (regArgs sig s) (entryR bytes j (x :: xs) s).mem =
              Curry.apply (sig.words abi.ptrBits) f (regArgs sig s) s.mem := fun s hs =>
          hleak f hf _ _ _ (regArgs_length sig s hk) (hP s hs) (entryR_buf hk hl hb hb1 hs)
            (fun r hr => by rw [Sig.lists_of_noLists _ _ _ _ hl] at hr; simp at hr)
        rw [regArgs_dropR, regArgs_dropR, E₁.args sig, E₂.args sig]
        exact (L s₁ h₁).trans ((plk f hf).trans (L s₂ h₂).symm)
      · rw [regArgs_dropR, regArgs_dropR, E₁.args sig, E₂.args sig]; exact pargs
      · rw [E₁.syms, E₂.syms]; exact hfn n hn
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, psp,
      hct _ _ _ _ _ _ (hE s₁ h₁ d₁) (hE s₂ h₂ d₂) hpS f₁ f₂]


open Scrub VG.Impl.Scrub.X86_64 in
/-- `verifiedScrubbedSlotted` for a function whose arguments are all in
registers. -/
theorem verifiedScrubbedSlottedR {name x : String} {xs : List String} {c c' : Prog isa} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hc : Slotted (slotOffs j (x :: xs)) 0 c c')
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hside : calleeSide c v.level stack = true)
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hln : Sig.noLists sig.params = true)
    (hb : 8 * (j + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s)
    (hleak : LeakLocalP pre leak)
    (hrb : sig.retBits 64 = rb := by rfl) (hl : litSide (stack + bytes + 8) rb = true := by decide) :
    VerifiedScrubbed target (scrubAll v rb (stack + bytes + 8) (Impl.ForwardCall.X86_64.forwardAt bytes j (x :: xs) name c'))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8) leak) rb := by
  subst hrb
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hside
  obtain ⟨⟨hd, hi⟩, hn⟩ := hside
  have hsp' : c'.all (fun i => !isa.writesSp i) = true := hc.all (fun _ => rfl) hsp
  have hslot : SlotVerified c' (sig.contract abi pre post wa stack leak) j (x :: xs) :=
    SlotVerified.of_slotted hc (SpSafe.of_all hsp) hn hd (by omega) h.1 h.2.1
      fun s₁ s₂ _ _ hp => ((pubL_regs hk hln).mp hp).1.1.1
  have hi' : c'.allInstrs (fun i => decide (i.vecLevelR ≤ v.level) && !loadsMxcsr i) = true :=
    hc.allInstrs (fun _ => by simp [Instr.vecLevelR, Instr.vecLevel, loadsMxcsr]) hi
  obtain ⟨hlv, hmx⟩ := allInstrs_level (Nat.le_refl _) (forwardAt_side (bytes := bytes) (j := j)
    (fns := x :: xs) (name := name) hi')
  refine verifiedScrubbedAllFns v (Verified.forwardR hslot hk hln hb hst hsp' (by rw [hc.depth]; exact hd) hpre hpost
    hpostOut hsat hleak)
    (PostOut.withFns (postOut_of_local_pre ScrubAbi.plain hpostOut)) (forwardAt_spSafe hsp') ?_ hlv (mxSame_of_noLoad hmx) ?_ rfl hl
  · simp only [forwardAt, Code.x86_64Depth, hc.depth, Instr.frameBytes]
    omega
  · intro n hn'
    have := hc.inames hn n (by simpa [forwardAt, UpperLock.inames] using hn')
    simpa [slotOffs, List.mem_map, Function.comp_def] using this

end

/-- A contract of register arguments' precondition, with less of the stack. -/
theorem _root_.VG.Sig.contract_pre_stackR {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {n n' : Nat} (hk : (sig.words abi.ptrBits).length ≤ 6) (hl : Sig.noLists sig.params = true) (hn : n ≤ n')
    {s : State} (h : (sig.contract abi pre post wa n' leak).pre s) : (sig.contract abi pre post wa n leak).pre s := by
  rw [pre_regs hk hl] at h ⊢
  obtain ⟨hs, hr, hw, hpw, hd, hb⟩ := h
  refine ⟨?_, hr, hw, hpw, ?_, hb⟩
  · right; rcases hs with hs | hs <;> omega
  · intro r hr a ha
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hd _ (List.mem_cons_self ..) a ha
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp [stackBelow] at hr
      · rw [stackBelow_pos _ h0, List.mem_singleton] at hr
        subst hr
        have hn0 : 0 < n' := by omega
        refine (hd (below (s.gpr .rsp) n') (List.mem_cons_of_mem _ (by rw [stackBelow_pos _ hn0]; simp)) a ha).sub_left
          (below_sub hn (by rcases hs with hs | hs <;> omega))

end VG.X86_64
