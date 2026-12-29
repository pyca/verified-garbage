module

public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Impl.Scrub.X86_64.Vclear
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFns
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardRegs
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardSlotsG
public import VerifiedGarbage.Proof.Framework.X86_64.GoForward
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
import VerifiedGarbage.Proof.Framework.X86_64.Call
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-!
# The cleanup with its vector registers cleared by a shared function (x86-64)

`Verified.scrubM` for `scrubWithCall`, whose cleanup clears the vector
registers by a call (`vclear`) rather than in its own code: the call stores
its return address 8 bytes below the stack pointer, in the stack the cleanup
wipes, and takes one of the state's unknowns for it, which two runs that
end with the same unknowns take alike. So the cleanup runs as `scrubTail`
from that state (`tail_runCall`), and what `Verified.scrubM` proves of
`scrubWith` holds of it. The functions with a cleanup `scrubAll` that the
framework proves (`verifiedScrubbedAllA`, `goVerifiedScrubbedSlottedR`,
`goVerifiedScrubbedSlottedG`) are proven so with `scrubAllCall`
(`verifiedScrubbedAllACall`, `goVerifiedScrubbedSlottedRCall`,
`goVerifiedScrubbedSlottedGCall`), from the same conditions.

What these proofs need of the cleanup is `TailRun` (`Verified.scrubTl`), and
what its users need is `Scrubber` (`Scrubber.goSlottedR`,
`Scrubber.goSlottedG`), so that a cleanup shared in another way
(`ScrubClearAll.lean`) proves only those.
-/

@[expose] public section

open VG.Impl.Scrub.X86_64

namespace VG.X86_64.Scrub

open VG.X86_64 VG.X86_64.Residue

/-- The state the cleanup leaves does not depend on the memory and the
unknowns of the state it starts from, which it replaces. -/
theorem finState_over (v : VecLevel) (rb : Nat) (xs : List XReg) (ps gs : List Reg) (m' : Mem)
    (U' : Nat → BitVec 64) (u : State) (f : VecLevel) (M : Mem) (U : Nat → BitVec 64) :
    finState v rb xs ps gs m' U' { u with mem := M, unknowns := U } f = finState v rb xs ps gs m' U' u f := by
  cases v <;> (unfold finState clearedP; split <;> rfl)

theorem writeW_congr8 {m₁ m₂ : Mem} (q : Addr) (w : BitVec 64) (x : Addr) (h : m₁ x = m₂ x) :
    m₁.writeW q w x = m₂.writeW q w x := by
  simp only [Mem.writeW, Mem.write]
  split
  · rfl
  · exact h

theorem writeW_out8 {m : Mem} {q : Addr} (w : BitVec 64) {x : Addr} (h : ¬ (x - q).toNat < 8) :
    m.writeW q w x = m x := by
  simp only [Mem.writeW, Mem.write, Nat.reduceDiv, h, ite_false]

/-- The return address of a call from `p` is in the `n ≥ 8` bytes below `p`. -/
theorem ret_not_out {p x : Addr} {n : Nat} (h8 : 8 ≤ n) (hn : n < 2 ^ 64)
    (hx : ¬ (⟨p - BitVec.ofNat 64 n, n⟩ : Region).Contains x 1) : ¬ (x - (p - 8)).toNat < 8 := by
  intro h
  refine hx (below_sub h8 hn x ?_)
  show (x - (p - BitVec.ofNat 64 8)).toNat + 1 ≤ 8
  exact h

/-- `scrubTailCall` runs as `scrubTail` from the state its call leaves: the
return address stored 8 bytes below the stack pointer, and one unknown
taken for it. -/
theorem tail_runCall (v : VecLevel) (rb : Nat) {ps gs : List Reg} {ks : List Nat} (cs : List Nat)
    {f : VecLevel} {lm : Nat} (ht : TailOk rb xregs ps gs ks) (u : State)
    (hv : ∀ b ∈ cs, 0 < b ∧ b < 4096 ∧ b % 8 = 0) (hs : cs.sum ≤ (u.gpr .rsp).toNat)
    (hev : EvexOk f ks cs (u.gpr .rsp)) :
    ∃ m', Exec isa (scrubTailCall v rb ps gs ks cs f (lm := lm)) u
        ([.addr (u.gpr .rsp - 8), .addr (u.gpr .rsp - 8)] ++ tailTr v gs ks cs (u.gpr .rsp) f (lm := lm))
        (finState v rb xregs ps gs m' (fun n => u.unknowns (n + wipeK cs + mxK f + 1)) u f) ∧
      ∀ x, m' x = tailMem f ks cs (u.gpr .rsp) (fun n => u.unknowns (n + 1))
        (u.mem.writeW (u.gpr .rsp - 8) (u.unknowns 0)) x := by
  let uC : State := { u with
    mem := u.mem.writeW (u.gpr .rsp - 8) (u.unknowns 0), unknowns := fun n => u.unknowns (n + 1) }
  obtain ⟨m', e, hm⟩ := tail_run (lm := lm) v rb cs ht uC hv hs hev
  refine ⟨m', ?_, hm⟩
  have e' : Exec isa (scrubTail v rb xregs ps gs ks cs f (lm := lm)) uC
      (tailTr v gs ks cs (u.gpr .rsp) f (lm := lm))
      (finState v rb xregs ps gs m' (fun n => u.unknowns (n + wipeK cs + mxK f + 1)) uC f) := e
  rw [finState_over] at e'
  have h₁ : execBlock isa (xregs.map (zeroX v) ++ clearHigh v ++ ps.map zeroR) uC =
      some (clearedP ps (clearedH v (clearedV v xregs uC)), []) := by
    rw [execBlock_append, execBlock_append, execBlock_vecs]
    simp only [Option.bind_some]
    rw [execBlock_high]
    simp only [Option.bind_some, Option.map_some]
    rw [execBlock_gprsP]
    rfl
  -- The call's run.
  have hB : execBlock isa (xregs.map (zeroX v) ++ clearHigh v) u.callEntry =
      some (clearedH v (clearedV v xregs u.callEntry), []) := by
    rw [execBlock_append, execBlock_vecs]
    simp only [Option.bind_some]
    rw [execBlock_high]
    rfl
  have hg : (clearedH v (clearedV v xregs u.callEntry)).gpr = u.callEntry.gpr := by cases v <;> rfl
  have hmm : (clearedH v (clearedV v xregs u.callEntry)).mem = u.callEntry.mem := by cases v <;> rfl
  have hr : isa.ret u.callEntry (clearedH v (clearedV v xregs u.callEntry)) =
      some (clearedH v (clearedV v xregs uC)) := by
    show ret _ _ = _
    unfold ret
    rw [hg, hmm]
    simp only [and_self, ↓reduceIte]
    have hgpr : (fun r' => if r' = Reg.rsp then u.callEntry.gpr Reg.rsp + 8 else u.callEntry.gpr r') = u.gpr := by
      funext r'
      by_cases h : r' = Reg.rsp
      · subst h; simp only [State.callEntry_rsp, ↓reduceIte, BitVec.sub_add_cancel]
      · simp only [h, ite_false, State.callEntry_gpr _ h]
    have hx : (clearedH v (clearedV v xregs u.callEntry)).setReg Reg.rsp (u.callEntry.gpr Reg.rsp + 8) =
        clearedH v (clearedV v xregs { u.callEntry with
          gpr := (fun r' => if r' = Reg.rsp then u.callEntry.gpr Reg.rsp + 8 else u.callEntry.gpr r') }) := by
      cases v <;> rfl
    rw [hx, hgpr]
    rfl
  have ec : Exec isa (vclear v) u ((isa.callAddrs u).map .addr ++ [] ++
      (isa.retAddrs (clearedH v (clearedV v xregs u.callEntry))).map .addr) (clearedH v (clearedV v xregs uC)) :=
    .call (call_callEntry u) (.block hB) hr
  have htr : (isa.callAddrs u).map Leak.addr ++ [] ++
      (isa.retAddrs (clearedH v (clearedV v xregs u.callEntry))).map Leak.addr =
      [.addr (u.gpr .rsp - 8), .addr (u.gpr .rsp - 8)] := by
    show [Leak.addr (u.gpr .rsp - 8)] ++ [] ++ [Leak.addr ((clearedH v (clearedV v xregs u.callEntry)).gpr .rsp)] = _
    rw [hg, State.callEntry_rsp]
    rfl
  rw [htr] at ec
  generalize tailTr v gs ks cs (u.gpr .rsp) f (lm := lm) = T at e' ⊢
  generalize finState v rb xregs ps gs m' (fun n => u.unknowns (n + wipeK cs + mxK f + 1)) u f = S at e' ⊢
  unfold scrubTail at e'
  cases e' with
  | seq a b =>
    cases a with
    | block ha =>
      rw [h₁] at ha
      cases ha
      have e₂ := Exec.seq (Exec.seq ec (.block (execBlock_gprsP ps _))) b
      unfold scrubTailCall
      simpa only [List.append_nil, List.nil_append, List.cons_append] using e₂
/-- What the cleanup `tl` does from any state with `n` bytes of stack: it
leaves what `scrubTail` does with every vector register cleared, with a trace
`T` of the stack pointer, the unknowns `N` of those before, and the memory `M`,
which differs from the memory before only in the `n` bytes below the stack
pointer, and in them does not depend on the bytes in `Cov`. -/
structure TailRun (tl : Prog isa) (v f : VecLevel) (rb : Nat) (ps gs : List Reg) (n : Nat) (T : Addr → List Leak)
    (N : (Nat → BitVec 64) → Nat → BitVec 64) (Cov : Addr → Addr → Prop)
    (M : Addr → (Nat → BitVec 64) → Mem → Mem) : Prop where
  run : ∀ u : State, n ≤ (u.gpr .rsp).toNat →
    ∃ m', Exec isa tl u (T (u.gpr .rsp)) (finState v rb xregs ps gs m' (N u.unknowns) u f) ∧
      ∀ x, m' x = M (u.gpr .rsp) u.unknowns u.mem x
  frame : ∀ (p : Addr) (U : Nat → BitVec 64) (m : Mem) (x : Addr), n ≤ p.toNat →
    ¬ (⟨p - BitVec.ofNat 64 n, n⟩ : Region).Contains x 1 → M p U m x = m x
  congr : ∀ (p : Addr) (U : Nat → BitVec 64) (m₁ m₂ : Mem) (x : Addr),
    (⟨p - BitVec.ofNat 64 n, n⟩ : Region).Contains x 1 → (¬ Cov p x → m₁ x = m₂ x) → M p U m₁ x = M p U m₂ x

/-- `scrubTailCall`'s `TailRun`. -/
theorem tailRunCall (v : VecLevel) (rb : Nat) {f : VecLevel} {lm n : Nat} {ps gs : List Reg} {ks cs : List Nat}
    (hcs : cs.sum = n) (hst : n + 8 < 2 ^ 64) (h8 : 8 ≤ n) (hv : ∀ b ∈ cs, 0 < b ∧ b < 4096 ∧ b % 8 = 0)
    (ht : TailOk rb xregs ps gs ks) (hev : ∀ p : Addr, cs.sum ≤ p.toNat → EvexOk f ks cs p) :
    TailRun (scrubTailCall v rb ps gs ks cs f (lm := lm)) v f rb ps gs n
      (fun p => [.addr (p - 8), .addr (p - 8)] ++ tailTr v gs ks cs p f (lm := lm))
      (fun U k => U (k + wipeK cs + mxK f + 1)) (WCov ks cs)
      (fun p U m => tailMem f ks cs p (fun k => U (k + 1)) (m.writeW (p - 8) (U 0))) where
  run u hl := tail_runCall v rb cs ht u hv (hcs ▸ hl) (hev _ (hcs ▸ hl))
  frame p U m x hl h := (tailMem_frame f ks cs p _ _ (fun h' => (hev _ (hcs ▸ hl) h').2.1) x fun r hr' => by
      simp only [List.mem_singleton] at hr'; subst hr'; rw [hcs]; exact h).trans
    (writeW_out8 _ (ret_not_out h8 (by omega_using [hst]) h))
  congr p U m₁ m₂ x _ h := tailMem_congr _ _ _ _ _ x fun hw => writeW_congr8 _ _ x (h hw)

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

/-- `Verified.scrubM` for a cleanup `tl` that calls functions (`TailRun`). -/
theorem Verified.scrubTl {c tl : Prog isa} {v f : VecLevel} {ps gs : List Reg} {ks : List Nat}
    {T : Addr → List Leak} {N : (Nat → BitVec 64) → Nat → BitVec 64} {Cov : Addr → Addr → Prop}
    {M : Addr → (Nat → BitVec 64) → Mem → Mem}
    (hA : ScrubAbiCore A)
    (h : Verified target c (sig.contract A pre post wa stack leak))
    (hsp : SpSafe c) (hd : c.x86_64Depth ≤ stack) (hst : stack + 8 < 2 ^ 64)
    (hlv : ∀ i ∈ instrs c, i.vecLevelR ≤ v.level)
    (hmx : f ≠ .evex → MxSame c)
    (hrb : sig.retBits A.ptrBits ≤ 32 ∨ sig.retBits A.ptrBits = 64)
    (hpost : ∀ s u u', (sig.contract A pre post wa stack leak).pre s →
      (sig.contract A pre post wa stack leak).post s u →
      (∀ x, (∃ r ∈ s.rd ++ s.wr, r.Contains x 1) → u'.mem x = u.mem x) →
      (u'.gpr .rax).setWidth (sig.retBits A.ptrBits) = (u.gpr .rax).setWidth (sig.retBits A.ptrBits) →
      (sig.contract A pre post wa stack leak).post s u')
    (hres : ∀ s₁ s₂ t₁ t₂ u₁ u₂, (sig.contract A pre post wa stack leak).pre s₁ →
      (sig.contract A pre post wa stack leak).pre s₂ → (sig.contract A pre post wa stack leak).pub s₁ s₂ →
      Outside 0 s₁ s₂ → s₁.unknowns = s₂.unknowns →
      (∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n) → Exec isa c s₁ t₁ u₁ → Exec isa c s₂ t₂ u₂ →
      ∀ x, (⟨s₁.gpr .rsp - BitVec.ofNat 64 stack, stack⟩ : Region).Contains x 1 →
        ¬ Cov (s₁.gpr .rsp) x → u₁.mem x = u₂.mem x)
    (hT : TailRun tl v f (sig.retBits A.ptrBits) ps gs stack T N Cov M)
    (ht : TailOk (sig.retBits A.ptrBits) xregs ps gs ks)
    (hgk : ∀ r ∈ scratchRegs, r ∉ gs → r ∉ ps → ∀ i ∈ instrs c, Taint.clobbers i r = false) :
    Verified target (.seq c tl) (sig.contract A pre post wa stack leak) ∧
      ((∀ s₁ s₂, (sig.contract A pre post wa stack leak).pub s₁ s₂ → ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n) →
        NoResidueBut (Impl.Scrub.X86_64.kRegsOf c) (.seq c tl)
        (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits)) := by
  have hxs : (∀ x, x ∈ xregs) ∨ ∀ i ∈ instrs c, writesVec i = false := .inl mem_xregs
  have hxe : v = .evex → ∀ x, x ∈ xregs := fun _ => mem_xregs
  have hnps : ∀ r, r ∉ scratchRegs → r ∉ ps := fun r h h' => h (ht.psOk r h')
  have hngs : ∀ r, r ∉ scratchRegs → r ∉ gs := fun r h h' => h (ht.gsOk r h')
  obtain ⟨hcor, hct, hsat⟩ := h
  -- What a run of `c`, then of the clearing, gives.
  have run : ∀ s t u, (sig.contract A pre post wa stack leak).pre s → Exec isa c s t u →
      abiPreserved s u ∧ (sig.contract A pre post wa stack leak).post s u ∧
      u.gpr .rsp = s.gpr .rsp ∧ stack ≤ (u.gpr .rsp).toNat := by
    intro s t u hs he
    obtain ⟨t', u', he', ha, hp⟩ := hcor s hs
    obtain ⟨-, rfl⟩ := Exec.det he he'
    have hr : u.gpr .rsp = s.gpr .rsp := ha.1 .rsp (by decide)
    refine ⟨ha, hp, hr, ?_⟩
    rcases (contract_pre_scrub hA hs).1 with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · rw [hr]; exact h0
  -- The clearing's run.
  have tail : ∀ s t u s' t', (sig.contract A pre post wa stack leak).pre s → Exec isa c s t u →
      Exec isa tl u t' s' →
      ∃ m', t' = T (s.gpr .rsp) ∧
        s' = finState v (sig.retBits A.ptrBits) xregs ps gs m' (N u.unknowns) u f ∧
        (∀ x, ¬ (⟨s.gpr .rsp - BitVec.ofNat 64 stack, stack⟩ : Region).Contains x 1 → m' x = u.mem x) ∧
        (∀ x, m' x = M (s.gpr .rsp) u.unknowns u.mem x) := by
    intro s t u s' t' hs he het
    obtain ⟨-, -, hr, hl⟩ := run s t u hs he
    obtain ⟨m', e, hm⟩ := hT.run u hl
    obtain ⟨rfl, rfl⟩ := Exec.det het e
    rw [hr] at hm
    have ho : ∀ x, ¬ (⟨s.gpr .rsp - BitVec.ofNat 64 stack, stack⟩ : Region).Contains x 1 → m' x = u.mem x :=
      fun x h => (hm x).trans (hT.frame _ _ _ x (hr ▸ hl) h)
    exact ⟨m', by rw [hr], rfl, ho, hm⟩
  -- Buffers are not in the stack the clearing wipes.
  have outB : ∀ s, (sig.contract A pre post wa stack leak).pre s → ∀ x,
      (∃ r ∈ s.rd ++ s.wr, r.Contains x 1) →
        ¬ (⟨s.gpr .rsp - BitVec.ofNat 64 stack, stack⟩ : Region).Contains x 1 := by
    intro s hs x ⟨r, hr, hx⟩ hb
    by_cases h0 : stack = 0
    · subst h0; simp [Region.Contains] at hb
    · exact ((contract_pre_scrub hA hs).2 r hr).2 h0 x hb hx
  refine ⟨⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩,
    fun hsy s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hun e₁ e₂ => ?_⟩
  · -- Correctness.
    obtain ⟨t, u, he, -⟩ := hcor s hs
    obtain ⟨ha, hq, hr, hl⟩ := run s t u hs he
    obtain ⟨m', et, hm⟩ := hT.run u hl
    rw [hr] at hm
    have hmo : ∀ x, ¬ (⟨s.gpr .rsp - BitVec.ofNat 64 stack, stack⟩ : Region).Contains x 1 → m' x = u.mem x :=
      fun x h => (hm x).trans (hT.frame _ _ _ x (hr ▸ hl) h)
    refine ⟨_, _, .seq he et, ⟨fun r hr' => ?_, ?_, ?_⟩, ?_⟩
    · have h1 : r ∉ scratchRegs := by revert hr'; revert r; decide
      have h2 : r ≠ .rax := by
        have : ∀ r ∈ calleeSaved, r ≠ Reg.rax := by decide
        exact this r hr'
      rw [finState_gpr (hnps r h1) (hngs r h1) h2]
      exact ha.1 r hr'
    · rw [← ha.2.1]
      apply Mem.readW_congr
      intro i hi
      rw [finState_other.1]
      exact hmo _ (slot_not_below hst (by
        simp only [Region.Contains]
        rw [show s.gpr .rsp + BitVec.ofNat 64 i - s.gpr .rsp = BitVec.ofNat 64 i by
          rw [BitVec.add_comm, BitVec.add_sub_cancel], BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hi])]
        simp only [Nat.reduceDiv] at hi; omega_using [hi]))
    · rw [finState_other.2.2.2.2.2.1, fixMx_ctl]; exact ha.2.2
    · refine hpost s u _ hs hq (fun x hx => hmo x (outB s hs x hx)) ?_
      rw [finState_rax (hngs _ (by decide))]
      exact retVal_low hrb _
  · -- Constant time.
    cases e₁ with | seq a₁ b₁ =>
    cases e₂ with | seq a₂ b₂ =>
    obtain ⟨m₁, rfl, -⟩ := tail s₁ _ _ _ _ h₁ a₁ b₁
    obtain ⟨m₂, rfl, -⟩ := tail s₂ _ _ _ _ h₂ a₂ b₂
    rw [hct _ _ _ _ _ _ h₁ h₂ hp a₁ a₂, contract_pub_rsp hA hp]
  · -- No residue.
    cases e₁ with | seq a₁ b₁ =>
    cases e₂ with | seq a₂ b₂ =>
    rename_i u₁ _ _ u₂ _ _
    obtain ⟨m₁, -, rfl, hmo₁, ht₁⟩ := tail s₁ _ _ _ _ h₁ a₁ b₁
    obtain ⟨m₂, -, rfl, hmo₂, ht₂⟩ := tail s₂ _ _ _ _ h₂ a₂ b₂
    -- The two runs of `c` have the same trace, so they end with the same unknowns.
    obtain ⟨-, hU⟩ := Exec.unknowns_agree a₁ [] [] a₂ hsp (hsy _ _ hp) (contract_pub_rsp hA hp) hun
      (by rw [List.append_nil, List.append_nil]; exact hct _ _ _ _ _ _ h₁ h₂ hp a₁ a₂)
    obtain ⟨ha₁, -, -, -⟩ := run s₁ _ _ h₁ a₁
    obtain ⟨ha₂, -, -, -⟩ := run s₂ _ _ h₂ a₂
    have ho' := ho
    obtain ⟨hrd, hwr, hg, -, -, -, -, -, hxm, hy, hz, hyH, hzH, hmx', hk', hm⟩ := ho
    have hsp' : s₁.gpr .rsp = s₂.gpr .rsp := hg .rsp (by decide)
    have rw₁ := Exec.rdwr a₁
    have rw₂ := Exec.rdwr a₂
    -- Below the level `evex`, the code keeps `zmm16`–`zmm31`, and leaves in
    -- MXCSR a function of MXCSR on entry, which is the same in both runs.
    have lv1 : v ≠ .evex → ∀ i ∈ instrs c, i.vecLevelR ≤ 1 := fun hne i hi => by
      have := hlv i hi
      cases v
      · simp only [VecLevel.level] at this; omega_using [this]
      · exact this
      · exact absurd rfl hne
    have k1 : v ≠ .evex → (u₁.ymmH = s₁.ymmH ∧ u₁.zmmHiH = s₁.zmmHiH) ∧
        (u₂.ymmH = s₂.ymmH ∧ u₂.zmmHiH = s₂.zmmHiH) := fun hne => by
      have k₁ := Exec.vecKeep1R (lv1 hne) a₁
      have k₂ := Exec.vecKeep1R (lv1 hne) a₂
      simp only [vk1R, Prod.mk.injEq] at k₁ k₂
      exact ⟨k₁, k₂⟩
    have kmx : f ≠ .evex → u₁.mxcsr = u₂.mxcsr := fun hne =>
      hmx hne _ _ _ _ _ a₁ (hct _ _ _ _ _ _ h₁ h₂ hp a₁ a₂ ▸ a₂) hmx'
    have cH : v ≠ .evex → ∀ w : State, (clearedH v w).ymmH = w.ymmH ∧ (clearedH v w).zmmHiH = w.zmmHiH :=
      fun hne w => by cases v <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl hne
    have hdep : c.x86_64Depth < 2 ^ 64 := by omega_using [hd, hst]
    have f₁ := Exec.stackFrame hsp a₁ hdep
    have f₂ := Exec.stackFrame hsp a₂ hdep
    have cs_ : ∀ r : Reg, r ∉ scratchRegs → r ≠ .rax → r ∈ calleeSaved := by intro r; cases r <;> decide
    -- With the vector registers' upper halves kept: code of level 0, or that writes none.
    have l0 : (∃ x, x ∉ xregs ∧ v ≠ .sse) → ∀ i ∈ instrs c, i.vecLevelR = 0 := by
      rintro ⟨x, hx, -⟩ i hi
      by_cases he : v = .evex
      · exact absurd (hxe he x) hx
      · rcases hxs with h | h
        · exact absurd (h x) hx
        · exact vecLevelR_of_writesVec (h i hi) (lv1 he i hi)
    have upper : ∀ x, ¬ (v ≠ .sse ∧ x ∈ xregs) → u₁.ymmHi x = u₂.ymmHi x ∧ u₁.zmmHi x = u₂.zmmHi x := by
      intro x hn
      have hl : ∀ i ∈ instrs c, i.vecLevelR = 0 := by
        by_cases hs : v = .sse
        · subst hs; exact fun i hi => by simpa [VecLevel.level] using hlv i hi
        · exact l0 ⟨x, fun h => hn ⟨hs, h⟩, hs⟩
      have k₁ := Exec.vecKeep0R hl a₁
      have k₂ := Exec.vecKeep0R hl a₂
      simp only [vk0R, Prod.mk.injEq] at k₁ k₂
      rw [k₁.2.2.1, k₂.2.2.1, k₁.2.2.2, k₂.2.2.2, hy, hz]
      exact ⟨rfl, rfl⟩
    refine ⟨⟨?_, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩,
      fun q hq => ?_, finState_flags⟩
    rotate_right
    · rw [finState_kreg, finState_kreg, Exec.kregKeepOf hq a₁, Exec.kregKeepOf hq a₂, hk']
    · rw [finState_other.2.1, finState_other.2.1, rw₁.1, rw₂.1, hrd]
    · rw [finState_other.2.2.1, finState_other.2.2.1, rw₁.2, rw₂.2, hwr]
    · by_cases hs : r ∈ scratchRegs
      · have h11 : r ≠ .rax := hr
        by_cases hg' : r ∈ gs
        · simp [finState, clearedG, hg']
        · by_cases hp' : r ∈ ps
          · simp [finState, clearedG, State.setReg, clearedP_gpr, hg', hp', h11]
          · rw [finState_gpr hp' hg' h11, finState_gpr hp' hg' h11, Exec.gpr (hgk r hs hg' hp') a₁,
              Exec.gpr (hgk r hs hg' hp') a₂]
            exact hg r hr
      · rw [finState_gpr (hnps r hs) (hngs r hs) hr, finState_gpr (hnps r hs) (hngs r hs) hr,
          ha₁.1 r (cs_ r hs hr), ha₂.1 r (cs_ r hs hr)]
        exact hg r hr
    · rw [finState_rax (hngs _ (by decide)), finState_rax (hngs _ (by decide)), retVal_hi hrb, retVal_hi hrb]
    · rw [finState_other.2.2.2.2.2.2.1, finState_other.2.2.2.2.2.2.1]
    · rw [finState_other.2.2.2.2.2.2.2.1, finState_other.2.2.2.2.2.2.2.1]
    · rw [finState_other.2.2.2.2.2.2.2.2.1, finState_other.2.2.2.2.2.2.2.2.1]
    · rw [finState_other.2.2.2.2.2.2.2.2.2, finState_other.2.2.2.2.2.2.2.2.2]
    · rw [finState_xmm, finState_xmm]
      funext x
      split
      · rfl
      · rename_i hx
        rcases hxs with h | h
        · exact absurd (h x) hx
        · rw [Exec.xmmKeep h a₁, Exec.xmmKeep h a₂, hxm]
    · rw [finState_ymmHi, finState_ymmHi]
      funext x
      split
      · rfl
      · rename_i hn; exact (upper x hn).1
    · rw [finState_zmmHi, finState_zmmHi]
      funext x
      split
      · rfl
      · rename_i hn; exact (upper x hn).2
    · rw [finState_other.2.2.2.1, finState_other.2.2.2.1]
      by_cases he : v = .evex
      · subst he; rfl
      · rw [(cH he _).1, (cH he _).1, (k1 he).1.1, (k1 he).2.1, hyH]
    · rw [finState_other.2.2.2.2.1, finState_other.2.2.2.2.1]
      by_cases he : v = .evex
      · subst he; rfl
      · rw [(cH he _).2, (cH he _).2, (k1 he).1.2, (k1 he).2.2, hzH]
    · rw [finState_other.2.2.2.2.2.1, finState_other.2.2.2.2.2.1]
      by_cases he : f = .evex
      · exact fixMx_congr f he (by rw [ha₁.2.2, ha₂.2.2, hmx'])
      · cases f
        · exact kmx he
        · exact kmx he
        · exact absurd rfl he
    · rw [finState_other.1, finState_other.1]
      have hx' : ∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1 := by
        rw [finState_other.2.1, finState_other.2.2.1, rw₁.1, rw₁.2] at hx
        exact hx
      by_cases hb : (⟨s₁.gpr .rsp - BitVec.ofNat 64 stack, stack⟩ : Region).Contains x 1
      · rw [ht₁ x, ht₂ x, ← hsp', hU]
        exact hT.congr _ _ _ _ x hb fun hw => hres _ _ _ _ _ _ h₁ h₂ hp ho' hun (hsy _ _ hp) a₁ a₂ x hb hw
      · have nd : ∀ sp : Addr, sp = s₁.gpr .rsp →
            ¬ (⟨sp - BitVec.ofNat 64 c.x86_64Depth, c.x86_64Depth⟩ : Region).Contains x 1 := by
          rintro sp rfl hc; exact hb (below_sub hd (by omega_using [hst]) x hc)
        have nw : ∀ r ∈ s₁.wr, ¬ r.Contains x 1 := fun r hr => hx' r (List.mem_append_right _ hr)
        rw [hmo₁ x hb, hmo₂ x (hsp' ▸ hb),
          f₁ x (fun r hr => by
            rcases List.mem_append.mp hr with hr | hr
            · exact nw r hr
            · simp only [List.mem_singleton] at hr; subst hr; exact nd _ rfl),
          f₂ x (fun r hr => by
            rcases List.mem_append.mp hr with hr | hr
            · exact nw r (hwr ▸ hr)
            · simp only [List.mem_singleton] at hr; subst hr; exact nd _ hsp'.symm)]
        exact hm x hx'

/-- `Verified.scrubM` for `scrubWithCall`, whose cleanup clears every vector
register by a call (`vclear`): its return address is in the `stack ≥ 8` bytes
the cleanup wipes. -/
theorem Verified.scrubMCall {c : Prog isa} {v f : VecLevel} {lm : Nat} {ps gs : List Reg} {ks cs : List Nat}
    (hA : ScrubAbiCore A)
    (h : Verified target c (sig.contract A pre post wa stack leak))
    (hsp : SpSafe c) (hd : c.x86_64Depth ≤ stack) (hcs : cs.sum = stack) (hst : stack + 8 < 2 ^ 64) (h8 : 8 ≤ stack)
    (hv : ∀ b ∈ cs, 0 < b ∧ b < 4096 ∧ b % 8 = 0)
    (hlv : ∀ i ∈ instrs c, i.vecLevelR ≤ v.level)
    (hmx : f ≠ .evex → MxSame c)
    (hrb : sig.retBits A.ptrBits ≤ 32 ∨ sig.retBits A.ptrBits = 64)
    (hpost : ∀ s u u', (sig.contract A pre post wa stack leak).pre s →
      (sig.contract A pre post wa stack leak).post s u →
      (∀ x, (∃ r ∈ s.rd ++ s.wr, r.Contains x 1) → u'.mem x = u.mem x) →
      (u'.gpr .rax).setWidth (sig.retBits A.ptrBits) = (u.gpr .rax).setWidth (sig.retBits A.ptrBits) →
      (sig.contract A pre post wa stack leak).post s u')
    (hres : ResOk c (sig.contract A pre post wa stack leak) stack ks cs)
    (ht : TailOk (sig.retBits A.ptrBits) xregs ps gs ks)
    (hev : ∀ p : Addr, cs.sum ≤ p.toNat → EvexOk f ks cs p)
    (hgk : ∀ r ∈ scratchRegs, r ∉ gs → r ∉ ps → ∀ i ∈ instrs c, Taint.clobbers i r = false) :
    Verified target (Impl.Scrub.X86_64.scrubWithCall v (sig.retBits A.ptrBits) ps gs ks cs c f lm)
        (sig.contract A pre post wa stack leak) ∧
      ((∀ s₁ s₂, (sig.contract A pre post wa stack leak).pub s₁ s₂ → ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n) →
        NoResidueBut (Impl.Scrub.X86_64.kRegsOf c) (Impl.Scrub.X86_64.scrubWithCall v (sig.retBits A.ptrBits) ps gs ks cs c f lm)
        (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits)) :=
  Verified.scrubTl hA h hsp hd hst hlv hmx hrb hpost hres (tailRunCall v (sig.retBits A.ptrBits) hcs hst h8 hv ht hev) ht hgk

end

/-! ## The code of the cleanup -/

theorem retFix_all (p : Instr → Bool) (rb : Nat) (hp : ∀ i ∈ retFix rb, p i = true) :
    (retFix rb).all p = true := List.all_eq_true.mpr hp

theorem scrubWithCall_spSafe {c : Prog isa} (v : VecLevel) (rb : Nat) (ps gs : List Reg)
    (ks cs : List Nat) {f : VecLevel} {lm : Nat} (hps : ∀ r ∈ ps, r ∈ scratchRegs) (hgs : ∀ r ∈ gs, r ∈ scratchRegs)
    (h : c.all (fun i => !isa.writesSp i) = true) :
    (scrubWithCall v rb ps gs ks cs c f lm).all (fun i => !isa.writesSp i) = true := by
  have hx : (xregs.map (zeroX v) ++ clearHigh v).all (fun i => !isa.writesSp i) = true := by
    cases v <;> decide
  have hp : (ps.map zeroR).all (fun i => !isa.writesSp i) = true := by
    simp only [List.all_map, List.all_eq_true]
    exact fun r hr => zeroR_spSafe r (hps r hr)
  have hm : (mxFix f).all (fun i => !isa.writesSp i) = true := by cases f <;> rfl
  have hg : (retFix rb ++ gs.map zeroR).all (fun i => !isa.writesSp i) = true := by
    simp only [List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, fun r hr => zeroR_spSafe r (hgs r hr)⟩
    unfold retFix
    split
    · intro i hi; simp at hi; subst hi; rfl
    · split
      · intro i hi; simp at hi; subst hi; rfl
      · split
        · intro i hi; simp at hi; subst hi; rfl
        · intro i hi; simp at hi
  rw [scrubWithCall, scrubTailCall, vclear]
  simp only [Code.all]
  rw [h, hx, hp, hm, wipe_spSafe lm (gs.contains .rcx) v.wide ks cs, hg]
  rfl

/-- No instruction of the cleanup writes `rbp`. -/
theorem scrubWithCall_fp {c : Prog isa} (v : VecLevel) (rb : Nat) (ps gs : List Reg)
    (ks cs : List Nat) {f : VecLevel} {lm : Nat} (hps : ∀ r ∈ ps, r ∈ scratchRegs) (hgs : ∀ r ∈ gs, r ∈ scratchRegs)
    (h : noFp c = true) :
    noFp (scrubWithCall v rb ps gs ks cs c f lm) = true := by
  unfold noFp at h ⊢
  have hx : (xregs.map (zeroX v) ++ clearHigh v).all (fun i => !Taint.clobbers i .rbp) = true := by
    cases v <;> decide
  have hp : (ps.map zeroR).all (fun i => !Taint.clobbers i .rbp) = true := by
    simp only [List.all_map, List.all_eq_true]
    exact fun r hr => zeroR_fp r (hps r hr)
  have hm : (mxFix f).all (fun i => !Taint.clobbers i .rbp) = true := by cases f <;> rfl
  have hg : (retFix rb ++ gs.map zeroR).all (fun i => !Taint.clobbers i .rbp) = true := by
    simp only [List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, fun r hr => zeroR_fp r (hgs r hr)⟩
    unfold retFix
    split
    · intro i hi; simp at hi; subst hi; rfl
    · split
      · intro i hi; simp at hi; subst hi; rfl
      · split
        · intro i hi; simp at hi; subst hi; rfl
        · intro i hi; simp at hi
  rw [scrubWithCall, scrubTailCall, vclear]
  simp only [Code.all]
  rw [h, hx, hp, hm, wipe_fp lm (gs.contains .rcx) v.wide ks cs, hg]
  rfl

theorem psOf_ok (ks : List Nat) : ∀ q ∈ psOf ks, q ∈ scratchRegs := fun q hq => by
  unfold psOf at hq; split at hq <;> simp_all [scratchRegs]

theorem gsAll_ok (ks : List Nat) : ∀ q ∈ gsAll ks, q ∈ scratchRegs := fun q hq => by
  unfold gsAll at hq; split at hq
  · exact hq
  · exact List.mem_of_mem_erase hq

theorem scrubKsCall_spSafe {lm : Nat} {v : VecLevel} {rb n : Nat} {ks : List Nat} {c : Prog isa}
    (h : c.all (fun i => !isa.writesSp i) = true) :
    (scrubKsCall v rb n ks c (lm := lm)).all (fun i => !isa.writesSp i) = true :=
  kSeq_spSafe _ <| scrubWithCall_spSafe v rb _ _ _ _ (psOf_ok ks) (gsAll_ok ks) h

theorem scrubKsCall_depth {lm : Nat} {v : VecLevel} {rb n : Nat} {ks : List Nat} {c : Prog isa}
    (hd : c.x86_64Depth ≤ n) (h8 : 8 ≤ n) :
    (scrubKsCall v rb n ks c (lm := lm)).x86_64Depth ≤ n ∧
      UpperLock.inames (scrubKsCall v rb n ks c (lm := lm)) = UpperLock.inames c := by
  obtain ⟨h₁, h₂⟩ := kSeq_depth (scrubWithCall v rb (psOf ks) (gsAll ks) ks (chunksA n) c .avx lm) (kRegsOf c)
  obtain ⟨h₃, h₄⟩ := wipe_depth lm ((gsAll ks).contains .rcx) v.wide ks (chunksA n)
  unfold scrubKsCall
  rw [h₁, h₂]
  simp only [scrubWithCall, scrubTailCall, vclear, Code.x86_64Depth, UpperLock.inames, mxFix, h₃, h₄,
    chunksA_sum, List.append_nil]
  exact ⟨by omega, trivial⟩

/-! ## Registering scrubbed code -/

/-- `verifiedScrubbedAllA` for `scrubAllCall`, with at least the 8 bytes of
stack its call takes. -/
theorem verifiedScrubbedAllACall {A : Abi isa} (hA : ScrubAbiCore A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    {lm : Nat} {c : Prog isa} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract A pre post wa stack leak))
    (hpost : PostOut (sig.contract A pre post wa stack leak) rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hlv : c.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true) (hmx : MxSame c)
    (hin : ∀ s₁ s₂, (sig.contract A pre post wa stack leak).pub s₁ s₂ →
      ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n) (hfp : noFp c = true) (h8 : 8 ≤ stack)
    (hb : sig.retBits A.ptrBits = rb) (hl : litSide stack rb = true := by decide) :
    VerifiedScrubbed target (scrubAllCall v rb stack c (lm := lm)) (sig.contract A pre post wa stack leak) rb := by
  subst hb
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  simp only [litSide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
  obtain ⟨⟨⟨hst, hcs⟩, hcv⟩, hrb⟩ := hl
  have hcv' : ∀ b ∈ chunksA stack, 0 < b ∧ b < 4096 ∧ b % 8 = 0 :=
    fun b hb => of_decide_eq_true (List.all_eq_true.mp hcv b hb)
  have hlv' : ∀ i ∈ instrs c, i.vecLevelR ≤ v.level := fun i hi => by
    simpa using List.all_eq_true.mp ((Code.allInstrs_eq _ c).symm.trans hlv) i hi
  let ks := wipeKs (chunksA stack)
  have hres : ResOk c (sig.contract A pre post wa stack leak) stack ks (chunksA stack) := by
    show ResOk c _ stack (wipeKs (chunksA stack)) (chunksA stack)
    rw [wipeKs_eq]
    exact RScrub.resOk_allC _ _ (fun b hb => (of_decide_eq_true (List.all_eq_true.mp hl'.1.2 b hb)).2.2)
      hl'.1.1.2
  have ht : TailOk (sig.retBits A.ptrBits) xregs (psOf ks) (gsAll ks) ks :=
    { x0 := fun _ => mem_xregs _
      r11 := fun hk => by simp [psOf, hk]
      psOk := psOf_ok ks
      gsOk := gsAll_ok ks
      gne := by unfold gsAll; split <;> simp [scratchRegs] }
  have hgk : ∀ q ∈ scratchRegs, q ∉ gsAll ks → q ∉ psOf ks → ∀ i ∈ instrs c,
      Taint.clobbers i q = false := fun q hq hg hp =>
    ((gsAll_cover ks q hq).elim (fun h => absurd h hg) (fun h => absurd h hp))
  have key := Verified.scrubMCall (f := .avx) (lm := lm) hA h (SpSafe.of_all hsp) hd
    hcs hst h8 hcv' hlv' (fun _ => hmx) hrb hpost hres ht (fun _ _ e => absurd e (by decide)) hgk
  exact VerifiedScrubbed.kSeq key.1 (key.2 hin)
    (fun ty _ h => by cases ty <;> cases h) hpost (scrubWithCall_fp _ _ _ _ _ _ ht.psOk ht.gsOk hfp)

/-- `S c` is `c` and a cleanup of the `n` bytes of stack below the stack
pointer, of every vector register at the level `v`, and of every caller-saved
register but the `rb` bits of the result. -/
structure Scrubber (v : VecLevel) (rb n : Nat) (S : Prog isa → Prog isa) : Prop where
  verified : ∀ {A : Abi isa}, ScrubAbiCore A → ∀ {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {c : Prog isa},
    Verified target c (sig.contract A pre post wa n leak) → PostOut (sig.contract A pre post wa n leak) rb →
    c.all (fun i => !isa.writesSp i) = true → c.x86_64Depth ≤ n →
    c.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true → MxSame c →
    (∀ s₁ s₂, (sig.contract A pre post wa n leak).pub s₁ s₂ → ∀ f ∈ UpperLock.inames c, s₁.syms f = s₂.syms f) →
    noFp c = true → sig.retBits A.ptrBits = rb →
    VerifiedScrubbed target (S c) (sig.contract A pre post wa n leak) rb
  spSafe : ∀ {c : Prog isa}, c.all (fun i => !isa.writesSp i) = true → (S c).all (fun i => !isa.writesSp i) = true
  depth : ∀ {c : Prog isa}, c.x86_64Depth ≤ n → (S c).x86_64Depth ≤ n ∧ UpperLock.inames (S c) = UpperLock.inames c

/-- `scrubAllCall` is one. -/
theorem scrubber_call {lm : Nat} (v : VecLevel) {rb n : Nat} (h8 : 8 ≤ n) (hl : litSide n rb = true) :
    Scrubber v rb n (scrubAllCall v rb n · lm) where
  verified hA _ _ _ _ _ _ h hpost hsp hd hlv hmx hin hfp hb :=
    verifiedScrubbedAllACall hA v h hpost hsp hd hlv hmx hin hfp h8 hb hl
  spSafe := scrubKsCall_spSafe
  depth hd := scrubKsCall_depth hd h8

/-- `verifiedScrubbedAllFns` for `scrubAllCall`. -/
theorem verifiedScrubbedAllFnsCall {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {x : String} {xs : List String}
    {lm : Nat} {c : Prog isa} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak))
    (hpost : PostOut (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak) rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hlv : c.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true) (hmx : MxSame c)
    (hin : ∀ n ∈ UpperLock.inames c, n ∈ x :: xs) (hfp : noFp c = true) (h8 : 8 ≤ stack)
    (hb : sig.retBits 64 = rb := by rfl) (hl : litSide stack rb = true := by decide) :
    VerifiedScrubbed target (scrubAllCall v rb stack c (lm := lm))
      (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak) rb :=
  verifiedScrubbedAllACall (scrubAbi_fns x xs) v h hpost hsp hd hlv hmx
    (fun _ _ hp n hn => fns_pub hp n (hin n hn)) hfp h8 hb hl

/-- `verifiedScrubbedAllF` for `scrubAllCall`. -/
theorem verifiedScrubbedAllFCall {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel) {rb : Nat}
    (hpost : PostOut r.contract (retBitsOf r))
    (hd : r.code.x86_64Depth ≤ r.stack)
    (hlv : r.code.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true)
    (hmx : MxSame r.code) (hic : tablesCall r.code r.tables = true) (hfp : noFp r.code = true)
    (h8 : 8 ≤ r.stack) (hl : litSide r.stack (retBitsOf r) = true := by decide)
    (hb : retBitsOf r = rb := by rfl) :
    VerifiedScrubbed target (scrubAllCall v rb r.stack r.code (lm := lm)) r.contract rb := by
  subst hb
  obtain ⟨pre, post, leak, e⟩ := r.ofSig
  have hv := r.verified
  have hp := hpost
  have hin := tablesCall_syms hic (pre := pre) (post := post) (wa := api.writeArgs) (stack := r.stack)
    (leak := leak) rfl
  unfold retBitsOf at hp hl ⊢
  rw [e] at hv hp ⊢
  exact verifiedScrubbedAllACall (ScrubAbi.of r.consts api.sig r.tables).core v hv hp r.spSafe hd hlv hmx hin
    hfp h8 rfl hl

/-- `verifiedScrubbedAllFill` for `scrubAllCall`. -/
theorem verifiedScrubbedAllFillCall {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel)
    {a : Prog isa} {ks k : Nat} {n : String → Nat} {stack rb : Nat}
    (hpost : PostOut r.contract (retBitsOf r)) (hf : Fill k n a r.code)
    (hks : ks ≤ k) (hk : k ≤ v.level) (ts : List (String × List FnTable) := [])
    (hn : r.stack = stack := by rfl) (hb : retBitsOf r = rb := by rfl) (htb : r.tables = ts := by rfl)
    (ha : stubSide a ks n stack ts = true := by lit_decide) (h8 : 8 ≤ stack := by decide)
    (hl : litSide stack rb = true := by decide) :
    VerifiedScrubbed target (scrubAllCall v rb stack r.code (lm := lm)) r.contract rb := by
  subst hn hb htb
  simp only [stubSide, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨hd, hs⟩, ht⟩ := ha
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level hk (hf.side (side_mono hks hs))
  have hic : tablesCall r.code r.tables = true := by rw [tablesCall, hf.inames_eq]; exact ht
  exact verifiedScrubbedAllFCall r v hpost (Nat.le_trans hf.depth_leH hd) hlv (mxSame_of_noLoad hmx) hic hfp h8 hl

end VG.X86_64.Scrub

namespace VG.X86_64

open VG.Impl.Frame.X86_64 VG.Impl.Scrub.X86_64 VG.X86_64.Scrub VG.X86_64.GoFramed

/-- `goFramed_scrubKsS` for `scrubKsCall`. -/
theorem goFramed_scrubKsCallS {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {K K' : Contract isa}
    {lm : Nat} {v : VecLevel} {rb n : Nat} {ks : List Nat} {c C : Prog isa}
    (h : VerifiedScrubbed target C K rb)
    (hpost : PostOut K rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ n) (h8 : 8 ≤ n) (hn : n ≤ stack)
    (hcs : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ f ∈ UpperLock.inames c, s₁.syms f = s₂.syms f)
    (hC : C = scrubKsCall v rb n ks c (lm := lm) := by rfl)
    (hK : K = sig.contract A pre post wa stack leak := by sig_rfl)
    (hK' : K' = sig.contract A pre post wa (stack + 16) leak := by sig_rfl)
    (hF : GoAbi A)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s)
    (hk : (sig.words A.ptrBits).length ≤ 6 := by decide) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (goFramed C) K' rb := by
  subst hC hK hK'
  obtain ⟨hdep, hin⟩ := scrubKsCall_depth (v := v) (rb := rb) (ks := ks) (lm := lm) hd h8
  exact goFramed_scrubbedS hF h (by rw [hin]; exact hcs) hk (SpSafe.of_all (scrubKsCall_spSafe hsp))
    (Nat.le_trans hdep hn) hpost hsat h64

/-- `goFramed_scrubKs` for `scrubKsCall`. -/
theorem goFramed_scrubKsCall {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {K K' : Contract isa}
    {lm : Nat} {v : VecLevel} {rb n : Nat} {ks : List Nat} {c C : Prog isa}
    (h : VerifiedScrubbed target C K rb)
    (hpost : PostOut K rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ n) (h8 : 8 ≤ n) (hn : n ≤ stack)
    (hi : (UpperLock.inames c).isEmpty = true)
    (hC : C = scrubKsCall v rb n ks c (lm := lm) := by rfl)
    (hK : K = sig.contract A pre post wa stack leak := by sig_rfl)
    (hK' : K' = sig.contract A pre post wa (stack + 16) leak := by sig_rfl)
    (hF : GoAbi A := by
      first | exact GoAbi.plain | exact GoAbi.consts _ | exact GoAbi.of _ _ (by decide) _)
    (hsat : ∃ s, (sig.contract A pre post wa (stack + 16) leak).pre s)
    (hk : (sig.words A.ptrBits).length ≤ 6 := by decide) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (goFramed C) K' rb :=
  goFramed_scrubKsCallS h hpost hsp hd h8 hn
    (fun _ _ _ _ hf => absurd (List.isEmpty_iff.mp hi ▸ hf) List.not_mem_nil) hC hK hK' hF hsat hk h64

/-- `goFramed_scrubKsSP` for `scrubKsCall`. -/
theorem goFramed_scrubKsCallSP {K K' : Contract isa} {stack : Nat} {lm : Nat} {v : VecLevel} {rb n : Nat}
    {ks : List Nat} {c C : Prog isa} (hP : GoPair K K' stack)
    (h : VerifiedScrubbed target C K' rb) (hpost : PostOut K' rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ n) (h8 : 8 ≤ n) (hn : n ≤ stack)
    (hcs : ∀ s₁ s₂, K.pub s₁ s₂ → ∀ f ∈ UpperLock.inames c, s₁.syms f = s₂.syms f)
    (hsat : ∃ s, K.pre s) (h64 : stack + 24 ≤ 2 ^ 64)
    (hC : C = scrubKsCall v rb n ks c (lm := lm) := by rfl) :
    VerifiedScrubbed target (goFramed C) K rb := by
  subst hC
  obtain ⟨hdep, hin⟩ := scrubKsCall_depth (v := v) (rb := rb) (ks := ks) (lm := lm) hd h8
  exact goFramed_scrubbedSP hP h (by rw [hin]; exact hcs) (SpSafe.of_all (scrubKsCall_spSafe hsp))
    (Nat.le_trans hdep hn) hpost hsat h64

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack bytes j : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

open VG.Impl.ForwardCall.X86_64 (forwardAt)

/-- `verifiedScrubbedSlottedR` for any cleanup (`Scrubber`). -/
theorem Scrub.Scrubber.slottedR {S : Prog isa → Prog isa} {name x : String} {xs : List String} {c c' : Prog isa} {v : VecLevel} {rb : Nat}
    (hS : Scrubber v rb (stack + bytes + 8) S)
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
    (hrb : sig.retBits 64 = rb := by rfl) :
    VerifiedScrubbed target (S (forwardAt bytes j (x :: xs) name c'))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8) leak) rb := by
  subst hrb
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hside
  obtain ⟨⟨hd, hi⟩, hn⟩ := hside
  have hsp' : c'.all (fun i => !isa.writesSp i) = true := hc.all (fun _ => rfl) hsp
  have hslot : SlotVerified c' (sig.contract abi pre post wa stack leak) j (x :: xs) :=
    SlotVerified.of_slotted hc (SpSafe.of_all hsp) hn hd (by omega) h.1 h.2.1
      fun s₁ s₂ _ _ hp => contract_pub_rsp ScrubAbi.plain.core hp
  have hi' : c'.allInstrs (fun i => (decide (i.vecLevelR ≤ v.level) && !loadsMxcsr i) && !Taint.clobbers i .rbp) = true :=
    hc.allInstrs (fun _ => by simp [Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers, reduceDstOf]) hi
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) (forwardAt_side (bytes := bytes) (j := j)
    (fns := x :: xs) (name := name) hi')
  refine hS.verified (scrubAbi_fns x xs) (Verified.forwardR hslot hk hln hb hst hsp' (by rw [hc.depth]; exact hd) hpre hpost
    hpostOut hsat hleak)
    (PostOut.withFns (postOut_of_local_pre ScrubAbi.plain hpostOut)) (forwardAt_spSafe hsp') ?_ hlv (mxSame_of_noLoad hmx) ?_
    hfp rfl
  · simp only [forwardAt, Code.x86_64Depth, hc.depth, Instr.frameBytes]
    omega
  · intro _ _ hp n hn'
    refine fns_pub hp n ?_
    have := hc.inames hn n (by simpa [forwardAt, UpperLock.inames] using hn')
    simpa [slotOffs, List.mem_map, Function.comp_def] using this

/-- `goVerifiedScrubbedSlottedR` for any cleanup (`Scrubber`). -/
theorem Scrub.Scrubber.goSlottedR {S : Prog isa → Prog isa} {name x : String} {xs : List String} {c c' : Prog isa}
    {v : VecLevel} {rb : Nat}
    (hS : Scrubber v rb (stack + bytes + 8) S)
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hc : Slotted (slotOffs j (x :: xs)) 0 c c')
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hside : calleeSide c v.level stack = true)
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hln : Sig.noLists sig.params = true)
    (hb : 8 * (j + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 8 + 24 ≤ 2 ^ 64)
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
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hleak : LeakLocalP pre leak)
    (hrb : sig.retBits 64 = rb := by rfl) :
    VerifiedScrubbed target
      (goFramed (S (forwardAt bytes j (x :: xs) name c')))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8 + 16) leak) rb := by
  have hsat' : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8) leak).pre s :=
    hsat.elim fun s hs => ⟨s, FrameAbi.plain.preMono hk (Nat.le_add_right _ 16) hs⟩
  have hv := hS.slottedR (name := name) h hc hsp hside hk hln hb (by omega) hpre hpost
    hpostOut hsat' hleak hrb
  subst hrb
  have hside' := hside
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hside'
  obtain ⟨⟨hd, -⟩, hn⟩ := hside'
  have hsp' : c'.all (fun i => !isa.writesSp i) = true := hc.all (fun _ => rfl) hsp
  have hdep : (forwardAt bytes j (x :: xs) name c').x86_64Depth ≤ stack + bytes + 8 := by
    simp only [forwardAt, Code.x86_64Depth, hc.depth, Instr.frameBytes]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.max_le.mpr ⟨Nat.zero_le _, Nat.add_le_add_right hd 8⟩) bytes)
      (Nat.le_of_eq (Nat.add_right_comm stack 8 bytes))
  obtain ⟨hdS, hiS⟩ := hS.depth hdep
  refine goFramed_scrubbedS (goAbi_fns x xs) hv ?_ hk (SpSafe.of_all (hS.spSafe (forwardAt_spSafe hsp'))) hdS
    (PostOut.withFns (postOut_of_local_pre ScrubAbi.plain hpostOut)) hsat (by omega)
  intro _ _ hp f hf
  rw [hiS] at hf
  have := hc.inames hn f (by simpa [forwardAt, UpperLock.inames] using hf)
  exact (show _ ∧ ∀ g ∈ x :: xs, _ from hp).2 f (by simpa [slotOffs, List.mem_map, Function.comp_def] using this)

/-- `goVerifiedScrubbedSlottedR` for `scrubAllCall`: the same conditions. -/
theorem goVerifiedScrubbedSlottedRCall {lm : Nat} {name x : String} {xs : List String} {c c' : Prog isa}
    (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hc : Slotted (slotOffs j (x :: xs)) 0 c c')
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hside : calleeSide c v.level stack = true)
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hln : Sig.noLists sig.params = true)
    (hb : 8 * (j + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hst : stack + bytes + 8 + 24 ≤ 2 ^ 64)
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
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hleak : LeakLocalP pre leak)
    (hrb : sig.retBits 64 = rb := by rfl) (hl : litSide (stack + bytes + 8) rb = true := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAllCall v rb (stack + bytes + 8) (forwardAt bytes j (x :: xs) name c') (lm := lm)))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8 + 16) leak) rb := by
  subst hrb
  exact (scrubber_call (lm := lm) v (Nat.le_add_left 8 (stack + bytes)) hl).goSlottedR h hc hsp hside hk hln hb hst hpre hpost
    hpostOut hsat hleak

end

section
variable {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64}
  {wa : Bool} {stack bytes : Nat} {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

open VG.Impl.ForwardCall.X86_64 in
/-- `goVerifiedScrubbedSlottedG` for any cleanup (`Scrubber`). -/
theorem Scrub.Scrubber.goSlottedG {S : Prog isa → Prog isa} {name x : String} {xs : List String} {c c' : Prog isa}
    {v : VecLevel} {rb : Nat}
    (hS : Scrubber v rb (stack + bytes + 8) S)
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
    (hrb : sig.retBits 64 = rb := by rfl)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (S (forwardSG bytes 16 (nStack sig) (x :: xs) name c')))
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
  have hV' := hS.verified (scrubAbiCore_abiG_fns 16 x xs) hV
    (postOut_of_local_preC (scrubAbiCore_abiG_fns 16 x xs) hpostOut) (forwardS_spSafeG hsp') hdep hlv
    (mxSame_of_noLoad hmx) (fun _ _ hp n hn => (Abi.pub_withFns_iff.mp hp).2 n (hin n hn)) hfp rfl
  obtain ⟨hdS, hiS⟩ := hS.depth hdep
  exact goFramed_scrubbedSP (goPair_fnsG hk) hV' (by rw [hiS]; exact fun _ _ hp n hn => fns_pub hp n (hin n hn))
    (SpSafe.of_all (hS.spSafe (forwardS_spSafeG hsp'))) hdS
    (postOut_of_local_preC (scrubAbiCore_abiG_fns 16 x xs) hpostOut) hsat h64

open VG.Impl.ForwardCall.X86_64 in
/-- `goVerifiedScrubbedSlottedG` for `scrubAllCall`: the same conditions. -/
theorem goVerifiedScrubbedSlottedGCall {lm : Nat} {name x : String} {xs : List String} {c c' : Prog isa}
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
      (goFramed (scrubAllCall v rb (stack + bytes + 8) (forwardSG bytes 16 (nStack sig) (x :: xs) name c') (lm := lm)))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8 + 16) leak) rb := by
  subst hrb
  exact (scrubber_call (lm := lm) v (Nat.le_add_left 8 (stack + bytes)) hl).goSlottedG h hc hsp hside hk hb hpre hpost hpostOut
    hsat hleak rfl h64

end

end VG.X86_64
