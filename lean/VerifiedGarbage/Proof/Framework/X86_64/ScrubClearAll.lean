module

public import VerifiedGarbage.Impl.Scrub.X86_64.ClearAll
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFns
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardRegs
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardSlotsG
public import VerifiedGarbage.Proof.Framework.X86_64.GoForward
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.ScrubChunks
import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
import VerifiedGarbage.Proof.Framework.X86_64.Call
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-!
# The cleanup as one shared function (x86-64)

`scrubAllShared` calls the function that cleans up. What the proofs of the
functions it follows need of such a cleanup is `Scrubber`, which follows from
what it does from any state, `TailRun` (`Verified.scrubTl`): `clearAll` runs
`scrubTail` from the state its call leaves, 8 bytes further down, and all it
leaves of the function's stack is its return address, an unknown that two runs
with the same trace take alike (`tailRunClearAll`, `scrubber_shared`).

One function serves all that clean the same number of bytes, so a function may
clean more than it uses (`Verified.raise`, `goFramed_sharedP`).
-/

@[expose] public section

open VG.Impl.Scrub.X86_64

namespace VG.X86_64.Scrub

open VG.X86_64 VG.X86_64.Residue

/-! ## A cleanup that calls a function -/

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

end

theorem psOf_ok (ks : List Nat) : ∀ q ∈ psOf ks, q ∈ scratchRegs := fun q hq => by
  unfold psOf at hq; split at hq <;> simp_all [scratchRegs]

theorem gsAll_ok (ks : List Nat) : ∀ q ∈ gsAll ks, q ∈ scratchRegs := fun q hq => by
  unfold gsAll at hq; split at hq
  · exact hq
  · exact List.mem_of_mem_erase hq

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

/-! ## The shared cleanup -/

/-- The return of the shared cleanup gives the state that a cleanup in the
caller's own code would. -/
theorem finState_ret (v : VecLevel) {ps gs : List Reg} (hp : .rsp ∉ ps) (hg : .rsp ∉ gs) (m' : Mem)
    (U' : Nat → BitVec 64) (u : State) :
    (finState v 64 xregs ps gs m' U' u.callEntry .avx).setReg .rsp (u.gpr .rsp) =
      finState v 64 xregs ps gs m' U' u .avx := by
  have h : ((finState v 64 xregs ps gs m' U' u.callEntry .avx).setReg .rsp (u.gpr .rsp)).gpr =
      (finState v 64 xregs ps gs m' U' u .avx).gpr := by
    funext r
    by_cases hr : r = .rsp
    · subst hr
      rw [finState_gpr hp hg (by decide)]
      simp [State.setReg]
    · simp only [finState, clearedG, State.setReg, hr, ↓reduceIte, clearedP_gpr, (clearedH_keep v _).1]
      simp only [clearedV, State.callEntry_gpr u hr, State.callEntry_gpr u (show Reg.rax ≠ .rsp by decide)]
  generalize hF : finState v 64 xregs ps gs m' U' u .avx = F at h ⊢
  have e : (finState v 64 xregs ps gs m' U' u.callEntry .avx).setReg .rsp (u.gpr .rsp) =
      { F with gpr := ((finState v 64 xregs ps gs m' U' u.callEntry .avx).setReg .rsp (u.gpr .rsp)).gpr } := by
    subst hF
    unfold finState clearedP
    cases v <;> split <;> rfl
  rw [e, h]

/-- What `retFix rb` does after a cleanup that left `rax`. -/
theorem retFix_run (v : VecLevel) {rb : Nat} (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) {ps gs : List Reg} (hax : .rax ∉ gs)
    (m' : Mem) (U' : Nat → BitVec 64) (u : State) :
    execBlock isa (retFix rb) (finState v 64 xregs ps gs m' U' u .avx) =
      some (finState v rb xregs ps gs m' U' u .avx, []) := by
  unfold finState
  generalize ({ clearedP ps (clearedH v (clearedV v xregs u)) with
    mem := m', mxcsr := fixMx .avx u.mxcsr, unknowns := U' } : State) = X
  have h64 : retVal 64 (u.gpr .rax) = u.gpr .rax := rfl
  rw [h64]
  generalize u.gpr .rax = a
  rcases hrb with rfl | rfl | rfl
  · rw [show retFix 0 = [Reg.rax].map zeroR from rfl, execBlock_gprs _ (by simp)]
    simp only [clearedG, State.setReg, retVal, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true, State.mk.injEq]
    funext r; by_cases hr : r = .rax
    · subst hr; simp [hax]
    · simp [hr]
  · rw [show retFix 32 = [.mov32 .rax (.reg .rax)] from rfl]
    simp only [execBlock, isa, reduceExec, readSrc32, Option.map_some, reduceAddrs, srcAddrs,
      List.map_nil, List.nil_append, Option.some.injEq, Prod.mk.injEq, and_true]
    simp only [clearedG, State.setReg32, State.setReg, hax, ↓reduceIte, State.mk.injEq, and_true]
    funext r; by_cases hr : r = .rax
    · subst hr; simp [hax, retVal]
    · simp [hr]
  · rfl

/-- The `a` bytes below a return address end where the `n = a + 8` below the
caller's stack pointer do. -/
theorem below_ret {p : Addr} {a n : Nat} (h : a + 8 = n) : p - 8 - BitVec.ofNat 64 a = p - BitVec.ofNat 64 n := by
  subst h
  rw [BitVec.ofNat_add]
  bv_omega

theorem sub_ret {p x : Addr} {a n : Nat} (h : a + 8 = n) :
    x - (p - 8) = x - (p - BitVec.ofNat 64 n) - BitVec.ofNat 64 a := by
  rw [← below_ret h]
  generalize p - 8 = q
  generalize BitVec.ofNat 64 a = b
  bv_omega

/-- `clearAll`'s `TailRun`, with `retFix` after it. -/
theorem tailRunClearAll (v : VecLevel) {rb n : Nat} (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) {ps gs : List Reg} {ks cs : List Nat}
    {nm : String} (hcs : cs.sum + 8 = n) (hst : n + 8 < 2 ^ 64) (hv : ∀ b ∈ cs, 0 < b ∧ b < 4096 ∧ b % 8 = 0)
    (ht : TailOk 64 xregs ps gs ks) :
    TailRun (.seq (.call nm (scrubTail v 64 xregs ps gs ks cs .avx)) (.block (retFix rb))) v .avx rb ps gs n
      (fun p => ([.addr (p - 8)] : List Leak) ++ tailTr v gs ks cs (p - 8) .avx ++ ([.addr (p - 8)] : List Leak))
      (fun U k => U (k + wipeK cs + mxK .avx + 1)) (fun p x => (x - (p - 8)).toNat < 8 ∨ WCov ks cs (p - 8) x)
      (fun p U m => tailMem .avx ks cs (p - 8) (fun k => U (k + 1)) (m.writeW (p - 8) (U 0))) where
  run u hl := by
    have hsp : .rsp ∉ ps := fun h => absurd (ht.psOk _ h) (by decide)
    have hsg : .rsp ∉ gs := fun h => absurd (ht.gsOk _ h) (by decide)
    have hax : .rax ∉ gs := fun h => absurd (ht.gsOk _ h) (by decide)
    have h8 : (u.gpr .rsp - 8).toNat = (u.gpr .rsp).toNat - 8 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 8 ≤ _; omega)]; rfl
    obtain ⟨m', e, hm⟩ := tail_run (lm := loopMin) (f := .avx) v 64 cs ht u.callEntry hv
      (by rw [State.callEntry_rsp, h8]; omega) (by rw [State.callEntry_rsp]; exact fun h => absurd h (by decide))
    rw [State.callEntry_rsp] at e hm
    refine ⟨m', ?_, hm⟩
    have hg : (finState v 64 xregs ps gs m' (fun n => u.callEntry.unknowns (n + wipeK cs + mxK .avx)) u.callEntry
        .avx).gpr .rsp = u.gpr .rsp - 8 := by
      rw [finState_gpr hsp hsg (by decide), State.callEntry_rsp]
    have hr : isa.ret u.callEntry (finState v 64 xregs ps gs m' (fun n => u.callEntry.unknowns (n + wipeK cs + mxK .avx))
        u.callEntry .avx) = some (finState v 64 xregs ps gs m'
          (fun n => u.callEntry.unknowns (n + wipeK cs + mxK .avx)) u .avx) := by
      show ret _ _ = _
      unfold ret
      rw [hg, State.callEntry_rsp, finState_other.1, ite_eq_left, BitVec.sub_add_cancel, finState_ret v hsp hsg]
      refine ⟨rfl, Mem.readW_congr fun i hi => ?_⟩
      rw [hm]
      refine tailMem_frame .avx ks cs _ _ _ (fun h => absurd h (by decide)) _ fun r hr' => ?_
      simp only [List.mem_singleton] at hr'
      subst hr'
      refine slot_not_below (by omega) ?_
      simp only [Region.Contains]
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [Nat.reduceDiv] at hi; omega
    have ec := Exec.seq (Exec.call (name := nm) (call_callEntry u) e hr) (.block (retFix_run v hrb hax m' _ u))
    have htr : ∀ t, (isa.callAddrs u).map Leak.addr ++ t ++
        (isa.retAddrs (finState v 64 xregs ps gs m' (fun n => u.callEntry.unknowns (n + wipeK cs + mxK .avx)) u.callEntry
          .avx)).map Leak.addr = [.addr (u.gpr .rsp - 8)] ++ t ++ [.addr (u.gpr .rsp - 8)] := by
      intro t
      show [Leak.addr (u.gpr .rsp - 8)] ++ t ++ [Leak.addr ((finState v 64 xregs ps gs m' _ u.callEntry .avx).gpr .rsp)] = _
      rw [hg]
    rw [htr, List.append_nil] at ec
    exact ec
  frame p U m x hl h := by
    refine (tailMem_frame .avx ks cs _ _ _ (fun h' => absurd h' (by decide)) x fun r hr' => ?_).trans
      (writeW_out8 _ (ret_not_out (by omega) (by omega) h))
    simp only [List.mem_singleton] at hr'
    subst hr'
    rw [below_ret hcs]
    intro hc
    refine h ?_
    simp only [Region.Contains] at hc ⊢
    omega
  congr p U m₁ m₂ x _ h := by
    refine tailMem_congr _ _ _ _ _ x fun hw => ?_
    by_cases hs : (x - (p - 8)).toNat < 8
    · simp only [Mem.writeW, Mem.write, Nat.reduceDiv, hs, ite_true]
    · exact writeW_congr8 _ _ x (h fun h' => h'.elim hs hw)

/-- What `clearAll` of `n` bytes needs. -/
def clearAllSide (n rb : Nat) : Bool :=
  decide (n + 8 < 2 ^ 64) && (clearAllCs n).sum + 8 == n &&
  (clearAllCs n).all (fun b => decide (0 < b ∧ b < 4096 ∧ b % 8 = 0)) && (rb == 0 || rb == 32 || rb == 64)

theorem scrubAllShared_spSafe {v : VecLevel} {rb n : Nat} {c : Prog isa}
    (h : c.all (fun i => !isa.writesSp i) = true) :
    (scrubAllShared v rb n c).all (fun i => !isa.writesSp i) = true := by
  refine kSeq_spSafe _ ?_
  have := scrubWith_spSafe (c := .block []) v 64 xregs (psOf (wipeKs (clearAllCs n))) (gsAll (wipeKs (clearAllCs n))) (wipeKs (clearAllCs n)) (clearAllCs n) (f := .avx) (lm := loopMin)
    (psOf_ok _) (gsAll_ok _) rfl
  simp only [scrubWith, Code.all, Bool.and_eq_true] at this
  simp only [clearAll, Code.all, Bool.and_eq_true]
  refine ⟨h, this.2, ?_⟩
  unfold retFix
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem scrubAllShared_fp {v : VecLevel} {rb n : Nat} {c : Prog isa} (h : noFp c = true) :
    noFp (.seq c (.seq (clearAll v n) (.block (retFix rb)))) = true := by
  have := scrubWith_fp (c := .block []) v 64 xregs (psOf (wipeKs (clearAllCs n))) (gsAll (wipeKs (clearAllCs n))) (wipeKs (clearAllCs n)) (clearAllCs n) (f := .avx) (lm := loopMin)
    (psOf_ok _) (gsAll_ok _) rfl
  unfold noFp at h this ⊢
  simp only [scrubWith, Code.all, Bool.and_eq_true] at this
  simp only [clearAll, Code.all, Bool.and_eq_true]
  refine ⟨h, this.2, ?_⟩
  unfold retFix
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem scrubAllShared_depth {v : VecLevel} {rb n : Nat} {c : Prog isa} (hn : (clearAllCs n).sum + 8 = n)
    (hd : c.x86_64Depth ≤ n) :
    (scrubAllShared v rb n c).x86_64Depth ≤ n ∧ UpperLock.inames (scrubAllShared v rb n c) = UpperLock.inames c := by
  obtain ⟨h₁, h₂⟩ := kSeq_depth (.seq c (.seq (clearAll v n) (.block (retFix rb)))) (kRegsOf c)
  unfold scrubAllShared
  rw [h₁, h₂]
  simp only [clearAll, scrubTail, Code.x86_64Depth, UpperLock.inames, mxFix, (wipe_depth _ _ _ _ _).1,
    (wipe_depth _ _ _ _ _).2, List.append_nil]
  exact ⟨by omega, trivial⟩

/-- `scrubAllShared` is a `Scrubber`. -/
theorem scrubber_shared (v : VecLevel) {rb n : Nat} (hs : clearAllSide n rb = true) :
    Scrubber v rb n (scrubAllShared v rb n) := by
  simp only [clearAllSide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  obtain ⟨⟨⟨hst, hcs⟩, hcv⟩, hrb⟩ := hs
  have hcv' : ∀ b ∈ clearAllCs n, 0 < b ∧ b < 4096 ∧ b % 8 = 0 :=
    fun b hb => of_decide_eq_true (List.all_eq_true.mp hcv b hb)
  refine ⟨?_, scrubAllShared_spSafe, scrubAllShared_depth hcs⟩
  intro A hA sig pre post wa leak c h hpost hsp hd hlv hmx hin hfp hb
  subst hb
  let ks := wipeKs (clearAllCs n)
  have ht : ∀ r, TailOk r xregs (psOf ks) (gsAll ks) ks := fun _ =>
    { x0 := fun _ => mem_xregs _
      r11 := fun hk => by simp [psOf, hk]
      psOk := psOf_ok ks
      gsOk := gsAll_ok ks
      gne := by unfold gsAll; split <;> simp [scratchRegs] }
  have hgk : ∀ q ∈ scratchRegs, q ∉ gsAll ks → q ∉ psOf ks → ∀ i ∈ instrs c, Taint.clobbers i q = false :=
    fun q hq hg hp => ((gsAll_cover ks q hq).elim (fun h => absurd h hg) (fun h => absurd h hp))
  have hlv' : ∀ i ∈ instrs c, i.vecLevelR ≤ v.level := fun i hi => by
    simpa using List.all_eq_true.mp ((Code.allInstrs_eq _ c).symm.trans hlv) i hi
  have key := Verified.scrubTl (f := .avx) hA h (SpSafe.of_all hsp) hd hst hlv' (fun _ => hmx)
    (by omega) hpost (fun s₁ s₂ _ _ _ _ _ _ _ _ _ _ _ _ x hx hn => by
      refine absurd ?_ hn
      by_cases h8 : (x - (s₁.gpr .rsp - 8)).toNat < 8
      · exact .inl h8
      · right
        show WCov (wipeKs (clearAllCs n)) _ _ _
        rw [wipeKs_eq]
        refine wcov_all (fun b hb => (hcv' b hb).2.2) ?_
        simp only [Region.Contains] at hx ⊢
        rw [below_ret hcs]
        refine Nat.lt_of_not_le fun hle => h8 ?_
        have ha : (BitVec.ofNat 64 (clearAllCs n).sum).toNat = (clearAllCs n).sum := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hst, hcs])]
        rw [sub_ret hcs, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha]; exact hle), ha]
        omega_using [hx, hcs])
    (tailRunClearAll v (nm := clearAllName v n) (by omega) hcs hst hcv' (ht 64)) (ht _) hgk
  exact VerifiedScrubbed.kSeq key.1 (key.2 hin) (fun ty _ h => by cases ty <;> cases h) hpost (scrubAllShared_fp hfp)

/-! ## Cleaning more stack than the function uses

Functions share a cleanup only if it clears the same `N` bytes of stack for all of
them, so one that uses `n ≤ N` bytes is verified with `n` and cleaned with `N`:
its contract with more stack asks for more (`Verified.raise`). -/

/-- The calling convention asks more of a state with more stack. -/
def StackMono (A : Abi isa) : Prop := ∀ ws n N s, n ≤ N → A.wf ws N s → A.wf ws n s

theorem stack_le {n N x : Nat} (h : match N with | 0 => True | N => N ≤ x) :
    n ≤ N → match n with | 0 => True | n => n ≤ x := by
  intro hn
  cases n with
  | zero => trivial
  | succ n =>
    cases N with
    | zero => exact absurd hn (Nat.not_succ_le_zero n)
    | succ N => exact Nat.le_trans hn h

theorem StackMono.abiG (g : Nat) : StackMono (abiG g) := by
  intro ws n N s hn h
  simp only [X86_64.abiG] at h ⊢
  split at h <;> rename_i hl <;> simp only [hl, ↓reduceIte] at h ⊢
  · exact stack_le h hn
  · exact ⟨stack_le h.1 hn, h.2⟩

theorem StackMono.withConsts {A : Abi isa} (hA : ScrubAbiCore A) (h : StackMono A)
    (cs : List (String × List (BitVec 64))) : StackMono (A.withConsts cs) := by
  unfold Abi.withConsts
  split
  · exact h
  · exact h
  · intro ws n N s hn hw
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hw
    refine ⟨h _ _ _ _ hn h₁, h₂, h₃, fun t ht => ⟨(h₄ t ht).1, (h₄ t ht).2.1, fun r hr => ?_⟩, h₅⟩
    have h₆ := (h₄ t ht).2.2
    rw [hA.reserved] at hr h₆
    exact (reserved_mono hn (hA.wf _ _ _ h₁).1 (fun q hq => (h₆ q hq).symm) r hr).symm

theorem StackMono.withFns {A : Abi isa} (h : StackMono A) (fns : List String) : StackMono (A.withFns fns) := by
  cases fns with
  | nil => exact h
  | cons => exact h

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits}
  {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {n N : Nat}

/-- A contract's precondition, with less of the stack. -/
theorem contract_pre_mono (hA : ScrubAbiCore A) (hm : StackMono A) (hn : n ≤ N) {s : State}
    (hs : (sig.contract A pre post wa N leak).pre s) : (sig.contract A pre post wa n leak).pre s := by
  have hst := (contract_pre_scrub hA hs).1
  simp only [Sig.contract] at hs ⊢
  split at hs
  · exact hs.elim
  · obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpr⟩ := hs
    rw [hA.reserved] at hres ⊢
    exact ⟨hm _ _ _ _ hn hwf, hrd, hwr, hpw,
      fun q hq a ha => reserved_mono hn hst (fun y hy => hres y hy a ha) q hq, hnw, hpr⟩

/-- A function verified with `n` bytes of stack is verified with more. -/
theorem _root_.VG.X86_64.Verified.raise {c : Prog isa} (hA : ScrubAbiCore A) (hm : StackMono A) (hn : n ≤ N)
    (h : Verified target c (sig.contract A pre post wa n leak))
    (hsat : ∃ s, (sig.contract A pre post wa N leak).pre s) :
    Verified target c (sig.contract A pre post wa N leak) :=
  h.of_implies ⟨fun _ => contract_pre_mono hA hm hn, fun _ _ _ q => q, fun _ _ _ _ q => q, hsat⟩

open VG.Impl.Frame.X86_64 GoFramed in
/-- `c`, which uses `n ≤ N` bytes of stack, followed by the cleanup of `N` that it
shares, inside Go's frame record: `hP` gives the calling convention `A` inside the
record from `K` outside. -/
theorem goFramed_sharedP {K : Contract isa} {c : Prog isa} {v : VecLevel} {rb : Nat}
    (hP : GoPair K (sig.contract A pre post wa N leak) N) (hA : ScrubAbiCore A) (hm : StackMono A)
    (h : Verified target c (sig.contract A pre post wa n leak)) (hpost : PostOut (sig.contract A pre post wa N leak) rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ n)
    (hlv : c.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true) (hmx : MxSame c)
    (hin' : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ f ∈ UpperLock.inames c, s₁.syms f = s₂.syms f)
    (hin : ∀ s₁ s₂, K.pub s₁ s₂ → ∀ f ∈ UpperLock.inames c, s₁.syms f = s₂.syms f)
    (hfp : noFp c = true) (hsat : ∃ s, K.pre s)
    (hn : n ≤ N := by decide) (hs : clearAllSide N rb = true := by decide) (hrb : sig.retBits A.ptrBits = rb := by rfl)
    (h64 : N + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (goFramed (scrubAllShared v rb N c)) K rb := by
  have hS := scrubber_shared v hs
  have hd' := Nat.le_trans hd hn
  obtain ⟨hdS, hiS⟩ := hS.depth hd'
  have hV := Verified.raise hA hm hn h (hsat.imp' _ fun s hs => (hP.pre s hs).2.2)
  exact goFramed_scrubbedSP hP
    (hS.verified hA hV hpost hsp hd' hlv hmx (fun _ _ hp => hin' _ _ (contract_pub hp)) hfp hrb)
    (by rw [hiS]; exact hin) (SpSafe.of_all (hS.spSafe hsp)) hdS hpost hsat h64

open VG.Impl.Frame.X86_64 GoFramed in
/-- `goFramed_sharedP` for a function whose arguments are all in registers. -/
theorem goFramed_sharedS {c : Prog isa} {v : VecLevel} {rb : Nat} {K K' K'' : Contract isa}
    (h : Verified target c K) (hpost : PostOut K' rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ n)
    (hlv : c.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true) (hmx : MxSame c)
    (hin : ∀ s₁ s₂, A.pub s₁ s₂ → ∀ f ∈ UpperLock.inames c, s₁.syms f = s₂.syms f) (hfp : noFp c = true)
    (hF : GoAbi A) (hsat : ∃ s, K''.pre s)
    (hK : K = sig.contract A pre post wa n leak := by sig_rfl)
    (hK' : K' = sig.contract A pre post wa N leak := by sig_rfl)
    (hK'' : K'' = sig.contract A pre post wa (N + 16) leak := by sig_rfl)
    (hk : (sig.words A.ptrBits).length ≤ 6 := by decide)
    (hn : n ≤ N := by decide) (hs : clearAllSide N rb = true := by decide) (hrb : sig.retBits A.ptrBits = rb := by rfl)
    (h64 : N + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (goFramed (scrubAllShared v rb N c)) K'' rb := by
  subst hK hK' hK''
  have hS := scrubber_shared v hs
  have hd' := Nat.le_trans hd hn
  obtain ⟨hdS, hiS⟩ := hS.depth hd'
  have hsat' := hsat.imp fun _ => hF.preMono hk (Nat.le_add_right N 16)
  have hV := h.of_implies ⟨fun _ => hF.preMono hk hn, fun _ _ _ q => q, fun _ _ _ _ q => q, hsat'⟩
  exact goFramed_scrubbedS hF
    (hS.verified hF.toScrubAbi hV hpost hsp hd' hlv hmx (fun _ _ hp => hin _ _ (contract_pub hp)) hfp hrb)
    (by rw [hiS]; exact hin) hk (SpSafe.of_all (hS.spSafe hsp)) hdS hpost hsat h64

open VG.Impl.Frame.X86_64 GoFramed in
/-- `goFramed_sharedS` for a function under `abi`, what the cleanup needs of its code
as `calleeSide`. -/
theorem goFramed_shared {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {c : Prog isa} {v : VecLevel}
    {rb : Nat} {K K' K'' : Contract isa}
    (h : Verified target c K) (hpost : PostOut K' rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hside : calleeSide c v.level n = true)
    (hsat : ∃ s, K''.pre s)
    (hK : K = sig.contract abi pre post wa n leak := by sig_rfl)
    (hK' : K' = sig.contract abi pre post wa N leak := by sig_rfl)
    (hK'' : K'' = sig.contract abi pre post wa (N + 16) leak := by sig_rfl)
    (hk : (sig.words abi.ptrBits).length ≤ 6 := by decide)
    (hn : n ≤ N := by decide) (hs : clearAllSide N rb = true := by decide) (hrb : sig.retBits abi.ptrBits = rb := by rfl)
    (h64 : N + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (goFramed (scrubAllShared v rb N c)) K'' rb := by
  subst hK''
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at hside
  obtain ⟨⟨hd, hi⟩, hin⟩ := hside
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) hi
  exact goFramed_sharedS (n := n) h hpost hsp hd hlv (mxSame_of_noLoad hmx)
    (fun _ _ _ _ hf => absurd (List.isEmpty_iff.mp hin ▸ hf) List.not_mem_nil) hfp GoAbi.plain hsat hK hK' rfl hk hn hs hrb h64

open VG.Impl.Frame.X86_64 GoFramed in
/-- `goFramed_sharedS` for a function that calls the functions `x :: xs` by their
addresses, and only those (`hin`). -/
theorem goVerifiedScrubbedFnsShared {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {x : String} {xs : List String} {c : Prog isa} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract (abi.withFns (x :: xs)) pre post wa n leak))
    (hpost : PostOut (sig.contract (abi.withFns (x :: xs)) pre post wa N leak) rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ n)
    (hlv : c.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true) (hmx : MxSame c)
    (hin : ∀ f ∈ UpperLock.inames c, f ∈ x :: xs) (hfp : noFp c = true)
    (hsat : ∃ s, (sig.contract abi pre post wa (N + 16) leak).pre s)
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hn : n ≤ N := by decide)
    (hs : clearAllSide N rb = true := by decide) (hrb : sig.retBits 64 = rb := by rfl)
    (h64 : N + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (goFramed (scrubAllShared v rb N c))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (N + 16) leak) rb :=
  goFramed_sharedS (A := abi.withFns (x :: xs)) h hpost hsp hd hlv hmx
    (fun _ _ hp f hf => (show _ ∧ ∀ g ∈ x :: xs, _ from hp).2 f (hin f hf)) hfp (goAbi_fns x xs) hsat rfl rfl rfl
    hk hn hs hrb h64

end

/-- What the cleanup needs of code over a stub that fills to `b`, as `calleeSide`. -/
theorem calleeSide_of_stubSide {ks k : Nat} {n : String → Nat} {a b : Prog isa} {stack : Nat}
    (hf : Fill k n a b) (hks : ks ≤ k) (ha : stubSide a ks n stack [] = true) : calleeSide b k stack = true := by
  obtain ⟨hd, hi⟩ := fill_facts hf ha
  simp only [stubSide, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hd, hf.side (side_mono hks ha.1.2)⟩, hi⟩

end VG.X86_64.Scrub

namespace VG.X86_64

open Scrub GoFramed
open VG.Impl.Frame.X86_64 (goFramed)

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
end

section
open VG.Impl.ForwardCall.X86_64

variable {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64}
  {wa : Bool} {stack bytes N j : Nat} {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

/-- `Scrubber.goSlottedR` for the shared cleanup of `N` bytes, which may be more than
the function uses. -/
theorem goVerifiedScrubbedSlottedRShared {name x : String} {xs : List String} {c c' : Prog isa}
    (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hc : Slotted (slotOffs j (x :: xs)) 0 c c')
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hside : calleeSide c v.level stack = true)
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hln : Sig.noLists sig.params = true)
    (hb : 8 * (j + (x :: xs).length) ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hN : stack + bytes + 8 ≤ N)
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
    (hsat : ∃ s, (sig.contract abi pre post wa (N + 16) leak).pre s)
    (hleak : LeakLocalP pre leak)
    (hrb : sig.retBits 64 = rb := by rfl) (hs : clearAllSide N rb = true := by decide)
    (h64 : N + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAllShared v rb N (forwardAt bytes j (x :: xs) name c')))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (N + 16) leak) rb := by
  obtain ⟨d, rfl⟩ : ∃ d, N = (stack + d) + bytes + 8 := ⟨N - (stack + bytes + 8), by omega⟩
  have h' := h.of_implies ⟨fun _ => Sig.contract_pre_stackR hk hln (Nat.le_add_right stack d), fun _ _ _ q => q,
    fun _ _ _ _ q => q, hsat.imp fun _ => Sig.contract_pre_stackR hk hln (by omega)⟩
  exact (scrubber_shared v hs).goSlottedR h' hc hsp (calleeSide_mono (Nat.le_refl _) (Nat.le_add_right stack d) hside)
    hk hln hb h64 hpre hpost hpostOut hsat hleak hrb

end

end VG.X86_64
