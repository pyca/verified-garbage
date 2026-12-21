module

public import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-!
# Code verified but for the link register (AArch64)

The code of a function that calls others, before it has the frame that saves its
return address: it meets its contract, but the calls overwrite `x30`. Its frame gives
that back: the frame record's (`VerifiedLr.framedL`), or that of a function of Go's
(`goVerified`, `Proof/Framework/AArch64/GoEntry.lean`).
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.Frame.AArch64 VG.AArch64.Scrub VG.Impl.Scrub.AArch64

/-- `abiPreserved`, but for the link register. -/
def abiPreservedLr (s s' : State) : Prop :=
  (∀ r ∈ preserved, r ≠ .x30 → s'.gpr r = s.gpr r) ∧ s'.sp = s.sp ∧
    ∀ r ∈ preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64

/-- `Verified`, but for the link register. -/
def VerifiedLr (c : Prog isa) (k : Contract isa) : Prop :=
  (∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreservedLr s s' ∧ k.post s s') ∧
    ConstantTime isa k.pre k.pub c ∧ ∃ s, k.pre s

theorem _root_.VG.Verified.lr {c : Prog isa} {k : Contract isa} (h : Verified target c k) : VerifiedLr c k :=
  ⟨fun s hs => by obtain ⟨t, s', e, ha, hq⟩ := h.1 s hs; exact ⟨t, s', e, ⟨fun r hr _ => ha.1 r hr, ha.2⟩, hq⟩, h.2⟩

section
variable {A : Abi isa} {sig : Sig} {K : Nat → Contract isa} {stack : Nat} {c : Prog isa}

/-- A contract's postcondition reads no register but the result's. -/
theorem contract_post_regs {pre post wa leak} (hA : FrameAbi A) {s u u' : State} (hm : u'.mem = u.mem)
    (hr : u'.gpr .x0 = u.gpr .x0) (h : (sig.contract A pre post wa stack leak).post s u) :
    (sig.contract A pre post wa stack leak).post s u' := by
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h
  · simpa only [hA.mem, hA.ret, hm, hr] using h

/-- What a run of `framed c` does, of code verified but for the link register. -/
theorem framed_runsLr {pre post wa leak} (hA : FrameAbi A) (h : VerifiedLr c (sig.contract A pre post wa stack leak))
    (hk : (sig.words A.ptrBits).length ≤ 8) {s : State} (hs : (sig.contract A pre post wa (stack + 16) leak).pre s) :
    ∃ t u m, Exec isa c (inner s) t u ∧ abiPreservedLr (inner s) u ∧
      (sig.contract A pre post wa stack leak).post (inner s) u ∧
      Exec isa (framed c) s
        ((addrs (.pushPair .x29 .x30 16) s).map .addr ++ t ++ (addrs (.popPair .x29 .x30 16) u).map .addr) (framedEnd s u m) ∧
      ∀ x, m x = if (record s).Contains x 1 then
        lose (withRecord s) (s.sp - BitVec.ofNat 64 16) 16 u.unknowns x else u.mem x := by
  obtain ⟨h₁, h₂, h₃⟩ := hA.contractPre hk hs
  obtain ⟨t, u, he, ha, hq⟩ := h.1 _ h₃
  obtain ⟨m, hm⟩ := framed_run h₁ h₂ he
  exact ⟨t, u, m, he, ha, hq, hm⟩

/-- `Verified.framedL`, of code verified but for the link register, which the frame gives back. -/
theorem VerifiedLr.framedL (hA : FrameAbi A) (hl : LocalContract A sig K) (h : VerifiedLr c (K stack))
    (hk : (sig.words A.ptrBits).length ≤ 8) (hsat : ∃ s, (K (stack + 16)).pre s) :
    Verified target (framed c) (K (stack + 16)) := by
  obtain ⟨pre, post, wa, leak, hK, hl⟩ := hl
  rw [hK] at h hsat ⊢
  have hpost := hA.kept_of_out (stack := stack) (wa := wa) (leak := leak) hk fun vs m m₁ m₂ r hv hp ha hq =>
    hl.onExit vs m m₁ m₂ r hv ha hp hq
  have run := fun s => framed_runsLr (s := s) hA h hk
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, m, -, ha, hq, e, hm⟩ := run s hs
    refine ⟨_, _, e, ⟨fun r hr => ?_, rfl, ha.2.2⟩, hpost s u m hs hq fun x hx => ?_⟩
    · have h29 : r ≠ .x29 := by rintro rfl; exact absurd hr (by decide)
      by_cases h30 : r = .x30
      · subst h30; rfl
      · have := ha.1 r hr h30
        simp only [inner, h29, ite_false] at this
        simp only [framedEnd, h29, h30, ite_false]; exact this
    · rw [hm, ite_eq_right hx]
  · obtain ⟨u₁, v₁, m₁, f₁, a₁, -, x₁, -⟩ := run s₁ h₁
    obtain ⟨u₂, v₂, m₂, f₂, a₂, -, x₂, -⟩ := run s₂ h₂
    obtain ⟨hsp, hp'⟩ := hA.contractPub hk hp
    have hv : v₁.sp = v₂.sp := by
      rw [a₁.2.1, a₂.2.1]; show _ - _ = _ - _; rw [hsp]
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1,
      h.2.1 _ _ _ _ _ _ (hA.contractPre hk h₁).2.2 (hA.contractPre hk h₂).2.2 hp' f₁ f₂]
    simp only [addrs, hsp, hv]

end

/-- `Verified.scrubAllG0`, of code verified but for the link register. -/
theorem VerifiedLr.scrubAllG0 {b : Bool} {c : Prog isa} {k : Contract isa} {rb : Nat} {cl : Clear} (hwf : cl.WF)
    (h : VerifiedLr c k) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) (hk : ScrubAllOk k 0 rb) :
    VerifiedLr (withRet rb (.seq c (clearCode b cl))) k := by
  obtain ⟨hcor, hct, hsat⟩ := h
  have hrun : ∀ s, k.pre s → ∃ t u g,
      Exec isa c s t u ∧ abiPreservedLr s u ∧ k.post s u ∧
      Exec isa (withRet rb (.seq c (clearCode b cl))) s ((t ++ []) ++ []) { clearedOf b cl u with gpr := g } ∧
      (∀ q, q ≠ .x0 → g q = (clearedOf b cl u).gpr q) ∧ (g .x0).setWidth rb = ((clearedOf b cl u).gpr .x0).setWidth rb := by
    intro s hs
    obtain ⟨t, u, he, ha, hq⟩ := hcor s hs
    obtain ⟨g, hg, hgq, -, hgx⟩ := retFix_hi hrb (clearedOf b cl u)
    exact ⟨t, u, g, he, ha, hq, Exec.seq (Exec.seq he (clearCode_run hwf u)) (Exec.block hg), hgq, hgx⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, g, -, ha, hq, e, hgq, hgx⟩ := hrun s hs
    obtain ⟨-, -, fs, fm, -⟩ := clearedOf_frame b cl u
    refine ⟨_, _, e, ⟨fun q hq' h30 => ?_, fs.trans ha.2.1, fun w hw => ?_⟩, ?_⟩
    · have h0 : q ≠ .x0 := by rintro rfl; simp [preserved] at hq'
      show g q = _
      rw [hgq q h0, clearedOf_gpr hwf u (preserved_not_all q hq')]; exact ha.1 q hq' h30
    · exact (clearedOf_lo hwf u (hi_of_preservedV w hw)).trans (ha.2.2 w hw)
    · refine hk.post s u _ hs hq (fun a _ => congrFun fm a) ?_
      show (g .x0).setWidth rb = _
      rw [hgx, clearedOf_gpr hwf u (by decide)]
  · obtain ⟨_, u₁, g₁, f₁, -, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨_, u₂, g₂, f₂, -, -, x₂, -⟩ := hrun s₂ h₂
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, hct _ _ _ _ _ _ h₁ h₂ hp f₁ f₂]

end VG.AArch64
