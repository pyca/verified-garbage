module

public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Spec.Cbc.Contract
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# Calling a function as emitted, its cleanup included (64-bit RISC-V)

A function that another calls is usually emitted twice: on its own, as
`scrubAll`'s cleanup around its code, and as an internal function of the code
alone, which its callers call. A caller can call the function as emitted
instead, so that only one copy of the code is emitted, if it knows what the
cleanup leaves: `scrubAll_ok` and `scrubAll_ct` give the cleaned-up code the
register-form contract `k` of the code itself, if `k` reserves `stack` bytes
below an aligned `sp` and its postcondition does not read the memory there,
which the cleanup zeroes. The cleanup clears only caller-saved registers
(`not_scratch_preserved`), and its trace is a function of `sp` (`tail_run`).
-/

@[expose] public section

open VG.Impl.Scrub.RISCV64

namespace VG.RISCV64.Scrub

/-- What a run of `c` gives under `k`, `scrubAll` gives too, if `k`'s
precondition leaves `stack` bytes below an aligned `sp` and its
postcondition does not read them. -/
theorem scrubAll_ok {k : Contract isa} {c : Prog isa} {stack : Nat} (h16 : stack % 16 = 0)
    (hok : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hsp : ∀ s, k.pre s → stack ≤ s.sp.toNat ∧ s.sp.toNat % 16 = 0)
    (hpost : ∀ s u u', k.pre s → k.post s u → Frame [below s.sp stack] u.mem u'.mem → k.post s u') :
    ∀ s, k.pre s → ∃ t s', Exec isa (scrubAll 0 stack c) s t s' ∧ abiPreserved s s' ∧ k.post s s' := by
  intro s hs
  obtain ⟨t, u, he, ha, hq⟩ := hok s hs
  obtain ⟨hst, h16s⟩ := hsp s hs
  have e := tail_run (rb := 0) (by decide) (chunks_valid h16) u
    (by rw [chunks_sum, ha.2.1]; exact hst) (by rw [ha.2.1]; exact h16s)
  refine ⟨_, _, .seq he e, ⟨fun r hr => ?_, ha.2.1, ?_⟩, hpost s u _ hs hq fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := not_scratch_preserved r hr
    show finG 0 u.gpr r = _
    simp only [finG, h1, h2, ite_false]
    exact ha.1 r hr
  · show finG 0 u.gpr .ra = _
    simp only [finG, show Reg.ra ∉ scratchRegs by decide, ite_false, show Reg.ra ≠ .a0 by decide]
    exact ha.2.2
  · show wipeMem (chunks stack) u.sp u.unknowns u.mem x = u.mem x
    rw [wipeMem_below, chunks_sum, ha.2.1]
    simp only [hx _ (List.mem_singleton_self _), ite_false]

/-- `scrubAll` is constant time under `k` if the code is and `k`'s public
part fixes `sp`. -/
theorem scrubAll_ct {k : Contract isa} {c : Prog isa} {stack : Nat} (h16 : stack % 16 = 0)
    (hok : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hsp : ∀ s, k.pre s → stack ≤ s.sp.toNat ∧ s.sp.toNat % 16 = 0)
    (hct : ConstantTime isa k.pre k.pub c) (hpub : ∀ a b, k.pub a b → a.sp = b.sp) :
    ConstantTime isa k.pre k.pub (scrubAll 0 stack c) := by
  have tl : ∀ s t u, k.pre s → Exec isa c s t u → ∀ t' u',
      Exec isa (scrubTail 0 (chunks stack)) u t' u' → t' = tailTr (chunks stack) s.sp := by
    intro s t u hs he t' u' e
    obtain ⟨t₀, u₀, he₀, ha, -⟩ := hok s hs
    obtain ⟨-, rfl⟩ := Exec.det he he₀
    obtain ⟨hst, h16s⟩ := hsp s hs
    have e' := tail_run (rb := 0) (by decide) (chunks_valid h16) u
      (by rw [chunks_sum, ha.2.1]; exact hst) (by rw [ha.2.1]; exact h16s)
    rw [(Exec.det e e').1, ha.2.1]
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  cases e₁ with | seq a₁ b₁ =>
  cases e₂ with | seq a₂ b₂ =>
  rw [hct _ _ _ _ _ _ h₁ h₂ hp a₁ a₂, tl _ _ _ h₁ a₁ _ _ b₁, tl _ _ _ h₂ a₂ _ _ b₂, hpub _ _ hp]

/-! ## A cleanup that clears no stack

`scrubAll rb 0` clears only registers, so it needs nothing of `sp`. -/

theorem tail_run_nil {rb : Nat} (hrb : rb ≤ 64) (u : State) :
    Exec isa (scrubTail rb []) u (tailTr [] u.sp) { u with gpr := finG rb u.gpr } := by
  have h₀ : execBlock isa [zeroR .t0] u =
      some ({ u with gpr := fun r => if r ∈ [Reg.t0] then 0 else u.gpr r }, []) := zeroRs_run [.t0] u
  generalize hu₁ : ({ u with gpr := fun r => if r ∈ [Reg.t0] then 0 else u.gpr r } : State) = u₁ at h₀
  have hsp : u₁.sp = u.sp := by rw [← hu₁]
  have hg₁ : ∀ r, r ≠ .t0 → u₁.gpr r = u.gpr r := fun r hr => by rw [← hu₁]; simp [hr]
  have hw : Exec isa (wipe []) u₁ [] u₁ := .block rfl
  have hc := execBlock_append (M := isa) (retFix rb) (scratchRegs.map zeroR) u₁
  rw [retFix_run hrb, Option.bind_some, zeroRs_run] at hc
  have e := Exec.seq (.block h₀) (.seq hw (.block hc))
  have eg : (fun r => if r ∈ scratchRegs then 0 else
      (fun r => if r = Reg.a0 then fixA rb (u₁.gpr .a0) else u₁.gpr r) r) = finG rb u.gpr := by
    funext r
    simp only [finG]
    by_cases h : r ∈ scratchRegs
    · simp [h]
    · have h0 : r ≠ .t0 := fun e => h (e ▸ by decide)
      simp only [h, ite_false, hg₁ r h0, hg₁ .a0 (by decide)]
  have et : ([] ++ ([] ++ ([] ++ []))) = tailTr [] u.sp := by
    simp [tailTr, wipeTr]
  simp only at e
  rw [eg, et] at e
  subst hu₁
  exact e

/-- `scrubAll_ok` for a cleanup that clears no stack. -/
theorem scrubAll0_ok {k : Contract isa} {c : Prog isa}
    (hok : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hpost : ∀ s u u', k.pre s → k.post s u → u'.mem = u.mem → k.post s u') :
    ∀ s, k.pre s → ∃ t s', Exec isa (scrubAll 0 0 c) s t s' ∧ abiPreserved s s' ∧ k.post s s' := by
  intro s hs
  obtain ⟨t, u, he, ha, hq⟩ := hok s hs
  have e := tail_run_nil (rb := 0) (by decide) u
  refine ⟨_, _, .seq he e, ⟨fun r hr => ?_, ha.2.1, ?_⟩, hpost s u _ hs hq rfl⟩
  · obtain ⟨h1, h2⟩ := not_scratch_preserved r hr
    show finG 0 u.gpr r = _
    simp only [finG, h1, h2, ite_false]
    exact ha.1 r hr
  · show finG 0 u.gpr .ra = _
    simp only [finG, show Reg.ra ∉ scratchRegs by decide, ite_false, show Reg.ra ≠ .a0 by decide]
    exact ha.2.2

/-- `scrubAll_ct` for a cleanup that clears no stack. -/
theorem scrubAll0_ct {k : Contract isa} {c : Prog isa}
    (hct : ConstantTime isa k.pre k.pub c) (hpub : ∀ a b, k.pub a b → a.sp = b.sp)
    (hsp : ∀ s t u, k.pre s → Exec isa c s t u → u.sp = s.sp) :
    ConstantTime isa k.pre k.pub (scrubAll 0 0 c) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  cases e₁ with | seq a₁ b₁ =>
  cases e₂ with | seq a₂ b₂ =>
  rw [hct _ _ _ _ _ _ h₁ h₂ hp a₁ a₂, (Exec.det b₁ (tail_run_nil (by decide) _)).1,
    (Exec.det b₂ (tail_run_nil (by decide) _)).1, hsp _ _ _ h₁ a₁, hsp _ _ _ h₂ a₂, hpub _ _ hp]

/-! ## Buffers apart from the cleared stack

The postconditions of the modes read the chaining value and the blocks, which
their preconditions keep apart from the stack the cleanup clears. -/

theorem bytesAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, n⟩ r) (hn : n ≤ 2 ^ 64) :
    Spec.Aes.bytesAt m' p n = Spec.Aes.bytesAt m p n := by
  simp only [Spec.Aes.bytesAt]
  exact List.map_congr_left fun i hi => hf.bytes (R := ⟨p, n⟩) hd hn (List.mem_range.mp hi)

theorem cbcBlocksAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, 16 * n⟩ r) (hn : 16 * n ≤ 2 ^ 64) :
    Spec.Cbc.blocksAt m' p n = Spec.Cbc.blocksAt m p n := by
  simp only [Spec.Cbc.blocksAt, Spec.Aes.bytesAt]
  refine List.map_congr_left fun i hi => List.map_congr_left fun j hj => ?_
  have := List.mem_range.mp hi
  have := List.mem_range.mp hj
  rw [Offset.add_add]
  exact hf.bytes (R := ⟨p, 16 * n⟩) hd hn (show 16 * i + j < 16 * n by omega)

end VG.RISCV64.Scrub
