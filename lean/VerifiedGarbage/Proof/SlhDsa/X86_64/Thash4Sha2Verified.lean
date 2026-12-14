module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Correct
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Avx
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on x86-64: SHA2's `thash4`, what `Verified` needs of it

For a step meeting `StepOk`: the facts of the calling convention
(`verified_of`, from `correct`: the return address is outside the regions
the code changes), the agreement of two runs from public arguments in the
taint `Thash4Avx.τ₀` (`agree₀`), from which each implementation's constant
time follows by the taint analysis, and a state satisfying the
precondition (`sat_pre`), whose `work` holds the hash value after the block
of the key of zeros.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Thash4Sha2

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Proof.SlhDsa.X86_64 (sha2Fam Thash4Pre thash4Contract thash4Changes msg outAt retR workLen tabMem)
open VG.Proof.SlhDsa.X86_64.Thash4Avx (τ₀ ret_below)

variable {stk : Nat}

/-! ## The calling convention -/

/-- The return address is outside every region `thash4` may change. -/
theorem ret_changes {σ : State} (hp : Thash4Pre sha2Fam 16 stk σ) (hk : stk + 8 ≤ 2 ^ 64) :
    ∀ r ∈ thash4Changes 16 stk σ, Region.Disjoint (retR σ) r := by
  intro r hr
  simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨k, hk', rfl⟩ | rfl | rfl | rfl
  · exact hp.ret_lanes.sub_right (out_sub hp hk')
  · exact hp.ret_work.sub_right (Region.sub_prefix (by decide))
  · exact hp.ret_work.sub_right (Offset.sub_base _ (by decide))
  · exact ret_below _ hk

/-- The first part of `Verified`, for `thash4 step` with a step that meets
`StepOk` and code that never loads MXCSR. -/
theorem hv_of {step : Prog isa} (hk : stk + 8 ≤ 2 ^ 64)
    (hst : ∀ σ, Thash4Pre sha2Fam 16 stk σ → StepOk σ step stk)
    (hmx : (thash4 step).allInstrs (fun i => !loadsMxcsr i) = true) :
    ∀ s, (thash4Contract sha2Fam 16 stk).pre s →
      ∃ t s', Exec isa (thash4 step) s t s' ∧ abiPreserved s s' ∧ (thash4Contract sha2Fam 16 stk).post s s' := by
  intro s hs
  obtain ⟨t, s', he, h1, h2, h3⟩ := correct hs (hst s hs)
  refine ⟨t, s', he, abiPreserved_of_exec hmx he ⟨h3, ?_⟩, h1, h2⟩
  exact h2.readW (r := retR s) (by simp [Region.Contains]) (ret_changes hs hk) (by decide)

/-! ## Constant time -/

theorem wf₀ {s : State} (h : Thash4Pre sha2Fam 16 stk s) : X86_64.Taint.Wf τ₀ s := by
  have hl : 4 * (s.gpr .rsi).toNat ≤ 2 ^ 64 := by have := (dims h).lanes_fit; simp only [str] at this; omega
  refine ⟨fun _ => ⟨by simp [h.wr, τ₀], by simp [h.wr, h.lanes_work], ?_⟩, fun p hp => ?_⟩
  · simp only [h.wr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · exact hl
    · simp [workLen]
  · simp only [τ₀, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [X86_64.Taint.region, h.wr]

theorem agree₀ {s₁ s₂ : State} (h₁ : Thash4Pre sha2Fam 16 stk s₁) (h₂ : Thash4Pre sha2Fam 16 stk s₂)
    (hpub : (thash4Contract sha2Fam 16 stk).pub s₁ s₂) : X86_64.Taint.Agree τ₀ s₁ s₂ := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpub
  refine ⟨⟨fun r hr => ?_, fun h => by cases h⟩, fun _ => ?_, wf₀ h₁, wf₀ h₂, ?_, ?_,
    X86_64.Taint.noLo, X86_64.Taint.noXr, X86_64.Taint.noKr⟩
  · simp only [τ₀, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption
  · rw [h₁.wr, h₂.wr, p1, p2, p5]
  · intro sl h; simp [τ₀] at h
  · intro sl h; simp [τ₀] at h

/-! ## A state satisfying the precondition -/

/-- `work`'s address in the witness. -/
abbrev satW : Addr := 0x100000

/-- A state satisfying the precondition: four lanes of 128 bytes, messages of
64 bytes, and `work` holding the hash value after the block of the key of
zeros. -/
def sat : State where
  gpr r := match r with
    | .rdi => 0x10000 | .rsi => 128 | .rdx => 64 | .rcx => 0x10000 + BitVec.ofNat 64 48 | .r8 => satW
    | .rsp => 0x200000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := tabMem (sha2Fam.sat 16) satW
  rd := []
  wr := [⟨0x10000, 512⟩, ⟨satW, 2400⟩]

theorem sat_pre : Thash4Pre sha2Fam 16 8 sat where
  rd := rfl
  wr := rfl
  lanes_work := Region.disjoint_of_sep (by
    show Region.sep ⟨(0x10000 : Addr), 4 * (128 : BitVec 64).toNat⟩ ⟨0x100000, workLen⟩ = true; decide)
  ret_lanes := Region.disjoint_of_sep (by
    show Region.sep ⟨(0x200000 : Addr), 8⟩ ⟨0x10000, 4 * (128 : BitVec 64).toNat⟩ = true; decide)
  ret_work := Region.disjoint_of_sep (by show Region.sep ⟨(0x200000 : Addr), 8⟩ ⟨0x100000, workLen⟩ = true; decide)
  stk_lanes := Region.disjoint_of_sep (by
    show Region.sep ⟨(0x200000 : Addr) - BitVec.ofNat 64 8, 8⟩ ⟨0x10000, 4 * (128 : BitVec 64).toNat⟩ = true; decide)
  stk_work := Region.disjoint_of_sep (by
    show Region.sep ⟨(0x200000 : Addr) - BitVec.ofNat 64 8, 8⟩ ⟨0x100000, workLen⟩ = true; decide)
  lanes_fit := by show (0x10000 : BitVec 64).toNat + 4 * (128 : BitVec 64).toNat ≤ 2 ^ 64; decide
  work_fit := by show (0x100000 : BitVec 64).toNat + workLen ≤ 2 ^ 64; decide
  len_pos := by show 0 < (64 : BitVec 64).toNat; decide
  len_mod := by show (64 : BitVec 64).toNat % 8 = 0; decide
  len_le := by show (64 : BitVec 64).toNat ≤ (128 : BitVec 64).toNat; decide
  out_eq := rfl
  out_fit := by show 16 + 32 + 16 ≤ (128 : BitVec 64).toNat; decide
  rc := ⟨_, sha2Fam.sat_tab 16 satW⟩
  len_ok := by show 16 + 40 ≤ (64 : BitVec 64).toNat ∧ (64 : BitVec 64).toNat ≤ 16 + 592; decide

/-! ## `Verified` -/

theorem verified_of {step : Prog isa} (hst : ∀ σ, Thash4Pre sha2Fam 16 8 σ → StepOk σ step 8)
    (hmx : (thash4 step).allInstrs (fun i => !loadsMxcsr i) = true)
    (hct : ConstantTime isa (thash4Contract sha2Fam 16 8).pre (thash4Contract sha2Fam 16 8).pub (thash4 step)) :
    Verified X86_64.target (thash4 step) (thash4Contract sha2Fam 16 8) :=
  ⟨hv_of (by decide) hst hmx, hct, ⟨_, sat_pre⟩⟩

end VG.Proof.SlhDsa.X86_64.Thash4Sha2
