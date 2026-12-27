module

public import VerifiedGarbage.Proof.EntropyRequest
public import VerifiedGarbage.Proof.RsaKeyGen.PPC64LE.Search.Contract
public import VerifiedGarbage.Proof.RsaKeyGen.SearchContract
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.RsaKeyGen.TrialTable32
meta import VerifiedGarbage.Proof.Framework.Contract

-- separate module: its proofs build in parallel with those of `Correct` and `CT`, which `Verified` also imports

/-! # The search's contract is its shared callable contract (PPC64LE)

Under `abi` for the state without the table (`search_implies_pre₀` and the
others), then under `abi.withConsts tables` (`pre_consts`, `post_consts`,
`pub_consts`).
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.PPC64LE.Search

open VG VG.PPC64LE VG.Spec.RsaKeyGen

theorem stackArgs_four (s : State) : List.map (stackArg s) (List.range 4) =
    [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3] := rfl

private theorem tables_eq' :
    tables = [(Impl.RsaKeyGen.TrialTable32.symbol, Impl.RsaKeyGen.TrialTable32.packed)] := rfl

/-! ## A state satisfying the precondition -/

private theorem packed_length' : Impl.RsaKeyGen.TrialTable32.packed.length = 1024 :=
  Proof.RsaKeyGen.TrialTable32.packed_length

/-- The state's words and the stack arguments: `rand_len` 0, `scratch` at
`0x10000`, `scratch_len` 544 and the state at `0x4000`, at `0x8060`; the
state's words 0, 32 and `32769 · 32`. -/
def satSmall : Mem := fun a =>
  if a = 0x806A then 1 else if a = 0x8070 then 0x20 else if a = 0x8071 then 2
  else if a = 0x8079 then 0x40 else if a = 0x4008 then 0x20 else if a = 0x4010 then 0x20
  else if a = 0x4012 then 0x10 else 0

/-- The witness's memory: the small words, and the table at `0x20000`
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def satMem : Mem := fun a =>
  if (a - 0x4000).toNat < 0x4080 then satSmall a else constMem 0x20000 Impl.RsaKeyGen.TrialTable32.packed a

theorem satMem_held : ∀ i < Impl.RsaKeyGen.TrialTable32.packed.length,
    satMem.readW (0x20000 + BitVec.ofNat 64 (8 * i)) 64 = Impl.RsaKeyGen.TrialTable32.packed.getD i 0 := by
  intro i hi
  rw [← constMem_held _ _ (by rw [packed_length']; decide) i hi]
  refine Mem.readW_congr fun j hj => ?_
  have hn : ¬ (0x20000 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j - 0x4000 : Addr).toNat < 0x4080 := by
    rw [packed_length'] at hi
    simp only [Nat.reduceDiv] at hj
    have h1 : (0x20000 : Addr).toNat = 131072 := rfl
    have h2 : (0x4000 : Addr).toNat = 16384 := rfl
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, h1, h2]
    omega_using [hi, hj]
  unfold satMem
  simp only [hn, ↓reduceIte]

theorem satMem_small (a : Addr) (ha : (a - 0x4000).toNat + 8 ≤ 0x4080) :
    satMem.readW a 64 = satSmall.readW a 64 := by
  refine Mem.readW_congr fun j hj => ?_
  have hn : (a + BitVec.ofNat 64 j - 0x4000 : Addr).toNat < 0x4080 := by
    simp only [Nat.reduceDiv] at hj
    have h2 : (0x4000 : Addr).toNat = 16384 := rfl
    have := a.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, h2] at ha ⊢
    omega_using [hj, ha]
  unfold satMem
  simp only [hn, ↓reduceIte]

/-- A 32-byte prime, `e = 0` of one octet, no other prime, an empty tape,
disjoint buffers, the state's words for the width, and the table. -/
def satState : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 32 | .r5 => 0x2000 | .r6 => 0x3000 | .r7 => 1 | .r8 => 0x5000
    | .r10 => 0x7000 | _ => 0
  lr := 0
  sp := 0x8000
  mem := satMem
  rd := [⟨0x3000, 1⟩, ⟨0x5000, 0⟩, ⟨0x7000, 0⟩, ⟨0x8060, 32⟩, ⟨0x20000, 8192⟩]
  wr := [⟨0x1000, 32⟩, ⟨0x2000, 8⟩, ⟨0x10000, 544 * 8⟩, ⟨0x4000, 32⟩]
  syms _ := 0x20000

theorem sat_arg (i : Nat) (hi : i < 4) :
    stackArg satState i = satSmall.readW (0x8000 + BitVec.ofNat 64 (32 + 8 * (8 + i))) 64 := by
  refine satMem_small _ ?_
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega_using [hi]
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem sat_arg0 : stackArg satState 0 = 0 := (sat_arg 0 (by decide)).trans (by decide)
theorem sat_arg1 : stackArg satState 1 = 0x10000 := (sat_arg 1 (by decide)).trans (by decide)
theorem sat_arg2 : stackArg satState 2 = 544 := (sat_arg 2 (by decide)).trans (by decide)
theorem sat_arg3 : stackArg satState 3 = 0x4000 := (sat_arg 3 (by decide)).trans (by decide)
theorem sat_w0 : satMem.readW 0x4000 64 = 0 := (satMem_small _ (by decide)).trans (by decide)
theorem sat_w8 : satMem.readW (0x4000 + 8) 64 = 32 := (satMem_small _ (by decide)).trans (by decide)
theorem sat_w16 : satMem.readW (0x4000 + 16) 64 = BitVec.ofNat 64 (primeEntropy 32) :=
  (satMem_small _ (by decide)).trans (by decide)

theorem sat_base : (primeSearchContract abi stackUse).pre (stripConsts tables satState) := by
  have a0 : stackArg (stripConsts tables satState) 0 = 0 := sat_arg0
  have a1 : stackArg (stripConsts tables satState) 1 = 0x10000 := sat_arg1
  have a2 : stackArg (stripConsts tables satState) 2 = 544 := sat_arg2
  have a3 : stackArg (stripConsts tables satState) 3 = 0x4000 := sat_arg3
  have w0 : (stripConsts tables satState).mem.readW 0x4000 64 = 0 := sat_w0
  have w8 : (stripConsts tables satState).mem.readW (0x4000 + 8) 64 = 32 := sat_w8
  have w16 : (stripConsts tables satState).mem.readW (0x4000 + 16) 64 = BitVec.ofNat 64 (primeEntropy 32) :=
    sat_w16
  unfold primeSearchContract
  refine Sig.contract_pre_of_check (by decide +kernel) ?_
  sig_reduce [primeSearchSig, abi, argRegs, stackArgs_four, List.append_eq, a0, a1, a2, a3, w0, w8, w16]
  sig_and_intros
  all_goals first
    | decide +kernel
    | trivial

theorem sat_consts : ConstsOk tables stackUse satState := by
  have hl := packed_length'
  have held := satMem_held
  rw [tables_eq']
  generalize Impl.RsaKeyGen.TrialTable32.packed = W at hl held ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [constRegs, Abi.constRegions_cons, Abi.constRegions_nil, hl]; rfl
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact held
  · rw [constRegs, Abi.constRegions_cons, Abi.constRegions_nil, hl]
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    refine ⟨by decide, fun r hr => ?_, fun r hr => ?_⟩
    · change r ∈ [⟨0x1000, 32⟩, ⟨0x2000, 8⟩, ⟨0x10000, 544 * 8⟩, ⟨0x4000, 32⟩] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
    · change r ∈ stackBelow 0x8000 stackUse ++ [(⟨0x8000 + 16, 8⟩ : Region)] at hr
      simp only [stackBelow, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · rw [constRegs, Abi.constRegions_cons, Abi.constRegions_nil, hl]
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    decide

theorem sat : (primeSearchContract (abi.withConsts tables) stackUse).pre satState := by
  unfold primeSearchContract
  rw [tables_eq']
  have h₁ := sat_base
  have h₂ := sat_consts
  unfold primeSearchContract at h₁
  rw [tables_eq'] at h₁ h₂
  exact pre_consts.mpr ⟨h₁, h₂⟩

end VG.Proof.RsaKeyGen.PPC64LE.Search
