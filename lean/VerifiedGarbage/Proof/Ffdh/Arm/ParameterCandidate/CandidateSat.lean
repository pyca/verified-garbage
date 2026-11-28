module

public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CandidatePre
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Ffdh.Contract
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Lit
import Batteries.Logic
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Spec.Ffdh.SievedContract

/-! The public ARMv7 candidate contract has a concrete allowed call. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm
open VG.Impl.Ffdh.Arm.ParameterCandidate (trialConsts trialSym trialWords)

def trialWitnessMem (fallback : Mem) : Mem := fun a =>
  if 0x100000 ≤ a.toNat ∧ a.toNat < 0x101000 then VG.constMem 0x100000 trialWords a else fallback a

theorem trialWitnessConsts (s : State) (stack : Nat) (fallback : Mem)
    (addr : s.syms trialSym = 0x100000) (memory : s.mem = trialWitnessMem fallback)
    (write : ∀ r ∈ s.wr, (⟨0x100000, 4096⟩ : Region).Disjoint r)
    (reserved : ∀ r ∈ abi.reserved stack s, (⟨0x100000, 4096⟩ : Region).Disjoint r) :
    ConstsOk trialConsts stack { s with rd := s.rd ++ constRegs trialConsts s } := by
  have regions : constRegs trialConsts s = [⟨0x100000, 4096⟩] := by
    rw [trialRegions, addr]; rfl
  apply constsOk_append
  · simp only [trialConsts, Abi.constsHeld, List.forall_mem_singleton]
    intro j hj
    change s.mem.readW (symAddr s trialSym + BitVec.ofNat 64 (8 * j)) 64 = trialWords.getD j 0
    rw [show symAddr s trialSym = 0x100000 from congrArg State.addr addr, memory,
      ← VG.constMem_held 0x100000 trialWords (by rw [trialWords_length]; decide) j hj]
    refine Mem.readW_congr fun i hi => ?_
    rw [trialWords_length] at hj
    change i < 8 at hi
    have a : (0x100000 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i).toNat = 0x100000 + 8 * j + i := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show (1048576 : Addr).toNat = 1048576 from rfl]
      rw [Nat.mod_eq_of_lt (by omega_using [hj, hi]), Nat.mod_eq_of_lt (by omega_using [hj, hi])]
      omega_arith
    rw [trialWitnessMem, ite_eq_left (by rw [a]; omega_using [hj, hi])]
  · rw [regions]
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨by decide, write, reserved⟩
  · rw [regions]
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    decide

private def candidateSat : State where
  gpr r := match r with | .r0 => 0x1000 | .r1 => 64 | .r2 => 0x1100 | .r3 => 512 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem := trialWitnessMem fun a =>
    if a = 0x8000 then 2 else if a = 0x8005 then 0x20 else if a = 0x800d then 0x30 else
    if a = 0x8010 then 0x20 else if a = 0x8011 then 4 else 0
  syms _ := 0x100000
  rd := [⟨0x2000, 0⟩, ⟨0x8000, 20⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x1100, 8⟩, ⟨0x3000, 8448⟩]

private theorem candidate_sat_plain : (Proof.Ffdh.sievedParameterCandidateContract abi 232).pre candidateSat := by
  sig_pre [Proof.Ffdh.sievedParameterCandidateContract, Proof.Ffdh.parameterCandidateSig,
    abi, argRegs, reduceClassify, Loc.val, State.addr]
  sig_and_intros
  all_goals first | rfl | decide | exact Region.disjoint_of_sep (by decide)

theorem candidate_sat : ∃ s, candidateContract.pre s := by
  apply sat_consts candidate_sat_plain
  apply trialWitnessConsts candidateSat 232 _ rfl rfl
  · intro r hr
    simp only [candidateSat, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals exact Region.disjoint_of_sep (by decide)
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact Region.disjoint_of_sep (by decide)

end VG.Proof.Ffdh.Arm.ParameterCandidate
