module

public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CandidateSat
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Lit
import Batteries.Logic
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Proof.Ffdh.ParameterPublic

/-! The unchanged public search contract admits a concrete ARMv7 call. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm
open VG.Proof.Ffdh.Arm.ParameterCandidate (trialWitnessMem trialWitnessConsts)

abbrev searchAbi := abi.withConsts Impl.Ffdh.Arm.ParameterCandidate.trialConsts

abbrev searchContract := Proof.Ffdh.sievedParameterSearchAskedContract searchAbi 280

private def searchSat : State where
  gpr r := match r with | .r0 => 0x1000 | .r1 => 64 | .r2 => 0x1100 | .r3 => 512 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  syms _ := 0x100000
  mem := trialWitnessMem fun a => if a = 0x8000 then 2 else if a = 0x8005 then 0x20 else if a = 0x800d then 0x30 else
    if a = 0x8010 then 0x20 else if a = 0x8011 then 4 else if a = 0x8015 then 0x60 else
    if a = 0x6008 then 0x40 else if a = 0x6010 then 0x40 else if a = 0x6012 then 0x20 else 0
  rd := [⟨0x2000, 0⟩, ⟨0x8000, 24⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x1100, 8⟩, ⟨0x3000, 8448⟩, ⟨0x6000, 128⟩]

private theorem search_sat_plain : (Proof.Ffdh.sievedParameterSearchAskedContract abi 280).pre searchSat := by
  sig_pre [Proof.Ffdh.sievedParameterSearchAskedContract, Spec.Ffdh.parameterSearchSig,
    abi, argRegs, reduceClassify, Loc.val, State.addr]
  sig_and_intros
  all_goals first | rfl | decide | exact Region.disjoint_of_sep (by decide)

theorem search_sat : ∃ s, searchContract.pre s := by
  apply sat_consts search_sat_plain
  apply trialWitnessConsts searchSat 280 _ rfl rfl
  · intro r hr
    simp only [searchSat, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals exact Region.disjoint_of_sep (by decide)
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact Region.disjoint_of_sep (by decide)

end VG.Proof.Ffdh.Arm.ParameterSearch
