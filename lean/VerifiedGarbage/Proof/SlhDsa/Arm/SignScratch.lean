module

public import VerifiedGarbage.Spec.SlhDsa.Contract
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Contract

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.SignScratch

open VG VG.Arm
open VG.Spec.SlhDsa

example (p : Params) (s : State) (h : (signContract p Arm.abi 16).pre s) : False := by
  sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, Arm.abi, argRegs, reduceClassify, Loc.val,
    List.range, List.range.loop] at h
  sig_split h
  trace_state
  sorry

example (p : Params) (s s' : State) (h : (signContract p Arm.abi 16).post s s') : False := by
  sig_post [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, Arm.abi, argRegs, reduceClassify, Loc.val,
    List.range, List.range.loop] at h
  trace_state
  sorry

example (p : Params) (s s' : State) (h : (signContract p Arm.abi 16).pub s s') : False := by
  sig_pub [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, Arm.abi, argRegs, reduceClassify, Loc.val,
    List.range, List.range.loop] at h
  trace_state
  sorry

end VG.Proof.SlhDsa.Arm.SignScratch
