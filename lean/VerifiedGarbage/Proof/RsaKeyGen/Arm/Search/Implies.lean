module

public import VerifiedGarbage.Proof.RsaKeyGen.Arm.Search.Contract
public import VerifiedGarbage.Proof.RsaKeyGen.SearchContract
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Arm.Contract

-- separate module: its proofs build in parallel with those of `Correct` and `CT`, which `Verified` also imports

/-! # The search's contract is its shared callable contract (ARMv7) -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.Search

open VG VG.Arm VG.Spec.RsaKeyGen
open VG.Impl.RsaKeyGen.Arm.Candidate (trialSym trialWords trialConsts)

theorem search_implies_preCore (s : State) (h : (primeSearchContract abi stackUse).pre s) :
    searchPreCore s := by
  sig_pre [primeSearchContract, primeSearchSig, abi, argRegs, reduceClassify, Loc.val, stackBelow,
    searchPreCore, inReads, inWrites, inOut, inUsed, inE, inP, inRand, inScr, inState, inArgs,
    inStack, State.addr, List.append_eq] at h
  sig_split h
  sig_reduce [primeSearchContract, primeSearchSig, abi, argRegs, reduceClassify, Loc.val, stackBelow,
    searchPreCore, inReads, inWrites, inOut, inUsed, inE, inP, inRand, inScr, inState, inArgs,
    inStack, State.addr, List.append_eq, searchRemaining, searchE, searchLen]
  simp only [List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, and_true, false_implies,
    implies_true]
  sig_and_intros
  sig_close
  all_goals first
    | (intro x hx; cases hx)
    | exact True.intro
    | with_reducible assumption
    | with_reducible rfl
    | omega
    | with_reducible exact Region.Disjoint.symm ‹_›

theorem search_implies_pre (s : State) (h : (primeSearchContract (abi.withConsts trialConsts) stackUse).pre s) :
    searchContract.pre s := by
  obtain ⟨h, ht⟩ := pre_consts.mp h
  exact ⟨search_implies_preCore _ h, ht⟩

theorem search_implies_post : ∀ s t, (primeSearchContract (abi.withConsts trialConsts) stackUse).pre s →
    searchContract.post s t → (primeSearchContract (abi.withConsts trialConsts) stackUse).post s t := by
  sig_implies_post [primeSearchContract, primeSearchSig, abi, argRegs, reduceClassify, Loc.val,
    searchContract, searchPost, searchResult, searchRand, searchE, searchP, searchLen, searchRemaining,
    State.addr]

theorem search_implies_pubCore (s t : State) (h : (primeSearchContract abi stackUse).pub s t) :
    searchPubCore s t := by
  sig_pub [primeSearchContract, primeSearchSig, abi, argRegs, reduceClassify, Loc.val] at h
  obtain ⟨hsp, hleak, r0, r1, r2, r3, a0, a1, a2, a3, a4, a5, a6, a7⟩ := h
  have hl1 : (List.map (fun x => BitVec.toNat x) (Spec.Rsa.bytesAt s.mem (BitVec.setWidth 64 (s.gpr .r3)) (stackArg s 0).toNat)).length =
      (List.map (fun x => BitVec.toNat x) (Spec.Rsa.bytesAt t.mem (BitVec.setWidth 64 (t.gpr .r3)) (stackArg t 0).toNat)).length := by
    simp only [List.length_map, Spec.Rsa.bytesAt, List.length_range, a0]
  have hl2 : (List.map (fun x => x.toNat) (Spec.Rsa.wordsAt s.mem (BitVec.setWidth 64 (stackArg s 7)) 4)).length =
      (List.map (fun x => x.toNat) (Spec.Rsa.wordsAt t.mem (BitVec.setWidth 64 (stackArg t 7)) 4)).length := by
    simp only [List.length_map, Spec.Rsa.wordsAt, List.length_range]
  obtain ⟨habc, htr⟩ := List.append_inj hleak (by simp only [List.length_append, hl1, hl2, List.length_cons,
    List.length_nil])
  obtain ⟨hab, hc⟩ := List.append_inj habc (by simp only [List.length_append, hl1, hl2])
  obtain ⟨he, hw⟩ := List.append_inj hab hl1
  simp only [List.cons.injEq, and_true] at hc
  refine ⟨hsp, r0, r1, r2, r3, fun j hj => ?_,
    (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 he,
    (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hw, hc.1, hc.2.1,
    (by rw [show searchLen s = searchLen t from congrArg BitVec.toNat r1]
        exact Entropy.requested_congr hc.1 hc.2.2), htr⟩
  match j, hj with
  | 0, _ => exact a0
  | 1, _ => exact a1
  | 2, _ => exact a2
  | 3, _ => exact a3
  | 4, _ => exact a4
  | 5, _ => exact a5
  | 6, _ => exact a6
  | 7, _ => exact a7
  | _ + 8, h => omega

theorem search_implies_pub (s t : State) (_hs : (primeSearchContract (abi.withConsts trialConsts) stackUse).pre s)
    (_ht : (primeSearchContract (abi.withConsts trialConsts) stackUse).pre t)
    (h : (primeSearchContract (abi.withConsts trialConsts) stackUse).pub s t) : searchContract.pub s t := by
  obtain ⟨hp, ht⟩ := pub_consts.mp h
  exact ⟨search_implies_pubCore _ _ hp, symAddr_eq_iff.mp (ht (trialSym, trialWords) List.mem_cons_self)⟩

/-- A 32-octet prime, `e = 0` of one octet, no other prime, an empty tape,
disjoint buffers and the state's words for the width. -/
private def searchSat : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 32 | .r2 => 0x2000 | .r3 => 0x3000 | _ => 0
  sp := 0x6000
  n := false
  z := false
  c := false
  v := false
  mem := TrialTable.witnessMem (fun a => if a = 0x6000 then 1 else if a = 0x6005 then 0x50 else if a = 0x600D then 0x70
    else if a = 0x6015 then 0x80 else if a = 0x6018 then 0x20 else if a = 0x6019 then 0x02
    else if a = 0x601D then 0x40 else if a = 0x4008 then 0x20
    else if a = 0x4010 then 0x20 else if a = 0x4012 then 0x10 else 0)
  syms _ := 0x100000
  rd := [⟨0x3000, 1⟩, ⟨0x5000, 0⟩, ⟨0x7000, 0⟩, ⟨0x6000, 32⟩, ⟨0x100000, 2048⟩]
  wr := [⟨0x1000, 32⟩, ⟨0x2000, 8⟩, ⟨0x8000, 544 * 8⟩, ⟨0x4000, 32⟩]

theorem search_implies : searchContract.Implies (primeSearchContract (abi.withConsts trialConsts) stackUse) where
  pre := search_implies_pre
  post := search_implies_post
  pub := search_implies_pub
  sat := by
    refine ⟨searchSat, pre_consts.mpr ⟨?_, ?_⟩⟩
    · sig_pre [primeSearchContract, primeSearchSig, abi, argRegs, reduceClassify, Loc.val, stackBelow,
        primeLenValid, State.addr]
      sig_and_intros
      all_goals first
        | exact Region.disjoint_of_sep (by decide +kernel)
        | decide +kernel
    · refine TrialTable.witness_consts rfl rfl rfl ?_ ?_
      · simp only [searchSat, List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl) <;> exact Region.disjoint_of_sep (by decide)
      · change ∀ r ∈ ([⟨State.addr 0x6000 - 232#64, 232⟩] : List Region), _
        simp only [List.mem_singleton]
        rintro r rfl
        exact Region.disjoint_of_sep (by decide)

end VG.Proof.RsaKeyGen.Arm.Search
