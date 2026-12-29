module

public import VerifiedGarbage.Proof.TripleDes.X86_64.EcbCall.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.Depth
public import VerifiedGarbage.Proof.TripleDes.X86_64.Bitsliced.Verified
public import VerifiedGarbage.Proof.TripleDes.X86_64.BitslicedSse.ConstantTime
public import VerifiedGarbage.Proof.TripleDes.X86_64.BitslicedAvx512.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Spec.Weierstrass
meta import VerifiedGarbage.Proof.TripleDes.X86_64.EcbCall.Lit
import VerifiedGarbage.Proof.TripleDes.X86_64.Bitsliced.SboxLit
meta import VerifiedGarbage.Proof.TripleDes.X86_64.Bitsliced.SboxLit
import VerifiedGarbage.Proof.TripleDes.X86_64.BitslicedSse.SboxLit
meta import VerifiedGarbage.Proof.TripleDes.X86_64.BitslicedSse.SboxLit
import VerifiedGarbage.Proof.TripleDes.X86_64.BitslicedAvx2.SboxLit
meta import VerifiedGarbage.Proof.TripleDes.X86_64.BitslicedAvx2.SboxLit
import VerifiedGarbage.Proof.TripleDes.X86_64.BitslicedAvx512.SboxLit
meta import VerifiedGarbage.Proof.TripleDes.X86_64.BitslicedAvx512.SboxLit
import VerifiedGarbage.Proof.TripleDes.X86_64.BitslicedSse.Verified
meta import VerifiedGarbage.Proof.TripleDes.X86_64.BitslicedSse.Verified
import VerifiedGarbage.Proof.TripleDes.X86_64.BitslicedAvx2.Verified
meta import VerifiedGarbage.Proof.TripleDes.X86_64.BitslicedAvx2.Verified
import VerifiedGarbage.Proof.TripleDes.X86_64.BitslicedAvx512.Verified
meta import VerifiedGarbage.Proof.TripleDes.X86_64.BitslicedAvx512.Verified
import VerifiedGarbage.Proof.TripleDes.X86_64.SpSafe
meta import VerifiedGarbage.Proof.TripleDes.X86_64.SpSafe
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Bitslice.Atoms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
import VerifiedGarbage.Proof.Framework.X86_64.Straight
import VerifiedGarbage.Proof.Framework.X86_64.StraightX
import VerifiedGarbage.Proof.Framework.X86_64.StraightZ
import VerifiedGarbage.Proof.Framework.Family
meta import VerifiedGarbage.Proof.Framework.Bitslice.Atoms
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.Frame
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Masked
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.X86_64.Sse
meta import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
meta import VerifiedGarbage.Proof.Framework.X86_64.StackScratchWipe
meta import VerifiedGarbage.Proof.Framework.X86_64.Straight
meta import VerifiedGarbage.Proof.Framework.X86_64.StraightX
meta import VerifiedGarbage.Proof.Framework.X86_64.StraightZ

/-!
# Triple DES ECB on x86-64, calling the core, verified

Each ECB function's code around the call of the core (`EcbCall.sse`, `avx2`,
`avx512`) is, with every call inlined, the code the bitsliced proofs verify
(`inlineAll`): correct by those proofs, constant time by taint tracking, and
verified against the contract with the working
space as an argument and 16 bytes of stack, for the return addresses of the
calls, which nest two deep and no buffer overlaps
(`Verified.of_inlineAll`).
-/

@[expose] public section

namespace VG.Proof.TripleDes.X86_64.EcbCall

open VG VG.X86_64 VG.Impl.TripleDes.X86_64.EcbCall
open VG.Proof.TripleDes.X86_64.Bitsliced (contract ecbTaint ecbTaint_agree satState publicRegs_five)

/-! ## The calls inlined -/

theorem sse_inlineAll (d : Spec.TripleDes.Direction) :
    (sse d).inlineAll = Impl.TripleDes.X86_64.BitsliceSse.ecb d := by
  cases d <;> kernel_rfl

theorem avx2_inlineAll (d : Spec.TripleDes.Direction) :
    (avx2 d).inlineAll = Impl.TripleDes.X86_64.BitsliceAvx2.ecb d := by
  cases d <;> kernel_rfl

theorem avx512_inlineAll (d : Spec.TripleDes.Direction) :
    (avx512 d).inlineAll = Impl.TripleDes.X86_64.BitsliceAvx512.ecb d := by
  cases d <;> kernel_rfl

/-! ## Constant time -/

taint_summary avx2EncSum : taintS ecbTaint Impl.TripleDes.X86_64.BitsliceAvx2.encrypt using BitslicedSse.encSum
taint_summary avx2DecSum : taintS ecbTaint Impl.TripleDes.X86_64.BitsliceAvx2.decrypt using BitslicedSse.decSum
taint_summary avx512EncSum : taintS ecbTaint Impl.TripleDes.X86_64.BitsliceAvx512.encrypt using avx2EncSum
taint_summary avx512DecSum : taintS ecbTaint Impl.TripleDes.X86_64.BitsliceAvx512.decrypt using avx2DecSum

theorem sse_ct (d : Spec.TripleDes.Direction) :
    ConstantTime isa (contract d).pre (contract d).pub (sse d).inlineAll := by
  rw [sse_inlineAll]
  cases d
  · exact let ⟨_, h⟩ := VG.Taint.exists_check_of_sumOk BitslicedSse.encSum (by decide +kernel)
      VG.Taint.constantTime (A := taintS) ecbTaint (ecbTaint_agree _) h
  · exact let ⟨_, h⟩ := VG.Taint.exists_check_of_sumOk BitslicedSse.decSum (by decide +kernel)
      VG.Taint.constantTime (A := taintS) ecbTaint (ecbTaint_agree _) h

theorem avx2_ct (d : Spec.TripleDes.Direction) :
    ConstantTime isa (contract d).pre (contract d).pub (avx2 d).inlineAll := by
  rw [avx2_inlineAll]
  cases d
  · exact let ⟨_, h⟩ := VG.Taint.exists_check_of_sumOk avx2EncSum (by decide +kernel)
      VG.Taint.constantTime (A := taintS) ecbTaint (ecbTaint_agree _) h
  · exact let ⟨_, h⟩ := VG.Taint.exists_check_of_sumOk avx2DecSum (by decide +kernel)
      VG.Taint.constantTime (A := taintS) ecbTaint (ecbTaint_agree _) h

theorem avx512_ct (d : Spec.TripleDes.Direction) :
    ConstantTime isa (contract d).pre (contract d).pub (avx512 d).inlineAll := by
  rw [avx512_inlineAll]
  cases d
  · exact let ⟨_, h⟩ := VG.Taint.exists_check_of_sumOk avx512EncSum (by decide +kernel)
      VG.Taint.constantTime (A := taintS) ecbTaint (ecbTaint_agree _) h
  · exact let ⟨_, h⟩ := VG.Taint.exists_check_of_sumOk avx512DecSum (by decide +kernel)
      VG.Taint.constantTime (A := taintS) ecbTaint (ecbTaint_agree _) h

/-! ## Correctness, with the core inlined -/

theorem sse_correct (d : Spec.TripleDes.Direction) (s : State) (hs : (contract d).pre s) :
    ∃ t s', Exec isa (sse d).inlineAll s t s' ∧ abiPreserved s s' ∧ (contract d).post s s' := by
  rw [sse_inlineAll]
  cases d
  · exact BitslicedSse.encrypt_correct s hs
  · exact BitslicedSse.decrypt_correct s hs

theorem avx2_correct (d : Spec.TripleDes.Direction) (s : State) (hs : (contract d).pre s) :
    ∃ t s', Exec isa (avx2 d).inlineAll s t s' ∧ abiPreserved s s' ∧ (contract d).post s s' := by
  rw [avx2_inlineAll]
  cases d
  · exact BitslicedAvx2.encrypt_correct s hs
  · exact BitslicedAvx2.decrypt_correct s hs

theorem avx512_correct (d : Spec.TripleDes.Direction) (s : State) (hs : (contract d).pre s) :
    ∃ t s', Exec isa (avx512 d).inlineAll s t s' ∧ abiPreserved s s' ∧ (contract d).post s s' := by
  rw [avx512_inlineAll]
  cases d
  · exact BitslicedAvx512.encrypt_correct s hs
  · exact BitslicedAvx512.decrypt_correct s hs

/-! ## The contract with 16 bytes of stack -/

theorem implies (d : Spec.TripleDes.Direction) :
    (contract d).Implies (Proof.TripleDes.ecbScratchContract abi d 16) := by
  sig_implies [Proof.TripleDes.ecbScratchContract, Proof.TripleDes.ecbScratchSig, Spec.TripleDes.ecbPost,
    abi, argRegs, contract, publicRegs_five] [satState] using satState

/-- The data are apart from the calls' return addresses. -/
theorem patch (d : Spec.TripleDes.Direction) (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Proof.TripleDes.ecbScratchContract abi d 16).pre s) (hp : (contract d).post s b) :
    (contract d).post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  obtain ⟨-, hwr, -, -, -, -, -, fit⟩ := (implies d).pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre (d := 1) hs) (p := s.gpr .rsi) (n := 8 * (s.gpr .rdx).toNat)
    (by rw [hwr]; simp) (by omega_using [fit])
  refine Eq.trans ?_ hp
  simp only [Spec.TripleDes.blocksAt, Spec.TripleDes.blockAt]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  refine congrArg Vector.ofFn (funext fun j => ?_)
  rw [Offset.add_add]
  simp only [State.patch, overlay, hb (8 * i + j.val) (by have := j.isLt; omega_using [hi]), ite_false]

theorem verified {c : Prog isa} {d : Spec.TripleDes.Direction} (hc : c.InlineOkN 2 = true)
    (hcor : ∀ s, (contract d).pre s →
      ∃ t s', Exec isa c.inlineAll s t s' ∧ abiPreserved s s' ∧ (contract d).post s s')
    (hct : ConstantTime isa (contract d).pre (contract d).pub c.inlineAll) :
    Verified target c (Proof.TripleDes.ecbScratchContract abi d 16) :=
  Verified.of_inlineAll hc (by decide) hcor hct (implies d) (fun _ h => Sig.clearN_of_pre (d := 1) h) (patch d)
    (fun _ _ _ _ h => Sig.rsp_of_pub h)

theorem sse_verified (d : Spec.TripleDes.Direction) :
    Verified target (sse d) (Proof.TripleDes.ecbScratchContract abi d 16) :=
  verified (by family_decide (cases d) => lit_decide) (sse_correct d) (sse_ct d)

theorem avx2_verified (d : Spec.TripleDes.Direction) :
    Verified target (avx2 d) (Proof.TripleDes.ecbScratchContract abi d 16) :=
  verified (by family_decide (cases d) => lit_decide) (avx2_correct d) (avx2_ct d)

theorem avx512_verified (d : Spec.TripleDes.Direction) :
    Verified target (avx512 d) (Proof.TripleDes.ecbScratchContract abi d 16) :=
  verified (by family_decide (cases d) => lit_decide) (avx512_correct d) (avx512_ct d)

/-! ## The frame's side conditions -/

theorem sse_sp (d : Spec.TripleDes.Direction) : (sse d).allInstrs (fun i => !isa.writesSp i) = true := by
  cases d <;> exact sse_ecb_sp _

theorem avx2_sp (d : Spec.TripleDes.Direction) : (avx2 d).allInstrs (fun i => !isa.writesSp i) = true := by
  cases d <;> exact avx2_ecb_sp _

theorem avx512_sp (d : Spec.TripleDes.Direction) :
    (avx512 d).allInstrs (fun i => !isa.writesSp i) = true := by
  cases d <;> exact avx512_ecb_sp _

theorem sse_depth (d : Spec.TripleDes.Direction) : (sse d).x86_64Depth ≤ 16 := by
  cases d <;> lit_decide

theorem avx2_depth (d : Spec.TripleDes.Direction) : (avx2 d).x86_64Depth ≤ 16 := by
  cases d <;> lit_decide

theorem avx512_depth (d : Spec.TripleDes.Direction) : (avx512 d).x86_64Depth ≤ 16 := by
  cases d <;> lit_decide

end VG.Proof.TripleDes.X86_64.EcbCall
