module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.Camellia.Arm.FbFinal
public import VerifiedGarbage.Impl.Camellia.Arm.Fn
public import VerifiedGarbage.Proof.Camellia.Arm.CtrFinal
public import VerifiedGarbage.Proof.Camellia.Arm.CtrVerified
public import VerifiedGarbage.Proof.Camellia.Arm.KeyVerified
public import VerifiedGarbage.Proof.Camellia.Arm.Keyed
public import VerifiedGarbage.Proof.Camellia.Arm.Verified
public import VerifiedGarbage.Proof.Camellia.CbcScratch
public import VerifiedGarbage.Proof.Camellia.CfbFinalScratch
public import VerifiedGarbage.Proof.Camellia.ScrubLocal
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Modes.Arm.Cbc
public import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
public import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
public import VerifiedGarbage.Proof.Modes.Arm.WideModes
public import VerifiedGarbage.Proof.Modes.Arm.Wrap
import VerifiedGarbage.Proof.Camellia.Arm.Lit
import VerifiedGarbage.Proof.Camellia.Scratch
import VerifiedGarbage.Proof.Framework.Arm.CallFwd
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.StackScratch
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Modes.Arm.CbcChained
import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
meta import VerifiedGarbage.Impl.Camellia.Arm.FbFinal
meta import VerifiedGarbage.Impl.Camellia.Arm.Fn
meta import VerifiedGarbage.Proof.Camellia.Arm.CtrFinal
meta import VerifiedGarbage.Proof.Camellia.Arm.CtrVerified
meta import VerifiedGarbage.Proof.Camellia.Arm.KeyVerified
meta import VerifiedGarbage.Proof.Camellia.Arm.Keyed
meta import VerifiedGarbage.Proof.Camellia.Arm.Lit
meta import VerifiedGarbage.Proof.Camellia.Arm.Verified
meta import VerifiedGarbage.Proof.Camellia.CbcScratch
meta import VerifiedGarbage.Proof.Camellia.CfbFinalScratch
meta import VerifiedGarbage.Proof.Camellia.Scratch
meta import VerifiedGarbage.Proof.Camellia.ScrubLocal
meta import VerifiedGarbage.Proof.Framework.Arm.CallFwd
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratch
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Modes.Arm.Cbc
meta import VerifiedGarbage.Proof.Modes.Arm.CbcChained
meta import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
meta import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
meta import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
meta import VerifiedGarbage.Proof.Modes.Arm.WideModes
meta import VerifiedGarbage.Proof.Modes.Arm.Wrap

/-!
# Camellia-CBC on ARMv7 meets its contracts

`cbcEncryptChained_verified`, `cbcDecryptChained_verified`: the generic CBC
encryption one block at a time and decryption a group of blocks at a time,
which return the chaining value in the IV (`Impl/Modes/Arm/CbcChained.lean`,
`Wide.lean`), meet the chained contracts with a scratch buffer, as OFB and
CFB do (`FbVerified.lean`), whose IV is also read and written. Decryption is
over Camellia's ECB function (`Proof.Modes.Arm.seqW_verified` with
`ecbSpec`), with the 128 bytes of the groups' buffer more stack. Encryption
is over the two functions that split it, the table of subkeys built once in
the scratch buffer (`Proof.Modes.Arm.seqK_verified` with `keyedSpec`,
`Keyed.lean`): its scratch buffer holds their working space, and it uses
the 8 bytes of stack of the call's push. The `_framed` theorems keep the
scratch buffer on the stack, which the functions' cleanup zeroes.
-/

@[expose] public section

namespace VG.Proof.Camellia.Arm

open VG VG.Arm VG.Impl.Camellia.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm

/-- A state satisfying the precondition with the scratch buffer (no blocks):
the schedule at `0x1000`, 18 rounds, the IV at `0x2000`, the data at
`0x3000`, and `n = 0` and the scratch buffer's address `0` (the stack
arguments, in memory that is zero). -/
def cbcSat (len : Nat) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 18 | .r2 => 0x2000 | .r3 => 0x3000 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x1000, 272⟩, ⟨0x8000, 8⟩]
  wr := [⟨0x2000, 16⟩, ⟨0x3000, len⟩, ⟨0, 72⟩]

/-- A state satisfying the functions' precondition (no blocks). -/
def cbcFrameSat (len : Nat) : State :=
  { cbcSat len with rd := [⟨0x1000, 272⟩, ⟨0x8000, 4⟩], wr := [⟨0x2000, 16⟩, ⟨0x3000, len⟩] }

/-- `cbcSat`, with the scratch buffer of the functions that keep the table
of subkeys in it. -/
def cbcSatK (len : Nat) : State := { cbcSat len with wr := [⟨0x2000, 16⟩, ⟨0x3000, len⟩, ⟨0, 2792⟩] }

theorem cbcEncryptChainedTaint : SeqTaintK (scrCore .encrypt) cbcEncChained :=
  ⟨⟨⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩,
    ⟨_, by native_taint_decide⟩⟩, ⟨_, by native_taint_decide⟩⟩

theorem cbcEncryptChained_implies : (seqArm (scrCore .encrypt) (scrSpec .encrypt) cbcEncChained).Implies
    (Proof.Camellia.cbcEncChainedScratchContract Arm.abi 349 8) where
  pre s h := seqArm_pre_rwR rfl (len := (· * 16)) (fun n => rfl) (by
    sig_pre [Proof.Camellia.cbcEncChainedScratchContract, Proof.Camellia.cbcChainedScratchSig, Spec.Camellia.cbcChainedSig, Proof.Camellia.cbcChainedPre, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Camellia.cbcEncChainedScratchContract, Proof.Camellia.cbcChainedScratchSig, Proof.Camellia.cbcEncChainedPost, Spec.Camellia.cbcChainedSig, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val]
    intro hR
    have e := cbcEncChained_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := scrCore .encrypt) rfl s
    simp only [show (scrCore .encrypt).bs = 16 from rfl, e1, e2, e3] at e
    simp only [scrSpec, dirCipher, rsel_eq hR, State.addr, VG.Proof.Modes.blocksOf_16] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Camellia.cbcEncChainedScratchContract, Proof.Camellia.cbcChainedScratchSig, Spec.Camellia.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] at h
    exact seqArm_pubR h
  sat := by
    sig_implies_sat [Proof.Camellia.cbcEncChainedScratchContract, Proof.Camellia.cbcChainedScratchSig, Spec.Camellia.cbcChainedSig, Proof.Camellia.cbcChainedPre, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
      [cbcSatK, cbcSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using cbcSatK 0

/-- `cbcEncryptChained`, from a table of subkeys built once in its scratch buffer: 8 bytes of stack. -/
theorem cbcEncryptChained_verified : Verified Arm.target cbcEncryptChained (Proof.Camellia.cbcEncChainedScratchContract Arm.abi 349 8) :=
  seqK_verified (keyedSpec .encrypt) (cbcEncChained_ok _) cbcEncryptChainedTaint cbcEncryptChained_implies

theorem cbcEncryptChainedFrameSat : ∃ s, (Proof.Camellia.cbcEncryptChainedContractSk Arm.abi 2824).pre s := by
  implies_sat [Proof.Camellia.cbcEncryptChainedContractSk, Spec.Camellia.cbcChainedSig, Proof.Camellia.cbcChainedPre, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [cbcFrameSat, cbcSat, stackArg, stackArgAddr, Mem.readW,
    Mem.read] using cbcFrameSat 0

/-- `cbcEncryptChained`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cbcEncryptChained_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 2816 1 cbcEncryptChained)
      (Spec.Camellia.cbcEncryptChainedContract Arm.abi 2824) :=
  Proof.Camellia.cbcEncryptChained_of_sk <|
  Arm.Verified.stackScratch (sig := Spec.Camellia.cbcChainedSig) (nm := "scratch") (e := .u64) (n := 349)
    (pre := Proof.Camellia.cbcChainedPre Arm.abi.ptrBits) (post := Proof.Camellia.cbcEncChainedPost Arm.abi.ptrBits)
    (wa := true) (stack := 8) (m := 1) (bytes := 2816)
    cbcEncryptChained_verified (by decide) (by decide) (by decide) (by decide)
    (Proof.Camellia.cbcChainedPre_local _) (Proof.Camellia.cbcEncChainedPost_local _) (fun vs mm m₁ m₂ r hl _ => Proof.Camellia.cbcEncChainedPostOut_local _ vs mm m₁ m₂ r hl) cbcEncryptChainedFrameSat

theorem cbcDecryptChainedTaint : SeqTaint (ecbCore .decrypt) cbcDecChained :=
  ⟨⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩⟩

/-- The taint checks of the code between the calls of the groups. -/
theorem cbcDecryptChainedWideTaint : WideTaint (ecbCore .decrypt) cbcDecW wideLevels wideBuf :=
  ⟨fun lg h => by
      simp only [wideLevels, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;>
        exact ⟨⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩⟩,
    ⟨_, by native_taint_decide⟩⟩

theorem cbcDecryptChained_implies :
    (seqArm (ecbCore .decrypt) ((ecbSpec .decrypt).deeper wideBuf rfl) cbcDecChained).Implies
      (Proof.Camellia.cbcDecChainedScratchContract Arm.abi 9 2944) where
  pre s h := seqArm_pre_rwR rfl (len := (· * 16)) (fun n => rfl) (by
    sig_pre [Proof.Camellia.cbcDecChainedScratchContract, Proof.Camellia.cbcChainedScratchSig, Spec.Camellia.cbcChainedSig, Proof.Camellia.cbcChainedPre, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Camellia.cbcDecChainedScratchContract, Proof.Camellia.cbcChainedScratchSig, Proof.Camellia.cbcDecChainedPost, Spec.Camellia.cbcChainedSig, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val]
    intro hR
    have e := cbcDecChained_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore .decrypt) rfl s
    simp only [show (ecbCore .decrypt).bs = 16 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, CoreSpec.deeper, dirCipher, rsel_eq hR, State.addr, VG.Proof.Modes.blocksOf_16] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Camellia.cbcDecChainedScratchContract, Proof.Camellia.cbcChainedScratchSig, Spec.Camellia.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] at h
    exact seqArm_pubR h
  sat := by
    sig_implies_sat [Proof.Camellia.cbcDecChainedScratchContract, Proof.Camellia.cbcChainedScratchSig, Spec.Camellia.cbcChainedSig, Proof.Camellia.cbcChainedPre, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
      [cbcSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using cbcSat 0

/-- `cbcDecryptChained`, in groups of blocks: the 2816 bytes of stack of the ECB function and the 128 of the groups' buffer. -/
theorem cbcDecryptChained_verified : Verified Arm.target cbcDecryptChained (Proof.Camellia.cbcDecChainedScratchContract Arm.abi 9 2944) :=
  seqW_verified rfl (ecbSpec .decrypt) (cbcDecChained_ok _) cbcDecryptChainedTaint wideBuf_ok (cbcDecW_levels rfl) cbcDecryptChainedWideTaint cbcDecryptChained_implies

theorem cbcDecryptChainedFrameSat : ∃ s, (Proof.Camellia.cbcDecryptChainedContractSk Arm.abi 3032).pre s := by
  implies_sat [Proof.Camellia.cbcDecryptChainedContractSk, Spec.Camellia.cbcChainedSig, Proof.Camellia.cbcChainedPre, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [cbcFrameSat, cbcSat, stackArg, stackArgAddr, Mem.readW,
    Mem.read] using cbcFrameSat 0

/-- `cbcDecryptChained`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cbcDecryptChained_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 88 1 cbcDecryptChained)
      (Spec.Camellia.cbcDecryptChainedContract Arm.abi 3032) :=
  Proof.Camellia.cbcDecryptChained_of_sk <|
  Arm.Verified.stackScratch (sig := Spec.Camellia.cbcChainedSig) (nm := "scratch") (e := .u64) (n := 9)
    (pre := Proof.Camellia.cbcChainedPre Arm.abi.ptrBits) (post := Proof.Camellia.cbcDecChainedPost Arm.abi.ptrBits)
    (wa := true) (stack := 2944) (m := 1) (bytes := 88)
    cbcDecryptChained_verified (by decide) (by decide) (by decide) (by decide)
    (Proof.Camellia.cbcChainedPre_local _) (Proof.Camellia.cbcDecChainedPost_local _) (fun vs mm m₁ m₂ r hl _ => Proof.Camellia.cbcDecChainedPostOut_local _ vs mm m₁ m₂ r hl) cbcDecryptChainedFrameSat

end VG.Proof.Camellia.Arm

end

/-!
# Camellia-CFB128 and Camellia-OFB of a message's last piece on ARMv7 meet their contracts

The generic CFB and OFB over a message's last piece (`Proof.Modes.Arm.seqFinal_verified`)
over Camellia's ECB encryption (`ecbSpec .encrypt`, a core taking the number
of rounds) meet the contracts on the subkeys at the schedule
(`Proof.Camellia.cfbEncFinalScratchContract`, …) with a scratch buffer of 9
words, as the whole-block functions do (`FbVerified.lean`), with the
specification's results (`Proof.Modes.Arm.cfbEncFinal_post`, …,
`Proof.Modes.Arm.ofbFinal_post`); the
`_framed` theorems keep the buffer on the stack, 88 bytes more, which the
functions' cleanup zeroes, and give the specification's contracts (`cfbEncryptFinal_of_sk`, …).
-/

@[expose] public section

namespace VG.Proof.Camellia.Arm

open VG VG.Arm VG.Impl.Camellia.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm

theorem cfbEncryptFinalTaint : FinalTaint (ecbCore .encrypt) cfbEnc :=
  ⟨⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩⟩

theorem cfbEncryptFinal_implies : (seqFinalArm (ecbCore .encrypt) (ecbSpec .encrypt) cfbEnc).Implies
    (Proof.Camellia.cfbEncFinalScratchContract Arm.abi 9 2816) where
  pre s h := seqArm_pre_rwR (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Proof.Camellia.cfbEncFinalScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Curry.app, Spec.Camellia.cfbFinalSig, Spec.Camellia.cfbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Camellia.cfbEncFinalScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Curry.app, Spec.Camellia.cfbFinalSig, Proof.Camellia.cfbEncryptFinalPostSk, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val]
    intro hR
    have e := cfbEncFinal_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore .encrypt) rfl s
    simp only [show (ecbCore .encrypt).bs = 16 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, rsel_eq hR, State.addr] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Camellia.cfbEncFinalScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Curry.app, Spec.Camellia.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pubR (M := byteMode) h
  sat := by
    sig_implies_sat [Proof.Camellia.cfbEncFinalScratchContract, Sig.scratchContract, Sig.withScratch,
      Curry.withScratch, Curry.app, Spec.Camellia.cfbFinalSig, Spec.Camellia.cfbFinalPre, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
      using fbSat 0

theorem cfbEncryptFinal_verified : Verified Arm.target cfbEncryptFinal
    (Proof.Camellia.cfbEncFinalScratchContract Arm.abi 9 2816) :=
  seqFinal_verified (ecbSpec .encrypt) (cfbEnc_finalOk _ (by decide) (by decide) (by decide)) cfbEncryptFinalTaint
    cfbEncryptFinal_implies

theorem cfbEncryptFinalFrameSat : ∃ s, (Proof.Camellia.cfbEncryptFinalContractSk Arm.abi 2904).pre s := by
  implies_sat [Proof.Camellia.cfbEncryptFinalContractSk, Spec.Camellia.cfbFinalSig, Spec.Camellia.cfbFinalPre,
    Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat, stackArg,
    stackArgAddr, Mem.readW, Mem.read] using fbFrameSat 0

/-- `cfbEncryptFinal`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cfbEncryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 88 1 cfbEncryptFinal)
      (Spec.Camellia.cfbEncryptFinalContract Arm.abi 2904) :=
  Proof.Camellia.cfbEncryptFinal_of_sk <|
  Arm.Verified.stackScratch (sig := Spec.Camellia.cfbFinalSig) (nm := "scratch") (e := .u64) (n := 9)
    (pre := Spec.Camellia.cfbFinalPre Arm.abi.ptrBits) (post := Proof.Camellia.cfbEncryptFinalPostSk Arm.abi.ptrBits)
    (wa := true) (stack := 2816) (m := 1) (bytes := 88)
    cfbEncryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (Proof.Camellia.cfbFinalPre_local _) (Proof.Camellia.cfbEncryptFinalPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.Camellia.cfbEncryptFinalPostOut_local _ vs mm m₁ m₂ r hl) cfbEncryptFinalFrameSat

theorem cfbDecryptFinalTaint : FinalTaint (ecbCore .encrypt) cfbDecF :=
  ⟨cfbDecryptTaint.pro, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, cfbDecryptTaint.epi⟩

theorem cfbDecryptFinal_implies : (seqFinalArm (ecbCore .encrypt) (ecbSpec .encrypt) cfbDecF).Implies
    (Proof.Camellia.cfbDecFinalScratchContract Arm.abi 9 2816) where
  pre s h := seqArm_pre_rwR (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Proof.Camellia.cfbDecFinalScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Curry.app, Spec.Camellia.cfbFinalSig, Spec.Camellia.cfbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Camellia.cfbDecFinalScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Curry.app, Spec.Camellia.cfbFinalSig, Proof.Camellia.cfbDecryptFinalPostSk, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val]
    intro hR
    have e := cfbDecFinal_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore .encrypt) rfl s
    simp only [show (ecbCore .encrypt).bs = 16 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, rsel_eq hR, State.addr] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Camellia.cfbDecFinalScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Curry.app, Spec.Camellia.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pubR (M := byteMode) h
  sat := by
    sig_implies_sat [Proof.Camellia.cfbDecFinalScratchContract, Sig.scratchContract, Sig.withScratch,
      Curry.withScratch, Curry.app, Spec.Camellia.cfbFinalSig, Spec.Camellia.cfbFinalPre, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
      using fbSat 0

theorem cfbDecryptFinal_verified : Verified Arm.target cfbDecryptFinal
    (Proof.Camellia.cfbDecFinalScratchContract Arm.abi 9 2816) :=
  seqFinal_verified (ecbSpec .encrypt) (cfbDecF_finalOk _ (by decide) (by decide) (by decide)) cfbDecryptFinalTaint
    cfbDecryptFinal_implies

theorem cfbDecryptFinalFrameSat : ∃ s, (Proof.Camellia.cfbDecryptFinalContractSk Arm.abi 2904).pre s := by
  implies_sat [Proof.Camellia.cfbDecryptFinalContractSk, Spec.Camellia.cfbFinalSig, Spec.Camellia.cfbFinalPre,
    Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat, stackArg,
    stackArgAddr, Mem.readW, Mem.read] using fbFrameSat 0

/-- `cfbDecryptFinal`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cfbDecryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 88 1 cfbDecryptFinal)
      (Spec.Camellia.cfbDecryptFinalContract Arm.abi 2904) :=
  Proof.Camellia.cfbDecryptFinal_of_sk <|
  Arm.Verified.stackScratch (sig := Spec.Camellia.cfbFinalSig) (nm := "scratch") (e := .u64) (n := 9)
    (pre := Spec.Camellia.cfbFinalPre Arm.abi.ptrBits) (post := Proof.Camellia.cfbDecryptFinalPostSk Arm.abi.ptrBits)
    (wa := true) (stack := 2816) (m := 1) (bytes := 88)
    cfbDecryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (Proof.Camellia.cfbFinalPre_local _) (Proof.Camellia.cfbDecryptFinalPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.Camellia.cfbDecryptFinalPostOut_local _ vs mm m₁ m₂ r hl) cfbDecryptFinalFrameSat

/-! ## OFB of a message's last piece -/

theorem ofbFinalTaint : FinalTaint (ecbCore .encrypt) VG.Impl.Modes.Arm.ofb :=
  ⟨⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩⟩

theorem ofbFinal_implies : (seqFinalArm (ecbCore .encrypt) (ecbSpec .encrypt) VG.Impl.Modes.Arm.ofb).Implies
    (Proof.Camellia.ofbFinalScratchContract Arm.abi 9 2816) where
  pre s h := seqArm_pre_rwR (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Proof.Camellia.ofbFinalScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Curry.app, Spec.Camellia.ofbFinalSig, Spec.Camellia.ofbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Camellia.ofbFinalScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Curry.app, Spec.Camellia.ofbFinalSig, Proof.Camellia.ofbFinalPostSk, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val]
    intro hR
    have e := ofbFinal_post h fun b => by
      show _ = 16
      simp [ecbSpec, dirCipher, Spec.Camellia.cipher]
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore .encrypt) rfl s
    simp only [show (ecbCore .encrypt).bs = 16 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, rsel_eq hR, State.addr] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Camellia.ofbFinalScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Curry.app, Spec.Camellia.ofbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pubR (M := byteMode) h
  sat := by
    sig_implies_sat [Proof.Camellia.ofbFinalScratchContract, Sig.scratchContract, Sig.withScratch,
      Curry.withScratch, Curry.app, Spec.Camellia.ofbFinalSig, Spec.Camellia.ofbFinalPre, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
      using fbSat 0

theorem ofbFinal_verified : Verified Arm.target ofbFinal
    (Proof.Camellia.ofbFinalScratchContract Arm.abi 9 2816) :=
  seqFinal_verified (ecbSpec .encrypt) (ofb_finalOk _ (by decide) (by decide) (by decide)) ofbFinalTaint
    ofbFinal_implies

theorem ofbFinalFrameSat : ∃ s, (Proof.Camellia.ofbFinalContractSk Arm.abi 2904).pre s := by
  implies_sat [Proof.Camellia.ofbFinalContractSk, Spec.Camellia.ofbFinalSig, Spec.Camellia.ofbFinalPre,
    Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat, stackArg,
    stackArgAddr, Mem.readW, Mem.read] using fbFrameSat 0

/-- `ofbFinal`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem ofbFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 88 1 ofbFinal)
      (Spec.Camellia.ofbFinalContract Arm.abi 2904) :=
  Proof.Camellia.ofbFinal_of_sk <|
  Arm.Verified.stackScratch (sig := Spec.Camellia.ofbFinalSig) (nm := "scratch") (e := .u64) (n := 9)
    (pre := Spec.Camellia.ofbFinalPre Arm.abi.ptrBits) (post := Proof.Camellia.ofbFinalPostSk Arm.abi.ptrBits)
    (wa := true) (stack := 2816) (m := 1) (bytes := 88)
    ofbFinal_verified (by decide) (by decide) (by decide) (by decide)
    (Proof.Camellia.ofbFinalPre_local _) (Proof.Camellia.ofbFinalPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.Camellia.ofbFinalPostOut_local _ vs mm m₁ m₂ r hl) ofbFinalFrameSat

end VG.Proof.Camellia.Arm

end

/-!
# Camellia on ARMv7, without secret residue

Every public function of Camellia on ARMv7 keeps its working space in a
frame, left as it is: key expansion's 2720 bytes (`withRegScratch`), the
modes one block at a time 2816 bytes of their own (the table of subkeys
built once, `Impl/Modes/Arm/SeqKeyed.lean`), the modes in groups of blocks
(`Impl/Modes/Arm/Wide.lean`) and over a message's last piece 88 bytes of
their own (`withStackScratch`) around the 2816 of the ECB core they call
(`Impl.Camellia.Arm.ecbCore`) and the groups' 128, and CTR over a message's
last piece 72 bytes around CTR's, whose code it calls under a name of its
own (`vg_camellia_ctr_entry`, `Impl.Camellia.Arm.ctrCall`). The ECB
functions call the core in a frame of 8 bytes (`Core.wrap`), and CTR calls
`vg_camellia_ctr_entry` with its arguments (`callFwd`). None makes an
indirect call, and their postconditions read the memory on return only
within their buffers (`Arm.Scrub.PostOut`, from the lemmas of
`Proof/Camellia/ScrubLocal.lean` that RISC-V uses too). Each is emitted
followed by `scrubAll` (`Impl.Camellia.Arm.Fn`), which zeroes the stack its
contract reserves (rounded up to a frame size the model accepts,
`Arm.Scrub.Verified.stack_le`) in a loop and sets the registers a callee may
change, but the result, and the flags to constants. `Fn` below states that
each returns without secret residue (`Arm.Scrub.verifiedScrubbedAll`, given
that its frames are within that stack: `CodeOk`), which is what its
registration binds.
-/

@[expose] public section

namespace VG.Proof.Camellia.Arm.Scrub

open VG VG.Spec.Camellia VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Proof.Modes.Arm
open VG.Proof.Camellia.ScrubLocal

/-! ## The postconditions -/

theorem len_le (x : BitVec 64) (k : Nat) : ((ArgWord.int Arm.abi.ptrBits).ofRaw x).toNat * k ≤ x.toNat * k :=
  Nat.mul_le_mul_right _ (by
    simp only [ArgWord.ofRaw, BitVec.toNat_setWidth]
    exact Nat.mod_le _ _)

theorem len_le1 (x : BitVec 64) : ((ArgWord.int Arm.abi.ptrBits).ofRaw x).toNat ≤ x.toNat * Elem.u8.size := by
  have := len_le x 1
  simpa only [Nat.mul_one, Elem.size] using this

theorem expandKeyOut (stack : Nat) : PostOut (expandKeyContract Arm.abi stack) (expandKeySig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Camellia.expandKeyPostOut_local _)

theorem ecbOut (d : Direction) (stack : Nat) : PostOut (ecbContract Arm.abi d stack) (ecbSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, dt, ln], _ =>
      simp only [ecbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → blocksAt m₂ dt _ = _
      intro key hk
      rw [blocksAt_of hb.2 (len_le ln 16)]
      exact h key hk

/-- The postcondition of a mode of whole blocks: its blocks and its IV (or
counter block). -/
theorem cbcEncryptOut (stack : Nat) :
    PostOut (cbcEncryptChainedContract Arm.abi stack) (cbcChainedSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [cbcChainedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [cbcBlocksAt_of hb.2.2 (len_le ln 16), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cbcDecryptOut (stack : Nat) :
    PostOut (cbcDecryptChainedContract Arm.abi stack) (cbcChainedSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [cbcChainedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [cbcBlocksAt_of hb.2.2 (len_le ln 16), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbEncryptOut (stack : Nat) : PostOut (cfbEncryptContract Arm.abi stack) (cfbSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [cfbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [cbcBlocksAt_of hb.2.2 (len_le ln 16), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbDecryptOut (stack : Nat) : PostOut (cfbDecryptContract Arm.abi stack) (cfbSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [cfbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [cbcBlocksAt_of hb.2.2 (len_le ln 16), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ofbOut (stack : Nat) : PostOut (ofbContract Arm.abi stack) (ofbSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [ofbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [cbcBlocksAt_of hb.2.2 (len_le ln 16), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ctrOut (stack : Nat) : PostOut (ctrContract Arm.abi stack) (ctrSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, ct, dt, ln], _ =>
      simp only [ctrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ ct 16 = _
      intro key hk
      rw [cbcBlocksAt_of hb.2.2 (len_le ln 16), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbEncryptFinalOut (stack : Nat) :
    PostOut (cfbEncryptFinalContract Arm.abi stack) (cfbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [cfbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [aesBytesAt_of hb.2.2 (len_le1 ln), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbDecryptFinalOut (stack : Nat) :
    PostOut (cfbDecryptFinalContract Arm.abi stack) (cfbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [cfbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [aesBytesAt_of hb.2.2 (len_le1 ln), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ofbFinalOut (stack : Nat) : PostOut (ofbFinalContract Arm.abi stack) (ofbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [ofbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [aesBytesAt_of hb.2.2 (len_le1 ln), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ctrFinalOut (stack : Nat) :
    PostOut (ctrFinalContract Arm.abi stack) (ctrFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, ct, dt, ln], _ =>
      simp only [ctrFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ ct 16 = _
      intro key hk
      rw [aesBytesAt_of hb.2.2 (len_le1 ln), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

/-! ## The code as literals

The code of the table's construction and of the encipherment from it, as
literals, which the residue analysis of the modes (`taint_decide_ct`) reads. -/
materialize_code ecbKeysEncrypt := Impl.Camellia.Arm.ecbKeys .encrypt
materialize_code ecbKeyedCode := Impl.Camellia.Arm.ecbKeyed

/-! ## The stack, rounded up to a frame size -/

theorem cbcEncryptSat : ∃ s, (cbcEncryptChainedContract Arm.abi 2832).pre s := by
  implies_sat [cbcEncryptChainedContract, cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [cbcFrameSat, cbcSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using cbcFrameSat 0

theorem cbcDecryptSat : ∃ s, (cbcDecryptChainedContract Arm.abi 3040).pre s := by
  implies_sat [cbcDecryptChainedContract, cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [cbcFrameSat, cbcSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using cbcFrameSat 0

theorem cfbEncryptSat : ∃ s, (cfbEncryptContract Arm.abi 2832).pre s := by
  implies_sat [cfbEncryptContract, cfbSig, cfbPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbFrameSat 0

theorem cfbDecryptSat : ∃ s, (cfbDecryptContract Arm.abi 3040).pre s := by
  implies_sat [cfbDecryptContract, cfbSig, cfbPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbFrameSat 0

theorem ofbSat : ∃ s, (ofbContract Arm.abi 2832).pre s := by
  implies_sat [ofbContract, ofbSig, ofbPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbFrameSat 0

theorem ctrSat : ∃ s, (ctrContract Arm.abi 3072).pre s := by
  implies_sat [ctrContract, ctrSig, ctrPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbFrameSat 0

theorem cfbEncryptFinalSat : ∃ s, (cfbEncryptFinalContract Arm.abi 2912).pre s := by
  implies_sat [cfbEncryptFinalContract, cfbFinalSig, cfbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbFrameSat 0

theorem cfbDecryptFinalSat : ∃ s, (cfbDecryptFinalContract Arm.abi 2912).pre s := by
  implies_sat [cfbDecryptFinalContract, cfbFinalSig, cfbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbFrameSat 0

theorem ofbFinalSat : ∃ s, (ofbFinalContract Arm.abi 2912).pre s := by
  implies_sat [ofbFinalContract, ofbFinalSig, ofbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbFrameSat 0

theorem ctrFinalSat : ∃ s, (ctrFinalContract Arm.abi 3120).pre s := by
  implies_sat [ctrFinalContract, ctrFinalSig, ctrFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [CtrFinal.ctrFinalFrameSat, CtrFinal.ctrFinalSat] using CtrFinal.ctrFinalFrameSat

/-! ## The stack the functions zeroed in a loop use

The frames of the key expansion and of the modes one block at a time, which
`scrubAll` zeroes (`Arm.Scrub.CodeOk`). -/

theorem expandKey_code :
    CodeOk (Impl.StackScratch.Arm.withRegScratch 2720 .r3 Impl.Camellia.Arm.expandKey) 2720 := by
  lit_decide

theorem cbcEncrypt_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 2816 1 Impl.Camellia.Arm.cbcEncryptChained) 2832 := by
  lit_decide

theorem cfbEncrypt_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 2816 1 Impl.Camellia.Arm.cfbEncrypt) 2832 := by
  lit_decide

theorem ofb_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 2816 1 Impl.Camellia.Arm.ofb) 2832 := by
  lit_decide

theorem cbcDecrypt_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 88 1 Impl.Camellia.Arm.cbcDecryptChained) 3040 := by
  lit_decide

theorem cfbDecrypt_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 88 1 Impl.Camellia.Arm.cfbDecrypt) 3040 := by
  lit_decide

theorem cfbEncryptFinal_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 88 1 Impl.Camellia.Arm.cfbEncryptFinal) 2912 := by
  lit_decide

theorem cfbDecryptFinal_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 88 1 Impl.Camellia.Arm.cfbDecryptFinal) 2912 := by
  lit_decide

theorem ofbFinal_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 88 1 Impl.Camellia.Arm.ofbFinal) 2912 := by
  lit_decide

theorem ctr_code : CodeOk Impl.Camellia.Arm.ctrFramed 3040 := by
  unfold Impl.Camellia.Arm.ctrFramed; lit_decide

theorem ctrFinal_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 72 1 Impl.Camellia.Arm.ctrFinal) 3120 := by
  lit_decide

theorem ecbWrap_code (d : Impl.Camellia.Arm.Dir) : CodeOk (Impl.Camellia.Arm.ecbCore d).wrap 2832 :=
  CodeOk.push (n := 2824) (CodeOk.seq ((CodeOk.block _).mono (Nat.zero_le _))
    (CodeOk.seq (CodeOk.call ⟨Nat.le_trans (ecb_stack d) (by decide), by cases d <;> lit_decide⟩)
      ((CodeOk.block _).mono (Nat.zero_le _))))

/-! ## The ECB functions: a call of the core -/

/-- The public ECB functions' contract on the subkeys, with the 8 bytes of
the call's frame more than the core's, is what the call of the core meets. -/
theorem ecbWrap_implies (dir : Impl.Camellia.Arm.Dir) :
    (wrapContract (ecbSpec dir)).Implies (Proof.Camellia.ecbContractSk Arm.abi (specDir dir) 2824) where
  pre s h := by
    sig_pre [Proof.Camellia.ecbContractSk, Spec.Camellia.ecbSig, Spec.Camellia.ecbPre, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val] at h
    obtain ⟨stk, -, rd, wr, kd, bk, bd, fK, fD, rr⟩ := h
    exact { stk := stk, rd := rd, wr := wr, kd := kd, bk := bk, bd := bd, fK := fK, fD := fD
            rr := fun _ => rr
            a3 := fun _ h => by cases h }
  post s s' _ h := by
    sig_post [Proof.Camellia.ecbContractSk, Spec.Camellia.ecbSig, Proof.Camellia.ecbPostSk, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val]
    intro rr
    change VG.Proof.Modes.blocksOf 16 s'.mem (State.addr (s.gpr .r2)) (s.gpr .r3).toNat =
      (VG.Proof.Modes.blocksOf 16 s.mem (State.addr (s.gpr .r2)) (s.gpr .r3).toNat).map
        (dirCipher dir (Spec.Camellia.subkeysAt s.mem (State.addr (s.gpr .r0)) (rsel (s.gpr .r1)))) at h
    rw [rsel_eq rr] at h
    simp only [State.addr] at h
    rw [blocksOf_eq, blocksOf_eq] at h
    refine (List.map_inj_right (fun a b e => Vector.toList_inj.mp e)).1 ?_
    rw [h, ecb_dir, List.map_map, List.map_map]
    exact List.map_congr_left fun v _ => dirCipher_toList dir _ v
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Camellia.ecbContractSk, Spec.Camellia.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2⟩
  sat := by
    implies_sat [Proof.Camellia.ecbContractSk, Spec.Camellia.ecbSig, Spec.Camellia.ecbPre, Proof.Camellia.ecbPostSk,
      Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
      [ecbFrameSat, ecbSat, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read] using ecbFrameSat

theorem ecbWrapSat (dir : Impl.Camellia.Arm.Dir) :
    ∃ s, (Proof.Camellia.ecbContractSk Arm.abi (specDir dir) 2832).pre s := by
  implies_sat [Proof.Camellia.ecbContractSk, Spec.Camellia.ecbSig, Spec.Camellia.ecbPre, Proof.Camellia.ecbPostSk,
    Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
    [ecbFrameSat, ecbSat, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read] using ecbFrameSat

/-- The ECB functions, by their contract. -/
theorem ecbWrap_verified (dir : Impl.Camellia.Arm.Dir) :
    Verified Arm.target (Impl.Camellia.Arm.ecbCore dir).wrap
      (ecbContract Arm.abi (specDir dir) 2832) :=
  Proof.Camellia.ecb_of_sk (Verified.stack_le (by decide)
    (Proof.Modes.Arm.wrap_verified (ecbSpec dir) rfl (ecbWrap_implies dir)) (ecbWrapSat dir))

/-! ## CTR: a call of its code

`vg_camellia_ctr` calls its code under the name `vg_camellia_ctr_final`
calls it by (`callFwd`), with its arguments: its contract reads the memory
on entry only within the buffers. -/

private theorem callFwd_calleeOk {k : Nat} {name : String} {body : Prog isa} (h : calleeOk body = true) :
    calleeOk (Impl.CallFwd.Arm.callFwd k name body) = true := by callee_ok

theorem ctrFwd_code : CodeOk (Impl.CallFwd.Arm.callFwd 1 "vg_camellia_ctr_entry" Impl.Camellia.Arm.ctrFramed) 3072 :=
  ⟨by rw [armStack_callFwd]; exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans ctr_code.1 (by decide)) _) _,
    callFwd_calleeOk ctr_code.2⟩

theorem ctrSat3048 : ∃ s, (ctrContract Arm.abi 3048).pre s := by
  implies_sat [ctrContract, ctrSig, ctrPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbFrameSat 0

/-- `vg_camellia_ctr`, by its contract: the call of its code. -/
theorem ctrFwd_verified :
    Verified Arm.target (Impl.CallFwd.Arm.callFwd 1 "vg_camellia_ctr_entry" Impl.Camellia.Arm.ctrFramed)
      (ctrContract Arm.abi 3072) :=
  Verified.callFwd (sig := ctrSig) (k := 1)
    (Verified.stack_le (by decide) Proof.Camellia.Arm.ctr_framed ctrSat3048) rfl rfl rfl (by decide)
    (Nat.le_trans ctr_code.1 (by decide))
    (fun vs _ _ hl _ h => by
      match_len vs, hl with
      | [_, _, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl hb h => by
      match_len vs, hl with
      | [sch, rd, ct, dt, ln], _ =>
        simp only [ctrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] at hb
        intro key hk
        have e := h key (keySchedule_of hb.1 hk)
        rwa [← cbcBlocksAt_of (p := ArgWord.addr.ofRaw dt) hb.2.2 (len_le ln 16),
          ← aesBytesAt_of (p := ArgWord.addr.ofRaw ct) (n := 16) hb.2.1 (Nat.le_refl _)] at e)
    (fun vs m m₁ m₂ r hl hb h => by
      match_len vs, hl with
      | [sch, rd, ct, dt, ln], _ =>
        simp only [ctrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] at hb
        show ∀ key, KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ ct 16 = _
        intro key hk
        rw [cbcBlocksAt_of hb.2.2 (len_le ln 16), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
        exact h key hk)
    ctrSat trivial

end VG.Proof.Camellia.Arm.Scrub

/-! ## The memory the contracts read

Each contract reads only the memory that its signature lists, so it survives moving the arguments into a frame
(`Proof/Framework/Arm/FramedScrub.lean`). -/

namespace VG.Proof.Camellia.Arm

open VG.Proof VG.Spec.Camellia

/-- `arm_entry_local`, for a schedule whose length is that of its rounds. -/
macro "camellia_local " sig:ident : tactic => `(tactic|
  entry_local [$sig] <;>
    (simp only [scheduleLength, rounds, IntTy.bits, Arm.abi, BitVec.toNat_setWidth] at *
     first | omega | (split at * <;> omega)))

theorem cbcEncryptChained_local :
    LocalContract Arm.abi Spec.Camellia.cbcChainedSig fun n => Spec.Camellia.cbcEncryptChainedContract Arm.abi n := by
  camellia_local Spec.Camellia.cbcChainedSig

theorem ofb_local :
    LocalContract Arm.abi Spec.Camellia.ofbSig fun n => Spec.Camellia.ofbContract Arm.abi n := by
  camellia_local Spec.Camellia.ofbSig

theorem ofbFinal_local :
    LocalContract Arm.abi Spec.Camellia.ofbFinalSig fun n => Spec.Camellia.ofbFinalContract Arm.abi n := by
  camellia_local Spec.Camellia.ofbFinalSig

theorem cfbEncrypt_local :
    LocalContract Arm.abi Spec.Camellia.cfbSig fun n => Spec.Camellia.cfbEncryptContract Arm.abi n := by
  camellia_local Spec.Camellia.cfbSig

theorem cfbEncryptFinal_local :
    LocalContract Arm.abi Spec.Camellia.cfbFinalSig fun n => Spec.Camellia.cfbEncryptFinalContract Arm.abi n := by
  camellia_local Spec.Camellia.cfbFinalSig

theorem cfbDecryptFinal_local :
    LocalContract Arm.abi Spec.Camellia.cfbFinalSig fun n => Spec.Camellia.cfbDecryptFinalContract Arm.abi n := by
  camellia_local Spec.Camellia.cfbFinalSig

theorem expandKey_local :
    LocalContract Arm.abi Spec.Camellia.expandKeySig fun n => Spec.Camellia.expandKeyContract Arm.abi n := by
  camellia_local Spec.Camellia.expandKeySig

theorem ecb_local {direction : Direction} :
    LocalContract Arm.abi Spec.Camellia.ecbSig fun n => Spec.Camellia.ecbContract Arm.abi direction n := by
  camellia_local Spec.Camellia.ecbSig

theorem cbcDecryptChained_local :
    LocalContract Arm.abi Spec.Camellia.cbcChainedSig fun n => Spec.Camellia.cbcDecryptChainedContract Arm.abi n := by
  camellia_local Spec.Camellia.cbcChainedSig

theorem cfbDecrypt_local :
    LocalContract Arm.abi Spec.Camellia.cfbSig fun n => Spec.Camellia.cfbDecryptContract Arm.abi n := by
  camellia_local Spec.Camellia.cfbSig

theorem ctr_local :
    LocalContract Arm.abi Spec.Camellia.ctrSig fun n => Spec.Camellia.ctrContract Arm.abi n := by
  camellia_local Spec.Camellia.ctrSig

theorem ctrFinal_local :
    LocalContract Arm.abi Spec.Camellia.ctrFinalSig fun n => Spec.Camellia.ctrFinalContract Arm.abi n := by
  camellia_local Spec.Camellia.ctrFinalSig

theorem ctrSk_local :
    LocalContract Arm.abi Spec.Camellia.ctrSig fun n => Proof.Camellia.ctrContractSk Arm.abi n :=
  ⟨_, _, _, _, fun _ => rfl, ⟨fun vs m₁ m₂ hl hb h => Proof.Camellia.ctrPre_local _ vs m₁ m₂ hl hb.1 h,
    fun vs m₁ m₂ m' r hl hb _ _ h => Proof.Camellia.ctrPost_local _ vs m₁ m₂ m' r hl hb.1 h,
    fun vs m m₁ m₂ r hl hb _ hp => Proof.Camellia.ctrPostOut_local _ vs m m₁ m₂ r hl hb hp, fun _ h => nomatch h⟩⟩

end VG.Proof.Camellia.Arm

namespace VG.Proof.Camellia.Arm.Fn

open VG VG.Spec.Camellia VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Proof.Modes.Arm VG.Arm.Rec
open VG.Proof.Camellia.ScrubLocal

/-- `vg_camellia_expand_key`. -/
theorem expandKey :
    VerifiedScrubbed target Impl.Camellia.Arm.Fn.expandKey (expandKeyContract Arm.abi (2720 + 8)) 0 :=
  framedAll (api := expandKeyApi)
    { code := Impl.StackScratch.Arm.withRegScratch 2720 .r3 Impl.Camellia.Arm.expandKey
      verified := Proof.Camellia.Arm.expandKey_framed }
    (Scrub.expandKeyOut _) (scrubSideF_of Scrub.expandKey_code (by decide) _) expandKey_local

/-- `vg_camellia_ecb_encrypt`. -/
theorem ecbEncrypt :
    VerifiedScrubbed target Impl.Camellia.Arm.Fn.ecbEncrypt (ecbContract Arm.abi .encrypt (2832 + 8)) 0 :=
  framedAll (api := ecbEncryptApi)
    { code := (Impl.Camellia.Arm.ecbCore .encrypt).wrap
      verified := Scrub.ecbWrap_verified .encrypt }
    (Scrub.ecbOut .encrypt _) (scrubSideF_of (Scrub.ecbWrap_code .encrypt) (by decide) _) (ecb_local (direction := .encrypt))

/-- `vg_camellia_ecb_decrypt`. -/
theorem ecbDecrypt :
    VerifiedScrubbed target Impl.Camellia.Arm.Fn.ecbDecrypt (ecbContract Arm.abi .decrypt (2832 + 8)) 0 :=
  framedAll (api := ecbDecryptApi)
    { code := (Impl.Camellia.Arm.ecbCore .decrypt).wrap
      verified := Scrub.ecbWrap_verified .decrypt }
    (Scrub.ecbOut .decrypt _) (scrubSideF_of (Scrub.ecbWrap_code .decrypt) (by decide) _) (ecb_local (direction := .decrypt))

/-- `vg_camellia_cbc_encrypt_chained`. -/
theorem cbcEncrypt :
    VerifiedScrubbed target Impl.Camellia.Arm.Fn.cbcEncrypt (cbcEncryptChainedContract Arm.abi (2832 + 16)) 0 :=
  framedAll (api := cbcEncryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 2816 1 Impl.Camellia.Arm.cbcEncryptChained
      verified := Verified.stack_le (by decide) Proof.Camellia.Arm.cbcEncryptChained_framed Scrub.cbcEncryptSat }
    (Scrub.cbcEncryptOut _) (scrubSideF_of Scrub.cbcEncrypt_code (by decide) _) cbcEncryptChained_local

/-- `vg_camellia_cbc_decrypt_chained`. -/
theorem cbcDecrypt :
    VerifiedScrubbed target Impl.Camellia.Arm.Fn.cbcDecrypt (cbcDecryptChainedContract Arm.abi (3040 + 16)) 0 :=
  framedAll (api := cbcDecryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 88 1 Impl.Camellia.Arm.cbcDecryptChained
      verified := Verified.stack_le (by decide) Proof.Camellia.Arm.cbcDecryptChained_framed Scrub.cbcDecryptSat }
    (Scrub.cbcDecryptOut _) (scrubSideF_of Scrub.cbcDecrypt_code (by decide) _) cbcDecryptChained_local

/-- `vg_camellia_cfb128_encrypt`. -/
theorem cfbEncrypt :
    VerifiedScrubbed target Impl.Camellia.Arm.Fn.cfbEncrypt (cfbEncryptContract Arm.abi (2832 + 16)) 0 :=
  framedAll (api := cfbEncryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 2816 1 Impl.Camellia.Arm.cfbEncrypt
      verified := Verified.stack_le (by decide) Proof.Camellia.Arm.cfbEncrypt_framed Scrub.cfbEncryptSat }
    (Scrub.cfbEncryptOut _) (scrubSideF_of Scrub.cfbEncrypt_code (by decide) _) cfbEncrypt_local

/-- `vg_camellia_cfb128_decrypt`. -/
theorem cfbDecrypt :
    VerifiedScrubbed target Impl.Camellia.Arm.Fn.cfbDecrypt (cfbDecryptContract Arm.abi (3040 + 16)) 0 :=
  framedAll (api := cfbDecryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 88 1 Impl.Camellia.Arm.cfbDecrypt
      verified := Verified.stack_le (by decide) Proof.Camellia.Arm.cfbDecrypt_framed Scrub.cfbDecryptSat }
    (Scrub.cfbDecryptOut _) (scrubSideF_of Scrub.cfbDecrypt_code (by decide) _) cfbDecrypt_local

/-- `vg_camellia_cfb128_encrypt_final`. -/
theorem cfbEncryptFinal :
    VerifiedScrubbed target Impl.Camellia.Arm.Fn.cfbEncryptFinal (cfbEncryptFinalContract Arm.abi (2912 + 16)) 0 :=
  framedAll (api := cfbEncryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 88 1 Impl.Camellia.Arm.cfbEncryptFinal
      verified := Verified.stack_le (by decide) Proof.Camellia.Arm.cfbEncryptFinal_framed Scrub.cfbEncryptFinalSat }
    (Scrub.cfbEncryptFinalOut _) (scrubSideF_of Scrub.cfbEncryptFinal_code (by decide) _) cfbEncryptFinal_local

/-- `vg_camellia_cfb128_decrypt_final`. -/
theorem cfbDecryptFinal :
    VerifiedScrubbed target Impl.Camellia.Arm.Fn.cfbDecryptFinal (cfbDecryptFinalContract Arm.abi (2912 + 16)) 0 :=
  framedAll (api := cfbDecryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 88 1 Impl.Camellia.Arm.cfbDecryptFinal
      verified := Verified.stack_le (by decide) Proof.Camellia.Arm.cfbDecryptFinal_framed Scrub.cfbDecryptFinalSat }
    (Scrub.cfbDecryptFinalOut _) (scrubSideF_of Scrub.cfbDecryptFinal_code (by decide) _) cfbDecryptFinal_local

/-- `vg_camellia_ctr`. -/
theorem ctr : VerifiedScrubbed target Impl.Camellia.Arm.Fn.ctr (ctrContract Arm.abi (3072 + 16)) 0 :=
  framedAll (api := ctrApi)
    { code := Impl.CallFwd.Arm.callFwd 1 "vg_camellia_ctr_entry" Impl.Camellia.Arm.ctrFramed
      verified := Scrub.ctrFwd_verified }
    (Scrub.ctrOut _) (scrubSideF_of Scrub.ctrFwd_code (by decide) _) ctr_local

/-- `vg_camellia_ctr_final`. -/
theorem ctrFinal : VerifiedScrubbed target Impl.Camellia.Arm.Fn.ctrFinal (ctrFinalContract Arm.abi (3120 + 16)) 0 :=
  framedAll (api := ctrFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 72 1 Impl.Camellia.Arm.ctrFinal
      verified := Verified.stack_le (by decide) Proof.Camellia.Arm.CtrFinal.ctrFinal_framed Scrub.ctrFinalSat }
    (Scrub.ctrFinalOut _) (scrubSideF_of Scrub.ctrFinal_code (by decide) _) ctrFinal_local

/-- `vg_camellia_ofb`. -/
theorem ofb : VerifiedScrubbed target Impl.Camellia.Arm.Fn.ofb (ofbContract Arm.abi (2832 + 16)) 0 :=
  framedAll (api := ofbApi)
    { code := Impl.StackScratch.Arm.withStackScratch 2816 1 Impl.Camellia.Arm.ofb
      verified := Verified.stack_le (by decide) Proof.Camellia.Arm.ofb_framed Scrub.ofbSat }
    (Scrub.ofbOut _) (scrubSideF_of Scrub.ofb_code (by decide) _) ofb_local

/-- `vg_camellia_ofb_final`. -/
theorem ofbFinal : VerifiedScrubbed target Impl.Camellia.Arm.Fn.ofbFinal (ofbFinalContract Arm.abi (2912 + 16)) 0 :=
  framedAll (api := ofbFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 88 1 Impl.Camellia.Arm.ofbFinal
      verified := Verified.stack_le (by decide) Proof.Camellia.Arm.ofbFinal_framed Scrub.ofbFinalSat }
    (Scrub.ofbFinalOut _) (scrubSideF_of Scrub.ofbFinal_code (by decide) _) ofbFinal_local

end VG.Proof.Camellia.Arm.Fn
