module

public import VerifiedGarbage.Impl.Seed.Arm.FbFinal
public import VerifiedGarbage.Impl.Seed.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.Modes.Arm.Cbc
public import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
public import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
public import VerifiedGarbage.Proof.Modes.Arm.WideModes
public import VerifiedGarbage.Proof.Modes.CfbFinalScratch
public import VerifiedGarbage.Proof.Seed.Arm.FbVerified
public import VerifiedGarbage.Proof.Seed.Arm.KeyVerified
public import VerifiedGarbage.Proof.Seed.Arm.ModeCore
public import VerifiedGarbage.Proof.Seed.Arm.Verified
public import VerifiedGarbage.Proof.Seed.CbcScratch
public import VerifiedGarbage.Spec.Seed.CfbFinal
public import VerifiedGarbage.Spec.Seed.OfbFinal
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.StackScratch
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Modes.Arm.CbcChained
import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
import VerifiedGarbage.Proof.Seed.Arm.Lit
import VerifiedGarbage.Proof.Seed.FbScratch
import VerifiedGarbage.Proof.Seed.Scratch
meta import VerifiedGarbage.Impl.Seed.Arm.FbFinal
meta import VerifiedGarbage.Impl.Seed.Arm.Fn
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratch
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.Scratch
meta import VerifiedGarbage.Proof.Modes.Arm.Cbc
meta import VerifiedGarbage.Proof.Modes.Arm.CbcChained
meta import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
meta import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
meta import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
meta import VerifiedGarbage.Proof.Modes.Arm.WideModes
meta import VerifiedGarbage.Proof.Modes.CfbFinalScratch
meta import VerifiedGarbage.Proof.Seed.Arm.FbVerified
meta import VerifiedGarbage.Proof.Seed.Arm.KeyVerified
meta import VerifiedGarbage.Proof.Seed.Arm.Lit
meta import VerifiedGarbage.Proof.Seed.Arm.ModeCore
meta import VerifiedGarbage.Proof.Seed.Arm.Verified
meta import VerifiedGarbage.Proof.Seed.CbcScratch
meta import VerifiedGarbage.Proof.Seed.FbScratch
meta import VerifiedGarbage.Proof.Seed.Scratch
meta import VerifiedGarbage.Spec.Seed.CfbFinal
meta import VerifiedGarbage.Spec.Seed.OfbFinal

/-!
# SEED-CBC on ARMv7 meets its contracts

`cbcEncryptChained_verified`, `cbcDecryptChained_verified`: the generic CBC
encryption one block at a time and decryption a group of blocks at a time,
which return the chaining value in the IV (`Impl/Modes/Arm/CbcChained.lean`,
`Wide.lean`), over SEED's ECB functions (`Proof.Modes.Arm.seq_verified` and
`seqW_verified` with `ecbSpec`) meet the chained contracts with a scratch
buffer, as OFB and CFB do (`FbVerified.lean`), whose IV is also read and
written; decryption with the 128 bytes of the groups' buffer more stack. The
`_framed` theorems keep the scratch buffer on the stack, which the functions'
cleanup zeroes.
-/

@[expose] public section

namespace VG.Proof.Seed.Arm

open VG VG.Arm VG.Impl.Seed.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm

/-- A state satisfying the precondition with the scratch buffer (one block at
`0x3000`), the IV read and written. -/
def cbcSat (len : Nat) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x2000 | .r2 => 0x3000 | .r3 => 1 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x1000, 128⟩, ⟨0x8000, 4⟩]
  wr := [⟨0x2000, 16⟩, ⟨0x3000, len⟩, ⟨0, 72⟩]

/-- A state satisfying the functions' precondition. -/
def cbcFrameSat (len : Nat) : State := { cbcSat len with rd := [⟨0x1000, 128⟩], wr := [⟨0x2000, 16⟩, ⟨0x3000, len⟩] }

theorem cbcEncryptChainedTaint : SeqTaint (ecbCore .encrypt) cbcEncChained :=
  ⟨⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩⟩

theorem cbcEncryptChained_implies : (seqArm (ecbCore .encrypt) (ecbSpec .encrypt) cbcEncChained).Implies
    (Proof.Seed.cbcEncChainedScratchContract Arm.abi 9 752) where
  pre s h := seqArm_pre_rw rfl (len := (· * 16)) (fun n => rfl) (by
    sig_pre [Proof.Seed.cbcEncChainedScratchContract, Proof.Seed.cbcChainedScratchSig, Spec.Seed.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Seed.cbcEncChainedScratchContract, Proof.Seed.cbcChainedScratchSig, Proof.Seed.cbcEncChainedPost, Spec.Seed.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cbcEncChained_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore .encrypt) rfl s
    simp only [show (ecbCore .encrypt).bs = 16 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, State.addr, VG.Proof.Modes.blocksOf_16] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Seed.cbcEncChainedScratchContract, Proof.Seed.cbcChainedScratchSig, Spec.Seed.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.Seed.cbcEncChainedScratchContract, Proof.Seed.cbcChainedScratchSig, Spec.Seed.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [cbcSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using cbcSat 16

theorem cbcEncryptChained_verified : Verified Arm.target cbcEncryptChained (Proof.Seed.cbcEncChainedScratchContract Arm.abi 9 752) :=
  seq_verified (ecbSpec .encrypt) (cbcEncChained_ok _) cbcEncryptChainedTaint cbcEncryptChained_implies

theorem cbcEncryptChainedFrameSat : ∃ s, (Spec.Seed.cbcEncryptChainedContract Arm.abi 832).pre s := by
  implies_sat [Spec.Seed.cbcEncryptChainedContract, Spec.Seed.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [cbcFrameSat, cbcSat] using cbcFrameSat 16

/-- `cbcEncryptChained`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cbcEncryptChained_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 80 0 cbcEncryptChained) (Spec.Seed.cbcEncryptChainedContract Arm.abi 832) :=
  Arm.Verified.stackScratch (sig := Spec.Seed.cbcChainedSig) (nm := "scratch") (e := .u64) (n := 9)
    (post := Proof.Seed.cbcEncChainedPost Arm.abi.ptrBits) (wa := true) (stack := 752) (m := 0) (bytes := 80)
    cbcEncryptChained_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Seed.cbcEncChainedPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.Seed.cbcEncChainedPostOut_local _ vs mm m₁ m₂ r hl) cbcEncryptChainedFrameSat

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
      (Proof.Seed.cbcDecChainedScratchContract Arm.abi 9 880) where
  pre s h := seqArm_pre_rw rfl (len := (· * 16)) (fun n => rfl) (by
    sig_pre [Proof.Seed.cbcDecChainedScratchContract, Proof.Seed.cbcChainedScratchSig, Spec.Seed.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Seed.cbcDecChainedScratchContract, Proof.Seed.cbcChainedScratchSig, Proof.Seed.cbcDecChainedPost, Spec.Seed.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cbcDecChained_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore .decrypt) rfl s
    simp only [show (ecbCore .decrypt).bs = 16 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, CoreSpec.deeper, dirCipher, State.addr, VG.Proof.Modes.blocksOf_16] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Seed.cbcDecChainedScratchContract, Proof.Seed.cbcChainedScratchSig, Spec.Seed.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.Seed.cbcDecChainedScratchContract, Proof.Seed.cbcChainedScratchSig, Spec.Seed.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [cbcSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using cbcSat 16

/-- `cbcDecryptChained`, in groups of blocks: the 752 bytes of stack of the ECB function and the 128 of the groups' buffer. -/
theorem cbcDecryptChained_verified : Verified Arm.target cbcDecryptChained (Proof.Seed.cbcDecChainedScratchContract Arm.abi 9 880) :=
  seqW_verified rfl (ecbSpec .decrypt) (cbcDecChained_ok _) cbcDecryptChainedTaint wideBuf_ok (cbcDecW_levels rfl) cbcDecryptChainedWideTaint cbcDecryptChained_implies

theorem cbcDecryptChainedFrameSat : ∃ s, (Spec.Seed.cbcDecryptChainedContract Arm.abi 960).pre s := by
  implies_sat [Spec.Seed.cbcDecryptChainedContract, Spec.Seed.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [cbcFrameSat, cbcSat] using cbcFrameSat 16

/-- `cbcDecryptChained`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cbcDecryptChained_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 80 0 cbcDecryptChained) (Spec.Seed.cbcDecryptChainedContract Arm.abi 960) :=
  Arm.Verified.stackScratch (sig := Spec.Seed.cbcChainedSig) (nm := "scratch") (e := .u64) (n := 9)
    (post := Proof.Seed.cbcDecChainedPost Arm.abi.ptrBits) (wa := true) (stack := 880) (m := 0) (bytes := 80)
    cbcDecryptChained_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Seed.cbcDecChainedPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.Seed.cbcDecChainedPostOut_local _ vs mm m₁ m₂ r hl) cbcDecryptChainedFrameSat

end VG.Proof.Seed.Arm

end

/-!
# SEED-CFB128 and SEED-OFB of a message's last piece on ARMv7 meet their contracts

The generic CFB and OFB over a message's last piece (`Proof.Modes.Arm.seqFinal_verified`)
over SEED's ECB function (`ecbSpec .encrypt`) meet the contracts with a scratch
buffer of 9 words, as the whole-block functions do (`FbVerified.lean`), with
the specification's results (`Proof.Modes.Arm.cfbEncFinal_post`, …,
`Proof.Modes.Arm.ofbFinal_post`); the
`_framed` theorems keep the buffer on the stack, 80 bytes more, which the
functions' cleanup zeroes.
-/

@[expose] public section

namespace VG.Proof.Seed.Arm

open VG VG.Arm VG.Impl.Seed.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm

/-- SEED's cipher of the schedule at `k`. -/
abbrev ciphAt (m : Mem) (k : Addr) : Spec.Cbc.Cipher := Spec.Seed.cipher (Spec.Seed.scheduleAt m k)

/-- The final functions' signature. -/
abbrev finalSig : Sig := Proof.Modes.finalSig "schedule" .u8 128 16

theorem ciphAt_congr {m₁ m₂ : Mem} {k : Addr}
    (h : ∀ i < 128 * Elem.size .u8, m₂ (k + BitVec.ofNat 64 i) = m₁ (k + BitVec.ofNat 64 i)) :
    ciphAt m₂ k = ciphAt m₁ k := by
  simp only [ciphAt, Proof.Seed.scheduleAt_congr h]

theorem cfbEncryptFinalTaint : FinalTaint (ecbCore .encrypt) cfbEnc :=
  ⟨cfbEncryptTaint.pro, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, cfbEncryptTaint.epi⟩

theorem cfbEncryptFinal_implies : (seqFinalArm (ecbCore .encrypt) (ecbSpec .encrypt) cfbEnc).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 9 (Curry.const (fun _ => True) _)
      (Proof.Modes.encFinalPost ciphAt 16 Arm.abi.ptrBits) true 752) where
  pre s h := seqArm_pre_rw (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.encFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbEncFinal_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := (ecbCore .encrypt)) rfl s
    simp only [show (ecbCore .encrypt).bs = 16 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, State.addr] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub (M := byteMode) rfl h
  sat := by
    sig_implies_sat [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW,
      Mem.read] using fbSat 1

theorem cfbEncryptFinal_verified : Verified Arm.target cfbEncryptFinal
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 9 (Curry.const (fun _ => True) _)
      (Proof.Modes.encFinalPost ciphAt 16 Arm.abi.ptrBits) true 752) :=
  seqFinal_verified (ecbSpec .encrypt) (cfbEnc_finalOk _ (by decide) (by decide) (by decide)) cfbEncryptFinalTaint
    cfbEncryptFinal_implies

theorem cfbDecryptFinalTaint : FinalTaint (ecbCore .encrypt) cfbDecF :=
  ⟨cfbDecryptTaint.pro, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, cfbDecryptTaint.epi⟩

theorem cfbDecryptFinal_implies : (seqFinalArm (ecbCore .encrypt) (ecbSpec .encrypt) cfbDecF).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 9 (Curry.const (fun _ => True) _)
      (Proof.Modes.decFinalPost ciphAt 16 Arm.abi.ptrBits) true 752) where
  pre s h := seqArm_pre_rw (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.decFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbDecFinal_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := (ecbCore .encrypt)) rfl s
    simp only [show (ecbCore .encrypt).bs = 16 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, State.addr] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub (M := byteMode) rfl h
  sat := by
    sig_implies_sat [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW,
      Mem.read] using fbSat 1

theorem cfbDecryptFinal_verified : Verified Arm.target cfbDecryptFinal
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 9 (Curry.const (fun _ => True) _)
      (Proof.Modes.decFinalPost ciphAt 16 Arm.abi.ptrBits) true 752) :=
  seqFinal_verified (ecbSpec .encrypt) (cfbDecF_finalOk _ (by decide) (by decide) (by decide)) cfbDecryptFinalTaint
    cfbDecryptFinal_implies

theorem cfbEncryptFinalFrameSat : ∃ s, (Spec.Seed.cfbEncryptFinalContract Arm.abi 832).pre s := by
  implies_sat [Spec.Seed.cfbEncryptFinalContract, Spec.Seed.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `cfbEncryptFinal`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cfbEncryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 80 0 cfbEncryptFinal)
      (Spec.Seed.cfbEncryptFinalContract Arm.abi 832) :=
  Arm.Verified.stackScratch (sig := Spec.Seed.cfbFinalSig) (nm := "scratch") (e := .u64) (n := 9)
    (post := Proof.Modes.encFinalPost ciphAt 16 Arm.abi.ptrBits) (wa := true) (stack := 752) (m := 0) (bytes := 80)
    cfbEncryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.encFinalPostIn_local _ ciphAt_congr)
    (fun vs mm m₁ m₂ r hl _ => Proof.Modes.encFinalPost_local _ vs mm m₁ m₂ r hl) cfbEncryptFinalFrameSat

theorem cfbDecryptFinalFrameSat : ∃ s, (Spec.Seed.cfbDecryptFinalContract Arm.abi 832).pre s := by
  implies_sat [Spec.Seed.cfbDecryptFinalContract, Spec.Seed.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `cfbDecryptFinal`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cfbDecryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 80 0 cfbDecryptFinal)
      (Spec.Seed.cfbDecryptFinalContract Arm.abi 832) :=
  Arm.Verified.stackScratch (sig := Spec.Seed.cfbFinalSig) (nm := "scratch") (e := .u64) (n := 9)
    (post := Proof.Modes.decFinalPost ciphAt 16 Arm.abi.ptrBits) (wa := true) (stack := 752) (m := 0) (bytes := 80)
    cfbDecryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.decFinalPostIn_local _ ciphAt_congr)
    (fun vs mm m₁ m₂ r hl _ => Proof.Modes.decFinalPost_local _ vs mm m₁ m₂ r hl) cfbDecryptFinalFrameSat

/-! ## OFB of a message's last piece -/

theorem ofbFinalTaint : FinalTaint (ecbCore .encrypt) VG.Impl.Modes.Arm.ofb :=
  ⟨ofbTaint.pro, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ofbTaint.epi⟩

theorem ofbFinal_implies : (seqFinalArm (ecbCore .encrypt) (ecbSpec .encrypt) VG.Impl.Modes.Arm.ofb).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 9 (Curry.const (fun _ => True) _)
      (Proof.Modes.ofbFinalPost ciphAt 16 Arm.abi.ptrBits) true 752) where
  pre s h := seqArm_pre_rw (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.ofbFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := ofbFinal_post h fun b => by
      show _ = 16
      simp [ecbSpec, dirCipher, Spec.Seed.cipher]
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := (ecbCore .encrypt)) rfl s
    simp only [show (ecbCore .encrypt).bs = 16 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, State.addr] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub (M := byteMode) rfl h
  sat := by
    sig_implies_sat [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW,
      Mem.read] using fbSat 1

theorem ofbFinal_verified : Verified Arm.target ofbFinal
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 9 (Curry.const (fun _ => True) _)
      (Proof.Modes.ofbFinalPost ciphAt 16 Arm.abi.ptrBits) true 752) :=
  seqFinal_verified (ecbSpec .encrypt) (ofb_finalOk _ (by decide) (by decide) (by decide)) ofbFinalTaint
    ofbFinal_implies

theorem ofbFinalFrameSat : ∃ s, (Spec.Seed.ofbFinalContract Arm.abi 832).pre s := by
  implies_sat [Spec.Seed.ofbFinalContract, Spec.Seed.ofbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `ofbFinal`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem ofbFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 80 0 ofbFinal)
      (Spec.Seed.ofbFinalContract Arm.abi 832) :=
  Arm.Verified.stackScratch (sig := Spec.Seed.ofbFinalSig) (nm := "scratch") (e := .u64) (n := 9)
    (post := Proof.Modes.ofbFinalPost ciphAt 16 Arm.abi.ptrBits) (wa := true) (stack := 752) (m := 0) (bytes := 80)
    ofbFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.ofbFinalPostIn_local _ ciphAt_congr)
    (fun vs mm m₁ m₂ r hl _ => Proof.Modes.ofbFinalPost_local _ vs mm m₁ m₂ r hl) ofbFinalFrameSat

end VG.Proof.Seed.Arm

end

/-!
# SEED on ARMv7, without secret residue

Every public function of SEED on ARMv7 keeps its working space in a frame,
left as it is: key expansion's 752 bytes (`withRegScratch`), and the modes'
80 bytes of their own (`withStackScratch`) around the 752 of the ECB core
they call (`Impl.Seed.Arm.ecbCore`, `ModeCore.lean`), with the groups' 128
for those in groups of blocks (`Impl/Modes/Arm/Wide.lean`); the ECB
functions call the core in a frame of 8 bytes (`Core.wrap`). None makes an
indirect call, and their postconditions read the memory on return only
within their buffers (`Arm.Scrub.PostOut`, from the lemmas of
`Proof/Seed/Scratch.lean`, `CbcScratch.lean`, `FbScratch.lean` and
`Proof/Modes/CfbFinalScratch.lean` that x86 uses too). Each is emitted
followed by `scrubAll` (`Impl.Seed.Arm.Fn`), which zeroes the stack its
contract reserves in a loop and sets the registers a callee may change and
the flags to constants. `Fn` below states that each returns without secret
residue (`Arm.Scrub.verifiedScrubbedAll`, given that its frames are within
that stack: `CodeOk`), which is what its registration binds.
-/

@[expose] public section

namespace VG.Proof.Seed.Arm.Scrub

open VG VG.Spec.Seed VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Proof.Modes.Arm

/-! ## The postconditions -/

theorem expandKeyOut (stack : Nat) : PostOut (expandKeyContract Arm.abi stack) (expandKeySig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Seed.expandKeyPostOut_local _)

theorem cbcEncryptOut (stack : Nat) :
    PostOut (cbcEncryptChainedContract Arm.abi stack) (cbcChainedSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Seed.cbcEncChainedPostOut_local _)

theorem cbcDecryptOut (stack : Nat) :
    PostOut (cbcDecryptChainedContract Arm.abi stack) (cbcChainedSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Seed.cbcDecChainedPostOut_local _)

theorem cfbEncryptOut (stack : Nat) : PostOut (cfbEncryptContract Arm.abi stack) (cfbSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Seed.cfbEncPostOut_local _)

theorem cfbDecryptOut (stack : Nat) : PostOut (cfbDecryptContract Arm.abi stack) (cfbSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Seed.cfbDecPostOut_local _)

theorem cfbEncryptFinalOut (stack : Nat) :
    PostOut (cfbEncryptFinalContract Arm.abi stack) (cfbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.encFinalPost_local _)

theorem cfbDecryptFinalOut (stack : Nat) :
    PostOut (cfbDecryptFinalContract Arm.abi stack) (cfbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.decFinalPost_local _)

theorem ofbOut (stack : Nat) : PostOut (ofbContract Arm.abi stack) (ofbSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Seed.ofbPostOut_local _)

theorem ofbFinalOut (stack : Nat) : PostOut (ofbFinalContract Arm.abi stack) (ofbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.ofbFinalPost_local _)

/-! ## The stack the functions zeroed in a loop use (`scrubAll`, `Arm.Scrub.CodeOk`) -/

theorem expandKey_code :
    CodeOk (Impl.StackScratch.Arm.withRegScratch 752 .r2 Impl.Seed.Arm.expandKey) 752 := by
  lit_decide

private theorem stackScratch_code {b m n : Nat} {c : Prog isa} (h : CodeOk c n) :
    CodeOk (Impl.StackScratch.Arm.withStackScratch b m c) (n + b) :=
  CodeOk.alloc (CodeOk.seq ((CodeOk.block _).mono (Nat.zero_le _)) h)

private theorem core_code (d : Direction) :
    armStack (Impl.Seed.Arm.ecbCore d).code + callExtraArm (Impl.Seed.Arm.ecbCore d) ≤ 752 ∧
      noIcall (Impl.Seed.Arm.ecbCore d).code = true :=
  ⟨by rw [show callExtraArm (Impl.Seed.Arm.ecbCore d) = 0 from rfl, Nat.add_zero]; exact ecb_stack d,
    by cases d <;> lit_decide⟩

theorem cbcEncrypt_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.cbcEncryptChained) 832 :=
  stackScratch_code (seq_scrubArm (core_code .encrypt) _)
theorem cfbEncrypt_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.cfbEncrypt) 832 :=
  stackScratch_code (seq_scrubArm (core_code .encrypt) _)
theorem ofb_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.ofb) 832 :=
  stackScratch_code (seq_scrubArm (core_code .encrypt) _)
theorem cfbEncryptFinal_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.cfbEncryptFinal) 832 :=
  stackScratch_code (seqFinal_scrubArm (core_code .encrypt) _)
theorem cfbDecryptFinal_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.cfbDecryptFinal) 832 :=
  stackScratch_code (seqFinal_scrubArm (core_code .encrypt) _)
theorem ofbFinal_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.ofbFinal) 832 :=
  stackScratch_code (seqFinal_scrubArm (core_code .encrypt) _)
theorem cbcDecrypt_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.cbcDecryptChained) 960 := by
  lit_decide
theorem cfbDecrypt_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.cfbDecrypt) 960 := by
  lit_decide

end VG.Proof.Seed.Arm.Scrub

namespace VG.Proof.Seed.Arm.Fn

open VG VG.Spec.Seed VG.Arm VG.Arm.Scrub

/-- `vg_seed_expand_key`. -/
theorem expandKey :
    VerifiedScrubbed target Impl.Seed.Arm.Fn.expandKey (expandKeyContract Arm.abi 752) 0 :=
  verifiedScrubbedAll (api := expandKeyApi)
    { code := Impl.StackScratch.Arm.withRegScratch 752 .r2 Impl.Seed.Arm.expandKey
      verified := Proof.Seed.Arm.expandKey_framed }
    (Scrub.expandKeyOut _)
    (scrubSideF_of Scrub.expandKey_code (by decide) _)

/-- `vg_seed_cbc_encrypt_chained`. -/
theorem cbcEncrypt :
    VerifiedScrubbed target Impl.Seed.Arm.Fn.cbcEncrypt (cbcEncryptChainedContract Arm.abi 832) 0 :=
  verifiedScrubbedAll (api := cbcEncryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.cbcEncryptChained
      verified := Proof.Seed.Arm.cbcEncryptChained_framed }
    (Scrub.cbcEncryptOut _)
    (scrubSideF_of Scrub.cbcEncrypt_code (by decide) _)

/-- `vg_seed_cbc_decrypt_chained`. -/
theorem cbcDecrypt :
    VerifiedScrubbed target Impl.Seed.Arm.Fn.cbcDecrypt (cbcDecryptChainedContract Arm.abi 960) 0 :=
  verifiedScrubbedAll (api := cbcDecryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.cbcDecryptChained
      verified := Proof.Seed.Arm.cbcDecryptChained_framed }
    (Scrub.cbcDecryptOut _)
    (scrubSideF_of Scrub.cbcDecrypt_code (by decide) _)

/-- `vg_seed_cfb128_encrypt`. -/
theorem cfbEncrypt :
    VerifiedScrubbed target Impl.Seed.Arm.Fn.cfbEncrypt (cfbEncryptContract Arm.abi 832) 0 :=
  verifiedScrubbedAll (api := cfbEncryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.cfbEncrypt
      verified := Proof.Seed.Arm.cfbEncrypt_framed }
    (Scrub.cfbEncryptOut _)
    (scrubSideF_of Scrub.cfbEncrypt_code (by decide) _)

/-- `vg_seed_cfb128_decrypt`. -/
theorem cfbDecrypt :
    VerifiedScrubbed target Impl.Seed.Arm.Fn.cfbDecrypt (cfbDecryptContract Arm.abi 960) 0 :=
  verifiedScrubbedAll (api := cfbDecryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.cfbDecrypt
      verified := Proof.Seed.Arm.cfbDecrypt_framed }
    (Scrub.cfbDecryptOut _)
    (scrubSideF_of Scrub.cfbDecrypt_code (by decide) _)

/-- `vg_seed_cfb128_encrypt_final`. -/
theorem cfbEncryptFinal :
    VerifiedScrubbed target Impl.Seed.Arm.Fn.cfbEncryptFinal (cfbEncryptFinalContract Arm.abi 832) 0 :=
  verifiedScrubbedAll (api := cfbEncryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.cfbEncryptFinal
      verified := Proof.Seed.Arm.cfbEncryptFinal_framed }
    (Scrub.cfbEncryptFinalOut _)
    (scrubSideF_of Scrub.cfbEncryptFinal_code (by decide) _)

/-- `vg_seed_cfb128_decrypt_final`. -/
theorem cfbDecryptFinal :
    VerifiedScrubbed target Impl.Seed.Arm.Fn.cfbDecryptFinal (cfbDecryptFinalContract Arm.abi 832) 0 :=
  verifiedScrubbedAll (api := cfbDecryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.cfbDecryptFinal
      verified := Proof.Seed.Arm.cfbDecryptFinal_framed }
    (Scrub.cfbDecryptFinalOut _)
    (scrubSideF_of Scrub.cfbDecryptFinal_code (by decide) _)

/-- `vg_seed_ofb`. -/
theorem ofb : VerifiedScrubbed target Impl.Seed.Arm.Fn.ofb (ofbContract Arm.abi 832) 0 :=
  verifiedScrubbedAll (api := ofbApi)
    { code := Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.ofb
      verified := Proof.Seed.Arm.ofb_framed }
    (Scrub.ofbOut _)
    (scrubSideF_of Scrub.ofb_code (by decide) _)

/-- `vg_seed_ofb_final`. -/
theorem ofbFinal : VerifiedScrubbed target Impl.Seed.Arm.Fn.ofbFinal (ofbFinalContract Arm.abi 832) 0 :=
  verifiedScrubbedAll (api := ofbFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 80 0 Impl.Seed.Arm.ofbFinal
      verified := Proof.Seed.Arm.ofbFinal_framed }
    (Scrub.ofbFinalOut _)
    (scrubSideF_of Scrub.ofbFinal_code (by decide) _)

end VG.Proof.Seed.Arm.Fn
