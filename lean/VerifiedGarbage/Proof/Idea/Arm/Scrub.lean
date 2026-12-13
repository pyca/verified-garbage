module

public import VerifiedGarbage.Impl.Idea.Arm.FbFinal
public import VerifiedGarbage.Impl.Idea.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.ScrubSel
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.Framework.TaintCTAll
public import VerifiedGarbage.Proof.Idea.Arm.FbVerified
public import VerifiedGarbage.Proof.Idea.Arm.Key
public import VerifiedGarbage.Proof.Idea.Arm.ModeCore
public import VerifiedGarbage.Proof.Idea.Arm.Verified
public import VerifiedGarbage.Proof.Idea.CbcScratch
public import VerifiedGarbage.Proof.Modes.Arm.Cbc
public import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
public import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
public import VerifiedGarbage.Proof.Modes.CfbFinalScratch
public import VerifiedGarbage.Spec.Idea.Cbc
public import VerifiedGarbage.Spec.Idea.Cfb
public import VerifiedGarbage.Spec.Idea.CfbFinal
public import VerifiedGarbage.Spec.Idea.Contract
public import VerifiedGarbage.Spec.Idea.Ofb
public import VerifiedGarbage.Spec.Idea.OfbFinal
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.StackScratchWipe
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Idea.Arith
import VerifiedGarbage.Proof.Idea.Arm.Lit
import VerifiedGarbage.Proof.Idea.ScrubLocal
import VerifiedGarbage.Proof.Modes.Arm.CbcChained
import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
meta import VerifiedGarbage.Impl.Idea.Arm.FbFinal
meta import VerifiedGarbage.Impl.Idea.Arm.Fn
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubSel
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratchWipe
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.Scratch
meta import VerifiedGarbage.Proof.Idea.Arith
meta import VerifiedGarbage.Proof.Idea.Arm.FbVerified
meta import VerifiedGarbage.Proof.Idea.Arm.Key
meta import VerifiedGarbage.Proof.Idea.Arm.Lit
meta import VerifiedGarbage.Proof.Idea.Arm.ModeCore
meta import VerifiedGarbage.Proof.Idea.Arm.Verified
meta import VerifiedGarbage.Proof.Idea.CbcScratch
meta import VerifiedGarbage.Proof.Idea.ScrubLocal
meta import VerifiedGarbage.Proof.Modes.Arm.Cbc
meta import VerifiedGarbage.Proof.Modes.Arm.CbcChained
meta import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
meta import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
meta import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
meta import VerifiedGarbage.Proof.Modes.CfbFinalScratch
meta import VerifiedGarbage.Spec.Idea.Cbc
meta import VerifiedGarbage.Spec.Idea.Cfb
meta import VerifiedGarbage.Spec.Idea.CfbFinal
meta import VerifiedGarbage.Spec.Idea.Contract
meta import VerifiedGarbage.Spec.Idea.Ofb
meta import VerifiedGarbage.Spec.Idea.OfbFinal
public meta import VerifiedGarbage.Proof.Framework.TaintCTAll

/-!
# IDEA-CBC on ARMv7 meets its contracts

`cbcEncryptChained_verified`, `cbcDecryptChained_verified`: the generic CBC
encryption and decryption one block at a time, which return the chaining
value in the IV (`Impl/Modes/Arm/CbcChained.lean`), over IDEA's ECB
function (`Proof.Modes.Arm.seq_verified` with `ecbSpec`, decryption under
the decryption subkeys its caller passes) meet the chained
contracts with a scratch buffer, as OFB and CFB do (`FbVerified.lean`), whose
IV is also read and written; the `_framed` theorems keep the buffer on the
stack, zeroed on return.
-/

@[expose] public section

namespace VG.Proof.Idea.Arm

open VG VG.Arm VG.Impl.Idea.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm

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
  rd := [⟨0x1000, 104⟩, ⟨0x8000, 4⟩]
  wr := [⟨0x2000, 8⟩, ⟨0x3000, len⟩, ⟨0, 56⟩]

/-- A state satisfying the functions' precondition. -/
def cbcFrameSat (len : Nat) : State := { cbcSat len with rd := [⟨0x1000, 104⟩], wr := [⟨0x2000, 8⟩, ⟨0x3000, len⟩] }

theorem cbcEncryptChainedTaint : SeqTaint (ecbCore) cbcEncChained :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cbcEncryptChained_implies : (seqArm (ecbCore) (ecbSpec) cbcEncChained).Implies
    (Proof.Idea.cbcEncChainedScratchContract Arm.abi 7 32) where
  pre s h := seqArm_pre_rw rfl (len := (· * 8)) (fun n => rfl) (by
    sig_pre [Proof.Idea.cbcEncChainedScratchContract, Proof.Idea.cbcChainedScratchSig, Spec.Idea.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Idea.cbcEncChainedScratchContract, Proof.Idea.cbcChainedScratchSig, Proof.Idea.cbcEncChainedPost, Spec.Idea.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cbcEncChained_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore) rfl s
    simp only [show (ecbCore).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, State.addr, blocksOf_eq] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Idea.cbcEncChainedScratchContract, Proof.Idea.cbcChainedScratchSig, Spec.Idea.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.Idea.cbcEncChainedScratchContract, Proof.Idea.cbcChainedScratchSig, Spec.Idea.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [cbcSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using cbcSat 8

theorem cbcEncryptChained_verified : Verified Arm.target cbcEncryptChained (Proof.Idea.cbcEncChainedScratchContract Arm.abi 7 32) :=
  seq_verified (ecbSpec) (cbcEncChained_ok _) cbcEncryptChainedTaint cbcEncryptChained_implies

theorem cbcEncryptChainedFrameSat : ∃ s, (Spec.Idea.cbcEncryptChainedContract Arm.abi 96).pre s := by
  implies_sat [Spec.Idea.cbcEncryptChainedContract, Spec.Idea.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [cbcFrameSat, cbcSat] using cbcFrameSat 8

/-- `cbcEncryptChained`, with its scratch buffer on the stack (zeroed on return). -/
theorem cbcEncryptChained_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 cbcEncryptChained) (Spec.Idea.cbcEncryptChainedContract Arm.abi 96) :=
  Arm.Verified.stackScratchWiped (sig := Spec.Idea.cbcChainedSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Idea.cbcEncChainedPost Arm.abi.ptrBits) (wa := true) (stack := 32) (m := 0) (bytes := 64)
    cbcEncryptChained_verified (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Idea.cbcEncChainedPost_local _)
    (Proof.Idea.cbcEncChainedPostOut_local _) cbcEncryptChainedFrameSat

theorem cbcDecryptChainedTaint : SeqTaint (ecbCore) cbcDecChained :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cbcDecryptChained_implies : (seqArm (ecbCore) (ecbSpec) cbcDecChained).Implies
    (Proof.Idea.cbcDecChainedScratchContract Arm.abi 7 32) where
  pre s h := seqArm_pre_rw rfl (len := (· * 8)) (fun n => rfl) (by
    sig_pre [Proof.Idea.cbcDecChainedScratchContract, Proof.Idea.cbcChainedScratchSig, Spec.Idea.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Idea.cbcDecChainedScratchContract, Proof.Idea.cbcChainedScratchSig, Proof.Idea.cbcDecChainedPost, Spec.Idea.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cbcDecChained_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore) rfl s
    simp only [show (ecbCore).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, State.addr, blocksOf_eq] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Idea.cbcDecChainedScratchContract, Proof.Idea.cbcChainedScratchSig, Spec.Idea.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.Idea.cbcDecChainedScratchContract, Proof.Idea.cbcChainedScratchSig, Spec.Idea.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [cbcSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using cbcSat 8

theorem cbcDecryptChained_verified : Verified Arm.target cbcDecryptChained (Proof.Idea.cbcDecChainedScratchContract Arm.abi 7 32) :=
  seq_verified (ecbSpec) (cbcDecChained_ok _) cbcDecryptChainedTaint cbcDecryptChained_implies

theorem cbcDecryptChainedFrameSat : ∃ s, (Spec.Idea.cbcDecryptChainedContract Arm.abi 96).pre s := by
  implies_sat [Spec.Idea.cbcDecryptChainedContract, Spec.Idea.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [cbcFrameSat, cbcSat] using cbcFrameSat 8

/-- `cbcDecryptChained`, with its scratch buffer on the stack (zeroed on return). -/
theorem cbcDecryptChained_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 cbcDecryptChained) (Spec.Idea.cbcDecryptChainedContract Arm.abi 96) :=
  Arm.Verified.stackScratchWiped (sig := Spec.Idea.cbcChainedSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Idea.cbcDecChainedPost Arm.abi.ptrBits) (wa := true) (stack := 32) (m := 0) (bytes := 64)
    cbcDecryptChained_verified (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Idea.cbcDecChainedPost_local _)
    (Proof.Idea.cbcDecChainedPostOut_local _) cbcDecryptChainedFrameSat

end VG.Proof.Idea.Arm

end

/-!
# IDEA-CFB64 and IDEA-OFB of a message's last piece on ARMv7 meet their contracts

The generic CFB and OFB over a message's last piece (`Proof.Modes.Arm.seqFinal_verified`)
over IDEA's ECB function (`ecbSpec`) meet the contracts with a scratch
buffer of 7 words, as the whole-block functions do (`FbVerified.lean`), with
the specification's results (`Proof.Modes.Arm.cfbEncFinal_post`, …,
`Proof.Modes.Arm.ofbFinal_post`); the
`_framed` theorems keep the buffer on the stack, zeroed on return: 64 bytes
more.
-/

@[expose] public section

namespace VG.Proof.Idea.Arm

open VG VG.Arm VG.Impl.Idea.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm

/-- IDEA's cipher of the schedule at `k`. -/
abbrev ciphAt (m : Mem) (k : Addr) : Spec.Cbc.Cipher := Spec.Idea.cipher (Spec.Idea.scheduleAt m k)

/-- The final functions' signature. -/
abbrev finalSig : Sig := Proof.Modes.finalSig "schedule" .u8 104 8

theorem ciphAt_congr {m₁ m₂ : Mem} {k : Addr}
    (h : ∀ i < 104 * Elem.size .u8, m₂ (k + BitVec.ofNat 64 i) = m₁ (k + BitVec.ofNat 64 i)) :
    ciphAt m₂ k = ciphAt m₁ k := by
  simp only [ciphAt, Proof.Idea.scheduleAt_congr (m := m₁) (m' := m₂) h]

theorem cfbEncryptFinalTaint : FinalTaint ecbCore cfbEnc :=
  ⟨cfbEncryptTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, cfbEncryptTaint.epi⟩

theorem cfbEncryptFinal_implies : (seqFinalArm ecbCore ecbSpec cfbEnc).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.encFinalPost ciphAt 8 Arm.abi.ptrBits) true 32) where
  pre s h := seqArm_pre_rw (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.encFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbEncFinal_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore) rfl s
    simp only [show ecbCore.bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, State.addr] at e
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
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.encFinalPost ciphAt 8 Arm.abi.ptrBits) true 32) :=
  seqFinal_verified ecbSpec (cfbEnc_finalOk _ (by decide) (by decide) (by decide)) cfbEncryptFinalTaint
    cfbEncryptFinal_implies

theorem cfbDecryptFinalTaint : FinalTaint ecbCore cfbDecF :=
  ⟨cfbDecryptTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, cfbDecryptTaint.epi⟩

theorem cfbDecryptFinal_implies : (seqFinalArm ecbCore ecbSpec cfbDecF).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.decFinalPost ciphAt 8 Arm.abi.ptrBits) true 32) where
  pre s h := seqArm_pre_rw (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.decFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbDecFinal_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore) rfl s
    simp only [show ecbCore.bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, State.addr] at e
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
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.decFinalPost ciphAt 8 Arm.abi.ptrBits) true 32) :=
  seqFinal_verified ecbSpec (cfbDecF_finalOk _ (by decide) (by decide) (by decide)) cfbDecryptFinalTaint
    cfbDecryptFinal_implies

theorem cfbEncryptFinalFrameSat : ∃ s, (Spec.Idea.cfbEncryptFinalContract Arm.abi 96).pre s := by
  implies_sat [Spec.Idea.cfbEncryptFinalContract, Spec.Idea.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `cfbEncryptFinal`, with its scratch buffer on the stack (zeroed on return). -/
theorem cfbEncryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 cfbEncryptFinal)
      (Spec.Idea.cfbEncryptFinalContract Arm.abi 96) :=
  Arm.Verified.stackScratchWiped (sig := Spec.Idea.cfbFinalSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Modes.encFinalPost ciphAt 8 Arm.abi.ptrBits) (wa := true) (stack := 32) (m := 0) (bytes := 64)
    cfbEncryptFinal_verified (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.encFinalPostIn_local _ ciphAt_congr)
    (Proof.Modes.encFinalPost_local _) cfbEncryptFinalFrameSat

theorem cfbDecryptFinalFrameSat : ∃ s, (Spec.Idea.cfbDecryptFinalContract Arm.abi 96).pre s := by
  implies_sat [Spec.Idea.cfbDecryptFinalContract, Spec.Idea.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `cfbDecryptFinal`, with its scratch buffer on the stack (zeroed on return). -/
theorem cfbDecryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 cfbDecryptFinal)
      (Spec.Idea.cfbDecryptFinalContract Arm.abi 96) :=
  Arm.Verified.stackScratchWiped (sig := Spec.Idea.cfbFinalSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Modes.decFinalPost ciphAt 8 Arm.abi.ptrBits) (wa := true) (stack := 32) (m := 0) (bytes := 64)
    cfbDecryptFinal_verified (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.decFinalPostIn_local _ ciphAt_congr)
    (Proof.Modes.decFinalPost_local _) cfbDecryptFinalFrameSat

/-! ## OFB of a message's last piece -/

theorem ofbFinalTaint : FinalTaint ecbCore VG.Impl.Modes.Arm.ofb :=
  ⟨ofbTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ofbTaint.epi⟩

theorem ofbFinal_implies : (seqFinalArm ecbCore ecbSpec VG.Impl.Modes.Arm.ofb).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.ofbFinalPost ciphAt 8 Arm.abi.ptrBits) true 32) where
  pre s h := seqArm_pre_rw (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.ofbFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := ofbFinal_post h fun b => by
      show _ = 8
      simp [ecbSpec, Spec.Idea.cipher]
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore) rfl s
    simp only [show ecbCore.bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, State.addr] at e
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
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.ofbFinalPost ciphAt 8 Arm.abi.ptrBits) true 32) :=
  seqFinal_verified ecbSpec (ofb_finalOk _ (by decide) (by decide) (by decide)) ofbFinalTaint
    ofbFinal_implies

theorem ofbFinalFrameSat : ∃ s, (Spec.Idea.ofbFinalContract Arm.abi 96).pre s := by
  implies_sat [Spec.Idea.ofbFinalContract, Spec.Idea.ofbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `ofbFinal`, with its scratch buffer on the stack (zeroed on return). -/
theorem ofbFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 ofbFinal)
      (Spec.Idea.ofbFinalContract Arm.abi 96) :=
  Arm.Verified.stackScratchWiped (sig := Spec.Idea.ofbFinalSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Modes.ofbFinalPost ciphAt 8 Arm.abi.ptrBits) (wa := true) (stack := 32) (m := 0) (bytes := 64)
    ofbFinal_verified (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.ofbFinalPostIn_local _ ciphAt_congr)
    (Proof.Modes.ofbFinalPost_local _) ofbFinalFrameSat

end VG.Proof.Idea.Arm

end

/-!
# IDEA on ARMv7, without secret residue

The functions as emitted (`Impl.Idea.Arm.Fn`) return without secret residue.
Key expansion has no frame, and then sets the registers a callee may change
to constants (`Arm.Scrub.verifiedScrubbed`). Key inversion and ECB keep their
working space in a frame of 24 and 32 bytes (`withRegScratch`), and the CBC,
CFB64 and OFB functions 64 bytes of their own around ECB's 32
(`withStackScratchWiped`). None makes an indirect call. Key inversion and
ECB are emitted followed by a wipe of the stack their contracts reserve,
then the registers (`Arm.Scrub.verifiedScrubbedAll`). The modes wipe their own
frame, and are emitted followed by a wipe of only the words of that stack
that the residue analysis (`Arm.rtaint`) finds may differ between two runs,
then the registers (`Arm.Scrub.verifiedScrubbedSel`, whose analysis the
kernel evaluates here: `taint_decide_ct`): of their 96 bytes, the 40 that
ECB's frame and theirs leave. Their postconditions read the memory on
return only within their buffers, as on the other targets
(`Proof/Idea/ScrubLocal.lean`).

The modes call ECB's code as it is verified, without the wipe, under a name
of its own (`vg_idea_ecb_entry`, `Impl.Idea.Arm.ecbCore`), which the
emitter writes as an internal function: the analysis of each mode covers
the frame of that call.
-/

@[expose] public section

namespace VG.Proof.Idea.Arm.Scrub

open VG VG.Spec.Idea VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Proof.Modes.Arm VG.Proof.Idea.ScrubLocal

/-! ## Postconditions -/

theorem len_le (ln : BitVec 64) (k : Nat) :
    ((ArgWord.int Arm.abi.ptrBits).ofRaw ln).toNat * k ≤ ln.toNat * k :=
  Nat.mul_le_mul_right _ (by simp only [ArgWord.ofRaw, BitVec.toNat_setWidth]; exact Nat.mod_le _ _)

theorem len_le1 (ln : BitVec 64) : ((ArgWord.int Arm.abi.ptrBits).ofRaw ln).toNat ≤ ln.toNat * Elem.u8.size := by
  have := len_le ln 1
  simpa only [Nat.mul_one, Elem.size] using this

theorem invertKeyOut (stack : Nat) : PostOut (invertKeyContract Arm.abi stack) (invertKeySig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 1) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨inv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [invertKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show scheduleAt m₂ inv = _
    rw [scheduleAt_of hb.2]
    exact h

theorem ecbOut (stack : Nat) : PostOut (Spec.Idea.ecbContract Arm.abi stack) (ecbSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 2) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [ecbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show blocksAt m₂ dt _ = _
    rw [blocksAt_of hb.2 (len_le ln 8)]
    exact h

theorem cbcEncryptOut (stack : Nat) : PostOut (cbcEncryptChainedContract Arm.abi stack) (cbcChainedSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [cbcChainedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [cbcBlocksAt_of hb.2.2 (len_le ln 8), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

theorem cbcDecryptOut (stack : Nat) : PostOut (cbcDecryptChainedContract Arm.abi stack) (cbcChainedSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [cbcChainedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [cbcBlocksAt_of hb.2.2 (len_le ln 8), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

theorem cfbEncryptOut (stack : Nat) : PostOut (cfbEncryptContract Arm.abi stack) (cfbSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [cfbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [cbcBlocksAt_of hb.2.2 (len_le ln 8), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

theorem cfbDecryptOut (stack : Nat) : PostOut (cfbDecryptContract Arm.abi stack) (cfbSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [cfbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [cbcBlocksAt_of hb.2.2 (len_le ln 8), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

theorem ofbOut (stack : Nat) : PostOut (ofbContract Arm.abi stack) (ofbSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [ofbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [cbcBlocksAt_of hb.2.2 (len_le ln 8), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

theorem cfbEncryptFinalOut (stack : Nat) : PostOut (cfbEncryptFinalContract Arm.abi stack) (cfbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [cfbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [bytesAt_of hb.2.2 (len_le1 ln), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

theorem cfbDecryptFinalOut (stack : Nat) : PostOut (cfbDecryptFinalContract Arm.abi stack) (cfbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [cfbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [bytesAt_of hb.2.2 (len_le1 ln), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

theorem ofbFinalOut (stack : Nat) : PostOut (ofbFinalContract Arm.abi stack) (ofbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨iv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dt, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [ofbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
    rw [bytesAt_of hb.2.2 (len_le1 ln), bytesAt_of (n := 8) hb.2.1 (Nat.le_refl _)]
    exact h

/-! ## The code: its frames, and no indirect call -/

theorem expandKey_noFrames : Impl.Idea.Arm.expandKey.noFrames = true := by lit_decide

theorem invertKey_code : armStack Impl.Idea.Arm.invertKey = 0 ∧
    noIcall Impl.Idea.Arm.invertKey = true := by lit_decide

theorem ecb_code : armStack Impl.Idea.Arm.ecb = 0 ∧ noIcall Impl.Idea.Arm.ecb = true := by lit_decide

theorem frameOk_24 : FrameOk 24 := by decide
theorem frameOk_32 : FrameOk 32 := by decide
theorem invertKey_scrub :
    CodeOk (Impl.StackScratch.Arm.withRegScratch 24 .r2 Impl.Idea.Arm.invertKey) 24 :=
  CodeOk.alloc (n := 0) (CodeOk.seq (CodeOk.block _) ⟨Nat.le_of_eq invertKey_code.1, invertKey_code.2⟩)

theorem ecbCode_scrub : CodeOk Impl.Idea.Arm.ecbCode 32 :=
  CodeOk.alloc (n := 0) (CodeOk.seq (CodeOk.block _) ⟨Nat.le_of_eq ecb_code.1, ecb_code.2⟩)

end VG.Proof.Idea.Arm.Scrub

namespace VG.Proof.Idea.Arm.Fn

open VG VG.Spec.Idea VG.Arm VG.Arm.Scrub

/-- `vg_idea_expand_key`. -/
theorem expandKey :
    VerifiedScrubbed target Impl.Idea.Arm.Fn.expandKey (expandKeyContract Arm.abi) 0 :=
  verifiedScrubbed (api := expandKeyApi)
    { code := Impl.Idea.Arm.expandKey, verified := Proof.Idea.Arm.expandKey_verified }
    Scrub.expandKey_noFrames

/-- `vg_idea_invert_key`. -/
theorem invertKey :
    VerifiedScrubbed target Impl.Idea.Arm.Fn.invertKey (invertKeyContract Arm.abi 24) 0 :=
  verifiedScrubbedAll (api := invertKeyApi)
    { code := Impl.StackScratch.Arm.withRegScratch 24 .r2 Impl.Idea.Arm.invertKey
      verified := Proof.Idea.Arm.invertKey_framed }
    (Scrub.invertKeyOut _) (scrubSideF_of Scrub.invertKey_scrub Scrub.frameOk_24 _)

/-- `vg_idea_ecb`. -/
theorem ecb : VerifiedScrubbed target Impl.Idea.Arm.Fn.ecb (ecbContract Arm.abi 32) 0 :=
  verifiedScrubbedAll (api := ecbApi)
    { code := Impl.Idea.Arm.ecbCode, verified := Proof.Idea.Arm.ecb_framed }
    (Scrub.ecbOut _) (scrubSideF_of Scrub.ecbCode_scrub Scrub.frameOk_32 _)

/-- The residue analyses of the functions' code, in one kernel evaluation
(`taint_decide_ct_all`), which analyses the code they share once. -/
theorem residue :
    rtaint.Ends (RTaint.init 96 []) Impl.Idea.Arm.Fn.cbcEncryptChained (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 96 []) Impl.Idea.Arm.Fn.cbcDecryptChained (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 96 []) Impl.Idea.Arm.Fn.cfbEncrypt (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 96 []) Impl.Idea.Arm.Fn.cfbDecrypt (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 96 []) Impl.Idea.Arm.Fn.cfbEncryptFinal (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 96 []) Impl.Idea.Arm.Fn.cfbDecryptFinal (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 96 []) Impl.Idea.Arm.Fn.ofb (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 96 []) Impl.Idea.Arm.Fn.ofbFinal (RTaint.done 0) := by
  taint_decide_ct_all

/-- `vg_idea_cbc_encrypt_chained`. -/
theorem cbcEncryptChained : VerifiedScrubbed target Impl.Idea.Arm.Fn.cbcEncryptChained (cbcEncryptChainedContract Arm.abi 96) 0 :=
  verifiedScrubbedSel (api := cbcEncryptChainedApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cbcEncryptChained
      verified := Proof.Idea.Arm.cbcEncryptChained_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.cbcEncryptOut _)
    (by decide) hbp_nil residue.1

/-- `vg_idea_cbc_decrypt_chained`. -/
theorem cbcDecryptChained : VerifiedScrubbed target Impl.Idea.Arm.Fn.cbcDecryptChained (cbcDecryptChainedContract Arm.abi 96) 0 :=
  verifiedScrubbedSel (api := cbcDecryptChainedApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cbcDecryptChained
      verified := Proof.Idea.Arm.cbcDecryptChained_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.cbcDecryptOut _)
    (by decide) hbp_nil residue.2.1

/-- `vg_idea_cfb64_encrypt`. -/
theorem cfbEncrypt : VerifiedScrubbed target Impl.Idea.Arm.Fn.cfbEncrypt (cfbEncryptContract Arm.abi 96) 0 :=
  verifiedScrubbedSel (api := cfbEncryptApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cfbEncrypt
      verified := Proof.Idea.Arm.cfbEncrypt_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.cfbEncryptOut _)
    (by decide) hbp_nil residue.2.2.1

/-- `vg_idea_cfb64_decrypt`. -/
theorem cfbDecrypt : VerifiedScrubbed target Impl.Idea.Arm.Fn.cfbDecrypt (cfbDecryptContract Arm.abi 96) 0 :=
  verifiedScrubbedSel (api := cfbDecryptApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cfbDecrypt
      verified := Proof.Idea.Arm.cfbDecrypt_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.cfbDecryptOut _)
    (by decide) hbp_nil residue.2.2.2.1

/-- `vg_idea_cfb64_encrypt_final`. -/
theorem cfbEncryptFinal : VerifiedScrubbed target Impl.Idea.Arm.Fn.cfbEncryptFinal (cfbEncryptFinalContract Arm.abi 96) 0 :=
  verifiedScrubbedSel (api := cfbEncryptFinalApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cfbEncryptFinal
      verified := Proof.Idea.Arm.cfbEncryptFinal_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.cfbEncryptFinalOut _)
    (by decide) hbp_nil residue.2.2.2.2.1

/-- `vg_idea_cfb64_decrypt_final`. -/
theorem cfbDecryptFinal : VerifiedScrubbed target Impl.Idea.Arm.Fn.cfbDecryptFinal (cfbDecryptFinalContract Arm.abi 96) 0 :=
  verifiedScrubbedSel (api := cfbDecryptFinalApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cfbDecryptFinal
      verified := Proof.Idea.Arm.cfbDecryptFinal_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.cfbDecryptFinalOut _)
    (by decide) hbp_nil residue.2.2.2.2.2.1

/-- `vg_idea_ofb`. -/
theorem ofb : VerifiedScrubbed target Impl.Idea.Arm.Fn.ofb (ofbContract Arm.abi 96) 0 :=
  verifiedScrubbedSel (api := ofbApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.ofb
      verified := Proof.Idea.Arm.ofb_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.ofbOut _)
    (by decide) hbp_nil residue.2.2.2.2.2.2.1

/-- `vg_idea_ofb_final`. -/
theorem ofbFinal : VerifiedScrubbed target Impl.Idea.Arm.Fn.ofbFinal (ofbFinalContract Arm.abi 96) 0 :=
  verifiedScrubbedSel (api := ofbFinalApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.ofbFinal
      verified := Proof.Idea.Arm.ofbFinal_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.ofbFinalOut _)
    (by decide) hbp_nil residue.2.2.2.2.2.2.2

end VG.Proof.Idea.Arm.Fn
