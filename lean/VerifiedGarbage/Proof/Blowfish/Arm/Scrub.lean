module

public import VerifiedGarbage.Impl.Blowfish.Arm.FbFinal
public import VerifiedGarbage.Impl.Blowfish.Arm.Fn
public import VerifiedGarbage.Impl.Blowfish.Arm.Modes
public import VerifiedGarbage.Proof.Blowfish.Arm.Frame
public import VerifiedGarbage.Proof.Blowfish.CbcScratch
public import VerifiedGarbage.Proof.Blowfish.FbScratch
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.Modes.Arm.Cbc
public import VerifiedGarbage.Proof.Modes.Arm.Core
public import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
public import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
public import VerifiedGarbage.Proof.Modes.Arm.Wrap
public import VerifiedGarbage.Proof.Modes.CfbFinalScratch
public import VerifiedGarbage.Spec.Blowfish.Cbc
public import VerifiedGarbage.Spec.Blowfish.Cfb
public import VerifiedGarbage.Spec.Blowfish.CfbFinal
public import VerifiedGarbage.Spec.Blowfish.Contract
public import VerifiedGarbage.Spec.Blowfish.Ofb
public import VerifiedGarbage.Spec.Blowfish.OfbFinal
import VerifiedGarbage.Proof.Blowfish.Arm.Ecb
import VerifiedGarbage.Proof.Blowfish.Arm.Lit
import VerifiedGarbage.Proof.Blowfish.Schedule
import VerifiedGarbage.Proof.Blowfish.ScrubLocal
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.StackScratch
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TaintSum
import VerifiedGarbage.Proof.Modes.Arm.CbcChained
import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
meta import VerifiedGarbage.Impl.Blowfish.Arm.FbFinal
meta import VerifiedGarbage.Impl.Blowfish.Arm.Fn
meta import VerifiedGarbage.Proof.Blowfish.Arm.Ecb
meta import VerifiedGarbage.Proof.Blowfish.Arm.Frame
meta import VerifiedGarbage.Proof.Blowfish.Arm.Lit
meta import VerifiedGarbage.Proof.Blowfish.CbcScratch
meta import VerifiedGarbage.Proof.Blowfish.FbScratch
meta import VerifiedGarbage.Proof.Blowfish.Schedule
meta import VerifiedGarbage.Proof.Blowfish.ScrubLocal
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratch
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Scratch
meta import VerifiedGarbage.Proof.Modes.Arm.Cbc
meta import VerifiedGarbage.Proof.Modes.Arm.CbcChained
meta import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
meta import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
meta import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
meta import VerifiedGarbage.Proof.Modes.Arm.Wrap
meta import VerifiedGarbage.Proof.Modes.CfbFinalScratch
meta import VerifiedGarbage.Spec.Blowfish.Cbc
meta import VerifiedGarbage.Spec.Blowfish.Cfb
meta import VerifiedGarbage.Spec.Blowfish.CfbFinal
meta import VerifiedGarbage.Spec.Blowfish.Contract
meta import VerifiedGarbage.Spec.Blowfish.Ofb
meta import VerifiedGarbage.Spec.Blowfish.OfbFinal

/-!
# Blowfish's ECB functions on ARMv7 as the modes' core

`ecbSpec up`: what the modes need of `vg_blowfish_ecb_encrypt` (`up`) and
`vg_blowfish_ecb_decrypt` (`Proof.Modes.Arm.CoreSpec`), from their shared
contract (`Spec.Blowfish.ecbContract`, with 256 bytes of stack) and its
proof (`ecb_framed`): the schedule is Blowfish's 4168-byte schedule, and the
cipher on a block is `Spec.Blowfish.cipher` or `Spec.Blowfish.invCipher` of
it.
-/

@[expose] public section

namespace VG.Proof.Blowfish.Arm

open VG VG.Arm VG.Impl.Blowfish.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm
open VG.Spec.Aes (bytesAt)
open VG.Proof.Modes (blocksOf)

/-- The cipher of `up`, on blocks as lists. -/
def dirCipher (up : Bool) : Spec.Blowfish.Schedule → Spec.Cbc.Cipher :=
  if up then Spec.Blowfish.cipher else Spec.Blowfish.invCipher

/-- The block function of `up`. -/
def dirBlock (up : Bool) : Spec.Blowfish.Schedule → Spec.Blowfish.Block → Spec.Blowfish.Block :=
  if up then Spec.Blowfish.encryptBlock else Spec.Blowfish.decryptBlock

theorem blocksOf_eq (m : Mem) (p : Addr) (n : Nat) :
    blocksOf 8 m p n = (Spec.Blowfish.blocksAt m p n).map Vector.toList := by
  simp only [VG.Proof.Modes.blocksOf, Spec.Blowfish.blocksAt, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  apply List.ext_getElem (by simp [bytesAt])
  intro j h₁ _
  simp [bytesAt, Spec.Blowfish.blockAt]

theorem ofFn_getD (v : Spec.Blowfish.Block) : (Vector.ofFn fun i : Fin 8 => v.toList.getD i.val 0) = v := by
  apply Vector.ext; intro i hi; simp [List.getD_eq_getElem?_getD]

theorem dirCipher_toList (up : Bool) (k : Spec.Blowfish.Schedule) (v : Spec.Blowfish.Block) :
    dirCipher up k v.toList = (dirBlock up k v).toList := by
  cases up <;> simp only [dirCipher, dirBlock, Spec.Blowfish.cipher, Spec.Blowfish.invCipher, ofFn_getD,
    Bool.false_eq_true, ↓reduceIte]

theorem ecb_dir (up : Bool) (k : Spec.Blowfish.Schedule) (xs : List Spec.Blowfish.Block) :
    Spec.Blowfish.ecb k (dir up) xs = xs.map (dirBlock up k) := by
  cases up <;> rfl

theorem ecb_stack (up : Bool) : VG.Arm.FrameStack.armStack (ecbCode up) ≤ 256 := by
  cases up <;> decide +kernel

/-- Blowfish's ECB function of `up`, as the modes' core. -/
def ecbSpec (up : Bool) : CoreSpec (ecbCore up) where
  keyLen := 4168
  stack := 256
  ciphAt m K _ := dirCipher up (Spec.Blowfish.scheduleAt m K)
  contract := Spec.Blowfish.ecbContract Arm.abi (dir up) 256
  correct := (ecb_framed up).1
  ct := (ecb_framed up).2.1
  depth := ecb_stack up
  pre_of _ s h := by
    obtain ⟨stk, rd, wr, kd, bk, bd, fK, fD, -⟩ := h
    sig_pre [Spec.Blowfish.ecbContract, Spec.Blowfish.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val]
    exact ⟨stk, by have := s.sp.isLt; omega_using [], rd, wr, kd, bk, bd, fK, fD⟩
  post_of _ s s' _ h := by
    sig_post [Spec.Blowfish.ecbContract, Spec.Blowfish.ecbSig, Spec.Blowfish.ecbPost, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val] at h
    show blocksOf 8 _ _ _ = (blocksOf 8 _ _ _).map _
    rw [show (ecbCore up).dReg = .r1 from rfl, show (ecbCore up).nReg = .r2 from rfl]
    simp only [State.addr]
    rw [blocksOf_eq, blocksOf_eq, h, ecb_dir, List.map_map, List.map_map]
    exact List.map_congr_left fun v _ => (dirCipher_toList up _ v).symm
  pub_of _ s₁ s₂ h0 h1 h2 h3 _ := by
    sig_pub [Spec.Blowfish.ecbContract, Spec.Blowfish.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val]
    exact ⟨h0, h1, h2, h3⟩
  ciphAt_congr h := by simp only [Proof.Blowfish.scheduleAt_congr h]
  ciphAt_R _ _ _ _ _ := rfl
  cipher_len m K _ b _ := by cases up <;> (simp [dirCipher, Spec.Blowfish.cipher, Spec.Blowfish.invCipher]; rfl)
  bw_pos := by cases up <;> decide
  bw_le := by cases up <;> decide
  bs_enc := by cases up <;> decide

end VG.Proof.Blowfish.Arm

end

/-!
# Blowfish-OFB and Blowfish-CFB128 on ARMv7 meet their contracts

The generic OFB and CFB one block at a time over Blowfish's ECB encryption
(`Proof.Modes.Arm.seq_verified` with `ecbSpec true`) meet the contracts
with a scratch buffer of 7 words (`Proof.Blowfish.fbScratchContract`), with the
256 bytes of stack the ECB function uses; the `_framed` theorems keep the
buffer on the stack, which the functions' cleanup (`scrubAll`) zeroes: 64
bytes more.
-/

@[expose] public section

namespace VG.Proof.Blowfish.Arm

open VG VG.Arm VG.Impl.Blowfish.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm

/-- A state satisfying the precondition with the scratch buffer (one block at
`0x5000`), the IV read and written. -/
def fbSat (len : Nat) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x4000 | .r2 => 0x5000 | .r3 => 1 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x1000, 4168⟩, ⟨0x8000, 4⟩]
  wr := [⟨0x4000, 8⟩, ⟨0x5000, len⟩, ⟨0, 56⟩]

/-- A state satisfying the functions' precondition. -/
def fbFrameSat (len : Nat) : State := { fbSat len with rd := [⟨0x1000, 4168⟩], wr := [⟨0x4000, 8⟩, ⟨0x5000, len⟩] }

theorem ofbTaint : SeqTaint (ecbCore true) VG.Impl.Modes.Arm.ofb :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem ofb_implies : (seqArm (ecbCore true) (ecbSpec true) VG.Impl.Modes.Arm.ofb).Implies
    (Proof.Blowfish.fbScratchContract Arm.abi 7 Proof.Blowfish.ofbPost 256) where
  pre s h := seqArm_pre_rw rfl (len := (· * 8)) (fun n => rfl) (by
    sig_pre [Proof.Blowfish.fbScratchContract, Proof.Blowfish.fbScratchSig, Spec.Blowfish.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Blowfish.fbScratchContract, Proof.Blowfish.fbScratchSig, Proof.Blowfish.ofbPost, Spec.Blowfish.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := ofb_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore true) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, State.addr, blocksOf_eq, ↓reduceIte] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Blowfish.fbScratchContract, Proof.Blowfish.fbScratchSig, Spec.Blowfish.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.Blowfish.fbScratchContract, Proof.Blowfish.fbScratchSig, Spec.Blowfish.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbSat 8

theorem ofb_verified : Verified Arm.target ofb (Proof.Blowfish.fbScratchContract Arm.abi 7 Proof.Blowfish.ofbPost 256) :=
  seq_verified (ecbSpec true) (ofb_ok _) ofbTaint ofb_implies

theorem ofbFrameSat : ∃ s, (Spec.Blowfish.ofbContract Arm.abi 320).pre s := by
  implies_sat [Spec.Blowfish.ofbContract, Spec.Blowfish.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 8

/-- `ofb`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem ofb_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 ofb) (Spec.Blowfish.ofbContract Arm.abi 320) :=
  Arm.Verified.stackScratch (sig := Spec.Blowfish.ofbSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Blowfish.ofbPost Arm.abi.ptrBits) (wa := true) (stack := 256) (m := 0) (bytes := 64)
    ofb_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Blowfish.ofbPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.Blowfish.ofbPostOut_local _ vs mm m₁ m₂ r hl) ofbFrameSat

theorem cfbEncryptTaint : SeqTaint (ecbCore true) cfbEnc :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cfbEncrypt_implies : (seqArm (ecbCore true) (ecbSpec true) cfbEnc).Implies
    (Proof.Blowfish.fbScratchContract Arm.abi 7 Proof.Blowfish.cfbEncPost 256) where
  pre s h := seqArm_pre_rw rfl (len := (· * 8)) (fun n => rfl) (by
    sig_pre [Proof.Blowfish.fbScratchContract, Proof.Blowfish.fbScratchSig, Spec.Blowfish.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Blowfish.fbScratchContract, Proof.Blowfish.fbScratchSig, Proof.Blowfish.cfbEncPost, Spec.Blowfish.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbEnc_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore true) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, State.addr, blocksOf_eq, ↓reduceIte] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Blowfish.fbScratchContract, Proof.Blowfish.fbScratchSig, Spec.Blowfish.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.Blowfish.fbScratchContract, Proof.Blowfish.fbScratchSig, Spec.Blowfish.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbSat 8

theorem cfbEncrypt_verified : Verified Arm.target cfbEncrypt (Proof.Blowfish.fbScratchContract Arm.abi 7 Proof.Blowfish.cfbEncPost 256) :=
  seq_verified (ecbSpec true) (cfbEnc_ok _) cfbEncryptTaint cfbEncrypt_implies

theorem cfbEncryptFrameSat : ∃ s, (Spec.Blowfish.cfbEncryptContract Arm.abi 320).pre s := by
  implies_sat [Spec.Blowfish.cfbEncryptContract, Spec.Blowfish.cfbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 8

/-- `cfbEncrypt`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem cfbEncrypt_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 cfbEncrypt) (Spec.Blowfish.cfbEncryptContract Arm.abi 320) :=
  Arm.Verified.stackScratch (sig := Spec.Blowfish.cfbSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Blowfish.cfbEncPost Arm.abi.ptrBits) (wa := true) (stack := 256) (m := 0) (bytes := 64)
    cfbEncrypt_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Blowfish.cfbEncPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.Blowfish.cfbEncPostOut_local _ vs mm m₁ m₂ r hl) cfbEncryptFrameSat

theorem cfbDecryptTaint : SeqTaint (ecbCore true) cfbDec :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cfbDecrypt_implies : (seqArm (ecbCore true) (ecbSpec true) cfbDec).Implies
    (Proof.Blowfish.fbScratchContract Arm.abi 7 Proof.Blowfish.cfbDecPost 256) where
  pre s h := seqArm_pre_rw rfl (len := (· * 8)) (fun n => rfl) (by
    sig_pre [Proof.Blowfish.fbScratchContract, Proof.Blowfish.fbScratchSig, Spec.Blowfish.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Blowfish.fbScratchContract, Proof.Blowfish.fbScratchSig, Proof.Blowfish.cfbDecPost, Spec.Blowfish.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbDec_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore true) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, State.addr, blocksOf_eq, ↓reduceIte] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Blowfish.fbScratchContract, Proof.Blowfish.fbScratchSig, Spec.Blowfish.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.Blowfish.fbScratchContract, Proof.Blowfish.fbScratchSig, Spec.Blowfish.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbSat 8

theorem cfbDecrypt_verified : Verified Arm.target cfbDecrypt (Proof.Blowfish.fbScratchContract Arm.abi 7 Proof.Blowfish.cfbDecPost 256) :=
  seq_verified (ecbSpec true) (cfbDec_ok _) cfbDecryptTaint cfbDecrypt_implies

theorem cfbDecryptFrameSat : ∃ s, (Spec.Blowfish.cfbDecryptContract Arm.abi 320).pre s := by
  implies_sat [Spec.Blowfish.cfbDecryptContract, Spec.Blowfish.cfbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 8

/-- `cfbDecrypt`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem cfbDecrypt_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 cfbDecrypt) (Spec.Blowfish.cfbDecryptContract Arm.abi 320) :=
  Arm.Verified.stackScratch (sig := Spec.Blowfish.cfbSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Blowfish.cfbDecPost Arm.abi.ptrBits) (wa := true) (stack := 256) (m := 0) (bytes := 64)
    cfbDecrypt_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Blowfish.cfbDecPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.Blowfish.cfbDecPostOut_local _ vs mm m₁ m₂ r hl) cfbDecryptFrameSat

end VG.Proof.Blowfish.Arm

end

/-!
# Blowfish-CBC on ARMv7 meets its contracts

`cbcEncryptChained_verified`, `cbcDecryptChained_verified`: the generic CBC
encryption and decryption one block at a time, which return the chaining
value in the IV (`Impl/Modes/Arm/CbcChained.lean`), over Blowfish's ECB
functions (`Proof.Modes.Arm.seq_verified` with `ecbSpec`) meet the chained
contracts with a scratch buffer, as OFB and CFB do (`FbVerified.lean`), whose
IV is also read and written; the `_framed` theorems keep the buffer on the
stack, which the functions' cleanup (`scrubAll`) zeroes.
-/

@[expose] public section

namespace VG.Proof.Blowfish.Arm

open VG VG.Arm VG.Impl.Blowfish.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm

/-- A state satisfying the precondition with the scratch buffer (one block at
`0x5000`), the IV read and written. -/
def cbcSat (len : Nat) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x4000 | .r2 => 0x5000 | .r3 => 1 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x1000, 4168⟩, ⟨0x8000, 4⟩]
  wr := [⟨0x4000, 8⟩, ⟨0x5000, len⟩, ⟨0, 56⟩]

/-- A state satisfying the functions' precondition. -/
def cbcFrameSat (len : Nat) : State := { cbcSat len with rd := [⟨0x1000, 4168⟩], wr := [⟨0x4000, 8⟩, ⟨0x5000, len⟩] }

theorem cbcEncryptChainedTaint : SeqTaint (ecbCore true) cbcEncChained :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cbcEncryptChained_implies : (seqArm (ecbCore true) (ecbSpec true) cbcEncChained).Implies
    (Proof.Blowfish.cbcEncChainedScratchContract Arm.abi 7 256) where
  pre s h := seqArm_pre_rw rfl (len := (· * 8)) (fun n => rfl) (by
    sig_pre [Proof.Blowfish.cbcEncChainedScratchContract, Proof.Blowfish.cbcChainedScratchSig, Spec.Blowfish.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Blowfish.cbcEncChainedScratchContract, Proof.Blowfish.cbcChainedScratchSig, Proof.Blowfish.cbcEncChainedPost, Spec.Blowfish.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cbcEncChained_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore true) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, State.addr, blocksOf_eq, ↓reduceIte] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Blowfish.cbcEncChainedScratchContract, Proof.Blowfish.cbcChainedScratchSig, Spec.Blowfish.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.Blowfish.cbcEncChainedScratchContract, Proof.Blowfish.cbcChainedScratchSig, Spec.Blowfish.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [cbcSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using cbcSat 8

theorem cbcEncryptChained_verified : Verified Arm.target cbcEncryptChained (Proof.Blowfish.cbcEncChainedScratchContract Arm.abi 7 256) :=
  seq_verified (ecbSpec true) (cbcEncChained_ok _) cbcEncryptChainedTaint cbcEncryptChained_implies

theorem cbcEncryptChainedFrameSat : ∃ s, (Spec.Blowfish.cbcEncryptChainedContract Arm.abi 320).pre s := by
  implies_sat [Spec.Blowfish.cbcEncryptChainedContract, Spec.Blowfish.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [cbcFrameSat, cbcSat] using cbcFrameSat 8

/-- `cbcEncryptChained`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem cbcEncryptChained_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 cbcEncryptChained) (Spec.Blowfish.cbcEncryptChainedContract Arm.abi 320) :=
  Arm.Verified.stackScratch (sig := Spec.Blowfish.cbcChainedSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Blowfish.cbcEncChainedPost Arm.abi.ptrBits) (wa := true) (stack := 256) (m := 0) (bytes := 64)
    cbcEncryptChained_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Blowfish.cbcEncChainedPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.Blowfish.cbcEncChainedPostOut_local _ vs mm m₁ m₂ r hl) cbcEncryptChainedFrameSat

theorem cbcDecryptChainedTaint : SeqTaint (ecbCore false) cbcDecChained :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cbcDecryptChained_implies : (seqArm (ecbCore false) (ecbSpec false) cbcDecChained).Implies
    (Proof.Blowfish.cbcDecChainedScratchContract Arm.abi 7 256) where
  pre s h := seqArm_pre_rw rfl (len := (· * 8)) (fun n => rfl) (by
    sig_pre [Proof.Blowfish.cbcDecChainedScratchContract, Proof.Blowfish.cbcChainedScratchSig, Spec.Blowfish.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Blowfish.cbcDecChainedScratchContract, Proof.Blowfish.cbcChainedScratchSig, Proof.Blowfish.cbcDecChainedPost, Spec.Blowfish.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cbcDecChained_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore false) rfl s
    simp only [show (ecbCore false).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, State.addr, blocksOf_eq] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Blowfish.cbcDecChainedScratchContract, Proof.Blowfish.cbcChainedScratchSig, Spec.Blowfish.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.Blowfish.cbcDecChainedScratchContract, Proof.Blowfish.cbcChainedScratchSig, Spec.Blowfish.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [cbcSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using cbcSat 8

theorem cbcDecryptChained_verified : Verified Arm.target cbcDecryptChained (Proof.Blowfish.cbcDecChainedScratchContract Arm.abi 7 256) :=
  seq_verified (ecbSpec false) (cbcDecChained_ok _) cbcDecryptChainedTaint cbcDecryptChained_implies

theorem cbcDecryptChainedFrameSat : ∃ s, (Spec.Blowfish.cbcDecryptChainedContract Arm.abi 320).pre s := by
  implies_sat [Spec.Blowfish.cbcDecryptChainedContract, Spec.Blowfish.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [cbcFrameSat, cbcSat] using cbcFrameSat 8

/-- `cbcDecryptChained`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem cbcDecryptChained_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 cbcDecryptChained) (Spec.Blowfish.cbcDecryptChainedContract Arm.abi 320) :=
  Arm.Verified.stackScratch (sig := Spec.Blowfish.cbcChainedSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Blowfish.cbcDecChainedPost Arm.abi.ptrBits) (wa := true) (stack := 256) (m := 0) (bytes := 64)
    cbcDecryptChained_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Blowfish.cbcDecChainedPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.Blowfish.cbcDecChainedPostOut_local _ vs mm m₁ m₂ r hl) cbcDecryptChainedFrameSat

end VG.Proof.Blowfish.Arm

end

/-!
# Blowfish-CFB64 and Blowfish-OFB of a message's last piece on ARMv7 meet their contracts

The generic CFB and OFB over a message's last piece (`Proof.Modes.Arm.seqFinal_verified`)
over Blowfish's ECB function (`ecbSpec true`) meet the contracts with a scratch
buffer of 7 words, as the whole-block functions do (`FbVerified.lean`), with
the specification's results (`Proof.Modes.Arm.cfbEncFinal_post`, …,
`Proof.Modes.Arm.ofbFinal_post`); the
`_framed` theorems keep the buffer on the stack, which the functions' cleanup
(`scrubAll`) zeroes: 64 bytes more.
-/

@[expose] public section

namespace VG.Proof.Blowfish.Arm

open VG VG.Arm VG.Impl.Blowfish.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm

/-- Blowfish's cipher of the schedule at `k`. -/
abbrev ciphAt (m : Mem) (k : Addr) : Spec.Cbc.Cipher := Spec.Blowfish.cipher (Spec.Blowfish.scheduleAt m k)

/-- The final functions' signature. -/
abbrev finalSig : Sig := Proof.Modes.finalSig "schedule" .u8 4168 8

theorem ciphAt_congr {m₁ m₂ : Mem} {k : Addr}
    (h : ∀ i < 4168 * Elem.size .u8, m₂ (k + BitVec.ofNat 64 i) = m₁ (k + BitVec.ofNat 64 i)) :
    ciphAt m₂ k = ciphAt m₁ k := by
  simp only [ciphAt, Proof.Blowfish.scheduleAt_congr (m := m₁) (m' := m₂) h]

theorem cfbEncryptFinalTaint : FinalTaint (ecbCore true) cfbEnc :=
  ⟨cfbEncryptTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, cfbEncryptTaint.epi⟩

theorem cfbEncryptFinal_implies : (seqFinalArm (ecbCore true) (ecbSpec true) cfbEnc).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.encFinalPost ciphAt 8 Arm.abi.ptrBits) true 256) where
  pre s h := seqArm_pre_rw (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.encFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbEncFinal_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := (ecbCore true)) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, State.addr, ↓reduceIte] at e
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
      (Proof.Modes.encFinalPost ciphAt 8 Arm.abi.ptrBits) true 256) :=
  seqFinal_verified (ecbSpec true) (cfbEnc_finalOk _ (by decide) (by decide) (by decide)) cfbEncryptFinalTaint
    cfbEncryptFinal_implies

theorem cfbDecryptFinalTaint : FinalTaint (ecbCore true) cfbDecF :=
  ⟨cfbDecryptTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, cfbDecryptTaint.epi⟩

theorem cfbDecryptFinal_implies : (seqFinalArm (ecbCore true) (ecbSpec true) cfbDecF).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.decFinalPost ciphAt 8 Arm.abi.ptrBits) true 256) where
  pre s h := seqArm_pre_rw (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.decFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbDecFinal_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := (ecbCore true)) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, State.addr, ↓reduceIte] at e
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
      (Proof.Modes.decFinalPost ciphAt 8 Arm.abi.ptrBits) true 256) :=
  seqFinal_verified (ecbSpec true) (cfbDecF_finalOk _ (by decide) (by decide) (by decide)) cfbDecryptFinalTaint
    cfbDecryptFinal_implies

theorem cfbEncryptFinalFrameSat : ∃ s, (Spec.Blowfish.cfbEncryptFinalContract Arm.abi 320).pre s := by
  implies_sat [Spec.Blowfish.cfbEncryptFinalContract, Spec.Blowfish.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `cfbEncryptFinal`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem cfbEncryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 cfbEncryptFinal)
      (Spec.Blowfish.cfbEncryptFinalContract Arm.abi 320) :=
  Arm.Verified.stackScratch (sig := Spec.Blowfish.cfbFinalSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Modes.encFinalPost ciphAt 8 Arm.abi.ptrBits) (wa := true) (stack := 256) (m := 0) (bytes := 64)
    cfbEncryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.encFinalPostIn_local _ ciphAt_congr)
    (fun vs mm m₁ m₂ r hl _ => Proof.Modes.encFinalPost_local _ vs mm m₁ m₂ r hl) cfbEncryptFinalFrameSat

theorem cfbDecryptFinalFrameSat : ∃ s, (Spec.Blowfish.cfbDecryptFinalContract Arm.abi 320).pre s := by
  implies_sat [Spec.Blowfish.cfbDecryptFinalContract, Spec.Blowfish.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `cfbDecryptFinal`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem cfbDecryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 cfbDecryptFinal)
      (Spec.Blowfish.cfbDecryptFinalContract Arm.abi 320) :=
  Arm.Verified.stackScratch (sig := Spec.Blowfish.cfbFinalSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Modes.decFinalPost ciphAt 8 Arm.abi.ptrBits) (wa := true) (stack := 256) (m := 0) (bytes := 64)
    cfbDecryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.decFinalPostIn_local _ ciphAt_congr)
    (fun vs mm m₁ m₂ r hl _ => Proof.Modes.decFinalPost_local _ vs mm m₁ m₂ r hl) cfbDecryptFinalFrameSat

/-! ## OFB of a message's last piece -/

theorem ofbFinalTaint : FinalTaint (ecbCore true) VG.Impl.Modes.Arm.ofb :=
  ⟨ofbTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ofbTaint.epi⟩

theorem ofbFinal_implies : (seqFinalArm (ecbCore true) (ecbSpec true) VG.Impl.Modes.Arm.ofb).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.ofbFinalPost ciphAt 8 Arm.abi.ptrBits) true 256) where
  pre s h := seqArm_pre_rw (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.ofbFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := ofbFinal_post h fun b => by
      simp only [ecbSpec, dirCipher, ↓reduceIte]
      simp [Spec.Blowfish.cipher]; rfl
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := (ecbCore true)) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, dirCipher, State.addr, ↓reduceIte] at e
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
      (Proof.Modes.ofbFinalPost ciphAt 8 Arm.abi.ptrBits) true 256) :=
  seqFinal_verified (ecbSpec true) (ofb_finalOk _ (by decide) (by decide) (by decide)) ofbFinalTaint
    ofbFinal_implies

theorem ofbFinalFrameSat : ∃ s, (Spec.Blowfish.ofbFinalContract Arm.abi 320).pre s := by
  implies_sat [Spec.Blowfish.ofbFinalContract, Spec.Blowfish.ofbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `ofbFinal`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem ofbFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 ofbFinal)
      (Spec.Blowfish.ofbFinalContract Arm.abi 320) :=
  Arm.Verified.stackScratch (sig := Spec.Blowfish.ofbFinalSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Modes.ofbFinalPost ciphAt 8 Arm.abi.ptrBits) (wa := true) (stack := 256) (m := 0) (bytes := 64)
    ofbFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.ofbFinalPostIn_local _ ciphAt_congr)
    (fun vs mm m₁ m₂ r hl _ => Proof.Modes.ofbFinalPost_local _ vs mm m₁ m₂ r hl) ofbFinalFrameSat

end VG.Proof.Blowfish.Arm

end

/-!
# Blowfish on ARMv7, without secret residue

The eleven Blowfish functions with their cleanup (`Impl.Blowfish.Arm.Fn`):
each zeroes the stack its contract reserves and returns with the registers a
callee may change set to constants (`Arm.Scrub.verifiedScrubbedAll`). Key
expansion and ECB keep their working space in a frame of 96 and 256 bytes
(`withRegScratch`), which they leave as it is; the modes keep theirs in a
frame of 64 bytes (`withStackScratch`) and
call ECB's code, with its frame, under a name of its own
(`vg_blowfish_ecb_encrypt_entry`, `Impl.Blowfish.Arm.ecbCore`), which the
emitter writes as an internal function: 320 bytes in all. The ECB
functions are a call of that function in a frame of 8 bytes (`Core.wrap`,
`ecbWrap_verified`): 264 bytes. What the cleanup
of ECB and the modes needs of their code (`CodeOk`) follows from ECB's,
evaluated once by `lit_decide`, through the generic modes'
(`Proof/Modes/Arm/ScrubCode.lean`), and key expansion's is evaluated by
`lit_decide`; and their postconditions read the memory
on return only within the buffers (`Arm.Scrub.PostOut`), as on x86
(`Proof/Blowfish/X86/Scrub.lean`); a length is the low 32 bits of its
argument word.
-/

@[expose] public section

namespace VG

materialize_code Impl.Blowfish.Arm.expandKey

end VG

namespace VG.Proof.Blowfish.Arm.Scrub

open VG VG.Spec.Blowfish VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Proof.Modes.Arm
open VG.Proof.Blowfish.ScrubLocal

/-! ## Postconditions -/

theorem len_le (ln : BitVec 64) (k : Nat) :
    ((ArgWord.int Arm.abi.ptrBits).ofRaw ln).toNat * k ≤ ln.toNat * k :=
  Nat.mul_le_mul_right _ (by simp only [ArgWord.ofRaw, BitVec.toNat_setWidth]; exact Nat.mod_le _ _)

theorem len_le1 (ln : BitVec 64) : ((ArgWord.int Arm.abi.ptrBits).ofRaw ln).toNat ≤ ln.toNat * Elem.u8.size := by
  have := len_le ln 1
  simpa only [Nat.mul_one, Elem.size] using this

theorem expandKeyOut (stack : Nat) :
    PostOut (expandKeyContract (Arm.abi.withConsts Impl.Blowfish.Arm.initConsts) stack) (expandKeySig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 2) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨kl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [expandKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show scheduleAt m₂ sc = _
    rw [scheduleAt_of hb.2]
    exact h

theorem ecbOut (d : Direction) (stack : Nat) : PostOut (ecbContract Arm.abi d stack) (ecbSig.retBits 32) :=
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

/-! ## The code: frames and indirect calls -/

theorem encrypt_armStack : armStack Impl.Blowfish.Arm.encrypt ≤ 0 := by lit_decide
theorem encrypt_noIcall : noIcall Impl.Blowfish.Arm.encrypt = true := by lit_decide
theorem decrypt_armStack : armStack Impl.Blowfish.Arm.decrypt ≤ 0 := by lit_decide
theorem decrypt_noIcall : noIcall Impl.Blowfish.Arm.decrypt = true := by lit_decide

/-- ECB's code, in its 256-byte scratch frame. -/
theorem ecbCode_ok (up : Bool) : CodeOk (Impl.Blowfish.Arm.ecbCode up) 256 := by
  cases up
  · exact CodeOk.alloc (n := 0) (CodeOk.seq (CodeOk.block _) ⟨decrypt_armStack, decrypt_noIcall⟩)
  · exact CodeOk.alloc (n := 0) (CodeOk.seq (CodeOk.block _) ⟨encrypt_armStack, encrypt_noIcall⟩)

/-- ECB's code, as the modes call it: it takes no working space of theirs,
so its call needs no frame. -/
theorem ecbCore_ok (up : Bool) :
    armStack (Impl.Blowfish.Arm.ecbCore up).code + callExtraArm (Impl.Blowfish.Arm.ecbCore up) ≤ 256 ∧
      noIcall (Impl.Blowfish.Arm.ecbCore up).code = true :=
  ecbCode_ok up

/-- A mode one block at a time, in its 64-byte scratch frame. -/
theorem seq_ok (up : Bool) (m : Impl.Modes.Arm.Mode) :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 64 0 ((Impl.Blowfish.Arm.ecbCore up).seq m)) 320 :=
  CodeOk.alloc (n := 256) (CodeOk.seq ((CodeOk.block _).mono (Nat.zero_le _)) (seq_scrubArm (ecbCore_ok up) m))

/-- A mode over a message's last piece, in its 64-byte scratch frame. -/
theorem seqFinal_ok (up : Bool) (m : Impl.Modes.Arm.Mode) :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 64 0 ((Impl.Blowfish.Arm.ecbCore up).seqFinal m)) 320 :=
  CodeOk.alloc (n := 256) (CodeOk.seq ((CodeOk.block _).mono (Nat.zero_le _)) (seqFinal_scrubArm (ecbCore_ok up) m))

/-- Key expansion's code, in its 96-byte scratch frame. -/
theorem expandKey_code :
    CodeOk (Impl.StackScratch.Arm.withRegScratch 96 .r3 Impl.Blowfish.Arm.expandKey) 96 := by
  lit_decide

theorem frameOk_96 : FrameOk 96 := by decide
theorem frameOk_264 : FrameOk 264 := by decide

/-! ## ECB: a call of the code the modes call -/

theorem ecbWrap_code (up : Bool) : CodeOk (Impl.Blowfish.Arm.ecbCore up).wrap 264 :=
  CodeOk.push (n := 256) (CodeOk.seq ((CodeOk.block _).mono (Nat.zero_le _))
    (CodeOk.seq (CodeOk.call (ecbCode_ok up)) ((CodeOk.block _).mono (Nat.zero_le _))))

/-- A state satisfying ECB's precondition (no blocks). -/
def ecbSat : Arm.State :=
  { fbSat 0 with
    gpr := fun r => match r with | .r0 => 0x1000 | .r1 => 0x4000 | _ => 0
    rd := [⟨0x1000, 4168⟩], wr := [⟨0x4000, 0⟩] }

/-- ECB's contract, with the 8 bytes of the call's frame more than its
code's, is what the call of its code meets. -/
theorem ecbWrap_implies (up : Bool) :
    (wrapContract (ecbSpec up)).Implies (Spec.Blowfish.ecbContract Arm.abi (dir up) 264) where
  pre s h := by
    sig_pre [Spec.Blowfish.ecbContract, Spec.Blowfish.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] at h
    obtain ⟨stk, -, rd, wr, kd, bk, bd, fK, fD⟩ := h
    exact { stk := stk, rd := rd, wr := wr, kd := kd, bk := bk, bd := bd, fK := fK, fD := fD
            rr := fun h => by cases up <;> cases h
            a3 := fun _ h => by cases up <;> cases h }
  post s s' _ h := by
    sig_post [Spec.Blowfish.ecbContract, Spec.Blowfish.ecbSig, Spec.Blowfish.ecbPost, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val]
    change VG.Proof.Modes.blocksOf 8 s'.mem (State.addr (s.gpr .r1)) (s.gpr .r2).toNat =
      (VG.Proof.Modes.blocksOf 8 s.mem (State.addr (s.gpr .r1)) (s.gpr .r2).toNat).map
        (dirCipher up (Spec.Blowfish.scheduleAt s.mem (State.addr (s.gpr .r0)))) at h
    simp only [State.addr] at h
    rw [blocksOf_eq, blocksOf_eq, List.map_map] at h
    refine (List.map_inj_right (fun a b e => Vector.toList_inj.mp e)).1 ?_
    rw [h, ecb_dir, List.map_map]
    exact List.map_congr_left fun v _ => dirCipher_toList up _ v
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.Blowfish.ecbContract, Spec.Blowfish.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun h => by cases up <;> cases h⟩
  sat := by
    implies_sat [Spec.Blowfish.ecbContract, Spec.Blowfish.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val, Arm.State.addr] [ecbSat, fbSat] using ecbSat

/-- `vg_blowfish_ecb_encrypt` (`up`) or `vg_blowfish_ecb_decrypt`, by its
contract: the call of its code. -/
theorem ecbWrap_verified (up : Bool) :
    Verified Arm.target (Impl.Blowfish.Arm.ecbCore up).wrap (Spec.Blowfish.ecbContract Arm.abi (dir up) 264) :=
  wrap_verified (ecbSpec up) (by cases up <;> rfl) (ecbWrap_implies up)
theorem frameOk_320 : FrameOk 320 := by decide

end VG.Proof.Blowfish.Arm.Scrub

namespace VG.Proof.Blowfish.Arm.Fn

open VG VG.Arm VG.Arm.Scrub

/-- `vg_blowfish_expand_key`. -/
theorem expandKey :
    VerifiedScrubbed target Impl.Blowfish.Arm.Fn.expandKey
      (Spec.Blowfish.expandKeyContract (abi.withConsts Impl.Blowfish.Arm.initConsts) 96) 0 :=
  verifiedScrubbedAll (api := Spec.Blowfish.expandKeyApi)
    { code := Impl.StackScratch.Arm.withRegScratch 96 .r3 Impl.Blowfish.Arm.expandKey
      verified := Proof.Blowfish.Arm.expandKey_framed }
    (Scrub.expandKeyOut 96) (scrubSideF_of Scrub.expandKey_code Scrub.frameOk_96 _)

/-- `vg_blowfish_ecb_encrypt`. -/
theorem ecbEncrypt :
    VerifiedScrubbed target Impl.Blowfish.Arm.Fn.ecbEncrypt (Spec.Blowfish.ecbEncryptContract abi 264) 0 :=
  verifiedScrubbedAll (api := Spec.Blowfish.ecbEncryptApi)
    { code := (Impl.Blowfish.Arm.ecbCore true).wrap, verified := Scrub.ecbWrap_verified true }
    (Scrub.ecbOut .encrypt 264) (scrubSideF_of (Scrub.ecbWrap_code true) Scrub.frameOk_264 _)

/-- `vg_blowfish_ecb_decrypt`. -/
theorem ecbDecrypt :
    VerifiedScrubbed target Impl.Blowfish.Arm.Fn.ecbDecrypt (Spec.Blowfish.ecbDecryptContract abi 264) 0 :=
  verifiedScrubbedAll (api := Spec.Blowfish.ecbDecryptApi)
    { code := (Impl.Blowfish.Arm.ecbCore false).wrap, verified := Scrub.ecbWrap_verified false }
    (Scrub.ecbOut .decrypt 264) (scrubSideF_of (Scrub.ecbWrap_code false) Scrub.frameOk_264 _)

/-- `vg_blowfish_cbc_encrypt_chained`. -/
theorem cbcEncryptChained :
    VerifiedScrubbed target Impl.Blowfish.Arm.Fn.cbcEncryptChained (Spec.Blowfish.cbcEncryptChainedContract abi 320) 0 :=
  verifiedScrubbedAll (api := Spec.Blowfish.cbcEncryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.Blowfish.Arm.cbcEncryptChained
      verified := Proof.Blowfish.Arm.cbcEncryptChained_framed }
    (Scrub.cbcEncryptOut 320) (scrubSideF_of (Scrub.seq_ok true Impl.Modes.Arm.cbcEncChained) Scrub.frameOk_320 _)

/-- `vg_blowfish_cbc_decrypt_chained`. -/
theorem cbcDecryptChained :
    VerifiedScrubbed target Impl.Blowfish.Arm.Fn.cbcDecryptChained (Spec.Blowfish.cbcDecryptChainedContract abi 320) 0 :=
  verifiedScrubbedAll (api := Spec.Blowfish.cbcDecryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.Blowfish.Arm.cbcDecryptChained
      verified := Proof.Blowfish.Arm.cbcDecryptChained_framed }
    (Scrub.cbcDecryptOut 320) (scrubSideF_of (Scrub.seq_ok false Impl.Modes.Arm.cbcDecChained) Scrub.frameOk_320 _)

/-- `vg_blowfish_cfb64_encrypt`. -/
theorem cfbEncrypt :
    VerifiedScrubbed target Impl.Blowfish.Arm.Fn.cfbEncrypt (Spec.Blowfish.cfbEncryptContract abi 320) 0 :=
  verifiedScrubbedAll (api := Spec.Blowfish.cfbEncryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.Blowfish.Arm.cfbEncrypt
      verified := Proof.Blowfish.Arm.cfbEncrypt_framed }
    (Scrub.cfbEncryptOut 320) (scrubSideF_of (Scrub.seq_ok true Impl.Modes.Arm.cfbEnc) Scrub.frameOk_320 _)

/-- `vg_blowfish_cfb64_decrypt`. -/
theorem cfbDecrypt :
    VerifiedScrubbed target Impl.Blowfish.Arm.Fn.cfbDecrypt (Spec.Blowfish.cfbDecryptContract abi 320) 0 :=
  verifiedScrubbedAll (api := Spec.Blowfish.cfbDecryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.Blowfish.Arm.cfbDecrypt
      verified := Proof.Blowfish.Arm.cfbDecrypt_framed }
    (Scrub.cfbDecryptOut 320) (scrubSideF_of (Scrub.seq_ok true Impl.Modes.Arm.cfbDec) Scrub.frameOk_320 _)

/-- `vg_blowfish_cfb64_encrypt_final`. -/
theorem cfbEncryptFinal :
    VerifiedScrubbed target Impl.Blowfish.Arm.Fn.cfbEncryptFinal (Spec.Blowfish.cfbEncryptFinalContract abi 320) 0 :=
  verifiedScrubbedAll (api := Spec.Blowfish.cfbEncryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.Blowfish.Arm.cfbEncryptFinal
      verified := Proof.Blowfish.Arm.cfbEncryptFinal_framed }
    (Scrub.cfbEncryptFinalOut 320) (scrubSideF_of (Scrub.seqFinal_ok true Impl.Modes.Arm.cfbEnc) Scrub.frameOk_320 _)

/-- `vg_blowfish_cfb64_decrypt_final`. -/
theorem cfbDecryptFinal :
    VerifiedScrubbed target Impl.Blowfish.Arm.Fn.cfbDecryptFinal (Spec.Blowfish.cfbDecryptFinalContract abi 320) 0 :=
  verifiedScrubbedAll (api := Spec.Blowfish.cfbDecryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.Blowfish.Arm.cfbDecryptFinal
      verified := Proof.Blowfish.Arm.cfbDecryptFinal_framed }
    (Scrub.cfbDecryptFinalOut 320) (scrubSideF_of (Scrub.seqFinal_ok true Impl.Modes.Arm.cfbDecF) Scrub.frameOk_320 _)

/-- `vg_blowfish_ofb`. -/
theorem ofb :
    VerifiedScrubbed target Impl.Blowfish.Arm.Fn.ofb (Spec.Blowfish.ofbContract abi 320) 0 :=
  verifiedScrubbedAll (api := Spec.Blowfish.ofbApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.Blowfish.Arm.ofb
      verified := Proof.Blowfish.Arm.ofb_framed }
    (Scrub.ofbOut 320) (scrubSideF_of (Scrub.seq_ok true Impl.Modes.Arm.ofb) Scrub.frameOk_320 _)

/-- `vg_blowfish_ofb_final`. -/
theorem ofbFinal :
    VerifiedScrubbed target Impl.Blowfish.Arm.Fn.ofbFinal (Spec.Blowfish.ofbFinalContract abi 320) 0 :=
  verifiedScrubbedAll (api := Spec.Blowfish.ofbFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.Blowfish.Arm.ofbFinal
      verified := Proof.Blowfish.Arm.ofbFinal_framed }
    (Scrub.ofbFinalOut 320) (scrubSideF_of (Scrub.seqFinal_ok true Impl.Modes.Arm.ofb) Scrub.frameOk_320 _)

end VG.Proof.Blowfish.Arm.Fn
