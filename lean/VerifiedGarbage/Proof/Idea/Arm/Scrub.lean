module

public import Aesop.BuiltinRules
public import VerifiedGarbage.Impl.Idea.Arm.FbFinal
public import VerifiedGarbage.Impl.Idea.Arm.Fn
public import VerifiedGarbage.Impl.Idea.Arm.Modes
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.Linear
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.ScrubSel
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.Framework.TaintCTAll
public import VerifiedGarbage.Proof.Idea.Arm.Mul
public import VerifiedGarbage.Proof.Idea.Arm.Verified
public import VerifiedGarbage.Proof.Idea.CbcScratch
public import VerifiedGarbage.Proof.Idea.FbScratch
public import VerifiedGarbage.Proof.Modes.Arm.Cbc
public import VerifiedGarbage.Proof.Modes.Arm.Core
public import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
public import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
public import VerifiedGarbage.Proof.Modes.CfbFinalScratch
public import VerifiedGarbage.Spec.Idea.Cbc
public import VerifiedGarbage.Spec.Idea.Cfb
public import VerifiedGarbage.Spec.Idea.CfbFinal
public import VerifiedGarbage.Spec.Idea.Contract
public import VerifiedGarbage.Spec.Idea.Ofb
public import VerifiedGarbage.Spec.Idea.OfbFinal
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.StackScratchWipe
import VerifiedGarbage.Proof.Framework.Arm.Taint
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Idea.Arith
import VerifiedGarbage.Proof.Idea.Arm.Lit
import VerifiedGarbage.Proof.Idea.KeyBits
import VerifiedGarbage.Proof.Idea.KeyBits32
import VerifiedGarbage.Proof.Idea.KeyLit32
import VerifiedGarbage.Proof.Idea.ScrubLocal
import VerifiedGarbage.Proof.Modes.Arm.CbcChained
import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
meta import VerifiedGarbage.Impl.Idea.Arm.FbFinal
meta import VerifiedGarbage.Impl.Idea.Arm.Fn
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubSel
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratchWipe
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.Scratch
meta import VerifiedGarbage.Proof.Idea.Arith
meta import VerifiedGarbage.Proof.Idea.Arm.Lit
meta import VerifiedGarbage.Proof.Idea.Arm.Verified
meta import VerifiedGarbage.Proof.Idea.CbcScratch
meta import VerifiedGarbage.Proof.Idea.FbScratch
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
# IDEA's ECB function on ARMv7 as the modes' core

`ecbSpec`: what the modes need of `vg_idea_ecb` (`Proof.Modes.Arm.CoreSpec`),
from its contract (`Spec.Idea.ecbContract`, with 32 bytes of stack) and its
proof (`ecb_framed`): the schedule is IDEA's 104-byte table of subkeys, and
the cipher on a block is `Spec.Idea.cipher` of it (encryption under the
encryption subkeys, decryption under the decryption subkeys).
-/

@[expose] public section

namespace VG.Proof.Idea.Arm

open VG VG.Arm VG.Impl.Idea.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm
open VG.Spec.Aes (bytesAt)
open VG.Proof.Modes (blocksOf)

theorem blocksOf_eq (m : Mem) (p : Addr) (n : Nat) : blocksOf 8 m p n = Spec.Idea.cbcBlocksAt m p n := by
  simp only [VG.Proof.Modes.blocksOf, Spec.Idea.cbcBlocksAt, Spec.Idea.blocksAt, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  apply List.ext_getElem (by simp [bytesAt])
  intro j h₁ _
  simp [bytesAt, Spec.Idea.blockAt]

theorem ofFn_getD (v : Spec.Idea.Block) : (Vector.ofFn fun i : Fin 8 => v.toList.getD i.val 0) = v := by
  apply Vector.ext; intro i hi; simp [List.getD_eq_getElem?_getD]

theorem cipher_toList (k : Spec.Idea.Schedule) (v : Spec.Idea.Block) :
    Spec.Idea.cipher k v.toList = (Spec.Idea.cryptBlock k v).toList := by
  simp only [Spec.Idea.cipher, ofFn_getD]

theorem ecb_stack : VG.Arm.FrameStack.armStack ecbCode ≤ 32 := by decide +kernel

/-- IDEA's ECB function, as the modes' core. -/
def ecbSpec : CoreSpec ecbCore where
  keyLen := 104
  stack := 32
  ciphAt m K _ := Spec.Idea.cipher (Spec.Idea.scheduleAt m K)
  contract := Spec.Idea.ecbContract Arm.abi 32
  correct := ecb_framed.1
  ct := ecb_framed.2.1
  depth := ecb_stack
  pre_of _ s h := by
    obtain ⟨stk, rd, wr, kd, bk, bd, fK, fD, -⟩ := h
    sig_pre [Spec.Idea.ecbContract, Spec.Idea.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    exact ⟨stk, by have := s.sp.isLt; omega_using [], rd, wr, kd, bk, bd, fK, fD⟩
  post_of _ s s' _ h := by
    sig_post [Spec.Idea.ecbContract, Spec.Idea.ecbSig, Spec.Idea.ecbPost, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] at h
    show blocksOf 8 _ _ _ = (blocksOf 8 _ _ _).map _
    rw [show ecbCore.dReg = .r1 from rfl, show ecbCore.nReg = .r2 from rfl]
    simp only [State.addr]
    rw [blocksOf_eq, blocksOf_eq, Spec.Idea.cbcBlocksAt, Spec.Idea.cbcBlocksAt, h, Spec.Idea.ecb, List.map_map,
      List.map_map]
    exact List.map_congr_left fun v _ => (cipher_toList _ v).symm
  pub_of _ s₁ s₂ h0 h1 h2 h3 _ := by
    sig_pub [Spec.Idea.ecbContract, Spec.Idea.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    exact ⟨h0, h1, h2, h3⟩
  ciphAt_congr h := by simp only [Proof.Idea.scheduleAt_congr h]
  ciphAt_R _ _ _ _ _ := rfl
  cipher_len m K _ b _ := by simp [Spec.Idea.cipher]; rfl
  bw_pos := by decide
  bw_le := by decide
  bs_enc := by decide

end VG.Proof.Idea.Arm

end

/-!
# IDEA-OFB and IDEA-CFB64 on ARMv7 meet their contracts

The generic OFB and CFB one block at a time over IDEA's ECB function
(`Proof.Modes.Arm.seq_verified` with `ecbSpec`) meet the contracts
with a scratch buffer of 7 words (`Proof.Idea.fbScratchContract`), with the
32 bytes of stack the ECB function uses; the `_framed` theorems keep the
buffer on the stack, zeroed on return: 64 bytes more.
-/

@[expose] public section

namespace VG.Proof.Idea.Arm

open VG VG.Arm VG.Impl.Idea.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm

/-- A state satisfying the precondition with the scratch buffer (one block at
`0x3000`), the IV read and written. -/
def fbSat (len : Nat) : State where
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
def fbFrameSat (len : Nat) : State := { fbSat len with rd := [⟨0x1000, 104⟩], wr := [⟨0x2000, 8⟩, ⟨0x3000, len⟩] }

theorem ofbTaint : SeqTaint (ecbCore) VG.Impl.Modes.Arm.ofb :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem ofb_implies : (seqArm (ecbCore) (ecbSpec) VG.Impl.Modes.Arm.ofb).Implies
    (Proof.Idea.fbScratchContract Arm.abi 7 Proof.Idea.ofbPost 32) where
  pre s h := seqArm_pre_rw rfl (len := (· * 8)) (fun n => rfl) (by
    sig_pre [Proof.Idea.fbScratchContract, Proof.Idea.fbScratchSig, Spec.Idea.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Idea.fbScratchContract, Proof.Idea.fbScratchSig, Proof.Idea.ofbPost, Spec.Idea.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := ofb_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore) rfl s
    simp only [show (ecbCore).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, State.addr, blocksOf_eq] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Idea.fbScratchContract, Proof.Idea.fbScratchSig, Spec.Idea.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.Idea.fbScratchContract, Proof.Idea.fbScratchSig, Spec.Idea.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbSat 8

theorem ofb_verified : Verified Arm.target ofb (Proof.Idea.fbScratchContract Arm.abi 7 Proof.Idea.ofbPost 32) :=
  seq_verified (ecbSpec) (ofb_ok _) ofbTaint ofb_implies

theorem ofbFrameSat : ∃ s, (Spec.Idea.ofbContract Arm.abi 96).pre s := by
  implies_sat [Spec.Idea.ofbContract, Spec.Idea.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 8

/-- `ofb`, with its scratch buffer on the stack (zeroed on return). -/
theorem ofb_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 ofb) (Spec.Idea.ofbContract Arm.abi 96) :=
  Arm.Verified.stackScratchWiped (sig := Spec.Idea.ofbSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Idea.ofbPost Arm.abi.ptrBits) (wa := true) (stack := 32) (m := 0) (bytes := 64)
    ofb_verified (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Idea.ofbPost_local _)
    (Proof.Idea.ofbPostOut_local _) ofbFrameSat

theorem cfbEncryptTaint : SeqTaint (ecbCore) cfbEnc :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cfbEncrypt_implies : (seqArm (ecbCore) (ecbSpec) cfbEnc).Implies
    (Proof.Idea.fbScratchContract Arm.abi 7 Proof.Idea.cfbEncPost 32) where
  pre s h := seqArm_pre_rw rfl (len := (· * 8)) (fun n => rfl) (by
    sig_pre [Proof.Idea.fbScratchContract, Proof.Idea.fbScratchSig, Spec.Idea.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Idea.fbScratchContract, Proof.Idea.fbScratchSig, Proof.Idea.cfbEncPost, Spec.Idea.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbEnc_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore) rfl s
    simp only [show (ecbCore).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, State.addr, blocksOf_eq] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Idea.fbScratchContract, Proof.Idea.fbScratchSig, Spec.Idea.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.Idea.fbScratchContract, Proof.Idea.fbScratchSig, Spec.Idea.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbSat 8

theorem cfbEncrypt_verified : Verified Arm.target cfbEncrypt (Proof.Idea.fbScratchContract Arm.abi 7 Proof.Idea.cfbEncPost 32) :=
  seq_verified (ecbSpec) (cfbEnc_ok _) cfbEncryptTaint cfbEncrypt_implies

theorem cfbEncryptFrameSat : ∃ s, (Spec.Idea.cfbEncryptContract Arm.abi 96).pre s := by
  implies_sat [Spec.Idea.cfbEncryptContract, Spec.Idea.cfbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 8

/-- `cfbEncrypt`, with its scratch buffer on the stack (zeroed on return). -/
theorem cfbEncrypt_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 cfbEncrypt) (Spec.Idea.cfbEncryptContract Arm.abi 96) :=
  Arm.Verified.stackScratchWiped (sig := Spec.Idea.cfbSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Idea.cfbEncPost Arm.abi.ptrBits) (wa := true) (stack := 32) (m := 0) (bytes := 64)
    cfbEncrypt_verified (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Idea.cfbEncPost_local _)
    (Proof.Idea.cfbEncPostOut_local _) cfbEncryptFrameSat

theorem cfbDecryptTaint : SeqTaint (ecbCore) cfbDec :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cfbDecrypt_implies : (seqArm (ecbCore) (ecbSpec) cfbDec).Implies
    (Proof.Idea.fbScratchContract Arm.abi 7 Proof.Idea.cfbDecPost 32) where
  pre s h := seqArm_pre_rw rfl (len := (· * 8)) (fun n => rfl) (by
    sig_pre [Proof.Idea.fbScratchContract, Proof.Idea.fbScratchSig, Spec.Idea.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.Idea.fbScratchContract, Proof.Idea.fbScratchSig, Proof.Idea.cfbDecPost, Spec.Idea.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbDec_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore) rfl s
    simp only [show (ecbCore).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, State.addr, blocksOf_eq] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Idea.fbScratchContract, Proof.Idea.fbScratchSig, Spec.Idea.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.Idea.fbScratchContract, Proof.Idea.fbScratchSig, Spec.Idea.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbSat 8

theorem cfbDecrypt_verified : Verified Arm.target cfbDecrypt (Proof.Idea.fbScratchContract Arm.abi 7 Proof.Idea.cfbDecPost 32) :=
  seq_verified (ecbSpec) (cfbDec_ok _) cfbDecryptTaint cfbDecrypt_implies

theorem cfbDecryptFrameSat : ∃ s, (Spec.Idea.cfbDecryptContract Arm.abi 96).pre s := by
  implies_sat [Spec.Idea.cfbDecryptContract, Spec.Idea.cfbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 8

/-- `cfbDecrypt`, with its scratch buffer on the stack (zeroed on return). -/
theorem cfbDecrypt_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 cfbDecrypt) (Spec.Idea.cfbDecryptContract Arm.abi 96) :=
  Arm.Verified.stackScratchWiped (sig := Spec.Idea.cfbSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Idea.cfbDecPost Arm.abi.ptrBits) (wa := true) (stack := 32) (m := 0) (bytes := 64)
    cfbDecrypt_verified (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Idea.cfbDecPost_local _)
    (Proof.Idea.cfbDecPostOut_local _) cfbDecryptFrameSat

end VG.Proof.Idea.Arm

end

/-!
# IDEA key expansion on ARMv7

Each schedule word (`expandWord w`, two subkeys) is a fixed bit permutation
of the key's four 32-bit words, checked by evaluation over the lane domain
(`expand_check`, `Straight.linear_ok`): bit `p` of `r12` is the key bit
`expandSrc32 w p`. The words are stored in turn (`words_run`), and every
subkey bit is then the key bit `Spec.Idea.expandKey` takes
(`expandKey_getLsbD`).
-/

@[expose] public section

namespace VG.Proof.Idea.Arm

open VG VG.Arm VG.Arm.Straight VG.Bitslice VG.Impl.Idea.Arm VG.Impl.Idea

/-- The key's four words at `r0`, no slots. -/
def eCfg : Cfg := { base := .r1, slots := 0, ext := .r0, exts := 4 }

/-- Bit `p` of word `w`: atom `32 j + t`, bit `t` of key word `j`. -/
def eG (w p : Nat) : List Nat := [32 * (expandSrc32 w p).1 + (expandSrc32 w p).2]

theorem expand_check : ∀ w < 26,
    check (lanes 32 7) eCfg (linExt 0) (expandWord w) (linEnv []) (linPost 7 [(.r12, eG w)]) = true := by
  lit_decide

/-- The registers `expandWord` keeps. -/
abbrev expandKept : List Reg :=
  [.r0, .r1, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .lr]

theorem expand_kept : ∀ w < 26, ∀ r ∈ expandKept,
    ((expandWord w).all fun i => !clobbers i r) = true := by
  lit_decide

theorem expandWord_run (w : Nat) (hw : w < 26) (s : State)
    (hk : ∀ j < 4, InRegions (s.rd ++ s.wr) (wordAddr (s.gpr .r0) j) 4) :
    ∃ s', runBlock isa (expandWord w) s = some s' ∧
      (∀ p < 32, (s'.gpr .r12).getLsbD p =
        (s.mem.readW (wordAddr (s.gpr .r0) (expandSrc32 w p).1) 32).getLsbD (expandSrc32 w p).2) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ s'.mem = s.mem ∧
      (∀ r ∈ expandKept, s'.gpr r = s.gpr r) := by
  have hok : Ok eCfg s := ⟨fun k hk' => absurd hk' (by simp [eCfg]), fun k hk' => hk k hk',
    by simp only [eCfg, Nat.mul_zero, Nat.add_zero]; exact Nat.le_of_lt (s.gpr .r1).isLt,
    fun k hk' => absurd hk' (by simp [eCfg])⟩
  obtain ⟨s', hs', hout, hrd, hwr, hsp, hoth, hfr⟩ := linear_ok (expand_check w hw) hok
    (fun i => s.mem.readW (wordAddr (s.gpr .r0) i) 32)
    (fun r i h => by simp at h) (fun j hj => by
      have hj' : j < 4 := hj
      refine ⟨by omega_arith, ?_⟩
      simp only [Nat.zero_add]
      rfl)
  refine ⟨s', hs', fun p hp => ?_, hrd, hwr, hsp, ?_, fun r hr => hoth r (expand_kept w hw r hr)⟩
  · have src := keyLoc32_spec (keyBit_lt (2 * w + p / 16) (p % 16))
    rw [hout .r12 (eG w) (by simp) p hp]
    simp only [eG, xorBits_cons, xorBits_nil, Bool.xor_false]
    rw [bitOf_word _ _ _ (by simpa [expandSrc32] using src.2.1)]
  · funext a
    exact hfr a fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; simp [slotRegion, eCfg, Region.Contains]

/-- What `vg_idea_expand_key` needs of its state: the key (16 bytes at `r0`)
readable, the schedule (104 bytes at `r1`) writable, apart, neither
wrapping around. -/
structure ExpPre (s : State) : Prop where
  key : ⟨State.addr (s.gpr .r0), 16⟩ ∈ s.rd ++ s.wr
  sched : ⟨State.addr (s.gpr .r1), 104⟩ ∈ s.wr
  sep : (⟨State.addr (s.gpr .r0), 16⟩ : Region).Disjoint ⟨State.addr (s.gpr .r1), 104⟩
  fit0 : (s.gpr .r0).toNat + 16 ≤ 2 ^ 32
  fit1 : (s.gpr .r1).toNat + 104 ≤ 2 ^ 32

/-- After `q` words: the schedule's first `q` words hold their key bits,
nothing else is written, and the pointers and other registers are kept. -/
structure ExpInv (s₀ : State) (q : Nat) (t : State) : Prop where
  r0 : t.gpr .r0 = s₀.gpr .r0
  r1 : t.gpr .r1 = s₀.gpr .r1
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  sp : t.sp = s₀.sp
  regs : ∀ r ∈ expandKept, t.gpr r = s₀.gpr r
  frame : Frame [⟨State.addr (s₀.gpr .r1), 4 * q⟩] s₀.mem t.mem
  words : ∀ i < q, ∀ p < 32,
    (t.mem.readW (State.addr (s₀.gpr .r1) + BitVec.ofNat 64 (4 * i)) 32).getLsbD p =
      (Spec.Idea.keyValue (Spec.Idea.keyAt s₀.mem (State.addr (s₀.gpr .r0)))).getLsbD
        (keyBit (2 * i + p / 16) (p % 16))

theorem words_run (s₀ : State) (hp : ExpPre s₀) : ∀ q ≤ 26, ∃ t,
    runBlock isa ((List.range q).flatMap fun w => expandWord w ++ ([.str .r12 .r1 (4 * w)] : List Instr)) s₀ =
      some t ∧ ExpInv s₀ q t
  | 0, _ => ⟨s₀, by simp [runBlock_nil], ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, Frame.refl _ _,
      fun i hi => absurd hi (by omega_arith)⟩⟩
  | q + 1, hq => by
    obtain ⟨t, ht, hi⟩ := words_run s₀ hp q (by omega_arith)
    obtain ⟨t₁, h₁, bits₁, rd₁, wr₁, sp₁, mem₁, regs₁⟩ := expandWord_run q (by omega_arith) t (fun j hj => by
      rw [hi.rd, hi.wr, hi.r0, wordAddr, addr_add (by have := hp.fit0; omega_arith)]
      exact ⟨_, hp.key, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
    have r1₁ : t₁.gpr .r1 = s₀.gpr .r1 := (regs₁ .r1 (by simp)).trans hi.r1
    have hfit : (t₁.gpr .r1).toNat + 4 * q < 2 ^ 32 := by rw [r1₁]; have := hp.fit1; omega_arith
    have hw : InRegions t₁.wr (State.addr (t₁.gpr .r1 + BitVec.ofNat 32 (4 * q))) 4 := by
      rw [addr_add hfit, r1₁, wr₁, hi.wr]
      exact ⟨_, hp.sched, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
    have h₂ : runBlock isa [.str .r12 .r1 (4 * q)] t₁ =
        some { t₁ with mem := t₁.mem.writeW (State.addr (t₁.gpr .r1 + BitVec.ofNat 32 (4 * q))) (t₁.gpr .r12) } := by
      rw [runBlock_cons, exec_str (by omega_arith) hw, runStep_some, runBlock_nil]
    rw [addr_add hfit, r1₁] at h₂
    refine ⟨{ t₁ with mem := t₁.mem.writeW (State.addr (s₀.gpr .r1) + BitVec.ofNat 64 (4 * q)) (t₁.gpr .r12) }, ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact run_append ht (run_append h₁ h₂)
    · refine ⟨(regs₁ .r0 (by simp)).trans hi.r0, r1₁, rd₁.trans hi.rd, wr₁.trans hi.wr,
        sp₁.trans hi.sp, fun r hr => (regs₁ r hr).trans (hi.regs r hr), ?_, ?_⟩
      · show Frame _ s₀.mem (t₁.mem.writeW _ _)
        rw [mem₁]
        refine (hi.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩).writeW
          (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
        simp only [List.mem_singleton] at hr; subst hr
        exact Region.sub_prefix (by omega_arith)
      · intro i hiq p hp32
        show ((t₁.mem.writeW _ _).readW _ 32).getLsbD p = _
        rw [mem₁]
        by_cases he : i = q
        · subst he
          rw [Mem.readW_writeW_self32, bits₁ p hp32]
          have src := keyLoc32_spec (keyBit_lt (2 * i + p / 16) (p % 16))
          rw [hi.r0, wordAddr, addr_add (by have := hp.fit0; simp only [expandSrc32] at src ⊢; omega_arith),
            readW32_getLsbD _ _ (by simpa [expandSrc32] using src.2.1), Offset.add_ofNat_add_ofNat]
          simp only [expandSrc32] at src ⊢
          rw [src.2.2.1, src.2.2.2, keyValue_getLsbD _ (keyBit_lt _ _), keyAt_getD _ _ (by omega_arith)]
          refine congrArg (fun b => BitVec.getLsbD b _) (hi.frame _ fun r hr hc => ?_)
          simp only [List.mem_singleton] at hr; subst hr
          exact hp.sep _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
            (Region.sub_prefix (by omega_arith) _ hc)
        · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_arith) (by omega_arith) (by omega_arith)) (by decide)]
          exact hi.words i (by omega_arith) p hp32

theorem schedule_eq (s₀ t : State) (hi : ExpInv s₀ 26 t) :
    Spec.Idea.scheduleAt t.mem (State.addr (s₀.gpr .r1)) =
      Spec.Idea.expandKey (Spec.Idea.keyAt s₀.mem (State.addr (s₀.gpr .r0))) := by
  apply Vector.ext
  intro n hn
  rw [← getD_lt _ 0 hn, ← getD_lt _ 0 hn]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [scheduleAt_getLsbD32 _ _ hn hb, hi.words (n / 2) (by omega_arith) _ (by omega_arith), expandKey_getLsbD _ hn hb,
    show 2 * (n / 2) + (16 * (n % 2) + b) / 16 = n by omega_arith, show (16 * (n % 2) + b) % 16 = b by omega_arith]

/-- `vg_idea_expand_key` on ARMv7. -/
def expandContract : Contract isa where
  pre s :=
    let key : Region := ⟨State.addr (s.gpr .r0), 16⟩
    let sched : Region := ⟨State.addr (s.gpr .r1), 104⟩
    s.rd = [key] ∧ s.wr = [sched] ∧ key.Disjoint sched ∧
      (s.gpr .r0).toNat + 16 ≤ 2 ^ 32 ∧ (s.gpr .r1).toNat + 104 ≤ 2 ^ 32
  post s s' := Spec.Idea.scheduleAt s'.mem (State.addr (s.gpr .r1)) =
    Spec.Idea.expandKey (Spec.Idea.keyAt s.mem (State.addr (s.gpr .r0)))
  pub := PublicRegs [.r0, .r1]

theorem expand_correct (s : State) (hs : expandContract.pre s) :
    ∃ t s', Exec isa expandKey s t s' ∧ abiPreserved s s' ∧ expandContract.post s s' := by
  obtain ⟨hrd, hwr, hsep, fit0, fit1⟩ := hs
  obtain ⟨t, ht, hi⟩ := words_run s ⟨by rw [hrd]; simp, by rw [hwr]; simp, hsep, fit0, fit1⟩ 26
    (by decide)
  obtain ⟨tr, s', he, hi⟩ : WP isa expandKey s (ExpInv s 26) := WP.of_runBlock ⟨t, ht, hi⟩
  refine ⟨tr, s', he, ⟨fun r hr => hi.regs r ?_, hi.sp⟩, schedule_eq s s' hi⟩
  simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def expandSat : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x2000 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x1000, 16⟩]
  wr := [⟨0x2000, 104⟩]

theorem publicRegs_two (s₁ s₂ : State) : PublicRegs [.r0, .r1] s₁ s₂ ↔
    s₁.sp = s₂.sp ∧ s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 := by
  simp [PublicRegs]

theorem expandKey_verified : Verified target expandKey (Spec.Idea.expandKeyContract abi) := by
  refine Verified.of_correct expand_correct (expandKey_constantTime _) ?_
  sig_implies [Spec.Idea.expandKeyContract, Spec.Idea.expandKeySig, Spec.Idea.expandKeyPost, abi,
    argRegs, reduceClassify, Loc.val, State.addr, expandContract, publicRegs_two] [expandSat] using expandSat

end VG.Proof.Idea.Arm

end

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

theorem expandKey_side : VG.Arm.Scrub.scrubSide Impl.Idea.Arm.expandKey = true := by lit_decide

theorem invertKey_code : armStack Impl.Idea.Arm.invertKey = 0 ∧
    calleeOk Impl.Idea.Arm.invertKey = true := by lit_decide

theorem ecb_code : armStack Impl.Idea.Arm.ecb = 0 ∧ calleeOk Impl.Idea.Arm.ecb = true := by lit_decide

theorem frameOk_24 : FrameOk 24 := by decide
theorem frameOk_32 : FrameOk 32 := by decide
theorem invertKey_scrub :
    CodeOk (Impl.StackScratch.Arm.withRegScratch 24 .r2 Impl.Idea.Arm.invertKey) 24 :=
  CodeOk.alloc (n := 0) (CodeOk.seq (CodeOk.block _) ⟨Nat.le_of_eq invertKey_code.1, invertKey_code.2⟩)

theorem ecbCode_scrub : CodeOk Impl.Idea.Arm.ecbCode 32 :=
  CodeOk.alloc (n := 0) (CodeOk.seq (CodeOk.block _) ⟨Nat.le_of_eq ecb_code.1, ecb_code.2⟩)

end VG.Proof.Idea.Arm.Scrub

/-! ## The memory the contracts read

Each contract reads only the memory that its signature lists, so it survives moving the arguments into a frame
(`Proof/Framework/Arm/FramedScrub.lean`). -/

namespace VG.Proof.Idea.Arm

open VG.Proof

theorem cbcEncryptChained_local :
    LocalContract Arm.abi Spec.Idea.cbcChainedSig fun n => Spec.Idea.cbcEncryptChainedContract Arm.abi n := by
  arm_entry_local [Spec.Idea.cbcChainedSig]

theorem cbcDecryptChained_local :
    LocalContract Arm.abi Spec.Idea.cbcChainedSig fun n => Spec.Idea.cbcDecryptChainedContract Arm.abi n := by
  arm_entry_local [Spec.Idea.cbcChainedSig]

theorem cfbEncrypt_local :
    LocalContract Arm.abi Spec.Idea.cfbSig fun n => Spec.Idea.cfbEncryptContract Arm.abi n := by
  arm_entry_local [Spec.Idea.cfbSig]

theorem cfbDecrypt_local :
    LocalContract Arm.abi Spec.Idea.cfbSig fun n => Spec.Idea.cfbDecryptContract Arm.abi n := by
  arm_entry_local [Spec.Idea.cfbSig]

theorem cfbEncryptFinal_local :
    LocalContract Arm.abi Spec.Idea.cfbFinalSig fun n => Spec.Idea.cfbEncryptFinalContract Arm.abi n := by
  arm_entry_local [Spec.Idea.cfbFinalSig]

theorem cfbDecryptFinal_local :
    LocalContract Arm.abi Spec.Idea.cfbFinalSig fun n => Spec.Idea.cfbDecryptFinalContract Arm.abi n := by
  arm_entry_local [Spec.Idea.cfbFinalSig]

theorem ofb_local :
    LocalContract Arm.abi Spec.Idea.ofbSig fun n => Spec.Idea.ofbContract Arm.abi n := by
  arm_entry_local [Spec.Idea.ofbSig]

theorem ofbFinal_local :
    LocalContract Arm.abi Spec.Idea.ofbFinalSig fun n => Spec.Idea.ofbFinalContract Arm.abi n := by
  arm_entry_local [Spec.Idea.ofbFinalSig]

end VG.Proof.Idea.Arm

namespace VG.Proof.Idea.Arm.Fn

open VG VG.Spec.Idea VG.Arm VG.Arm.Scrub VG.Arm.Rec

/-- `vg_idea_expand_key`. -/
theorem expandKey :
    VerifiedScrubbed target Impl.Idea.Arm.Fn.expandKey (expandKeyContract Arm.abi) 0 :=
  verifiedScrubbed (api := expandKeyApi)
    { code := Impl.Idea.Arm.expandKey, verified := Proof.Idea.Arm.expandKey_verified }
    Scrub.expandKey_side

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
    rtaint.Ends (RTaint.init 96 [])
      (Impl.Scrub.Arm.scrubSel 0 96 Impl.Idea.Arm.Fn.modeWords (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cbcEncryptChained))
      (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 96 [])
      (Impl.Scrub.Arm.scrubSel 0 96 Impl.Idea.Arm.Fn.modeWords (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cbcDecryptChained))
      (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 96 [])
      (Impl.Scrub.Arm.scrubSel 0 96 Impl.Idea.Arm.Fn.modeWords (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cfbEncrypt))
      (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 96 [])
      (Impl.Scrub.Arm.scrubSel 0 96 Impl.Idea.Arm.Fn.modeWords (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cfbDecrypt))
      (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 96 [])
      (Impl.Scrub.Arm.scrubSel 0 96 Impl.Idea.Arm.Fn.modeWords (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cfbEncryptFinal))
      (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 96 [])
      (Impl.Scrub.Arm.scrubSel 0 96 Impl.Idea.Arm.Fn.modeWords (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cfbDecryptFinal))
      (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 96 [])
      (Impl.Scrub.Arm.scrubSel 0 96 Impl.Idea.Arm.Fn.modeWords (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.ofb))
      (RTaint.done 0) ∧
    rtaint.Ends (RTaint.init 96 [])
      (Impl.Scrub.Arm.scrubSel 0 96 Impl.Idea.Arm.Fn.modeWords (Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.ofbFinal))
      (RTaint.done 0) := by
  taint_decide_ct_all

/-- `vg_idea_cbc_encrypt_chained`. -/
theorem cbcEncryptChained : VerifiedScrubbed target Impl.Idea.Arm.Fn.cbcEncryptChained (cbcEncryptChainedContract Arm.abi (96 + 8)) 0 :=
  framedOf cbcEncryptChained_local (by arm_frame_sat) (verifiedScrubbedSel (api := cbcEncryptChainedApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cbcEncryptChained
      verified := Proof.Idea.Arm.cbcEncryptChained_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.cbcEncryptOut _)
    (by decide) hbp_nil residue.1)

/-- `vg_idea_cbc_decrypt_chained`. -/
theorem cbcDecryptChained : VerifiedScrubbed target Impl.Idea.Arm.Fn.cbcDecryptChained (cbcDecryptChainedContract Arm.abi (96 + 8)) 0 :=
  framedOf cbcDecryptChained_local (by arm_frame_sat) (verifiedScrubbedSel (api := cbcDecryptChainedApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cbcDecryptChained
      verified := Proof.Idea.Arm.cbcDecryptChained_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.cbcDecryptOut _)
    (by decide) hbp_nil residue.2.1)

/-- `vg_idea_cfb64_encrypt`. -/
theorem cfbEncrypt : VerifiedScrubbed target Impl.Idea.Arm.Fn.cfbEncrypt (cfbEncryptContract Arm.abi (96 + 8)) 0 :=
  framedOf cfbEncrypt_local (by arm_frame_sat) (verifiedScrubbedSel (api := cfbEncryptApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cfbEncrypt
      verified := Proof.Idea.Arm.cfbEncrypt_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.cfbEncryptOut _)
    (by decide) hbp_nil residue.2.2.1)

/-- `vg_idea_cfb64_decrypt`. -/
theorem cfbDecrypt : VerifiedScrubbed target Impl.Idea.Arm.Fn.cfbDecrypt (cfbDecryptContract Arm.abi (96 + 8)) 0 :=
  framedOf cfbDecrypt_local (by arm_frame_sat) (verifiedScrubbedSel (api := cfbDecryptApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cfbDecrypt
      verified := Proof.Idea.Arm.cfbDecrypt_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.cfbDecryptOut _)
    (by decide) hbp_nil residue.2.2.2.1)

/-- `vg_idea_cfb64_encrypt_final`. -/
theorem cfbEncryptFinal : VerifiedScrubbed target Impl.Idea.Arm.Fn.cfbEncryptFinal (cfbEncryptFinalContract Arm.abi (96 + 8)) 0 :=
  framedOf cfbEncryptFinal_local (by arm_frame_sat) (verifiedScrubbedSel (api := cfbEncryptFinalApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cfbEncryptFinal
      verified := Proof.Idea.Arm.cfbEncryptFinal_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.cfbEncryptFinalOut _)
    (by decide) hbp_nil residue.2.2.2.2.1)

/-- `vg_idea_cfb64_decrypt_final`. -/
theorem cfbDecryptFinal : VerifiedScrubbed target Impl.Idea.Arm.Fn.cfbDecryptFinal (cfbDecryptFinalContract Arm.abi (96 + 8)) 0 :=
  framedOf cfbDecryptFinal_local (by arm_frame_sat) (verifiedScrubbedSel (api := cfbDecryptFinalApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.cfbDecryptFinal
      verified := Proof.Idea.Arm.cfbDecryptFinal_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.cfbDecryptFinalOut _)
    (by decide) hbp_nil residue.2.2.2.2.2.1)

/-- `vg_idea_ofb`. -/
theorem ofb : VerifiedScrubbed target Impl.Idea.Arm.Fn.ofb (ofbContract Arm.abi (96 + 8)) 0 :=
  framedOf ofb_local (by arm_frame_sat) (verifiedScrubbedSel (api := ofbApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.ofb
      verified := Proof.Idea.Arm.ofb_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.ofbOut _)
    (by decide) hbp_nil residue.2.2.2.2.2.2.1)

/-- `vg_idea_ofb_final`. -/
theorem ofbFinal : VerifiedScrubbed target Impl.Idea.Arm.Fn.ofbFinal (ofbFinalContract Arm.abi (96 + 8)) 0 :=
  framedOf ofbFinal_local (by arm_frame_sat) (verifiedScrubbedSel (api := ofbFinalApi) (W := 96)
    { code := Impl.StackScratch.Arm.withStackScratchWiped 64 0 14 Impl.Idea.Arm.ofbFinal
      verified := Proof.Idea.Arm.ofbFinal_framed }
    Impl.Idea.Arm.Fn.modeWords []
    (Scrub.ofbFinalOut _)
    (by decide) hbp_nil residue.2.2.2.2.2.2.2)

end VG.Proof.Idea.Arm.Fn
