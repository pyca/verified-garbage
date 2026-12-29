module

public import VerifiedGarbage.Impl.StackScratch.Arm
public import VerifiedGarbage.Impl.TripleDes.Arm.Cbc
public import VerifiedGarbage.Impl.TripleDes.Arm.Fb
public import VerifiedGarbage.Impl.TripleDes.Arm.FbFinal
public import VerifiedGarbage.Impl.TripleDes.Arm.Fn
public import VerifiedGarbage.Impl.TripleDes.Arm.Wide
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.Scrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.Taint
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Proof.Modes.Arm.Cbc
public import VerifiedGarbage.Proof.Modes.Arm.Core
public import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
public import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
public import VerifiedGarbage.Proof.Modes.Arm.Wrap
public import VerifiedGarbage.Proof.Modes.Cbc
public import VerifiedGarbage.Proof.Modes.CfbFinalScratch
public import VerifiedGarbage.Proof.Modes.Ctr
public import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.Verified
public import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.Wide
public import VerifiedGarbage.Proof.TripleDes.Arm.Frame
public import VerifiedGarbage.Proof.TripleDes.Arm.Key.Verified
public import VerifiedGarbage.Proof.TripleDes.Bitslice.Tdea
public import VerifiedGarbage.Proof.TripleDes.CbcScratch
public import VerifiedGarbage.Proof.TripleDes.FbScratch
public import VerifiedGarbage.Spec.Cfb8
public import VerifiedGarbage.Spec.TripleDes.Cbc
public import VerifiedGarbage.Spec.TripleDes.Cfb
public import VerifiedGarbage.Spec.TripleDes.CfbFinal
public import VerifiedGarbage.Spec.TripleDes.OfbFinal
public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.ArgTaint
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.StackScratch
import VerifiedGarbage.Proof.Framework.Arm.StackScratchWipe
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Modes.Arm.CbcChained
import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
import VerifiedGarbage.Proof.Modes.CbcNext
import VerifiedGarbage.Proof.Modes.CfbDec
import VerifiedGarbage.Proof.Modes.Fb
import VerifiedGarbage.Proof.TripleDes.Arm.FunctionsLit
import VerifiedGarbage.Proof.TripleDes.CbcBlocks
import VerifiedGarbage.Proof.TripleDes.Scratch
meta import VerifiedGarbage.Impl.StackScratch.Arm
meta import VerifiedGarbage.Impl.TripleDes.Arm.Cbc
meta import VerifiedGarbage.Impl.TripleDes.Arm.Fb
meta import VerifiedGarbage.Impl.TripleDes.Arm.FbFinal
meta import VerifiedGarbage.Impl.TripleDes.Arm.Fn
meta import VerifiedGarbage.Impl.TripleDes.Arm.Wide
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Arm.ArgTaint
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.Exec
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
meta import VerifiedGarbage.Proof.Framework.Arm.Scrub
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratch
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratchWipe
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.Scratch
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Modes.Arm.Cbc
meta import VerifiedGarbage.Proof.Modes.Arm.CbcChained
meta import VerifiedGarbage.Proof.Modes.Arm.Core
meta import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
meta import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
meta import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
meta import VerifiedGarbage.Proof.Modes.Arm.Wrap
meta import VerifiedGarbage.Proof.Modes.Cbc
meta import VerifiedGarbage.Proof.Modes.CbcNext
meta import VerifiedGarbage.Proof.Modes.CfbDec
meta import VerifiedGarbage.Proof.Modes.CfbFinalScratch
meta import VerifiedGarbage.Proof.Modes.Ctr
meta import VerifiedGarbage.Proof.Modes.Fb
meta import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.Verified
meta import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.Wide
meta import VerifiedGarbage.Proof.TripleDes.Arm.Frame
meta import VerifiedGarbage.Proof.TripleDes.Arm.FunctionsLit
meta import VerifiedGarbage.Proof.TripleDes.Arm.Key.Verified
meta import VerifiedGarbage.Proof.TripleDes.Bitslice.Tdea
meta import VerifiedGarbage.Proof.TripleDes.CbcBlocks
meta import VerifiedGarbage.Proof.TripleDes.CbcScratch
meta import VerifiedGarbage.Proof.TripleDes.FbScratch
meta import VerifiedGarbage.Proof.TripleDes.Scratch
meta import VerifiedGarbage.Spec.Cfb8
meta import VerifiedGarbage.Spec.TripleDes.Cbc
meta import VerifiedGarbage.Spec.TripleDes.Cfb
meta import VerifiedGarbage.Spec.TripleDes.CfbFinal
meta import VerifiedGarbage.Spec.TripleDes.OfbFinal
meta import VerifiedGarbage.TCB.Arm.Target
meta import VerifiedGarbage.TCB.Registration

/-!
# Triple DES's ECB functions on ARMv7 as the modes' core

`ecbSpec d`: what the modes need of Triple DES's ECB cores,
`vg_triple_des_ecb_encrypt_core` and `vg_triple_des_ecb_decrypt_core`
(`Proof.Modes.Arm.CoreSpec`), from the ECB functions' shared contract
(`Spec.TripleDes.ecbContract`, with 1024 bytes of stack) and the proof of
each (`ecb_framed`): the schedule is the 384-byte schedule, and the cipher on
a block is `Spec.TripleDes.cipher` or `Spec.TripleDes.invCipher` of it.

`vg_triple_des_ecb_encrypt` and `vg_triple_des_ecb_decrypt` call the cores in
a frame of 8 bytes (`Core.wrap`, `Proof.Modes.Arm.wrap_verified`), and so
meet the same contract with 1032 bytes of stack (`ecbWrap_implies`), and
with 1040, the stack their cleanup zeroes; `Fn` has the theorems their
registrations bind.
-/

@[expose] public section

namespace VG.Proof.TripleDes.Arm

open VG VG.Arm VG.Impl.TripleDes.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm
open VG.Spec.Aes (bytesAt)
open VG.Proof.Modes (blocksOf)

/-- The cipher of a direction, on blocks as lists. -/
def dirCipher : Spec.TripleDes.Direction → Spec.TripleDes.Schedule → Spec.Cbc.Cipher
  | .encrypt => Spec.TripleDes.cipher
  | .decrypt => Spec.TripleDes.invCipher

/-- The block function of a direction. -/
def dirBlock : Spec.TripleDes.Direction → Spec.TripleDes.Schedule → Spec.TripleDes.Block → Spec.TripleDes.Block
  | .encrypt => Spec.TripleDes.encryptBlock
  | .decrypt => Spec.TripleDes.decryptBlock

theorem blocksOf_eq (m : Mem) (p : Addr) (n : Nat) : blocksOf 8 m p n = Spec.TripleDes.cbcBlocksAt m p n := by
  simp only [VG.Proof.Modes.blocksOf, Spec.TripleDes.cbcBlocksAt, Spec.TripleDes.blocksAt, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  apply List.ext_getElem (by simp [bytesAt])
  intro j h₁ _
  simp [bytesAt, Spec.TripleDes.blockAt]

theorem ofFn_getD (v : Spec.TripleDes.Block) : (Vector.ofFn fun i : Fin 8 => v.toList.getD i.val 0) = v := by
  apply Vector.ext; intro i hi; simp [List.getD_eq_getElem?_getD]

theorem dirCipher_toList (d : Spec.TripleDes.Direction) (k : Spec.TripleDes.Schedule) (v : Spec.TripleDes.Block) :
    dirCipher d k v.toList = (dirBlock d k v).toList := by
  cases d <;> simp only [dirCipher, dirBlock, Spec.TripleDes.cipher, Spec.TripleDes.invCipher, ofFn_getD]

theorem ecb_dir (d : Spec.TripleDes.Direction) (k : Spec.TripleDes.Schedule) (xs : List Spec.TripleDes.Block) :
    Spec.TripleDes.ecb k d xs = xs.map (dirBlock d k) := by
  cases d <;> rfl

theorem ecbOut (d : Spec.TripleDes.Direction) (stack : Nat) :
    VG.Arm.Scrub.PostOut (Spec.TripleDes.ecbContract Arm.abi d stack) (Spec.TripleDes.ecbSig.retBits 32) :=
  VG.Arm.Scrub.postOut_of_local (leak := none) VG.Arm.Scrub.ScrubAbi.plain (Proof.TripleDes.ecbPostOut_local _ d)

end VG.Proof.TripleDes.Arm

namespace VG.Proof.TripleDes.Arm

open VG VG.Arm VG.Impl.TripleDes.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm
open VG.Proof.Modes (blocksOf)

theorem ecb_stack (d : Spec.TripleDes.Direction) : VG.Arm.FrameStack.armStack (ecbCore d).code ≤ 1024 := by
  cases d <;> lit_decide

/-- The ECB cores, by the ECB functions' shared contract. -/
theorem ecbVerified : ∀ d : Spec.TripleDes.Direction,
    Verified Arm.target (ecbCore d).code (Spec.TripleDes.ecbContract Arm.abi d 1024)
  | .encrypt => ecb_framed Bitsliced.encrypt_verified
  | .decrypt => ecb_framed Bitsliced.decrypt_verified

/-- Triple DES's ECB function in the direction `d`, as the modes' core. -/
def ecbSpec (d : Spec.TripleDes.Direction) : CoreSpec (ecbCore d) where
  keyLen := 384
  stack := 1024
  ciphAt m K _ := dirCipher d (Spec.TripleDes.scheduleAt m K)
  contract := Spec.TripleDes.ecbContract Arm.abi d 1024
  correct := (ecbVerified d).1
  ct := (ecbVerified d).2.1
  depth := ecb_stack d
  pre_of _ s h := by
    obtain ⟨stk, rd, wr, kd, bk, bd, fK, fD, -⟩ := h
    sig_pre [Spec.TripleDes.ecbContract, Spec.TripleDes.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val]
    exact ⟨stk, by have := s.sp.isLt; omega_using [], rd, wr, kd, bk, bd, fK, fD⟩
  post_of _ s s' _ h := by
    sig_post [Spec.TripleDes.ecbContract, Spec.TripleDes.ecbSig, Spec.TripleDes.ecbPost, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val] at h
    show blocksOf 8 _ _ _ = (blocksOf 8 _ _ _).map _
    rw [show (ecbCore d).dReg = .r1 from rfl, show (ecbCore d).nReg = .r2 from rfl]
    simp only [State.addr]
    rw [blocksOf_eq, blocksOf_eq, Spec.TripleDes.cbcBlocksAt, Spec.TripleDes.cbcBlocksAt, h, ecb_dir,
      List.map_map, List.map_map]
    exact List.map_congr_left fun v _ => (dirCipher_toList d _ v).symm
  pub_of _ s₁ s₂ h0 h1 h2 h3 _ := by
    sig_pub [Spec.TripleDes.ecbContract, Spec.TripleDes.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val]
    exact ⟨h0, h1, h2, h3⟩
  ciphAt_congr h := by simp only [Proof.TripleDes.scheduleAt_copy h]
  ciphAt_R _ _ _ _ _ := rfl
  cipher_len m K _ b _ := by
    cases d <;> (simp [dirCipher, Spec.TripleDes.cipher, Spec.TripleDes.invCipher]; rfl)
  bw_pos := by cases d <;> decide
  bw_le := by cases d <;> decide
  bs_enc := by cases d <;> decide

/-- The public ECB functions' contract, with the 8 bytes of the call's frame
more than the core's, is what the call of the core meets. -/
theorem ecbWrap_implies (d : Spec.TripleDes.Direction) :
    (wrapContract (ecbSpec d)).Implies (Spec.TripleDes.ecbContract Arm.abi d 1032) where
  pre s h := by
    sig_pre [Spec.TripleDes.ecbContract, Spec.TripleDes.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] at h
    obtain ⟨stk, -, rd, wr, kd, bk, bd, fK, fD⟩ := h
    exact { stk := stk, rd := rd, wr := wr, kd := kd, bk := bk, bd := bd, fK := fK, fD := fD
            rr := fun h => by cases h
            a3 := fun _ h => by cases h }
  post s s' _ h := by
    sig_post [Spec.TripleDes.ecbContract, Spec.TripleDes.ecbSig, Spec.TripleDes.ecbPost, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val]
    change blocksOf 8 s'.mem (State.addr (s.gpr .r1)) (s.gpr .r2).toNat =
      (blocksOf 8 s.mem (State.addr (s.gpr .r1)) (s.gpr .r2).toNat).map
        (dirCipher d (Spec.TripleDes.scheduleAt s.mem (State.addr (s.gpr .r0)))) at h
    simp only [State.addr] at h
    rw [blocksOf_eq, blocksOf_eq, Spec.TripleDes.cbcBlocksAt, Spec.TripleDes.cbcBlocksAt] at h
    refine (List.map_inj_right (fun a b e => Vector.toList_inj.mp e)).1 ?_
    rw [h, ecb_dir, List.map_map, List.map_map]
    exact List.map_congr_left fun v _ => dirCipher_toList d _ v
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.TripleDes.ecbContract, Spec.TripleDes.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun h => by cases h⟩
  sat := by
    implies_sat [Spec.TripleDes.ecbContract, Spec.TripleDes.ecbSig, Spec.TripleDes.ecbPost, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [ecbFrameSat] using ecbFrameSat

theorem ecbWrapSat (d : Spec.TripleDes.Direction) : ∃ s, (Spec.TripleDes.ecbContract Arm.abi d 1040).pre s := by
  implies_sat [Spec.TripleDes.ecbContract, Spec.TripleDes.ecbSig, Spec.TripleDes.ecbPost, Arm.abi,
    Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [ecbFrameSat] using ecbFrameSat

end VG.Proof.TripleDes.Arm

/-! ## The memory the contracts read

Each contract reads only the memory that its signature lists, so it survives moving the arguments into a frame
(`Proof/Framework/Arm/FramedScrub.lean`). -/

namespace VG.Proof.TripleDes.Arm

open VG.Proof VG.Spec.TripleDes

theorem ecb_local {direction : Direction} :
    LocalContract Arm.abi Spec.TripleDes.ecbSig fun n => Spec.TripleDes.ecbContract Arm.abi direction n := by
  arm_entry_local [Spec.TripleDes.ecbSig]

theorem cbcEncryptChained_local :
    LocalContract Arm.abi Spec.TripleDes.cbcChainedSig fun n => Spec.TripleDes.cbcEncryptChainedContract Arm.abi n := by
  arm_entry_local [Spec.TripleDes.cbcChainedSig]

theorem cbcDecryptChained_local :
    LocalContract Arm.abi Spec.TripleDes.cbcChainedSig fun n => Spec.TripleDes.cbcDecryptChainedContract Arm.abi n := by
  arm_entry_local [Spec.TripleDes.cbcChainedSig]

theorem cfbEncrypt_local :
    LocalContract Arm.abi Spec.TripleDes.cfbSig fun n => Spec.TripleDes.cfbEncryptContract Arm.abi n := by
  arm_entry_local [Spec.TripleDes.cfbSig]

theorem cfbDecrypt_local :
    LocalContract Arm.abi Spec.TripleDes.cfbSig fun n => Spec.TripleDes.cfbDecryptContract Arm.abi n := by
  arm_entry_local [Spec.TripleDes.cfbSig]

theorem cfbEncryptFinal_local :
    LocalContract Arm.abi Spec.TripleDes.cfbFinalSig fun n => Spec.TripleDes.cfbEncryptFinalContract Arm.abi n := by
  arm_entry_local [Spec.TripleDes.cfbFinalSig]

theorem cfbDecryptFinal_local :
    LocalContract Arm.abi Spec.TripleDes.cfbFinalSig fun n => Spec.TripleDes.cfbDecryptFinalContract Arm.abi n := by
  arm_entry_local [Spec.TripleDes.cfbFinalSig]

theorem cfb8Encrypt_local :
    LocalContract Arm.abi Spec.TripleDes.cfb8Sig fun n => Spec.TripleDes.cfb8EncryptContract Arm.abi n := by
  arm_entry_local [Spec.TripleDes.cfb8Sig]

theorem cfb8Decrypt_local :
    LocalContract Arm.abi Spec.TripleDes.cfb8Sig fun n => Spec.TripleDes.cfb8DecryptContract Arm.abi n := by
  arm_entry_local [Spec.TripleDes.cfb8Sig]

theorem ofb_local :
    LocalContract Arm.abi Spec.TripleDes.ofbSig fun n => Spec.TripleDes.ofbContract Arm.abi n := by
  arm_entry_local [Spec.TripleDes.ofbSig]

theorem ofbFinal_local :
    LocalContract Arm.abi Spec.TripleDes.ofbFinalSig fun n => Spec.TripleDes.ofbFinalContract Arm.abi n := by
  arm_entry_local [Spec.TripleDes.ofbFinalSig]

end VG.Proof.TripleDes.Arm

namespace VG.Proof.TripleDes.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec

theorem ecbWrap_code (d : Spec.TripleDes.Direction) : CodeOk (Impl.TripleDes.Arm.ecbCore d).wrap 1040 :=
  CodeOk.push (n := 1032) (CodeOk.seq ((CodeOk.block _).mono (Nat.zero_le _))
    (CodeOk.seq (CodeOk.call ⟨Nat.le_trans (ecb_stack d) (by decide), by cases d <;> lit_decide⟩)
      ((CodeOk.block _).mono (Nat.zero_le _))))

/-- `vg_triple_des_ecb_encrypt`. -/
theorem ecbEncrypt :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.ecbEncrypt (Spec.TripleDes.ecbContract Arm.abi .encrypt (1040 + 8)) 0 :=
  framedAll (api := Spec.TripleDes.ecbEncryptApi)
    { code := (Impl.TripleDes.Arm.ecbCore .encrypt).wrap
      verified := Verified.stack_le (by decide)
        (Proof.Modes.Arm.wrap_verified (ecbSpec .encrypt) rfl (ecbWrap_implies .encrypt)) (ecbWrapSat .encrypt) }
    (ecbOut .encrypt _)
    (scrubSideF_of (ecbWrap_code .encrypt) (by decide) _) (ecb_local (direction := .encrypt))

/-- `vg_triple_des_ecb_decrypt`. -/
theorem ecbDecrypt :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.ecbDecrypt (Spec.TripleDes.ecbContract Arm.abi .decrypt (1040 + 8)) 0 :=
  framedAll (api := Spec.TripleDes.ecbDecryptApi)
    { code := (Impl.TripleDes.Arm.ecbCore .decrypt).wrap
      verified := Verified.stack_le (by decide)
        (Proof.Modes.Arm.wrap_verified (ecbSpec .decrypt) rfl (ecbWrap_implies .decrypt)) (ecbWrapSat .decrypt) }
    (ecbOut .decrypt _)
    (scrubSideF_of (ecbWrap_code .decrypt) (by decide) _) (ecb_local (direction := .decrypt))

end VG.Proof.TripleDes.Arm.Fn

end

/-! ### `Modes.Arm.Cfb8`, which only this module used -/

section

/-!
# CFB8 as a mode a byte at a time on ARMv7

`Impl.Modes.Arm.cfb8Enc` and `cfb8Dec` run CFB with `s = 8` (SP 800-38A
§6.3, `Spec/Cfb8.lean`): with the input block in the chaining block (from
the IV), whatever the spare block holds, `runSeq` on the data's bytes (as
one-byte elements) gives `Spec.Cfb8.encrypt` and `Spec.Cfb8.decrypt`, and
leaves in the chaining block the input block to continue from
(`Spec.Cfb8.next`), which they return in the IV.
-/

@[expose] public section

namespace VG.Proof.Modes.Arm

open VG VG.Arm VG.Impl.Modes.Arm
open VG.Spec.Aes (bytesAt)

theorem cfb8Enc_ok (c : Core) (h : encodable (BitVec.ofNat 32 (oOff + c.bs)) = true) : ModeOk c cfb8Enc :=
  ⟨by rfl, by rfl, by decide, h⟩

theorem cfb8Dec_ok (c : Core) (h : encodable (BitVec.ofNat 32 (oOff + c.bs)) = true) : ModeOk c cfb8Dec :=
  ⟨by rfl, by rfl, by decide, h⟩

theorem next_cons (iv cs : List Byte) (x : Byte) (hiv : iv ≠ []) :
    Spec.Cfb8.next iv (x :: cs) = Spec.Cfb8.next (iv.tail ++ [x]) cs := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hiv
  simp [Spec.Cfb8.next]

theorem runSeq_cfb8Enc (ciph : Spec.Cbc.Cipher) :
    ∀ (b : Blks) (xs : List (List Byte)), b.o ≠ [] → (∀ x ∈ xs, x.length = 1) →
      (runSeq cfb8Enc ciph b xs).1.flatten = Spec.Cfb8.encrypt ciph b.o xs.flatten ∧
        (runSeq cfb8Enc ciph b xs).2.o = Spec.Cfb8.next b.o (Spec.Cfb8.encrypt ciph b.o xs.flatten)
  | _, [], _, _ => ⟨rfl, by simp [Spec.Cfb8.next, Spec.Cfb8.encrypt, runSeq]⟩
  | b, x :: xs, ho, hx => by
    obtain ⟨p, rfl⟩ : ∃ p, x = [p] := by
      have := hx x List.mem_cons_self
      match x, this with | [p], _ => exact ⟨p, rfl⟩
    have hd : (stepOf cfb8Enc ciph (b.set .d [p])).d = [p ^^^ (ciph b.o).headD 0] := by
      simp [stepOf, runOps, runOp, cfb8Enc, Blks.set, Blks.get, xorHead]
    have hO : (stepOf cfb8Enc ciph (b.set .d [p])).o = b.o.tail ++ [p ^^^ (ciph b.o).headD 0] := by
      simp [stepOf, runOps, runOp, cfb8Enc, Blks.set, Blks.get, xorHead]
    have ih := runSeq_cfb8Enc ciph (stepOf cfb8Enc ciph (b.set .d [p])) xs (by rw [hO]; simp)
      (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    rw [hO] at ih
    refine ⟨?_, ?_⟩
    · simp only [runSeq, List.flatten_cons, hd, ih.1, List.singleton_append, Spec.Cfb8.encrypt]
    · simp only [runSeq, List.flatten_cons, ih.2, List.singleton_append, Spec.Cfb8.encrypt, next_cons _ _ _ ho]

theorem runSeq_cfb8Dec (ciph : Spec.Cbc.Cipher) :
    ∀ (b : Blks) (xs : List (List Byte)), b.o ≠ [] → (∀ x ∈ xs, x.length = 1) →
      (runSeq cfb8Dec ciph b xs).1.flatten = Spec.Cfb8.decrypt ciph b.o xs.flatten ∧
        (runSeq cfb8Dec ciph b xs).2.o = Spec.Cfb8.next b.o xs.flatten
  | _, [], _, _ => ⟨rfl, by simp [Spec.Cfb8.next, runSeq]⟩
  | b, x :: xs, ho, hx => by
    obtain ⟨p, rfl⟩ : ∃ p, x = [p] := by
      have := hx x List.mem_cons_self
      match x, this with | [p], _ => exact ⟨p, rfl⟩
    have hd : (stepOf cfb8Dec ciph (b.set .d [p])).d = [p ^^^ (ciph b.o).headD 0] := by
      simp [stepOf, runOps, runOp, cfb8Dec, Blks.set, Blks.get, xorHead]
    have hO : (stepOf cfb8Dec ciph (b.set .d [p])).o = b.o.tail ++ [p] := by
      simp [stepOf, runOps, runOp, cfb8Dec, Blks.set, Blks.get, xorHead]
    have ih := runSeq_cfb8Dec ciph (stepOf cfb8Dec ciph (b.set .d [p])) xs (by rw [hO]; simp)
      (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    rw [hO] at ih
    refine ⟨?_, ?_⟩
    · simp only [runSeq, List.flatten_cons, hd, ih.1, List.singleton_append, Spec.Cfb8.decrypt]
    · simp only [runSeq, List.flatten_cons, ih.2, List.singleton_append, next_cons _ _ _ ho]

/-- The bytes of the data, as one-byte elements. -/
theorem flatten_blocksOf_one (m : Mem) (p : Addr) (n : Nat) :
    (VG.Proof.Modes.blocksOf 1 m p n).flatten = bytesAt m p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [VG.Proof.Modes.blocksOf, List.range_succ, List.map_append, List.flatten_append] at ih ⊢
    rw [ih]
    simp [bytesAt, List.range_succ, Nat.one_mul]

theorem blocksOf_one_len (m : Mem) (p : Addr) (n : Nat) : ∀ x ∈ VG.Proof.Modes.blocksOf 1 m p n, x.length = 1 := by
  intro x hx
  simp only [VG.Proof.Modes.blocksOf, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  simp [bytesAt]

theorem cfb8Enc_post {c : Core} {S : CoreSpec c} (hbs : 0 < c.bs) {s s' : State}
    (h : (seqArm c S cfb8Enc).post s s') :
    let ciph := S.ciphAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r1)
    let iv := bytesAt s.mem (State.addr (ivArg c s)) c.bs
    let xs := bytesAt s.mem (State.addr (dArg c s)) (nArg c s).toNat
    bytesAt s'.mem (State.addr (dArg c s)) (nArg c s).toNat = Spec.Cfb8.encrypt ciph iv xs ∧
      bytesAt s'.mem (State.addr (ivArg c s)) c.bs = Spec.Cfb8.next iv (Spec.Cfb8.encrypt ciph iv xs) := by
  have e := runSeq_cfb8Enc (S.ciphAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r1)) ⟨[], bytesAt s.mem
    (State.addr (ivArg c s)) c.bs, bytesAt s.mem (State.addr (scArg c s) +
      BitVec.ofNat 64 (oOff + c.bs)) c.bs⟩
    (VG.Proof.Modes.blocksOf 1 s.mem (State.addr (dArg c s)) (nArg c s).toNat)
    (by show bytesAt _ _ c.bs ≠ []; simp [bytesAt]; omega_using [hbs]) (blocksOf_one_len _ _ _)
  rw [flatten_blocksOf_one] at e
  have h1 := congrArg List.flatten h.1
  rw [show c.ds cfb8Enc = 1 from rfl, flatten_blocksOf_one] at h1
  exact ⟨h1.trans e.1, (h.2 rfl).trans e.2⟩

theorem cfb8Dec_post {c : Core} {S : CoreSpec c} (hbs : 0 < c.bs) {s s' : State}
    (h : (seqArm c S cfb8Dec).post s s') :
    let ciph := S.ciphAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r1)
    let iv := bytesAt s.mem (State.addr (ivArg c s)) c.bs
    let xs := bytesAt s.mem (State.addr (dArg c s)) (nArg c s).toNat
    bytesAt s'.mem (State.addr (dArg c s)) (nArg c s).toNat = Spec.Cfb8.decrypt ciph iv xs ∧
      bytesAt s'.mem (State.addr (ivArg c s)) c.bs = Spec.Cfb8.next iv xs := by
  have e := runSeq_cfb8Dec (S.ciphAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r1)) ⟨[], bytesAt s.mem
    (State.addr (ivArg c s)) c.bs, bytesAt s.mem (State.addr (scArg c s) +
      BitVec.ofNat 64 (oOff + c.bs)) c.bs⟩
    (VG.Proof.Modes.blocksOf 1 s.mem (State.addr (dArg c s)) (nArg c s).toNat)
    (by show bytesAt _ _ c.bs ≠ []; simp [bytesAt]; omega_using [hbs]) (blocksOf_one_len _ _ _)
  rw [flatten_blocksOf_one] at e
  have h1 := congrArg List.flatten h.1
  rw [show c.ds cfb8Dec = 1 from rfl, flatten_blocksOf_one] at h1
  exact ⟨h1.trans e.1, (h.2 rfl).trans e.2⟩

end VG.Proof.Modes.Arm

end

end

/-!
# Triple DES-OFB, -CFB64 and -CFB8 on ARMv7 meet their contracts

The generic OFB, CFB and CFB8 one element at a time over Triple DES's ECB
encryption (`Proof.Modes.Arm.seq_verified` with `ecbSpec .encrypt`) meet the
contracts with a scratch buffer of 7 words (`Proof.TripleDes.fbScratchContract`,
`cfb8ScratchContract`), with the 1024 bytes of stack the ECB function uses;
the `_framed` theorems keep the buffer on the stack, 64 bytes more, which the
functions' cleanup zeroes. CFB64 decryption is
`Bitsliced/WideVerified.lean`'s.
-/

@[expose] public section

namespace VG.Proof.TripleDes.Arm

open VG VG.Arm VG.Impl.TripleDes.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm

/-- A state satisfying the precondition with the scratch buffer (one block,
or `len` bytes, at `0x3000`), the IV read and written. -/
def fbSat (len : Nat) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x2000 | .r2 => 0x3000 | .r3 => 1 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x1000, 384⟩, ⟨0x8000, 4⟩]
  wr := [⟨0x2000, 8⟩, ⟨0x3000, len⟩, ⟨0, 56⟩]

/-- A state satisfying the functions' precondition. -/
def fbFrameSat (len : Nat) : State := { fbSat len with rd := [⟨0x1000, 384⟩], wr := [⟨0x2000, 8⟩, ⟨0x3000, len⟩] }

theorem ofbTaint : SeqTaint (ecbCore .encrypt) VG.Impl.Modes.Arm.ofb :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem ofb_implies : (seqArm (ecbCore .encrypt) (ecbSpec .encrypt) VG.Impl.Modes.Arm.ofb).Implies
    (Proof.TripleDes.fbScratchContract Arm.abi 7 Proof.TripleDes.ofbPost 1024) where
  pre s h := seqArm_pre_rw rfl (len := (· * 8)) (fun n => rfl) (by
    sig_pre [Proof.TripleDes.fbScratchContract, Proof.TripleDes.fbScratchSig, Spec.TripleDes.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.TripleDes.fbScratchContract, Proof.TripleDes.fbScratchSig, Proof.TripleDes.ofbPost, Spec.TripleDes.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := ofb_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore .encrypt) rfl s
    simp only [e1, e2, e3] at e
    rw [show (ecbCore .encrypt).bs = 8 from rfl] at e
    simp only [ecbSpec, dirCipher, State.addr, blocksOf_eq] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.TripleDes.fbScratchContract, Proof.TripleDes.fbScratchSig, Spec.TripleDes.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.TripleDes.fbScratchContract, Proof.TripleDes.fbScratchSig, Spec.TripleDes.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbSat 8

theorem ofb_verified : Verified Arm.target ofb (Proof.TripleDes.fbScratchContract Arm.abi 7 Proof.TripleDes.ofbPost 1024) :=
  seq_verified (ecbSpec .encrypt) (ofb_ok _) ofbTaint ofb_implies

theorem ofbFrameSat : ∃ s, (Spec.TripleDes.ofbContract Arm.abi 1088).pre s := by
  implies_sat [Spec.TripleDes.ofbContract, Spec.TripleDes.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 8

/-- `ofb`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem ofb_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 ofb) (Spec.TripleDes.ofbContract Arm.abi 1088) :=
  Arm.Verified.stackScratch (sig := Spec.TripleDes.ofbSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.TripleDes.ofbPost Arm.abi.ptrBits) (wa := true) (stack := 1024) (m := 0) (bytes := 64)
    ofb_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.TripleDes.ofbPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.TripleDes.ofbPostOut_local _ vs mm m₁ m₂ r hl) ofbFrameSat

theorem cfbEncryptTaint : SeqTaint (ecbCore .encrypt) cfbEnc :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cfbEncrypt_implies : (seqArm (ecbCore .encrypt) (ecbSpec .encrypt) cfbEnc).Implies
    (Proof.TripleDes.fbScratchContract Arm.abi 7 Proof.TripleDes.cfbEncPost 1024) where
  pre s h := seqArm_pre_rw rfl (len := (· * 8)) (fun n => rfl) (by
    sig_pre [Proof.TripleDes.fbScratchContract, Proof.TripleDes.fbScratchSig, Spec.TripleDes.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.TripleDes.fbScratchContract, Proof.TripleDes.fbScratchSig, Proof.TripleDes.cfbEncPost, Spec.TripleDes.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbEnc_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore .encrypt) rfl s
    simp only [e1, e2, e3] at e
    rw [show (ecbCore .encrypt).bs = 8 from rfl] at e
    simp only [ecbSpec, dirCipher, State.addr, blocksOf_eq] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.TripleDes.fbScratchContract, Proof.TripleDes.fbScratchSig, Spec.TripleDes.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.TripleDes.fbScratchContract, Proof.TripleDes.fbScratchSig, Spec.TripleDes.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbSat 8

theorem cfbEncrypt_verified : Verified Arm.target cfbEncrypt (Proof.TripleDes.fbScratchContract Arm.abi 7 Proof.TripleDes.cfbEncPost 1024) :=
  seq_verified (ecbSpec .encrypt) (cfbEnc_ok _) cfbEncryptTaint cfbEncrypt_implies

theorem cfbEncryptFrameSat : ∃ s, (Spec.TripleDes.cfbEncryptContract Arm.abi 1088).pre s := by
  implies_sat [Spec.TripleDes.cfbEncryptContract, Spec.TripleDes.cfbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 8

/-- `cfbEncrypt`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cfbEncrypt_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 cfbEncrypt) (Spec.TripleDes.cfbEncryptContract Arm.abi 1088) :=
  Arm.Verified.stackScratch (sig := Spec.TripleDes.cfbSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.TripleDes.cfbEncPost Arm.abi.ptrBits) (wa := true) (stack := 1024) (m := 0) (bytes := 64)
    cfbEncrypt_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.TripleDes.cfbEncPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.TripleDes.cfbEncPostOut_local _ vs mm m₁ m₂ r hl) cfbEncryptFrameSat

theorem cfb8EncryptTaint : SeqTaint (ecbCore .encrypt) cfb8Enc :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cfb8Encrypt_implies : (seqArm (ecbCore .encrypt) (ecbSpec .encrypt) cfb8Enc).Implies
    (Proof.TripleDes.cfb8ScratchContract Arm.abi 7 Proof.TripleDes.cfb8EncPost 1024) where
  pre s h := seqArm_pre_rw rfl (M := cfb8Enc) (len := id) (fun n => show n = n * 1 from (Nat.mul_one n).symm) (by
    sig_pre [Proof.TripleDes.cfb8ScratchContract, Proof.TripleDes.cfb8ScratchSig, Spec.TripleDes.cfb8Sig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.TripleDes.cfb8ScratchContract, Proof.TripleDes.cfb8ScratchSig, Proof.TripleDes.cfb8EncPost, Spec.TripleDes.cfb8Sig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfb8Enc_post (by decide) h
    simp only [ecbSpec, dirCipher, State.addr] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.TripleDes.cfb8ScratchContract, Proof.TripleDes.cfb8ScratchSig, Spec.TripleDes.cfb8Sig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.TripleDes.cfb8ScratchContract, Proof.TripleDes.cfb8ScratchSig, Spec.TripleDes.cfb8Sig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbSat 1

theorem cfb8Encrypt_verified : Verified Arm.target cfb8Encrypt (Proof.TripleDes.cfb8ScratchContract Arm.abi 7 Proof.TripleDes.cfb8EncPost 1024) :=
  seq_verified (ecbSpec .encrypt) (cfb8Enc_ok _ (by decide)) cfb8EncryptTaint cfb8Encrypt_implies

theorem cfb8EncryptFrameSat : ∃ s, (Spec.TripleDes.cfb8EncryptContract Arm.abi 1088).pre s := by
  implies_sat [Spec.TripleDes.cfb8EncryptContract, Spec.TripleDes.cfb8Sig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `cfb8Encrypt`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cfb8Encrypt_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 cfb8Encrypt) (Spec.TripleDes.cfb8EncryptContract Arm.abi 1088) :=
  Arm.Verified.stackScratch (sig := Spec.TripleDes.cfb8Sig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.TripleDes.cfb8EncPost Arm.abi.ptrBits) (wa := true) (stack := 1024) (m := 0) (bytes := 64)
    cfb8Encrypt_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.TripleDes.cfb8EncPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.TripleDes.cfb8EncPostOut_local _ vs mm m₁ m₂ r hl) cfb8EncryptFrameSat

theorem cfb8DecryptTaint : SeqTaint (ecbCore .encrypt) cfb8Dec :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cfb8Decrypt_implies : (seqArm (ecbCore .encrypt) (ecbSpec .encrypt) cfb8Dec).Implies
    (Proof.TripleDes.cfb8ScratchContract Arm.abi 7 Proof.TripleDes.cfb8DecPost 1024) where
  pre s h := seqArm_pre_rw rfl (M := cfb8Dec) (len := id) (fun n => show n = n * 1 from (Nat.mul_one n).symm) (by
    sig_pre [Proof.TripleDes.cfb8ScratchContract, Proof.TripleDes.cfb8ScratchSig, Spec.TripleDes.cfb8Sig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.TripleDes.cfb8ScratchContract, Proof.TripleDes.cfb8ScratchSig, Proof.TripleDes.cfb8DecPost, Spec.TripleDes.cfb8Sig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfb8Dec_post (by decide) h
    simp only [ecbSpec, dirCipher, State.addr] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.TripleDes.cfb8ScratchContract, Proof.TripleDes.cfb8ScratchSig, Spec.TripleDes.cfb8Sig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.TripleDes.cfb8ScratchContract, Proof.TripleDes.cfb8ScratchSig, Spec.TripleDes.cfb8Sig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [fbSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using fbSat 1

theorem cfb8Decrypt_verified : Verified Arm.target cfb8Decrypt (Proof.TripleDes.cfb8ScratchContract Arm.abi 7 Proof.TripleDes.cfb8DecPost 1024) :=
  seq_verified (ecbSpec .encrypt) (cfb8Dec_ok _ (by decide)) cfb8DecryptTaint cfb8Decrypt_implies

theorem cfb8DecryptFrameSat : ∃ s, (Spec.TripleDes.cfb8DecryptContract Arm.abi 1088).pre s := by
  implies_sat [Spec.TripleDes.cfb8DecryptContract, Spec.TripleDes.cfb8Sig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `cfb8Decrypt`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cfb8Decrypt_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 cfb8Decrypt) (Spec.TripleDes.cfb8DecryptContract Arm.abi 1088) :=
  Arm.Verified.stackScratch (sig := Spec.TripleDes.cfb8Sig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.TripleDes.cfb8DecPost Arm.abi.ptrBits) (wa := true) (stack := 1024) (m := 0) (bytes := 64)
    cfb8Decrypt_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.TripleDes.cfb8DecPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.TripleDes.cfb8DecPostOut_local _ vs mm m₁ m₂ r hl) cfb8DecryptFrameSat

end VG.Proof.TripleDes.Arm

end

/-!
# Triple DES-CBC and -CFB64 decryption on ARMv7, a batch at a time, meet their contracts

`cbcDecrypt_framed`, `cfbDecrypt_framed`: the batched functions
(`Impl/TripleDes/Arm/Wide.lean`), proven with their working space of 1024
bytes as a stack argument (`wideC`), with it on the stack, zeroed on return.

Constant time is the taint analysis's: the pointers and the count of blocks
are public, and the working space, whose address is the stack argument, is
a writable region whose public slots keep the pointers and the counters
public through memory.
-/

@[expose] public section

namespace VG.Proof.TripleDes.Arm.Bitsliced

open VG VG.Arm VG.Impl.TripleDes.Arm.Wide VG.Spec.TripleDes
open VG.Proof.TripleDes.Bitslice (wAt)
open VG.Proof.Modes (blocksOf)

/-! ## The blocks, as the modes' specifications have them -/

theorem cbcPrev_toList (m : Mem) (D I : Addr) (q : Nat) :
    Modes.cbcPrev 8 m D (Spec.Aes.bytesAt m I 8) q = (prevBlock m D I q).toList := by
  unfold Modes.cbcPrev prevBlock
  by_cases h0 : q = 0
  · rw [ite_eq_left h0, ite_eq_left h0]; exact Proof.TripleDes.bytesAt_eq m I
  · rw [ite_eq_right h0, ite_eq_right h0]; exact Proof.TripleDes.bytesAt_eq m _

theorem invCipher_bytes (K : Schedule) (m : Mem) (p : Addr) :
    invCipher K (Spec.Aes.bytesAt m p 8) = (decryptBlock K (blockAt m p)).toList := by
  rw [invCipher, Proof.TripleDes.ofFn_bytesAt]

theorem ofFn_toList (v : Block) : (Vector.ofFn fun i : Fin 8 => v.toList.getD i.val 0) = v := by
  apply Vector.ext; intro i hi; simp [List.getD_eq_getElem?_getD]

theorem cipher_toList (K : Schedule) (v : Block) : cipher K v.toList = (encryptBlock K v).toList := by
  rw [cipher, ofFn_toList]

/-- The chaining value after the blocks. -/
theorem next_prev (m m' : Mem) (D I : Addr) (N : Nat) (ivo : blockAt m' I = prevBlock m D I N) :
    Spec.Aes.bytesAt m' I 8 = Spec.Cbc.next (Spec.Aes.bytesAt m I 8) (blocksOf 8 m D N) := by
  rw [Proof.TripleDes.bytesAt_eq, ivo, ← cbcPrev_toList]
  unfold Modes.cbcPrev
  by_cases h0 : N = 0
  · subst h0; rfl
  · rw [ite_eq_right h0, Modes.next_blocksOf 8 m D _ h0]

/-- The data and the chaining value after CBC decryption's batches. -/
theorem cbc_spec (K : Schedule) (m m' : Mem) (D I : Addr) (N : Nat)
    (out : ∀ q < N, ∀ r < 8, m' (wAt D q + BitVec.ofNat 64 r) =
      cbcF K (blockAt m (wAt D q)) (prevBlock m D I q) r)
    (ivo : blockAt m' I = prevBlock m D I N) :
    blocksOf 8 m' D N = Spec.Cbc.decrypt (invCipher K) (Spec.Aes.bytesAt m I 8) (blocksOf 8 m D N) ∧
      Spec.Aes.bytesAt m' I 8 = Spec.Cbc.next (Spec.Aes.bytesAt m I 8) (blocksOf 8 m D N) := by
  have hc : ∀ b, (invCipher K b).length = 8 := fun b => by simp [invCipher]
  have hiv : (Spec.Aes.bytesAt m I 8).length = 8 := by simp [Spec.Aes.bytesAt]
  refine ⟨Modes.cbc_of_dinv hc hiv (Modes.dinv_of_blocks (by decide) fun q hq r hr => ?_), next_prev m m' D I N ivo⟩
  rw [ite_eq_left hq, Modes.cbcOut_getD hc m D hiv q hr, ← Offset.add_add, out q hq r hr, cbcPrev_toList,
    invCipher_bytes]
  rfl

/-- The data and the chaining value after CFB decryption's batches. -/
theorem cfb_spec (K : Schedule) (m m' : Mem) (D I : Addr) (N : Nat)
    (out : ∀ q < N, ∀ r < 8, m' (wAt D q + BitVec.ofNat 64 r) =
      cfbF K (blockAt m (wAt D q)) (prevBlock m D I q) r)
    (ivo : blockAt m' I = prevBlock m D I N) :
    blocksOf 8 m' D N = Spec.Cfb.decrypt (cipher K) (Spec.Aes.bytesAt m I 8) (blocksOf 8 m D N) ∧
      Spec.Aes.bytesAt m' I 8 = Spec.Cbc.next (Spec.Aes.bytesAt m I 8) (blocksOf 8 m D N) := by
  have hc : ∀ b, (cipher K b).length = 8 := fun b => by simp [cipher]
  refine ⟨Modes.CfbDec.of_dinv hc (Modes.dinv_of_blocks (by decide) fun q hq r hr => ?_), next_prev m m' D I N ivo⟩
  rw [ite_eq_left hq, Modes.fbOut_getD .cfbDec hc m D _ q hr, Modes.CfbDec.input_eq, ← Offset.add_add,
    out q hq r hr, cbcPrev_toList, cipher_toList]
  unfold cfbF
  rw [bbyte_blockAt m _ hr]
  rfl

/-! ## The contracts as the code sees them -/

/-- The contract of a function on the schedule, the chaining value and the
data, with its working space as a stack argument, as `sig_pre` evaluates it. -/
def wideC (post : State → State → Prop) : Contract isa where
  pre s :=
    let key : Region := ⟨State.addr (s.gpr .r0), 384⟩
    let iv : Region := ⟨State.addr (s.gpr .r1), 8⟩
    let data : Region := ⟨State.addr (s.gpr .r2), 8 * (s.gpr .r3).toNat⟩
    let scr : Region := ⟨State.addr (stackArg s 0), 1024⟩
    let arg : Region := ⟨stackArgAddr s 0, 4⟩
    s.sp.toNat + 4 ≤ 2 ^ 32 ∧ s.rd = [key, arg] ∧ s.wr = [iv, data, scr] ∧ key.Disjoint iv ∧
      key.Disjoint data ∧ key.Disjoint scr ∧ iv.Disjoint data ∧ iv.Disjoint scr ∧ iv.Disjoint arg ∧
      data.Disjoint scr ∧ data.Disjoint arg ∧ scr.Disjoint arg ∧ (s.gpr .r0).toNat + 384 ≤ 2 ^ 32 ∧
      (s.gpr .r1).toNat + 8 ≤ 2 ^ 32 ∧ (s.gpr .r2).toNat + 8 * (s.gpr .r3).toNat ≤ 2 ^ 32 ∧
      (stackArg s 0).toNat + 1024 ≤ 2 ^ 32
  post := post
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧
    s₁.gpr .r2 = s₂.gpr .r2 ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ stackArg s₁ 0 = stackArg s₂ 0

theorem wideC_fn {post : State → State → Prop} {s : State} (h : (wideC post).pre s) : WideFn s := by
  obtain ⟨sp, rd, wr, ki, kd, ks, id, is, -, ds, -, -, fk, fi, fd, fs⟩ := h
  exact ⟨sp, rd, wr, ki, kd, ks, id, is, ds, fk, fi, fd, fs⟩

/-- CBC decryption's postcondition. -/
def cbcPost (s s' : State) : Prop :=
  blocksOf 8 s'.mem (State.addr (s.gpr .r2)) (s.gpr .r3).toNat =
      Spec.Cbc.decrypt (invCipher (scheduleAt s.mem (State.addr (s.gpr .r0))))
        (Spec.Aes.bytesAt s.mem (State.addr (s.gpr .r1)) 8)
        (blocksOf 8 s.mem (State.addr (s.gpr .r2)) (s.gpr .r3).toNat) ∧
    Spec.Aes.bytesAt s'.mem (State.addr (s.gpr .r1)) 8 =
      Spec.Cbc.next (Spec.Aes.bytesAt s.mem (State.addr (s.gpr .r1)) 8)
        (blocksOf 8 s.mem (State.addr (s.gpr .r2)) (s.gpr .r3).toNat)

/-- CFB decryption's postcondition. -/
def cfbPost (s s' : State) : Prop :=
  blocksOf 8 s'.mem (State.addr (s.gpr .r2)) (s.gpr .r3).toNat =
      Spec.Cfb.decrypt (cipher (scheduleAt s.mem (State.addr (s.gpr .r0))))
        (Spec.Aes.bytesAt s.mem (State.addr (s.gpr .r1)) 8)
        (blocksOf 8 s.mem (State.addr (s.gpr .r2)) (s.gpr .r3).toNat) ∧
    Spec.Aes.bytesAt s'.mem (State.addr (s.gpr .r1)) 8 =
      Spec.Cbc.next (Spec.Aes.bytesAt s.mem (State.addr (s.gpr .r1)) 8)
        (blocksOf 8 s.mem (State.addr (s.gpr .r2)) (s.gpr .r3).toNat)

theorem cfb_ok (s : State) (hs : (wideC cfbPost).pre s) :
    ∃ t s', Exec isa cfbDecrypt s t s' ∧ abiPreserved s s' ∧ (wideC cfbPost).post s s' := by
  obtain ⟨t, s', he, hp, out, ivo⟩ := wide_wp (by lit_decide) (fun h => cfbBatch_ok h) (wideC_fn hs)
  exact ⟨t, s', he, ⟨hp, Exec.sp he⟩, cfb_spec _ _ _ _ _ _ out ivo⟩

theorem cbc_ok (s : State) (hs : (wideC cbcPost).pre s) :
    ∃ t s', Exec isa cbcDecrypt s t s' ∧ abiPreserved s s' ∧ (wideC cbcPost).post s s' := by
  obtain ⟨t, s', he, hp, out, ivo⟩ := wide_wp (by lit_decide) (fun h => cbcBatch_ok h) (wideC_fn hs)
  exact ⟨t, s', he, ⟨hp, Exec.sp he⟩, cbc_spec _ _ _ _ _ _ out ivo⟩

/-! ## Constant time -/

/-- The initial taint: the arguments, and the working space, the third
writable region, whose address is the stack argument. -/
def τW : VG.Arm.Taint.T :=
  { regs := .ofList [.r0, .r1, .r2, .r3], flags := false, lens := [8, 0, 1024], argLen := 4,
    argBases := [(0, 2)] }

theorem τW_wf {post : State → State → Prop} {s : State} (h : (wideC post).pre s) : VG.Arm.Taint.Wf τW s := by
  obtain ⟨hspF, -, hwr, -, -, -, id, is, ia, ds, da, sa, -, fi, fd, fs⟩ := h
  have harg : (⟨stackArgAddr s 0, 4⟩ : Region) = ⟨State.addr s.sp, 4⟩ := by simp [stackArgAddr]
  refine ⟨fun _ => ⟨by simp [hwr, τW], ?_, ?_⟩, fun p hp => by simp [τW] at hp,
    fun _ => ⟨hspF, fun r hr => ?_⟩, fun p hp => ?_⟩
  · simp only [hwr, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil]
    exact ⟨⟨id, is⟩, ds, fun _ h => h.elim, trivial⟩
  · simp only [hwr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> simp only [State.addr, BitVec.toNat_setWidth] <;> omega_arith
  · simp only [hwr, List.mem_cons, List.not_mem_nil, or_false] at hr
    show (⟨State.addr s.sp, 4⟩ : Region).Disjoint r
    rw [← harg]
    rcases hr with rfl | rfl | rfl
    · exact ia.symm
    · exact da.symm
    · exact sa.symm
  · simp only [τW, List.mem_singleton] at hp; subst hp
    refine ⟨by decide, ?_⟩
    simp [VG.Arm.Taint.region, hwr, stackArg, stackArgAddr]

theorem τW_agree {post : State → State → Prop} (s₁ s₂ : State) (h₁ : (wideC post).pre s₁)
    (h₂ : (wideC post).pre s₂) (hp : (wideC post).pub s₁ s₂) : VG.Arm.Taint.Agree τW s₁ s₂ := by
  obtain ⟨psp, p0, p1, p2, p3, pa⟩ := hp
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun _ => ?_, τW_wf h₁, τW_wf h₂,
    fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, fun _ => psp, ?_⟩
  · simp only [τW, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> with_reducible assumption
  · rw [h₁.2.2.1, h₂.2.2.1, p1, p2, p3, pa]
  · exact fun k hk => argMem_of (j := 1) psp (by simpa using h₁.1)
      (fun i hi => by obtain rfl : i = 0 := by omega_using [hi]
                      exact pa) k hk

theorem cbc_ct : ConstantTime isa (wideC cbcPost).pre (wideC cbcPost).pub cbcDecrypt :=
  VG.Taint.constantTime (A := VG.Arm.taint) τW τW_agree (by native_taint_decide)

theorem cfb_ct : ConstantTime isa (wideC cfbPost).pre (wideC cfbPost).pub cfbDecrypt :=
  VG.Taint.constantTime (A := VG.Arm.taint) τW τW_agree (by native_taint_decide)

/-! ## The contracts -/

/-- A state satisfying the precondition with the working space as an
argument: the schedule at `0x1000`, the chaining value at `0x2000`, one
block at `0x3000`, the working space at 0 (the stack argument, which reads 0). -/
def wideSat : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x2000 | .r2 => 0x3000 | .r3 => 1 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x1000, 384⟩, ⟨0x8000, 4⟩]
  wr := [⟨0x2000, 8⟩, ⟨0x3000, 8⟩, ⟨0, 1024⟩]

/-- A state satisfying the functions' precondition. -/
def wideFrameSat : State := { wideSat with rd := [⟨0x1000, 384⟩], wr := [⟨0x2000, 8⟩, ⟨0x3000, 8⟩] }

theorem cbc_implies : (wideC cbcPost).Implies (Proof.TripleDes.cbcDecChainedScratchContract Arm.abi 128 0) where
  pre s h := by
    sig_pre [Proof.TripleDes.cbcDecChainedScratchContract, Proof.TripleDes.cbcChainedScratchSig,
      Spec.TripleDes.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    rcases h with ⟨sp, rd, wr, ki, kd, ks, id, ivs, ia, ds, da, sa, fk, fi, fd, fb⟩
    rw [Nat.mul_comm] at wr kd id ds da fd
    exact ⟨sp, rd, wr, ki, kd, ks, id, ivs, ia, ds, da, sa, fk, fi, fd, fb⟩
  post s s' _ h := by
    sig_post [Proof.TripleDes.cbcDecChainedScratchContract, Proof.TripleDes.cbcChainedScratchSig,
      Proof.TripleDes.cbcDecChainedPost, Spec.TripleDes.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val]
    rw [Proof.TripleDes.cbcBlocksAt_eq, Proof.TripleDes.cbcBlocksAt_eq]
    change cbcPost s s' at h
    unfold cbcPost at h
    exact h
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.TripleDes.cbcDecChainedScratchContract, Proof.TripleDes.cbcChainedScratchSig,
      Spec.TripleDes.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h
  sat := by
    sig_implies_sat [Proof.TripleDes.cbcDecChainedScratchContract, Proof.TripleDes.cbcChainedScratchSig,
      Spec.TripleDes.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, State.addr]
      [wideSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using wideSat

theorem cbcDecrypt_verified :
    Verified Arm.target cbcDecrypt (Proof.TripleDes.cbcDecChainedScratchContract Arm.abi 128 0) :=
  Verified.of_correct cbc_ok cbc_ct cbc_implies

theorem cbcDecryptFrameSat : ∃ s, (Spec.TripleDes.cbcDecryptChainedContract Arm.abi 1040).pre s := by
  implies_sat [Spec.TripleDes.cbcDecryptChainedContract, Spec.TripleDes.cbcChainedSig, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [wideFrameSat, wideSat] using wideFrameSat

/-- `cbcDecrypt`, with its working space on the stack (zeroed on return). -/
theorem cbcDecrypt_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 1040 0 cbcDecrypt)
      (Spec.TripleDes.cbcDecryptChainedContract Arm.abi 1040) :=
  Arm.Verified.stackScratch (sig := Spec.TripleDes.cbcChainedSig) (nm := "scratch") (e := .u64) (n := 128)
    (post := Proof.TripleDes.cbcDecChainedPost Arm.abi.ptrBits) (wa := true) (stack := 0) (m := 0) (bytes := 1040)
    cbcDecrypt_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.TripleDes.cbcDecChainedPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.TripleDes.cbcDecChainedPostOut_local _ vs mm m₁ m₂ r hl) cbcDecryptFrameSat

theorem cfb_implies :
    (wideC cfbPost).Implies (Proof.TripleDes.fbScratchContract Arm.abi 128 Proof.TripleDes.cfbDecPost 0) where
  pre s h := by
    sig_pre [Proof.TripleDes.fbScratchContract, Proof.TripleDes.fbScratchSig, Spec.TripleDes.ofbSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    rcases h with ⟨sp, rd, wr, ki, kd, ks, id, ivs, ia, ds, da, sa, fk, fi, fd, fb⟩
    rw [Nat.mul_comm] at wr kd id ds da fd
    exact ⟨sp, rd, wr, ki, kd, ks, id, ivs, ia, ds, da, sa, fk, fi, fd, fb⟩
  post s s' _ h := by
    sig_post [Proof.TripleDes.fbScratchContract, Proof.TripleDes.fbScratchSig, Proof.TripleDes.cfbDecPost,
      Spec.TripleDes.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    rw [Proof.TripleDes.cbcBlocksAt_eq, Proof.TripleDes.cbcBlocksAt_eq]
    change cfbPost s s' at h
    unfold cfbPost at h
    exact h
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.TripleDes.fbScratchContract, Proof.TripleDes.fbScratchSig, Spec.TripleDes.ofbSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h
  sat := by
    sig_implies_sat [Proof.TripleDes.fbScratchContract, Proof.TripleDes.fbScratchSig, Spec.TripleDes.ofbSig,
      Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, State.addr]
      [wideSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using wideSat

theorem cfbDecrypt_verified :
    Verified Arm.target cfbDecrypt (Proof.TripleDes.fbScratchContract Arm.abi 128 Proof.TripleDes.cfbDecPost 0) :=
  Verified.of_correct cfb_ok cfb_ct cfb_implies

theorem cfbDecryptFrameSat : ∃ s, (Spec.TripleDes.cfbDecryptContract Arm.abi 1040).pre s := by
  implies_sat [Spec.TripleDes.cfbDecryptContract, Spec.TripleDes.cfbSig, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val, Arm.State.addr] [wideFrameSat, wideSat] using wideFrameSat

/-- `cfbDecrypt`, with its working space on the stack (zeroed on return). -/
theorem cfbDecrypt_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 1040 0 cfbDecrypt)
      (Spec.TripleDes.cfbDecryptContract Arm.abi 1040) :=
  Arm.Verified.stackScratch (sig := Spec.TripleDes.cfbSig) (nm := "scratch") (e := .u64) (n := 128)
    (post := Proof.TripleDes.cfbDecPost Arm.abi.ptrBits) (wa := true) (stack := 0) (m := 0) (bytes := 1040)
    cfbDecrypt_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.TripleDes.cfbDecPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.TripleDes.cfbDecPostOut_local _ vs mm m₁ m₂ r hl) cfbDecryptFrameSat

end VG.Proof.TripleDes.Arm.Bitsliced

end

/-!
# Triple DES-CBC on ARMv7 meets its contracts

`cbcEncryptChained_verified`: the generic CBC encryption one block at a
time, which returns the chaining value in the IV
(`Impl/Modes/Arm/CbcChained.lean`), over Triple DES's ECB encryption
(`Proof.Modes.Arm.seq_verified` with `ecbSpec`) meets the chained contract
with a scratch buffer, as OFB and CFB do (`FbVerified.lean`), whose IV is
also read and written; `cbcEncryptChained_framed` keeps the buffer on the
stack, which the function's cleanup zeroes. Decryption is `Bitsliced/WideVerified.lean`'s.
-/

@[expose] public section

namespace VG.Proof.TripleDes.Arm

open VG VG.Arm VG.Impl.TripleDes.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm

/-- A state satisfying the precondition with the scratch buffer (one block,
or `len` bytes, at `0x3000`), the IV read and written. -/
def cbcSat (len : Nat) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x2000 | .r2 => 0x3000 | .r3 => 1 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x1000, 384⟩, ⟨0x8000, 4⟩]
  wr := [⟨0x2000, 8⟩, ⟨0x3000, len⟩, ⟨0, 56⟩]

/-- A state satisfying the functions' precondition. -/
def cbcFrameSat (len : Nat) : State := { cbcSat len with rd := [⟨0x1000, 384⟩], wr := [⟨0x2000, 8⟩, ⟨0x3000, len⟩] }

theorem cbcEncryptChainedTaint : SeqTaint (ecbCore .encrypt) cbcEncChained :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cbcEncryptChained_implies : (seqArm (ecbCore .encrypt) (ecbSpec .encrypt) cbcEncChained).Implies
    (Proof.TripleDes.cbcEncChainedScratchContract Arm.abi 7 1024) where
  pre s h := seqArm_pre_rw rfl (len := (· * 8)) (fun n => rfl) (by
    sig_pre [Proof.TripleDes.cbcEncChainedScratchContract, Proof.TripleDes.cbcChainedScratchSig, Spec.TripleDes.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Proof.TripleDes.cbcEncChainedScratchContract, Proof.TripleDes.cbcChainedScratchSig, Proof.TripleDes.cbcEncChainedPost, Spec.TripleDes.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cbcEncChained_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := ecbCore .encrypt) rfl s
    simp only [e1, e2, e3] at e
    rw [show (ecbCore .encrypt).bs = 8 from rfl] at e
    simp only [ecbSpec, dirCipher, State.addr, blocksOf_eq] at e
    exact e
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.TripleDes.cbcEncChainedScratchContract, Proof.TripleDes.cbcChainedScratchSig, Spec.TripleDes.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pub rfl h
  sat := by
    sig_implies_sat [Proof.TripleDes.cbcEncChainedScratchContract, Proof.TripleDes.cbcChainedScratchSig, Spec.TripleDes.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] [cbcSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using cbcSat 8

theorem cbcEncryptChained_verified : Verified Arm.target cbcEncryptChained (Proof.TripleDes.cbcEncChainedScratchContract Arm.abi 7 1024) :=
  seq_verified (ecbSpec .encrypt) (cbcEncChained_ok _) cbcEncryptChainedTaint cbcEncryptChained_implies

theorem cbcEncryptChainedFrameSat : ∃ s, (Spec.TripleDes.cbcEncryptChainedContract Arm.abi 1088).pre s := by
  implies_sat [Spec.TripleDes.cbcEncryptChainedContract, Spec.TripleDes.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [cbcFrameSat, cbcSat] using cbcFrameSat 8

/-- `cbcEncryptChained`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cbcEncryptChained_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 cbcEncryptChained) (Spec.TripleDes.cbcEncryptChainedContract Arm.abi 1088) :=
  Arm.Verified.stackScratch (sig := Spec.TripleDes.cbcChainedSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.TripleDes.cbcEncChainedPost Arm.abi.ptrBits) (wa := true) (stack := 1024) (m := 0) (bytes := 64)
    cbcEncryptChained_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.TripleDes.cbcEncChainedPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.TripleDes.cbcEncChainedPostOut_local _ vs mm m₁ m₂ r hl) cbcEncryptChainedFrameSat

end VG.Proof.TripleDes.Arm

end

/-!
# Triple DES-CFB64 and Triple DES-OFB of a message's last piece on ARMv7 meet their contracts

The generic CFB and OFB over a message's last piece (`Proof.Modes.Arm.seqFinal_verified`)
over Triple DES's ECB function (`ecbSpec .encrypt`) meet the contracts with a scratch
buffer of 7 words, as the whole-block functions do (`FbVerified.lean`), with
the specification's results (`Proof.Modes.Arm.cfbEncFinal_post`, …,
`Proof.Modes.Arm.ofbFinal_post`); the
`_framed` theorems keep the buffer on the stack, 64 bytes more, which the
functions' cleanup zeroes.
-/

@[expose] public section

namespace VG.Proof.TripleDes.Arm

open VG VG.Arm VG.Impl.TripleDes.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm

/-- Triple DES's cipher of the schedule at `k`. -/
abbrev ciphAt (m : Mem) (k : Addr) : Spec.Cbc.Cipher := Spec.TripleDes.cipher (Spec.TripleDes.scheduleAt m k)

/-- The final functions' signature. -/
abbrev finalSig : Sig := Proof.Modes.finalSig "schedule" .u8 384 8

theorem ciphAt_congr {m₁ m₂ : Mem} {k : Addr}
    (h : ∀ i < 384 * Elem.size .u8, m₂ (k + BitVec.ofNat 64 i) = m₁ (k + BitVec.ofNat 64 i)) :
    ciphAt m₂ k = ciphAt m₁ k := by
  simp only [ciphAt, Proof.TripleDes.scheduleAt_copy h]

theorem cfbEncryptFinalTaint : FinalTaint (ecbCore .encrypt) cfbEnc :=
  ⟨cfbEncryptTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, cfbEncryptTaint.epi⟩

theorem cfbEncryptFinal_implies : (seqFinalArm (ecbCore .encrypt) (ecbSpec .encrypt) cfbEnc).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.encFinalPost ciphAt 8 Arm.abi.ptrBits) true 1024) where
  pre s h := seqArm_pre_rw (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.encFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbEncFinal_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := (ecbCore .encrypt)) rfl s
    simp only [show (ecbCore .encrypt).bs = 8 from rfl, e1, e2, e3] at e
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
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.encFinalPost ciphAt 8 Arm.abi.ptrBits) true 1024) :=
  seqFinal_verified (ecbSpec .encrypt) (cfbEnc_finalOk _ (by decide) (by decide) (by decide)) cfbEncryptFinalTaint
    cfbEncryptFinal_implies

theorem cfbDecryptFinalTaint : FinalTaint (ecbCore .encrypt) cfbDecF :=
  ⟨cfbEncryptTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cfbDecryptFinal_implies : (seqFinalArm (ecbCore .encrypt) (ecbSpec .encrypt) cfbDecF).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.decFinalPost ciphAt 8 Arm.abi.ptrBits) true 1024) where
  pre s h := seqArm_pre_rw (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.decFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbDecFinal_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := (ecbCore .encrypt)) rfl s
    simp only [show (ecbCore .encrypt).bs = 8 from rfl, e1, e2, e3] at e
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
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.decFinalPost ciphAt 8 Arm.abi.ptrBits) true 1024) :=
  seqFinal_verified (ecbSpec .encrypt) (cfbDecF_finalOk _ (by decide) (by decide) (by decide)) cfbDecryptFinalTaint
    cfbDecryptFinal_implies

theorem cfbEncryptFinalFrameSat : ∃ s, (Spec.TripleDes.cfbEncryptFinalContract Arm.abi 1088).pre s := by
  implies_sat [Spec.TripleDes.cfbEncryptFinalContract, Spec.TripleDes.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `cfbEncryptFinal`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cfbEncryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 cfbEncryptFinal)
      (Spec.TripleDes.cfbEncryptFinalContract Arm.abi 1088) :=
  Arm.Verified.stackScratch (sig := Spec.TripleDes.cfbFinalSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Modes.encFinalPost ciphAt 8 Arm.abi.ptrBits) (wa := true) (stack := 1024) (m := 0) (bytes := 64)
    cfbEncryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.encFinalPostIn_local _ ciphAt_congr)
    (fun vs mm m₁ m₂ r hl _ => Proof.Modes.encFinalPost_local _ vs mm m₁ m₂ r hl) cfbEncryptFinalFrameSat

theorem cfbDecryptFinalFrameSat : ∃ s, (Spec.TripleDes.cfbDecryptFinalContract Arm.abi 1088).pre s := by
  implies_sat [Spec.TripleDes.cfbDecryptFinalContract, Spec.TripleDes.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `cfbDecryptFinal`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cfbDecryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 cfbDecryptFinal)
      (Spec.TripleDes.cfbDecryptFinalContract Arm.abi 1088) :=
  Arm.Verified.stackScratch (sig := Spec.TripleDes.cfbFinalSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Modes.decFinalPost ciphAt 8 Arm.abi.ptrBits) (wa := true) (stack := 1024) (m := 0) (bytes := 64)
    cfbDecryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.decFinalPostIn_local _ ciphAt_congr)
    (fun vs mm m₁ m₂ r hl _ => Proof.Modes.decFinalPost_local _ vs mm m₁ m₂ r hl) cfbDecryptFinalFrameSat

/-! ## OFB of a message's last piece -/

theorem ofbFinalTaint : FinalTaint (ecbCore .encrypt) VG.Impl.Modes.Arm.ofb :=
  ⟨ofbTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ofbTaint.epi⟩

theorem ofbFinal_implies : (seqFinalArm (ecbCore .encrypt) (ecbSpec .encrypt) VG.Impl.Modes.Arm.ofb).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.ofbFinalPost ciphAt 8 Arm.abi.ptrBits) true 1024) where
  pre s h := seqArm_pre_rw (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.ofbFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := ofbFinal_post h fun b => by
      show _ = 8
      simp [ecbSpec, dirCipher, Spec.TripleDes.cipher]
    obtain ⟨e1, e2, e3, -, -⟩ := args_plain (c := (ecbCore .encrypt)) rfl s
    simp only [show (ecbCore .encrypt).bs = 8 from rfl, e1, e2, e3] at e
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
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 7 (Curry.const (fun _ => True) _)
      (Proof.Modes.ofbFinalPost ciphAt 8 Arm.abi.ptrBits) true 1024) :=
  seqFinal_verified (ecbSpec .encrypt) (ofb_finalOk _ (by decide) (by decide) (by decide)) ofbFinalTaint
    ofbFinal_implies

theorem ofbFinalFrameSat : ∃ s, (Spec.TripleDes.ofbFinalContract Arm.abi 1088).pre s := by
  implies_sat [Spec.TripleDes.ofbFinalContract, Spec.TripleDes.ofbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `ofbFinal`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem ofbFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 64 0 ofbFinal)
      (Spec.TripleDes.ofbFinalContract Arm.abi 1088) :=
  Arm.Verified.stackScratch (sig := Spec.TripleDes.ofbFinalSig) (nm := "scratch") (e := .u64) (n := 7)
    (post := Proof.Modes.ofbFinalPost ciphAt 8 Arm.abi.ptrBits) (wa := true) (stack := 1024) (m := 0) (bytes := 64)
    ofbFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.ofbFinalPostIn_local _ ciphAt_congr)
    (fun vs mm m₁ m₂ r hl _ => Proof.Modes.ofbFinalPost_local _ vs mm m₁ m₂ r hl) ofbFinalFrameSat

end VG.Proof.TripleDes.Arm

end

/-!
# Triple DES on ARMv7, without secret residue

Every public function of Triple DES on ARMv7 keeps its working space in a
frame, left as it is: key expansion's 512 bytes (`withRegScratch`), the
batched CBC and CFB64 decryption's 1040, and the modes one block at a time
64 bytes of their own (`withStackScratch`) around the 1024 of the ECB core
they call (`Impl.TripleDes.Arm.ecbCore`, `ModeCore.lean`); the ECB functions
call the core in a frame of 8 bytes (`Core.wrap`), within 1040. None makes
an indirect call, and their postconditions read the memory on return only
within their buffers (`Arm.Scrub.PostOut`, from the lemmas of
`Proof/TripleDes/Scratch.lean`, `CbcScratch.lean`, `FbScratch.lean` and
`Proof/Modes/CfbFinalScratch.lean` that x86-64 uses too). Each is emitted
followed by `scrubAll` (`Impl.TripleDes.Arm.Fn`), which zeroes the stack its
contract reserves in a loop and sets the registers a callee may change, but
the result, and the flags to constants. `Fn` below states that each returns
without secret residue (`Arm.Scrub.verifiedScrubbedAll`, given that its
frames are within that stack: `CodeOk`), which is what its registration
binds.
-/

@[expose] public section

namespace VG.Proof.TripleDes.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Proof.Modes.Arm

/-! ## The postconditions -/

theorem expandKeyOut : PostOut (Spec.TripleDes.expandKeyContract Arm.abi 512) (Spec.TripleDes.expandKeySig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.expandKeyPostOut_local _)

theorem cbcEncryptOut :
    PostOut (Spec.TripleDes.cbcEncryptChainedContract Arm.abi 1088) (Spec.TripleDes.cbcChainedSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.cbcEncChainedPostOut_local _)

theorem cbcDecryptOut :
    PostOut (Spec.TripleDes.cbcDecryptChainedContract Arm.abi 1040) (Spec.TripleDes.cbcChainedSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.cbcDecChainedPostOut_local _)

theorem cfbEncryptOut : PostOut (Spec.TripleDes.cfbEncryptContract Arm.abi 1088) (Spec.TripleDes.cfbSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.cfbEncPostOut_local _)

theorem cfbDecryptOut : PostOut (Spec.TripleDes.cfbDecryptContract Arm.abi 1040) (Spec.TripleDes.cfbSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.cfbDecPostOut_local _)

theorem cfbEncryptFinalOut :
    PostOut (Spec.TripleDes.cfbEncryptFinalContract Arm.abi 1088) (Spec.TripleDes.cfbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.encFinalPost_local _)

theorem cfbDecryptFinalOut :
    PostOut (Spec.TripleDes.cfbDecryptFinalContract Arm.abi 1088) (Spec.TripleDes.cfbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.decFinalPost_local _)

theorem cfb8EncryptOut : PostOut (Spec.TripleDes.cfb8EncryptContract Arm.abi 1088) (Spec.TripleDes.cfb8Sig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.cfb8EncPostOut_local _)

theorem cfb8DecryptOut : PostOut (Spec.TripleDes.cfb8DecryptContract Arm.abi 1088) (Spec.TripleDes.cfb8Sig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.cfb8DecPostOut_local _)

theorem ofbOut : PostOut (Spec.TripleDes.ofbContract Arm.abi 1088) (Spec.TripleDes.ofbSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.TripleDes.ofbPostOut_local _)

theorem ofbFinalOut : PostOut (Spec.TripleDes.ofbFinalContract Arm.abi 1088) (Spec.TripleDes.ofbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.ofbFinalPost_local _)

/-! ## The stack the functions zeroed in a loop use (`scrubAll`, `Arm.Scrub.CodeOk`) -/

theorem expandKey_code :
    CodeOk (Impl.StackScratch.Arm.withRegScratch 512 .r3 Impl.TripleDes.Arm.Key.expandKey) 512 := by
  lit_decide

theorem cbcDecrypt_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 1040 0 Impl.TripleDes.Arm.Wide.cbcDecrypt) 1040 := by
  lit_decide

theorem cfbDecrypt_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 1040 0 Impl.TripleDes.Arm.Wide.cfbDecrypt) 1040 := by
  lit_decide

private theorem stackScratch_code {b m n : Nat} {c : Prog isa} (h : CodeOk c n) :
    CodeOk (Impl.StackScratch.Arm.withStackScratch b m c) (n + b) :=
  CodeOk.alloc (CodeOk.seq ((CodeOk.block _).mono (Nat.zero_le _)) h)

private theorem core_code :
    armStack (Impl.TripleDes.Arm.ecbCore .encrypt).code + callExtraArm (Impl.TripleDes.Arm.ecbCore .encrypt)
      ≤ 1024 ∧ calleeOk (Impl.TripleDes.Arm.ecbCore .encrypt).code = true :=
  ⟨by rw [show callExtraArm (Impl.TripleDes.Arm.ecbCore .encrypt) = 0 from rfl, Nat.add_zero]; exact ecb_stack _,
    by lit_decide⟩

theorem cbcEncrypt_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cbcEncryptChained) 1088 :=
  stackScratch_code (seq_scrubArm core_code _)
theorem cfbEncrypt_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfbEncrypt) 1088 :=
  stackScratch_code (seq_scrubArm core_code _)
theorem cfb8Encrypt_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfb8Encrypt) 1088 :=
  stackScratch_code (seq_scrubArm core_code _)
theorem cfb8Decrypt_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfb8Decrypt) 1088 :=
  stackScratch_code (seq_scrubArm core_code _)
theorem ofb_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.ofb) 1088 :=
  stackScratch_code (seq_scrubArm core_code _)
theorem cfbEncryptFinal_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfbEncryptFinal) 1088 :=
  stackScratch_code (seqFinal_scrubArm core_code _)
theorem cfbDecryptFinal_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfbDecryptFinal) 1088 :=
  stackScratch_code (seqFinal_scrubArm core_code _)
theorem ofbFinal_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.ofbFinal) 1088 :=
  stackScratch_code (seqFinal_scrubArm core_code _)

end VG.Proof.TripleDes.Arm.Scrub

namespace VG.Proof.TripleDes.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Proof.Modes.Arm VG.Arm.Rec

/-- `vg_triple_des_expand_key`. -/
theorem expandKey :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.expandKey (Spec.TripleDes.expandKeyContract Arm.abi 512) 0 :=
  verifiedScrubbedAll (api := Spec.TripleDes.expandKeyApi)
    { code := Impl.StackScratch.Arm.withRegScratch 512 .r3 Impl.TripleDes.Arm.Key.expandKey
      verified := Proof.TripleDes.Arm.expandKey_framed }
    Scrub.expandKeyOut
    (scrubSideF_of Scrub.expandKey_code (by decide) _)

/-- `vg_triple_des_cbc_encrypt_chained`. -/
theorem cbcEncrypt :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cbcEncrypt (Spec.TripleDes.cbcEncryptChainedContract Arm.abi (1088 + 8)) 0 :=
  framedAll (api := Spec.TripleDes.cbcEncryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cbcEncryptChained
      verified := Proof.TripleDes.Arm.cbcEncryptChained_framed }
    Scrub.cbcEncryptOut
    (scrubSideF_of Scrub.cbcEncrypt_code (by decide) _) cbcEncryptChained_local

/-- `vg_triple_des_cbc_decrypt_chained`. -/
theorem cbcDecrypt :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cbcDecrypt (Spec.TripleDes.cbcDecryptChainedContract Arm.abi (1040 + 8)) 0 :=
  framedAll (api := Spec.TripleDes.cbcDecryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 1040 0 Impl.TripleDes.Arm.Wide.cbcDecrypt
      verified := Proof.TripleDes.Arm.Bitsliced.cbcDecrypt_framed }
    Scrub.cbcDecryptOut
    (scrubSideF_of Scrub.cbcDecrypt_code (by decide) _) cbcDecryptChained_local

/-- `vg_triple_des_cfb64_encrypt`. -/
theorem cfbEncrypt :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cfbEncrypt (Spec.TripleDes.cfbEncryptContract Arm.abi (1088 + 8)) 0 :=
  framedAll (api := Spec.TripleDes.cfbEncryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfbEncrypt
      verified := Proof.TripleDes.Arm.cfbEncrypt_framed }
    Scrub.cfbEncryptOut
    (scrubSideF_of Scrub.cfbEncrypt_code (by decide) _) cfbEncrypt_local

/-- `vg_triple_des_cfb64_decrypt`. -/
theorem cfbDecrypt :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cfbDecrypt (Spec.TripleDes.cfbDecryptContract Arm.abi (1040 + 8)) 0 :=
  framedAll (api := Spec.TripleDes.cfbDecryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 1040 0 Impl.TripleDes.Arm.Wide.cfbDecrypt
      verified := Proof.TripleDes.Arm.Bitsliced.cfbDecrypt_framed }
    Scrub.cfbDecryptOut
    (scrubSideF_of Scrub.cfbDecrypt_code (by decide) _) cfbDecrypt_local

/-- `vg_triple_des_cfb64_encrypt_final`. -/
theorem cfbEncryptFinal :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cfbEncryptFinal (Spec.TripleDes.cfbEncryptFinalContract Arm.abi (1088 + 8)) 0 :=
  framedAll (api := Spec.TripleDes.cfbEncryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfbEncryptFinal
      verified := Proof.TripleDes.Arm.cfbEncryptFinal_framed }
    Scrub.cfbEncryptFinalOut
    (scrubSideF_of Scrub.cfbEncryptFinal_code (by decide) _) cfbEncryptFinal_local

/-- `vg_triple_des_cfb64_decrypt_final`. -/
theorem cfbDecryptFinal :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cfbDecryptFinal (Spec.TripleDes.cfbDecryptFinalContract Arm.abi (1088 + 8)) 0 :=
  framedAll (api := Spec.TripleDes.cfbDecryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfbDecryptFinal
      verified := Proof.TripleDes.Arm.cfbDecryptFinal_framed }
    Scrub.cfbDecryptFinalOut
    (scrubSideF_of Scrub.cfbDecryptFinal_code (by decide) _) cfbDecryptFinal_local

/-- `vg_triple_des_cfb8_encrypt`. -/
theorem cfb8Encrypt :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cfb8Encrypt (Spec.TripleDes.cfb8EncryptContract Arm.abi (1088 + 8)) 0 :=
  framedAll (api := Spec.TripleDes.cfb8EncryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfb8Encrypt
      verified := Proof.TripleDes.Arm.cfb8Encrypt_framed }
    Scrub.cfb8EncryptOut
    (scrubSideF_of Scrub.cfb8Encrypt_code (by decide) _) cfb8Encrypt_local

/-- `vg_triple_des_cfb8_decrypt`. -/
theorem cfb8Decrypt :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cfb8Decrypt (Spec.TripleDes.cfb8DecryptContract Arm.abi (1088 + 8)) 0 :=
  framedAll (api := Spec.TripleDes.cfb8DecryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfb8Decrypt
      verified := Proof.TripleDes.Arm.cfb8Decrypt_framed }
    Scrub.cfb8DecryptOut
    (scrubSideF_of Scrub.cfb8Decrypt_code (by decide) _) cfb8Decrypt_local

/-- `vg_triple_des_ofb`. -/
theorem ofb : VerifiedScrubbed target Impl.TripleDes.Arm.Fn.ofb (Spec.TripleDes.ofbContract Arm.abi (1088 + 8)) 0 :=
  framedAll (api := Spec.TripleDes.ofbApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.ofb
      verified := Proof.TripleDes.Arm.ofb_framed }
    Scrub.ofbOut
    (scrubSideF_of Scrub.ofb_code (by decide) _) ofb_local

/-- `vg_triple_des_ofb_final`. -/
theorem ofbFinal :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.ofbFinal (Spec.TripleDes.ofbFinalContract Arm.abi (1088 + 8)) 0 :=
  framedAll (api := Spec.TripleDes.ofbFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.ofbFinal
      verified := Proof.TripleDes.Arm.ofbFinal_framed }
    Scrub.ofbFinalOut
    (scrubSideF_of Scrub.ofbFinal_code (by decide) _) ofbFinal_local

end VG.Proof.TripleDes.Arm.Fn
