module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.Cast5.Arm.FbFinal
public import VerifiedGarbage.Impl.Cast5.Arm.Fn
public import VerifiedGarbage.Impl.Cast5.Arm.Modes
public import VerifiedGarbage.Proof.Cast5.Arm.EcbVerified
public import VerifiedGarbage.Proof.Cast5.Arm.KeyVerified
public import VerifiedGarbage.Proof.Cast5.CfbFinal
public import VerifiedGarbage.Proof.Cast5.ModeCipher
public import VerifiedGarbage.Proof.Cast5.ModeScratch
public import VerifiedGarbage.Proof.Cast5.Rounds
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Modes.Arm.Cbc
public import VerifiedGarbage.Proof.Modes.Arm.Core
public import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
public import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
public import VerifiedGarbage.Proof.Modes.Arm.WrapS
public import VerifiedGarbage.Spec.Cast5.Cbc
public import VerifiedGarbage.Spec.Cast5.Cfb
public import VerifiedGarbage.Spec.Cast5.CfbFinal
public import VerifiedGarbage.Spec.Cast5.Contract
public import VerifiedGarbage.Spec.Cast5.Ofb
public import VerifiedGarbage.Spec.Cast5.OfbFinal
import Batteries.Logic
import VerifiedGarbage.Proof.Aes.Blocks
import VerifiedGarbage.Proof.Aes.ScrubLocal
import VerifiedGarbage.Proof.AesCtr.Ctr32
import VerifiedGarbage.Proof.AesCtr.Spec
import VerifiedGarbage.Proof.Cast5.Arm.Lit
import VerifiedGarbage.Proof.Cast5.ScrubLocal
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Cmac.Mem
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.CmacAes.Arm.Words
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.Lit
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Arm.StackScratchWipe
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Modes.Addr
import VerifiedGarbage.Proof.Modes.Arm.CbcChained
import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
import VerifiedGarbage.Proof.Modes.Arm.Ops
import VerifiedGarbage.Proof.Sha256.Stream
import VerifiedGarbage.Spec.Ctr.Contract
meta import Batteries.Logic
meta import VerifiedGarbage.Impl.Cast5.Arm.FbFinal
meta import VerifiedGarbage.Impl.Cast5.Arm.Fn
meta import VerifiedGarbage.Impl.Cast5.Arm.Modes
meta import VerifiedGarbage.Impl.StackScratch.Arm
meta import VerifiedGarbage.Proof.Aes.Blocks
meta import VerifiedGarbage.Proof.Aes.ScrubLocal
meta import VerifiedGarbage.Proof.AesCtr.Ctr32
meta import VerifiedGarbage.Proof.AesCtr.Spec
meta import VerifiedGarbage.Proof.Cast5.Arm.EcbVerified
meta import VerifiedGarbage.Proof.Cast5.Arm.KeyVerified
meta import VerifiedGarbage.Proof.Cast5.Arm.Lit
meta import VerifiedGarbage.Proof.Cast5.CfbFinal
meta import VerifiedGarbage.Proof.Cast5.ModeCipher
meta import VerifiedGarbage.Proof.Cast5.ModeScratch
meta import VerifiedGarbage.Proof.Cast5.Rounds
meta import VerifiedGarbage.Proof.Cast5.ScrubLocal
meta import VerifiedGarbage.Proof.Cast5.Table
meta import VerifiedGarbage.Proof.Cmac.Frame
meta import VerifiedGarbage.Proof.Cmac.Mem
meta import VerifiedGarbage.Proof.Cmac.Spec
meta import VerifiedGarbage.Proof.CmacAes.Arm.Words
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.RelCT
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratchWipe
meta import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Modes.Addr
meta import VerifiedGarbage.Proof.Modes.Arm.Cbc
meta import VerifiedGarbage.Proof.Modes.Arm.CbcChained
meta import VerifiedGarbage.Proof.Modes.Arm.Core
meta import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
meta import VerifiedGarbage.Proof.Modes.Arm.Ops
meta import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
meta import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
meta import VerifiedGarbage.Proof.Modes.Arm.WrapS
meta import VerifiedGarbage.Proof.Sha256.Stream
meta import VerifiedGarbage.Spec.Cast5.Cbc
meta import VerifiedGarbage.Spec.Cast5.Cfb
meta import VerifiedGarbage.Spec.Cast5.CfbFinal
meta import VerifiedGarbage.Spec.Cast5.Contract
meta import VerifiedGarbage.Spec.Cast5.Ofb
meta import VerifiedGarbage.Spec.Cast5.OfbFinal
meta import VerifiedGarbage.Spec.Ctr.Contract

/-! ### `Cast5.Arm.ModeCore`, which only this module used -/

section

/-!
# CAST5's ECB functions as the ARMv7 modes' core

`ecbSpec up`: `vg_cast5_ecb_encrypt` (`up`) or `vg_cast5_ecb_decrypt`, which
take their working space as a stack argument, meet what the modes need of a
core (`Proof.Modes.Arm.CoreSpec`) from their shared contract, with the
cipher `Proof.Cast5.dirCipher up` under the subkeys at `r0` and the number
of rounds in `r1`. They use no stack of their own: the 8 bytes of the push
of their stack argument. They read the table `VG_CAST5_S1234` (`consts`).
-/

@[expose] public section

namespace VG.Proof.Cast5.Arm

open VG VG.Arm VG.Impl.Cast5.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm
open VG.Proof.Modes (blocksOf)
open VG.Impl.Cast5 (s1234Sym s1234 ecbConsts)

/-- The direction of `up`. -/
def upDir (up : Bool) : Spec.Cast5.Direction := if up then .encrypt else .decrypt

theorem ecb_verified (up : Bool) :
    Verified target (ecb up) (Proof.Cast5.ecbRoundsContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) (upDir up)) := by
  cases up
  · exact ecbDecrypt_verified
  · exact ecbEncrypt_verified

theorem blocksOf_eq (m : Mem) (p : Addr) (n : Nat) :
    blocksOf 8 m p n = (Spec.Cast5.blocksAt m p n).map Vector.toList := by
  simp only [VG.Proof.Modes.blocksOf, Spec.Cast5.blocksAt, List.map_map]
  exact List.map_congr_left fun i _ => Proof.Cast5.bytesAt_eq _ _

theorem dirCipher_toList (up : Bool) (k : Spec.Cast5.Schedule) (n : Nat) (v : Spec.Cast5.Block) :
    Proof.Cast5.dirCipher up k n v.toList =
      ((match upDir up with
        | .encrypt => Spec.Cast5.encryptBlock k n | .decrypt => Spec.Cast5.decryptBlock k n) v).toList := by
  have e : (Vector.ofFn fun i : Fin 8 => v.toList.getD i.val 0) = v := by ext i hi; simp
  cases up <;> simp only [Proof.Cast5.dirCipher, upDir, Spec.Cast5.cipher, Spec.Cast5.invCipher, e,
    Bool.false_eq_true, ↓reduceIte]

theorem ecb_stack (up : Bool) : VG.Arm.FrameStack.armStack (ecbCore up).code + 8 ≤ 8 := by
  cases up <;> decide +kernel

theorem dReg_eq (up : Bool) : (ecbCore up).dReg = .r2 := rfl
theorem nReg_eq (up : Bool) : (ecbCore up).nReg = .r3 := rfl

/-- CAST5's ECB function of `up`, as the modes' core. -/
def ecbSpec (up : Bool) : CoreSpec (ecbCore up) where
  keyLen := 128
  stack := 8
  rok R := R.toNat = 12 ∨ R.toNat = 16
  consts := ecbConsts
  ciphAt m K R := Proof.Cast5.dirCipher up (Spec.Cast5.scheduleAt m K) R.toNat
  contract := Proof.Cast5.ecbRoundsContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) (upDir up)
  correct := (ecb_verified up).1
  ct := (ecb_verified up).2.1
  depth := by have := ecb_stack up; omega_using [this]
  pre_of h := absurd h (by cases up <;> decide)
  post_of h := absurd h (by cases up <;> decide)
  pub_of h := absurd h (by cases up <;> decide)
  ciphAt_congr h := congrArg (Proof.Cast5.dirCipher up · _) (Proof.Cast5.scheduleAt_congr h)
  ciphAt_R h := by simp [ecbCore] at h
  cipher_len _ _ _ b _ := Proof.Cast5.dirCipher_length up _ _ b
  bw_pos := by cases up <;> decide
  bw_le := by cases up <;> decide
  bs_enc := by cases up <;> decide
  consts_plain h := absurd h (by cases up <;> decide)
  pre_ofS _ s h := by
    obtain ⟨_, spF, rd, wr, kd, ks, ds, da, sa, -, -, -, -, fK, fD, fS, rr, held, tabs, tAl⟩ := h
    have rr := rr rfl
    have hl : s.rd.length = 3 := by rw [rd]; rfl
    refine pre_consts.mpr ⟨?_, ?_, held, fun t ht => ⟨(tabs t ht).1, (tabs t ht).2.1, fun r hr => ?_⟩, tAl⟩
    · have rd' : (stripConsts ecbConsts s).rd = [⟨State.addr (s.gpr .r0), 128⟩, ⟨stackArgAddr s 0, 4⟩] := by
        simp only [stripConsts, State.withRegions_rd, hl]; rw [rd]; rfl
      sig_pre [Proof.Cast5.ecbRoundsContract, Spec.Cast5.ecbSig, Spec.Cast5.ecbPre, Arm.abi, Arm.argRegs,
        Arm.reduceClassify, Arm.Loc.val]
      exact ⟨spF, rd', wr, kd, ks, ds, da, sa, fK, fD, fS, rr⟩
    · rw [hl, rd]; rfl
    · exact absurd hr (by simp [Arm.abi, stackBelow])
  post_ofS _ s s' hp h := by
    have rr := hp.rr rfl
    have h := post_consts.mp h
    sig_post [Proof.Cast5.ecbRoundsContract, Spec.Cast5.ecbSig, Proof.Cast5.ecbRoundsPost, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val] at h
    show blocksOf 8 _ _ _ = (blocksOf 8 _ _ _).map _
    rw [dReg_eq, nReg_eq]
    simp only [State.addr]
    rw [blocksOf_eq, blocksOf_eq, h, Spec.Cast5.ecb.eq_def, List.map_map, List.map_map]
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp, dirCipher_toList]
    rfl
  pub_ofS _ s₁ s₂ h0 h1 h2 h3 h4 h5 h6 := by
    refine pub_consts.mpr ⟨?_, fun x hx => symAddr_eq_iff.mpr (h6 x hx)⟩
    sig_pub [Proof.Cast5.ecbRoundsContract, Spec.Cast5.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    exact ⟨h0, h1, h2, h3, h4 rfl, h5⟩
  depthS _ := ecb_stack up
  cs_enc _ := by cases up <;> decide

end VG.Proof.Cast5.Arm

end

end

/-!
# CAST5-CBC, CAST5-OFB and CAST5-CFB64 on ARMv7 meet their contracts

The generic modes one block at a time over CAST5's ECB functions
(`Proof.Modes.Arm.seq_verified` with `ecbSpec`, a core taking the number of
rounds and its working space as a stack argument) meet the contracts with a
scratch buffer of 39 words (`Proof.Cast5.modeScratchContract`): the modes'
72 bytes, then the 256 bytes the ECB function works in. The ECB functions use
no stack of their own, so the modes need only the 8 bytes their push of that
working space takes. The `_framed` theorems keep the buffer on the stack,
which the functions' cleanup (`scrubAll`) zeroes: 328 bytes more. The contracts are under
`Arm.abi.withConsts ecbConsts`: the ECB functions read the table
`VG_CAST5_S1234`, which the modes hold apart from what they write
(`tabsOk_of`).
-/

@[expose] public section

namespace VG.Proof.Cast5.Arm

open VG VG.Arm VG.Impl.Cast5.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm
open VG.Impl.Cast5 (s1234Sym s1234 ecbConsts)

theorem blocksOf_eq' (m : Mem) (p : Addr) (n : Nat) :
    VG.Proof.Modes.blocksOf 8 m p n = Spec.Cast5.cbcBlocksAt m p n :=
  (Proof.Cast5.cbcBlocksAt_eq m p n).symm

/-- A state satisfying the precondition with the scratch buffer (no
blocks): the subkeys at `0x1000`, 12 rounds, the IV at `0x2000`, the data at
`0x3000`, and `n` and the scratch buffer's address `0` (the stack
arguments, in memory that is zero); the IV read (`ivW = false`) or read and
written. -/
def modeSat (ivW : Bool) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 12 | .r2 => 0x2000 | .r3 => 0x3000 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := if ivW then [⟨0x1000, 128⟩, ⟨0x8000, 8⟩] else [⟨0x1000, 128⟩, ⟨0x2000, 8⟩, ⟨0x8000, 8⟩]
  wr := if ivW then [⟨0x2000, 8⟩, ⟨0x3000, 0⟩, ⟨0, 312⟩] else [⟨0x3000, 0⟩, ⟨0, 312⟩]

/-- A state satisfying the functions' precondition (no blocks). -/
def frameSat (ivW : Bool) : State :=
  { modeSat ivW with
    rd := if ivW then [⟨0x1000, 128⟩, ⟨0x8000, 4⟩] else [⟨0x1000, 128⟩, ⟨0x2000, 8⟩, ⟨0x8000, 4⟩]
    wr := if ivW then [⟨0x2000, 8⟩, ⟨0x3000, 0⟩] else [⟨0x3000, 0⟩] }

/-- What the contract says of the table, as the modes need it. -/
theorem tabsOk_of {s : State} {st : Nat} (h : ConstsOk ecbConsts st s) (hst : 0 < st) :
    TabsOk ecbConsts st s := by
  refine ⟨h.2.1, fun t ht => ⟨?_, (h.2.2.1 t ht).1, (h.2.2.1 t ht).2.1, (h.2.2.1 t ht).2.2 _ ?_⟩, h.2.2.2⟩
  · have hm : t ∈ s.rd.drop (s.rd.length - ecbConsts.length) := by rw [h.1]; exact ht
    exact List.mem_of_mem_drop hm
  · obtain ⟨k, rfl⟩ : ∃ k, st = k + 1 := ⟨st - 1, by omega_using [hst]⟩
    exact List.mem_singleton_self _

theorem s1234_length : s1234.length = 512 := by rw [Impl.Cast5.s1234, table_length]

/-- The memory of the witnesses: the table at `0x100000`, zero elsewhere
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def modeSatMem : Mem := constMem 0x100000 s1234

theorem modeSatMem_held : ∀ i < s1234.length,
    modeSatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = s1234.getD i 0 := by
  unfold modeSatMem
  exact constMem_held _ _ (by rw [s1234_length]; decide)

/-- The witnesses' memory below the table. -/
theorem modeSatMem_readW (a : Addr) (ha : ∀ i < 4, ¬ (a + BitVec.ofNat 64 i - 0x100000).toNat < 4096) :
    modeSatMem.readW a 32 = 0 := by
  have e : modeSatMem.readW a 32 = Mem.readW (fun _ => (0 : Byte)) a 32 := by
    apply Mem.readW_congr
    intro i hi
    unfold modeSatMem constMem
    rw [s1234_length, ite_eq_right (ha i hi)]
  rw [e, Mem.readW, Mem.read_eq_of_bytes (n := 32 / 8) (v := 0) (fun i _ => by simp)]
  decide

/-- `modeSat` with the table. -/
def modeSatC (ivW : Bool) : State :=
  { modeSat ivW with mem := modeSatMem, rd := (modeSat ivW).rd ++ [⟨0x100000, 4096⟩], syms := fun _ => 0x100000 }

/-- `frameSat` with the table. -/
def frameSatC (ivW : Bool) : State :=
  { frameSat ivW with mem := modeSatMem, rd := (frameSat ivW).rd ++ [⟨0x100000, 4096⟩], syms := fun _ => 0x100000 }

theorem modeSatC_arg (ivW : Bool) {i : Nat} (hi : i < 2) : stackArg (modeSatC ivW) i = 0 :=
  modeSatMem_readW _ (by rcases (show i = 0 ∨ i = 1 by omega_using [hi]) with rfl | rfl <;> cases ivW <;> decide)

theorem frameSatC_arg (ivW : Bool) {i : Nat} (hi : i < 2) : stackArg (frameSatC ivW) i = 0 :=
  modeSatMem_readW _ (by rcases (show i = 0 ∨ i = 1 by omega_using [hi]) with rfl | rfl <;> cases ivW <;> decide)

theorem cbc_sat (post : Spec.Cast5.cbcChainedSig.Post Arm.abi.ptrBits) :
    ∃ s, (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cbcChainedSig 39
      (Proof.Cast5.cbcChainedPre Arm.abi.ptrBits) post 8).pre s := by
  refine ⟨modeSatC true, ?_⟩
  have a0 := modeSatC_arg true (i := 0) (by decide)
  have a1 := modeSatC_arg true (i := 1) (by decide)
  have held := modeSatMem_held
  generalize e : modeSatC true = s at a0 a1
  sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
    Spec.Cast5.cbcChainedSig, Proof.Cast5.cbcChainedPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, ecbConsts_eq,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, s1234_length]
  subst e
  rw [a0, a1]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x2000, 8⟩, ⟨0x3000, 0⟩, ⟨0, 312⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

theorem cbcFrame_sat (post : Spec.Cast5.cbcChainedSig.Post Arm.abi.ptrBits) :
    ∃ s, (Spec.Cast5.cbcChainedSig.contract (Arm.abi.withConsts Impl.Cast5.ecbConsts) (Proof.Cast5.cbcChainedPre Arm.abi.ptrBits) post true
      (8 + 328)).pre s := by
  refine ⟨frameSatC true, ?_⟩
  have a0 := frameSatC_arg true (i := 0) (by decide)
  have held := modeSatMem_held
  generalize e : frameSatC true = s at a0
  sig_pre [Spec.Cast5.cbcChainedSig, Proof.Cast5.cbcChainedPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, ecbConsts_eq,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, s1234_length]
  subst e
  rw [a0]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x2000, 8⟩, ⟨0x3000, 0⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

theorem ofb_sat (post : Spec.Cast5.ofbSig.Post Arm.abi.ptrBits) :
    ∃ s, (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.ofbSig 39
      (Spec.Cast5.ofbPre Arm.abi.ptrBits) post 8).pre s := by
  refine ⟨modeSatC true, ?_⟩
  have a0 := modeSatC_arg true (i := 0) (by decide)
  have a1 := modeSatC_arg true (i := 1) (by decide)
  have held := modeSatMem_held
  generalize e : modeSatC true = s at a0 a1
  sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
    Spec.Cast5.ofbSig, Spec.Cast5.ofbPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, ecbConsts_eq,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, s1234_length]
  subst e
  rw [a0, a1]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x2000, 8⟩, ⟨0x3000, 0⟩, ⟨0, 312⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

theorem ofbFrame_sat (post : Spec.Cast5.ofbSig.Post Arm.abi.ptrBits) :
    ∃ s, (Spec.Cast5.ofbSig.contract (Arm.abi.withConsts Impl.Cast5.ecbConsts) (Spec.Cast5.ofbPre Arm.abi.ptrBits) post true
      (8 + 328)).pre s := by
  refine ⟨frameSatC true, ?_⟩
  have a0 := frameSatC_arg true (i := 0) (by decide)
  have held := modeSatMem_held
  generalize e : frameSatC true = s at a0
  sig_pre [Spec.Cast5.ofbSig, Spec.Cast5.ofbPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, ecbConsts_eq,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, s1234_length]
  subst e
  rw [a0]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x2000, 8⟩, ⟨0x3000, 0⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

theorem cfb_sat (post : Spec.Cast5.cfbSig.Post Arm.abi.ptrBits) :
    ∃ s, (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cfbSig 39
      (Spec.Cast5.cfbPre Arm.abi.ptrBits) post 8).pre s := by
  refine ⟨modeSatC true, ?_⟩
  have a0 := modeSatC_arg true (i := 0) (by decide)
  have a1 := modeSatC_arg true (i := 1) (by decide)
  have held := modeSatMem_held
  generalize e : modeSatC true = s at a0 a1
  sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
    Spec.Cast5.cfbSig, Spec.Cast5.cfbPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, ecbConsts_eq,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, s1234_length]
  subst e
  rw [a0, a1]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x2000, 8⟩, ⟨0x3000, 0⟩, ⟨0, 312⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

theorem cfbFrame_sat (post : Spec.Cast5.cfbSig.Post Arm.abi.ptrBits) :
    ∃ s, (Spec.Cast5.cfbSig.contract (Arm.abi.withConsts Impl.Cast5.ecbConsts) (Spec.Cast5.cfbPre Arm.abi.ptrBits) post true
      (8 + 328)).pre s := by
  refine ⟨frameSatC true, ?_⟩
  have a0 := frameSatC_arg true (i := 0) (by decide)
  have held := modeSatMem_held
  generalize e : frameSatC true = s at a0
  sig_pre [Spec.Cast5.cfbSig, Spec.Cast5.cfbPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, ecbConsts_eq,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, s1234_length]
  subst e
  rw [a0]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x2000, 8⟩, ⟨0x3000, 0⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

theorem cbcEncryptChainedTaint : SeqTaint (ecbCore true) cbcEncChained :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cbcEncryptChained_implies : (seqArm (ecbCore true) (ecbSpec true) cbcEncChained).Implies
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cbcChainedSig 39
      (Proof.Cast5.cbcChainedPre Arm.abi.ptrBits) (Proof.Cast5.cbcEncChainedPost Arm.abi.ptrBits) 8) where
  pre s h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h1, hk⟩ := pre_consts.mp h
    refine seqArm_pre_rwR' rfl (len := (· * 8)) (fun n => rfl) (rd' := (stripConsts ecbConsts s).rd) ?_
      (fun r hr => stripConsts_rd_mem hr) (tabsOk_of hk (by decide))
    sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.cbcChainedSig, Proof.Cast5.cbcChainedPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h1
    exact h1
  post s s' _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract
    refine post_consts.mpr ?_
    sig_post [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.cbcChainedSig, Proof.Cast5.cbcEncChainedPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cbcEncChained_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore true) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, Proof.Cast5.dirCipher, ↓reduceIte, State.addr, blocksOf_eq'] at e
    exact e
  pub s₁ s₂ _ _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h, hsy⟩ := pub_consts.mp h
    sig_pub [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pubR h fun x hx => symAddr_eq_iff.mp (hsy x hx)
  sat := cbc_sat _

theorem cbcEncryptChained_verified : Verified Arm.target cbcEncryptChained
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cbcChainedSig 39
      (Proof.Cast5.cbcChainedPre Arm.abi.ptrBits) (Proof.Cast5.cbcEncChainedPost Arm.abi.ptrBits) 8) :=
  seq_verified (ecbSpec true) (cbcEncChained_ok _) cbcEncryptChainedTaint cbcEncryptChained_implies

/-- `cbcEncryptChained`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem cbcEncryptChained_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 328 1 cbcEncryptChained)
      (Proof.Cast5.cbcEncryptChainedRoundsContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) :=
  Arm.Verified.stackScratchC (c₀ := (s1234Sym, s1234)) (cs := []) (sig := Spec.Cast5.cbcChainedSig) (nm := "scratch")
    (e := .u64) (n := 39) (pre := Proof.Cast5.cbcChainedPre Arm.abi.ptrBits) (post := Proof.Cast5.cbcEncChainedPost Arm.abi.ptrBits)
    (wa := true) (stack := 8) (m := 1) (bytes := 328)
    cbcEncryptChained_verified (by decide) (by decide) (by decide) (by decide)
    (fun vs m₁ m₂ hl _ h => Proof.Cast5.modePre_local _ vs m₁ m₂ hl h) (Proof.Cast5.cbcEncChainedPost_local _)
    (Proof.Cast5.cbcEncChainedPostOut_local _) (cbcFrame_sat _)

theorem cbcDecryptChainedTaint : SeqTaint (ecbCore false) cbcDecChained :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cbcDecryptChained_implies : (seqArm (ecbCore false) (ecbSpec false) cbcDecChained).Implies
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cbcChainedSig 39
      (Proof.Cast5.cbcChainedPre Arm.abi.ptrBits) (Proof.Cast5.cbcDecChainedPost Arm.abi.ptrBits) 8) where
  pre s h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h1, hk⟩ := pre_consts.mp h
    refine seqArm_pre_rwR' rfl (len := (· * 8)) (fun n => rfl) (rd' := (stripConsts ecbConsts s).rd) ?_
      (fun r hr => stripConsts_rd_mem hr) (tabsOk_of hk (by decide))
    sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.cbcChainedSig, Proof.Cast5.cbcChainedPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h1
    exact h1
  post s s' _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract
    refine post_consts.mpr ?_
    sig_post [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.cbcChainedSig, Proof.Cast5.cbcDecChainedPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cbcDecChained_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore false) rfl s
    simp only [show (ecbCore false).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, Proof.Cast5.dirCipher, Bool.false_eq_true, ↓reduceIte, State.addr, blocksOf_eq'] at e
    exact e
  pub s₁ s₂ _ _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h, hsy⟩ := pub_consts.mp h
    sig_pub [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.cbcChainedSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pubR h fun x hx => symAddr_eq_iff.mp (hsy x hx)
  sat := cbc_sat _

theorem cbcDecryptChained_verified : Verified Arm.target cbcDecryptChained
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cbcChainedSig 39
      (Proof.Cast5.cbcChainedPre Arm.abi.ptrBits) (Proof.Cast5.cbcDecChainedPost Arm.abi.ptrBits) 8) :=
  seq_verified (ecbSpec false) (cbcDecChained_ok _) cbcDecryptChainedTaint cbcDecryptChained_implies

/-- `cbcDecryptChained`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem cbcDecryptChained_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 328 1 cbcDecryptChained)
      (Proof.Cast5.cbcDecryptChainedRoundsContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) :=
  Arm.Verified.stackScratchC (c₀ := (s1234Sym, s1234)) (cs := []) (sig := Spec.Cast5.cbcChainedSig) (nm := "scratch")
    (e := .u64) (n := 39) (pre := Proof.Cast5.cbcChainedPre Arm.abi.ptrBits) (post := Proof.Cast5.cbcDecChainedPost Arm.abi.ptrBits)
    (wa := true) (stack := 8) (m := 1) (bytes := 328)
    cbcDecryptChained_verified (by decide) (by decide) (by decide) (by decide)
    (fun vs m₁ m₂ hl _ h => Proof.Cast5.modePre_local _ vs m₁ m₂ hl h) (Proof.Cast5.cbcDecChainedPost_local _)
    (Proof.Cast5.cbcDecChainedPostOut_local _) (cbcFrame_sat _)

theorem ofbTaint : SeqTaint (ecbCore true) VG.Impl.Modes.Arm.ofb :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem ofb_implies : (seqArm (ecbCore true) (ecbSpec true) VG.Impl.Modes.Arm.ofb).Implies
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.ofbSig 39
      (Spec.Cast5.ofbPre Arm.abi.ptrBits) (Proof.Cast5.ofbPost Arm.abi.ptrBits) 8) where
  pre s h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h1, hk⟩ := pre_consts.mp h
    refine seqArm_pre_rwR' rfl (len := (· * 8)) (fun n => rfl) (rd' := (stripConsts ecbConsts s).rd) ?_
      (fun r hr => stripConsts_rd_mem hr) (tabsOk_of hk (by decide))
    sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.ofbSig, Spec.Cast5.ofbPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h1
    exact h1
  post s s' _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract
    refine post_consts.mpr ?_
    sig_post [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.ofbSig, Proof.Cast5.ofbPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := ofb_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore true) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, Proof.Cast5.dirCipher, ↓reduceIte, State.addr, blocksOf_eq'] at e
    exact e
  pub s₁ s₂ _ _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h, hsy⟩ := pub_consts.mp h
    sig_pub [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pubR h fun x hx => symAddr_eq_iff.mp (hsy x hx)
  sat := ofb_sat _

theorem ofb_verified : Verified Arm.target ofb
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.ofbSig 39
      (Spec.Cast5.ofbPre Arm.abi.ptrBits) (Proof.Cast5.ofbPost Arm.abi.ptrBits) 8) :=
  seq_verified (ecbSpec true) (ofb_ok _) ofbTaint ofb_implies

/-- `ofb`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem ofb_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 328 1 ofb)
      (Proof.Cast5.ofbRoundsContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) :=
  Arm.Verified.stackScratchC (c₀ := (s1234Sym, s1234)) (cs := []) (sig := Spec.Cast5.ofbSig) (nm := "scratch")
    (e := .u64) (n := 39) (pre := Spec.Cast5.ofbPre Arm.abi.ptrBits) (post := Proof.Cast5.ofbPost Arm.abi.ptrBits)
    (wa := true) (stack := 8) (m := 1) (bytes := 328)
    ofb_verified (by decide) (by decide) (by decide) (by decide)
    (fun vs m₁ m₂ hl _ h => Proof.Cast5.modePre_local _ vs m₁ m₂ hl h) (Proof.Cast5.ofbPost_local _)
    (Proof.Cast5.ofbPostOut_local _) (ofbFrame_sat _)

theorem cfbEncryptTaint : SeqTaint (ecbCore true) cfbEnc :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cfbEncrypt_implies : (seqArm (ecbCore true) (ecbSpec true) cfbEnc).Implies
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cfbSig 39
      (Spec.Cast5.cfbPre Arm.abi.ptrBits) (Proof.Cast5.cfbEncPost Arm.abi.ptrBits) 8) where
  pre s h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h1, hk⟩ := pre_consts.mp h
    refine seqArm_pre_rwR' rfl (len := (· * 8)) (fun n => rfl) (rd' := (stripConsts ecbConsts s).rd) ?_
      (fun r hr => stripConsts_rd_mem hr) (tabsOk_of hk (by decide))
    sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.cfbSig, Spec.Cast5.cfbPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h1
    exact h1
  post s s' _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract
    refine post_consts.mpr ?_
    sig_post [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.cfbSig, Proof.Cast5.cfbEncPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbEnc_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore true) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, Proof.Cast5.dirCipher, ↓reduceIte, State.addr, blocksOf_eq'] at e
    exact e
  pub s₁ s₂ _ _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h, hsy⟩ := pub_consts.mp h
    sig_pub [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.cfbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pubR h fun x hx => symAddr_eq_iff.mp (hsy x hx)
  sat := cfb_sat _

theorem cfbEncrypt_verified : Verified Arm.target cfbEncrypt
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cfbSig 39
      (Spec.Cast5.cfbPre Arm.abi.ptrBits) (Proof.Cast5.cfbEncPost Arm.abi.ptrBits) 8) :=
  seq_verified (ecbSpec true) (cfbEnc_ok _) cfbEncryptTaint cfbEncrypt_implies

/-- `cfbEncrypt`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem cfbEncrypt_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 328 1 cfbEncrypt)
      (Proof.Cast5.cfbEncryptRoundsContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) :=
  Arm.Verified.stackScratchC (c₀ := (s1234Sym, s1234)) (cs := []) (sig := Spec.Cast5.cfbSig) (nm := "scratch")
    (e := .u64) (n := 39) (pre := Spec.Cast5.cfbPre Arm.abi.ptrBits) (post := Proof.Cast5.cfbEncPost Arm.abi.ptrBits)
    (wa := true) (stack := 8) (m := 1) (bytes := 328)
    cfbEncrypt_verified (by decide) (by decide) (by decide) (by decide)
    (fun vs m₁ m₂ hl _ h => Proof.Cast5.modePre_local _ vs m₁ m₂ hl h) (Proof.Cast5.cfbEncPost_local _)
    (Proof.Cast5.cfbEncPostOut_local _) (cfbFrame_sat _)

theorem cfbDecryptTaint : SeqTaint (ecbCore true) cfbDec :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cfbDecrypt_implies : (seqArm (ecbCore true) (ecbSpec true) cfbDec).Implies
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cfbSig 39
      (Spec.Cast5.cfbPre Arm.abi.ptrBits) (Proof.Cast5.cfbDecPost Arm.abi.ptrBits) 8) where
  pre s h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h1, hk⟩ := pre_consts.mp h
    refine seqArm_pre_rwR' rfl (len := (· * 8)) (fun n => rfl) (rd' := (stripConsts ecbConsts s).rd) ?_
      (fun r hr => stripConsts_rd_mem hr) (tabsOk_of hk (by decide))
    sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.cfbSig, Spec.Cast5.cfbPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h1
    exact h1
  post s s' _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract
    refine post_consts.mpr ?_
    sig_post [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.cfbSig, Proof.Cast5.cfbDecPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbDec_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore true) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, Proof.Cast5.dirCipher, ↓reduceIte, State.addr, blocksOf_eq'] at e
    exact e
  pub s₁ s₂ _ _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h, hsy⟩ := pub_consts.mp h
    sig_pub [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch, Spec.Cast5.cfbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pubR h fun x hx => symAddr_eq_iff.mp (hsy x hx)
  sat := cfb_sat _

theorem cfbDecrypt_verified : Verified Arm.target cfbDecrypt
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cfbSig 39
      (Spec.Cast5.cfbPre Arm.abi.ptrBits) (Proof.Cast5.cfbDecPost Arm.abi.ptrBits) 8) :=
  seq_verified (ecbSpec true) (cfbDec_ok _) cfbDecryptTaint cfbDecrypt_implies

/-- `cfbDecrypt`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem cfbDecrypt_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 328 1 cfbDecrypt)
      (Proof.Cast5.cfbDecryptRoundsContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) :=
  Arm.Verified.stackScratchC (c₀ := (s1234Sym, s1234)) (cs := []) (sig := Spec.Cast5.cfbSig) (nm := "scratch")
    (e := .u64) (n := 39) (pre := Spec.Cast5.cfbPre Arm.abi.ptrBits) (post := Proof.Cast5.cfbDecPost Arm.abi.ptrBits)
    (wa := true) (stack := 8) (m := 1) (bytes := 328)
    cfbDecrypt_verified (by decide) (by decide) (by decide) (by decide)
    (fun vs m₁ m₂ hl _ h => Proof.Cast5.modePre_local _ vs m₁ m₂ hl h) (Proof.Cast5.cfbDecPost_local _)
    (Proof.Cast5.cfbDecPostOut_local _) (cfbFrame_sat _)

end VG.Proof.Cast5.Arm

end

/-!
# CAST5-CFB64 and CAST5-OFB of a message's last piece on ARMv7 meet their contracts

The generic CFB and OFB over a message's last piece (`Proof.Modes.Arm.seqFinal_verified`)
over CAST5's ECB encryption (`ecbSpec true`, a core taking the number of
rounds and its working space as a stack argument, and reading the table
`VG_CAST5_S1234`) meet the contracts on the subkeys at the schedule
(`Proof.Cast5.cfbEncFinalPost`, …) with a scratch buffer of 39 words, as the
whole-block functions do (`ModesVerified.lean`), with the specification's
results (`Proof.Modes.Arm.cfbEncFinal_post`, …,
`Proof.Modes.Arm.ofbFinal_post`); the `_framed` theorems keep
the buffer on the stack, which the functions' cleanup (`scrubAll`) zeroes:
328 bytes more.
-/

@[expose] public section

namespace VG.Proof.Cast5.Arm

open VG VG.Arm VG.Impl.Cast5.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm
open VG.Impl.Cast5 (s1234Sym s1234 ecbConsts)

theorem cfbFinal_sat (post : Spec.Cast5.cfbFinalSig.Post Arm.abi.ptrBits) :
    ∃ s, (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cfbFinalSig 39
      (Spec.Cast5.cfbFinalPre Arm.abi.ptrBits) post 8).pre s := by
  refine ⟨modeSatC true, ?_⟩
  have a0 := modeSatC_arg true (i := 0) (by decide)
  have a1 := modeSatC_arg true (i := 1) (by decide)
  have held := modeSatMem_held
  generalize e : modeSatC true = s at a0 a1
  sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
    Spec.Cast5.cfbFinalSig, Spec.Cast5.cfbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, ecbConsts_eq,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, s1234_length]
  subst e
  rw [a0, a1]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x2000, 8⟩, ⟨0x3000, 0⟩, ⟨0, 312⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

theorem cfbFinalFrame_sat (post : Spec.Cast5.cfbFinalSig.Post Arm.abi.ptrBits) :
    ∃ s, (Spec.Cast5.cfbFinalSig.contract (Arm.abi.withConsts Impl.Cast5.ecbConsts) (Spec.Cast5.cfbFinalPre Arm.abi.ptrBits) post
      true (8 + 328)).pre s := by
  refine ⟨frameSatC true, ?_⟩
  have a0 := frameSatC_arg true (i := 0) (by decide)
  have held := modeSatMem_held
  generalize e : frameSatC true = s at a0
  sig_pre [Spec.Cast5.cfbFinalSig, Spec.Cast5.cfbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    ecbConsts_eq, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, s1234_length]
  subst e
  rw [a0]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x2000, 8⟩, ⟨0x3000, 0⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

theorem cfbEncryptFinalTaint : FinalTaint (ecbCore true) cfbEnc :=
  ⟨cfbEncryptTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, cfbEncryptTaint.epi⟩

theorem cfbEncryptFinal_implies : (seqFinalArm (ecbCore true) (ecbSpec true) cfbEnc).Implies
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cfbFinalSig 39
      (Spec.Cast5.cfbFinalPre Arm.abi.ptrBits) (Proof.Cast5.cfbEncFinalPost Arm.abi.ptrBits) 8) where
  pre s h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h1, hk⟩ := pre_consts.mp h
    refine seqArm_pre_rwR' (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm)
      (rd' := (stripConsts ecbConsts s).rd) ?_ (fun r hr => stripConsts_rd_mem hr) (tabsOk_of hk (by decide))
    sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.cfbFinalSig, Spec.Cast5.cfbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h1
    exact h1
  post s s' _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract
    refine post_consts.mpr ?_
    sig_post [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.cfbFinalSig, Proof.Cast5.cfbEncFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbEncFinal_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore true) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, Proof.Cast5.dirCipher, ↓reduceIte, State.addr] at e
    exact e
  pub s₁ s₂ _ _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h, hsy⟩ := pub_consts.mp h
    sig_pub [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pubR (M := byteMode) h fun x hx => symAddr_eq_iff.mp (hsy x hx)
  sat := cfbFinal_sat _

theorem cfbEncryptFinal_verified : Verified Arm.target cfbEncryptFinal
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cfbFinalSig 39
      (Spec.Cast5.cfbFinalPre Arm.abi.ptrBits) (Proof.Cast5.cfbEncFinalPost Arm.abi.ptrBits) 8) :=
  seqFinal_verified (ecbSpec true) (cfbEnc_finalOk _ (by decide) (by decide) (by decide)) cfbEncryptFinalTaint
    cfbEncryptFinal_implies

/-- `cfbEncryptFinal`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem cfbEncryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 328 1 cfbEncryptFinal)
      (Proof.Cast5.cfbEncryptFinalRoundsContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) :=
  Arm.Verified.stackScratchC (c₀ := (s1234Sym, s1234)) (cs := []) (sig := Spec.Cast5.cfbFinalSig)
    (nm := "scratch") (e := .u64) (n := 39) (pre := Spec.Cast5.cfbFinalPre Arm.abi.ptrBits)
    (post := Proof.Cast5.cfbEncFinalPost Arm.abi.ptrBits) (wa := true) (stack := 8) (m := 1) (bytes := 328)
    cfbEncryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun vs m₁ m₂ hl _ h => Proof.Cast5.cfbFinalPre_local _ vs m₁ m₂ hl h) (Proof.Cast5.cfbEncFinalPost_local _)
    (Proof.Cast5.cfbEncFinalPostOut_local _) (cfbFinalFrame_sat _)

theorem cfbDecryptFinalTaint : FinalTaint (ecbCore true) cfbDecF :=
  ⟨cfbDecryptTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, cfbDecryptTaint.epi⟩

theorem cfbDecryptFinal_implies : (seqFinalArm (ecbCore true) (ecbSpec true) cfbDecF).Implies
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cfbFinalSig 39
      (Spec.Cast5.cfbFinalPre Arm.abi.ptrBits) (Proof.Cast5.cfbDecFinalPost Arm.abi.ptrBits) 8) where
  pre s h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h1, hk⟩ := pre_consts.mp h
    refine seqArm_pre_rwR' (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm)
      (rd' := (stripConsts ecbConsts s).rd) ?_ (fun r hr => stripConsts_rd_mem hr) (tabsOk_of hk (by decide))
    sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.cfbFinalSig, Spec.Cast5.cfbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h1
    exact h1
  post s s' _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract
    refine post_consts.mpr ?_
    sig_post [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.cfbFinalSig, Proof.Cast5.cfbDecFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbDecFinal_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore true) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, Proof.Cast5.dirCipher, ↓reduceIte, State.addr] at e
    exact e
  pub s₁ s₂ _ _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h, hsy⟩ := pub_consts.mp h
    sig_pub [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pubR (M := byteMode) h fun x hx => symAddr_eq_iff.mp (hsy x hx)
  sat := cfbFinal_sat _

theorem cfbDecryptFinal_verified : Verified Arm.target cfbDecryptFinal
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.cfbFinalSig 39
      (Spec.Cast5.cfbFinalPre Arm.abi.ptrBits) (Proof.Cast5.cfbDecFinalPost Arm.abi.ptrBits) 8) :=
  seqFinal_verified (ecbSpec true) (cfbDecF_finalOk _ (by decide) (by decide) (by decide)) cfbDecryptFinalTaint
    cfbDecryptFinal_implies

/-- `cfbDecryptFinal`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem cfbDecryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 328 1 cfbDecryptFinal)
      (Proof.Cast5.cfbDecryptFinalRoundsContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) :=
  Arm.Verified.stackScratchC (c₀ := (s1234Sym, s1234)) (cs := []) (sig := Spec.Cast5.cfbFinalSig)
    (nm := "scratch") (e := .u64) (n := 39) (pre := Spec.Cast5.cfbFinalPre Arm.abi.ptrBits)
    (post := Proof.Cast5.cfbDecFinalPost Arm.abi.ptrBits) (wa := true) (stack := 8) (m := 1) (bytes := 328)
    cfbDecryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun vs m₁ m₂ hl _ h => Proof.Cast5.cfbFinalPre_local _ vs m₁ m₂ hl h) (Proof.Cast5.cfbDecFinalPost_local _)
    (Proof.Cast5.cfbDecFinalPostOut_local _) (cfbFinalFrame_sat _)

/-! ## OFB of a message's last piece -/

theorem ofbFinal_sat (post : Spec.Cast5.ofbFinalSig.Post Arm.abi.ptrBits) :
    ∃ s, (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.ofbFinalSig 39
      (Spec.Cast5.ofbFinalPre Arm.abi.ptrBits) post 8).pre s := by
  refine ⟨modeSatC true, ?_⟩
  have a0 := modeSatC_arg true (i := 0) (by decide)
  have a1 := modeSatC_arg true (i := 1) (by decide)
  have held := modeSatMem_held
  generalize e : modeSatC true = s at a0 a1
  sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
    Spec.Cast5.ofbFinalSig, Spec.Cast5.ofbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, ecbConsts_eq,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, s1234_length]
  subst e
  rw [a0, a1]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x2000, 8⟩, ⟨0x3000, 0⟩, ⟨0, 312⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

theorem ofbFinalFrame_sat (post : Spec.Cast5.ofbFinalSig.Post Arm.abi.ptrBits) :
    ∃ s, (Spec.Cast5.ofbFinalSig.contract (Arm.abi.withConsts Impl.Cast5.ecbConsts) (Spec.Cast5.ofbFinalPre Arm.abi.ptrBits) post
      true (8 + 328)).pre s := by
  refine ⟨frameSatC true, ?_⟩
  have a0 := frameSatC_arg true (i := 0) (by decide)
  have held := modeSatMem_held
  generalize e : frameSatC true = s at a0
  sig_pre [Spec.Cast5.ofbFinalSig, Spec.Cast5.ofbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    ecbConsts_eq, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, s1234_length]
  subst e
  rw [a0]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x2000, 8⟩, ⟨0x3000, 0⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

theorem ofbFinalTaint : FinalTaint (ecbCore true) VG.Impl.Modes.Arm.ofb :=
  ⟨ofbTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ofbTaint.epi⟩

theorem ofbFinal_implies : (seqFinalArm (ecbCore true) (ecbSpec true) VG.Impl.Modes.Arm.ofb).Implies
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.ofbFinalSig 39
      (Spec.Cast5.ofbFinalPre Arm.abi.ptrBits) (Proof.Cast5.ofbFinalPost Arm.abi.ptrBits) 8) where
  pre s h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h1, hk⟩ := pre_consts.mp h
    refine seqArm_pre_rwR' (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm)
      (rd' := (stripConsts ecbConsts s).rd) ?_ (fun r hr => stripConsts_rd_mem hr) (tabsOk_of hk (by decide))
    sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.ofbFinalSig, Spec.Cast5.ofbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h1
    exact h1
  post s s' _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract
    refine post_consts.mpr ?_
    sig_post [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.ofbFinalSig, Proof.Cast5.ofbFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := ofbFinal_post h fun b => by
      show _ = 8
      simp [ecbSpec, Proof.Cast5.dirCipher, Spec.Cast5.cipher]
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore true) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, Proof.Cast5.dirCipher, ↓reduceIte, State.addr] at e
    exact e
  pub s₁ s₂ _ _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h, hsy⟩ := pub_consts.mp h
    sig_pub [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.ofbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pubR (M := byteMode) h fun x hx => symAddr_eq_iff.mp (hsy x hx)
  sat := ofbFinal_sat _

theorem ofbFinal_verified : Verified Arm.target ofbFinal
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) Spec.Cast5.ofbFinalSig 39
      (Spec.Cast5.ofbFinalPre Arm.abi.ptrBits) (Proof.Cast5.ofbFinalPost Arm.abi.ptrBits) 8) :=
  seqFinal_verified (ecbSpec true) (ofb_finalOk _ (by decide) (by decide) (by decide)) ofbFinalTaint
    ofbFinal_implies

/-- `ofbFinal`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem ofbFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 328 1 ofbFinal)
      (Proof.Cast5.ofbFinalRoundsContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) :=
  Arm.Verified.stackScratchC (c₀ := (s1234Sym, s1234)) (cs := []) (sig := Spec.Cast5.ofbFinalSig)
    (nm := "scratch") (e := .u64) (n := 39) (pre := Spec.Cast5.ofbFinalPre Arm.abi.ptrBits)
    (post := Proof.Cast5.ofbFinalPost Arm.abi.ptrBits) (wa := true) (stack := 8) (m := 1) (bytes := 328)
    ofbFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun vs m₁ m₂ hl _ h => Proof.Cast5.ofbFinalPre_local _ vs m₁ m₂ hl h) (Proof.Cast5.ofbFinalPost_local _)
    (Proof.Cast5.ofbFinalPostOut_local _) (ofbFinalFrame_sat _)

end VG.Proof.Cast5.Arm

end

/-!
# CAST5 on ARMv7, without secret residue

The eleven CAST5 functions with their cleanup (`Impl.Cast5.Arm.Fn`): each
returns with the registers a callee may change set to constants. Key
expansion and ECB keep their working space in their caller's `scratch` and
have no frames (`Arm.Scrub.verifiedScrubbed`, `Code.noFrames` evaluated by
`lit_decide`). The modes keep theirs in a frame of 328 bytes and call ECB's
code, in a frame of 8 more, under a name of its own
(`vg_cast5_ecb_encrypt_entry`, `Impl.Cast5.Arm.ecbCore`), which the emitter
writes as an internal function. They leave their frame as it is, and their
cleanup zeroes the 336 bytes their contracts reserve in a loop
(`Arm.Scrub.verifiedScrubbedAll`, from their frames' size and that they make
no indirect call, `CodeOk`, which the kernel evaluates here: `lit_decide`),
and their postconditions read the memory on return only within the buffers
(`Arm.Scrub.PostOut`): the schedule, the data and the chaining block, as on
x86 (`Proof/Cast5/X86/Scrub.lean`); a length is the low 32 bits of its
argument word.
-/

@[expose] public section

namespace VG.Proof.Cast5.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Proof.Modes.Arm VG.Proof.Cast5.ScrubLocal
open VG.Proof.Aes.ScrubLocal (bytesAt_of0)

/-- The data's length, under the tables' ABI. -/
theorem lenC (x : BitVec 64) (k : Nat) :
    ((ArgWord.int (Arm.abi.withConsts Impl.Cast5.ecbConsts).ptrBits).ofRaw x).toNat * k ≤ x.toNat * k :=
  Nat.mul_le_mul_right _ (by simp only [ArgWord.ofRaw, BitVec.toNat_setWidth]; exact Nat.mod_le _ _)

theorem len1C (x : BitVec 64) :
    ((ArgWord.int (Arm.abi.withConsts Impl.Cast5.ecbConsts).ptrBits).ofRaw x).toNat ≤ x.toNat * Elem.u8.size := by
  have := lenC x 1
  simpa only [Nat.mul_one, Elem.size] using this

/-! ## The modes' postconditions -/

theorem cbcEncryptOut :
    PostOut (Spec.Cast5.cbcEncryptChainedContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.cbcChainedSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cbcChainedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cbcDecryptOut :
    PostOut (Spec.Cast5.cbcDecryptChainedContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.cbcChainedSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cbcChainedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbEncryptOut :
    PostOut (Spec.Cast5.cfbEncryptContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.cfbSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cfbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbDecryptOut :
    PostOut (Spec.Cast5.cfbDecryptContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.cfbSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cfbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ofbOut :
    PostOut (Spec.Cast5.ofbContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.ofbSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.ofbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbEncryptFinalOut :
    PostOut (Spec.Cast5.cfbEncryptFinalContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.cfbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cfbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2 (len1C ln), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbDecryptFinalOut :
    PostOut (Spec.Cast5.cfbDecryptFinalContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.cfbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cfbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2 (len1C ln), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ofbFinalOut :
    PostOut (Spec.Cast5.ofbFinalContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.ofbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.ofbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2 (len1C ln), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

/-! ## The code: frames and indirect calls -/

theorem expandKey_side : VG.Arm.Scrub.scrubSide Impl.Cast5.Arm.expandKey = true := by lit_decide

/-! ## The stack the modes zeroed in a loop use (`scrubAll`, `Arm.Scrub.CodeOk`) -/

theorem cbcEncryptChained_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cbcEncryptChained) 336 := by
  lit_decide
theorem cbcDecryptChained_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cbcDecryptChained) 336 := by
  lit_decide
theorem cfbEncrypt_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbEncrypt) 336 := by
  lit_decide
theorem cfbDecrypt_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbDecrypt) 336 := by
  lit_decide
theorem cfbEncryptFinal_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbEncryptFinal) 336 := by
  lit_decide
theorem cfbDecryptFinal_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbDecryptFinal) 336 := by
  lit_decide
theorem ofb_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.ofb) 336 := by
  lit_decide
theorem ofbFinal_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.ofbFinal) 336 := by
  lit_decide

/-! ## ECB: a call of the code the modes call, with its working space pushed -/

section

open VG.Impl.Cast5.Arm VG.Impl.Modes.Arm
open VG.Impl.Cast5 (s1234Sym s1234 ecbConsts)

theorem ecbOut (dir : Spec.Cast5.Direction) :
    PostOut (Spec.Cast5.ecbContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) dir 8) (Spec.Cast5.ecbSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, dt, ln, sc], _ =>
      simp only [Spec.Cast5.ecbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key → Spec.Cast5.blocksAt m₂ dt _ = _
      intro key hk
      rw [blocksAt_of0 hb.2.1 (lenC ln 8)]
      exact h key hk

theorem ecbWrapS_code (up : Bool) : CodeOk (Impl.Cast5.Arm.ecbCore up).wrapS 8 := by
  have h := ecb_stack up
  have hn : calleeOk (Impl.Cast5.Arm.ecbCore up).code = true := by cases up <;> lit_decide
  refine CodeOk.seq ((CodeOk.block _).mono (Nat.zero_le _))
    (CodeOk.push (n := 0) (CodeOk.seq (CodeOk.call ⟨by omega_using [h], hn⟩) (CodeOk.block _)))

/-- A state satisfying ECB's precondition (no blocks), with the table. -/
def ecbSatC : State :=
  { frameSatC true with
    gpr := fun r => match r with | .r0 => 0x1000 | .r1 => 12 | .r2 => 0x3000 | _ => 0
    rd := [⟨0x1000, 128⟩, ⟨0x8000, 4⟩, ⟨0x100000, 4096⟩]
    wr := [⟨0x3000, 0⟩, ⟨0, 256⟩] }

theorem ecb_sat (dir : Spec.Cast5.Direction) :
    ∃ s, (Proof.Cast5.ecbRoundsContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) dir 8).pre s := by
  refine ⟨ecbSatC, ?_⟩
  have a0 : stackArg ecbSatC 0 = 0 := modeSatMem_readW _ (by decide)
  have held := modeSatMem_held
  generalize e : ecbSatC = s at a0
  sig_pre [Proof.Cast5.ecbRoundsContract, Spec.Cast5.ecbSig, Spec.Cast5.ecbPre, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val, ecbConsts_eq, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow,
    s1234_length]
  subst e
  rw [a0]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x3000, 0⟩, ⟨0, 256⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

/-- ECB's contract under the subkeys, with the 8 bytes of the call's push,
is what the call of its code meets. -/
theorem ecbWrapS_implies (up : Bool) :
    (wrapSContract (ecbSpec up)).Implies (Proof.Cast5.ecbRoundsContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) (upDir up) 8) where
  pre s h := by
    obtain ⟨hp, hdrop, held, tabs, tAl⟩ := pre_consts.mp h
    sig_pre [Proof.Cast5.ecbRoundsContract, Spec.Cast5.ecbSig, Spec.Cast5.ecbPre, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val, stackBelow] at hp
    obtain ⟨stk, spF, rd', wr, kd, ks, ds, da, sa, bk, bd, bs, ba, fK, fD, fS, rr⟩ := hp
    simp only [List.length_singleton] at hdrop
    have e := List.take_append_drop (s.rd.length - 1) s.rd
    rw [rd', hdrop] at e
    refine ⟨stk, spF, e.symm, by cases up <;> exact wr, kd, ks, by cases up <;> exact ds,
      by cases up <;> exact da, sa, bk, by cases up <;> exact bd, bs, ba, fK, by cases up <;> exact fD, fS,
      fun _ => rr, held, fun t ht => ⟨(tabs t ht).1, (tabs t ht).2.1, (tabs t ht).2.2 _ (by simp [Arm.abi, stackBelow, ecbSpec])⟩,
      tAl, fun k hk => by cases up <;> cases hk⟩
  post s s' _ h := by
    refine post_consts.mpr ?_
    sig_post [Proof.Cast5.ecbRoundsContract, Spec.Cast5.ecbSig, Proof.Cast5.ecbRoundsPost, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val]
    change VG.Proof.Modes.blocksOf 8 s'.mem (State.addr (s.gpr .r2)) (s.gpr .r3).toNat =
      (VG.Proof.Modes.blocksOf 8 s.mem (State.addr (s.gpr .r2)) (s.gpr .r3).toNat).map
        (Proof.Cast5.dirCipher up (Spec.Cast5.scheduleAt s.mem (State.addr (s.gpr .r0))) (s.gpr .r1).toNat) at h
    simp only [State.addr] at h
    rw [blocksOf_eq, blocksOf_eq, List.map_map] at h
    refine (List.map_inj_right (fun a b e => Vector.toList_inj.mp e)).1 ?_
    rw [h, Spec.Cast5.ecb.eq_def, List.map_map]
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp, dirCipher_toList]
    rfl
  pub s₁ s₂ _ _ h := by
    obtain ⟨hp, hs⟩ := pub_consts.mp h
    sig_pub [Proof.Cast5.ecbRoundsContract, Spec.Cast5.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] at hp
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun _ => hp.2.2.2.2.1, hp.2.2.2.2.2,
      fun x hx => symAddr_eq_iff.mp (hs x hx)⟩
  sat := ecb_sat _

/-- `vg_cast5_ecb_encrypt` (`up`) or `vg_cast5_ecb_decrypt`, by its
contract under the subkeys: the call of its code. -/
theorem ecbWrapS_verified (up : Bool) :
    Verified Arm.target (Impl.Cast5.Arm.ecbCore up).wrapS
      (Proof.Cast5.ecbRoundsContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) (upDir up) 8) :=
  wrapS_verified (ecbSpec up) (by cases up <;> decide) (ecbWrapS_implies up)

end

end VG.Proof.Cast5.Arm.Scrub

/-! ## The memory the contracts read

Each contract reads only the memory that its signature lists, so it survives moving the arguments into a frame
(`Proof/Framework/Arm/FramedScrub.lean`). -/

namespace VG.Proof.Cast5.Arm

open VG.Proof VG.Spec.Cast5

theorem ecb_local {cs : List (String × List (BitVec 64))} (direction : Direction) :
    LocalContract (Arm.abi.withConsts cs) Spec.Cast5.ecbSig
      fun n => Spec.Cast5.ecbContract (Arm.abi.withConsts cs) direction n := by
  arm_entry_local [Spec.Cast5.ecbSig]

theorem ecbEncrypt_local {cs : List (String × List (BitVec 64))} :
    LocalContract (Arm.abi.withConsts cs) Spec.Cast5.ecbSig fun n => Spec.Cast5.ecbEncryptContract (Arm.abi.withConsts cs) n := ecb_local .encrypt

theorem ecbDecrypt_local {cs : List (String × List (BitVec 64))} :
    LocalContract (Arm.abi.withConsts cs) Spec.Cast5.ecbSig fun n => Spec.Cast5.ecbDecryptContract (Arm.abi.withConsts cs) n := ecb_local .decrypt

theorem cbcEncryptChained_local {cs : List (String × List (BitVec 64))} :
    LocalContract (Arm.abi.withConsts cs) Spec.Cast5.cbcChainedSig fun n => Spec.Cast5.cbcEncryptChainedContract (Arm.abi.withConsts cs) n := by
  arm_entry_local [Spec.Cast5.cbcChainedSig]

theorem cbcDecryptChained_local {cs : List (String × List (BitVec 64))} :
    LocalContract (Arm.abi.withConsts cs) Spec.Cast5.cbcChainedSig fun n => Spec.Cast5.cbcDecryptChainedContract (Arm.abi.withConsts cs) n := by
  arm_entry_local [Spec.Cast5.cbcChainedSig]

theorem cfbEncrypt_local {cs : List (String × List (BitVec 64))} :
    LocalContract (Arm.abi.withConsts cs) Spec.Cast5.cfbSig fun n => Spec.Cast5.cfbEncryptContract (Arm.abi.withConsts cs) n := by
  arm_entry_local [Spec.Cast5.cfbSig]

theorem cfbDecrypt_local {cs : List (String × List (BitVec 64))} :
    LocalContract (Arm.abi.withConsts cs) Spec.Cast5.cfbSig fun n => Spec.Cast5.cfbDecryptContract (Arm.abi.withConsts cs) n := by
  arm_entry_local [Spec.Cast5.cfbSig]

theorem cfbEncryptFinal_local {cs : List (String × List (BitVec 64))} :
    LocalContract (Arm.abi.withConsts cs) Spec.Cast5.cfbFinalSig fun n => Spec.Cast5.cfbEncryptFinalContract (Arm.abi.withConsts cs) n := by
  arm_entry_local [Spec.Cast5.cfbFinalSig]

theorem cfbDecryptFinal_local {cs : List (String × List (BitVec 64))} :
    LocalContract (Arm.abi.withConsts cs) Spec.Cast5.cfbFinalSig fun n => Spec.Cast5.cfbDecryptFinalContract (Arm.abi.withConsts cs) n := by
  arm_entry_local [Spec.Cast5.cfbFinalSig]

theorem ofb_local {cs : List (String × List (BitVec 64))} :
    LocalContract (Arm.abi.withConsts cs) Spec.Cast5.ofbSig fun n => Spec.Cast5.ofbContract (Arm.abi.withConsts cs) n := by
  arm_entry_local [Spec.Cast5.ofbSig]

theorem ofbFinal_local {cs : List (String × List (BitVec 64))} :
    LocalContract (Arm.abi.withConsts cs) Spec.Cast5.ofbFinalSig fun n => Spec.Cast5.ofbFinalContract (Arm.abi.withConsts cs) n := by
  arm_entry_local [Spec.Cast5.ofbFinalSig]

end VG.Proof.Cast5.Arm

namespace VG.Proof.Cast5.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec

/-- `vg_cast5_expand_key`. -/
theorem expandKey :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.expandKey
      (Spec.Cast5.expandKeyContract (abi.withConsts Impl.Cast5.keyConsts)) 0 :=
  verifiedScrubbed (api := Spec.Cast5.expandKeyApi)
    { code := Impl.Cast5.Arm.expandKey, verified := Proof.Cast5.Arm.expandKey_verified }
    Scrub.expandKey_side

/-- `vg_cast5_ecb_encrypt`. -/
theorem ecbEncrypt :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.ecbEncrypt
      (Spec.Cast5.ecbEncryptContract (abi.withConsts Impl.Cast5.ecbConsts) (8 + 16)) 0 :=
  framedAll (api := Spec.Cast5.ecbEncryptApi)
    { code := (Impl.Cast5.Arm.ecbCore true).wrapS
      verified := Proof.Cast5.ecbEncrypt_keyed (Scrub.ecbWrapS_verified true) }
    (Scrub.ecbOut _) (scrubSideF_of (Scrub.ecbWrapS_code true) (by decide) _) ecbEncrypt_local

/-- `vg_cast5_ecb_decrypt`. -/
theorem ecbDecrypt :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.ecbDecrypt
      (Spec.Cast5.ecbDecryptContract (abi.withConsts Impl.Cast5.ecbConsts) (8 + 16)) 0 :=
  framedAll (api := Spec.Cast5.ecbDecryptApi)
    { code := (Impl.Cast5.Arm.ecbCore false).wrapS
      verified := Proof.Cast5.ecbDecrypt_keyed (Scrub.ecbWrapS_verified false) }
    (Scrub.ecbOut _) (scrubSideF_of (Scrub.ecbWrapS_code false) (by decide) _) ecbDecrypt_local

/-- `vg_cast5_cbc_encrypt_chained`. -/
theorem cbcEncryptChained :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.cbcEncryptChained
      (Spec.Cast5.cbcEncryptChainedContract (abi.withConsts Impl.Cast5.ecbConsts) (336 + 16)) 0 :=
  framedAll (api := Spec.Cast5.cbcEncryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cbcEncryptChained
      verified := Proof.Cast5.cbcEncryptChained_keyed Proof.Cast5.Arm.cbcEncryptChained_framed }
    Scrub.cbcEncryptOut
    (scrubSideF_of Scrub.cbcEncryptChained_code (by decide) _) cbcEncryptChained_local

/-- `vg_cast5_cbc_decrypt_chained`. -/
theorem cbcDecryptChained :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.cbcDecryptChained
      (Spec.Cast5.cbcDecryptChainedContract (abi.withConsts Impl.Cast5.ecbConsts) (336 + 16)) 0 :=
  framedAll (api := Spec.Cast5.cbcDecryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cbcDecryptChained
      verified := Proof.Cast5.cbcDecryptChained_keyed Proof.Cast5.Arm.cbcDecryptChained_framed }
    Scrub.cbcDecryptOut
    (scrubSideF_of Scrub.cbcDecryptChained_code (by decide) _) cbcDecryptChained_local

/-- `vg_cast5_cfb64_encrypt`. -/
theorem cfbEncrypt :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.cfbEncrypt
      (Spec.Cast5.cfbEncryptContract (abi.withConsts Impl.Cast5.ecbConsts) (336 + 16)) 0 :=
  framedAll (api := Spec.Cast5.cfbEncryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbEncrypt
      verified := Proof.Cast5.cfbEncrypt_keyed Proof.Cast5.Arm.cfbEncrypt_framed }
    Scrub.cfbEncryptOut
    (scrubSideF_of Scrub.cfbEncrypt_code (by decide) _) cfbEncrypt_local

/-- `vg_cast5_cfb64_decrypt`. -/
theorem cfbDecrypt :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.cfbDecrypt
      (Spec.Cast5.cfbDecryptContract (abi.withConsts Impl.Cast5.ecbConsts) (336 + 16)) 0 :=
  framedAll (api := Spec.Cast5.cfbDecryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbDecrypt
      verified := Proof.Cast5.cfbDecrypt_keyed Proof.Cast5.Arm.cfbDecrypt_framed }
    Scrub.cfbDecryptOut
    (scrubSideF_of Scrub.cfbDecrypt_code (by decide) _) cfbDecrypt_local

/-- `vg_cast5_cfb64_encrypt_final`. -/
theorem cfbEncryptFinal :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.cfbEncryptFinal
      (Spec.Cast5.cfbEncryptFinalContract (abi.withConsts Impl.Cast5.ecbConsts) (336 + 16)) 0 :=
  framedAll (api := Spec.Cast5.cfbEncryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbEncryptFinal
      verified := Proof.Cast5.cfbEncryptFinal_keyed Proof.Cast5.Arm.cfbEncryptFinal_framed }
    Scrub.cfbEncryptFinalOut
    (scrubSideF_of Scrub.cfbEncryptFinal_code (by decide) _) cfbEncryptFinal_local

/-- `vg_cast5_cfb64_decrypt_final`. -/
theorem cfbDecryptFinal :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.cfbDecryptFinal
      (Spec.Cast5.cfbDecryptFinalContract (abi.withConsts Impl.Cast5.ecbConsts) (336 + 16)) 0 :=
  framedAll (api := Spec.Cast5.cfbDecryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbDecryptFinal
      verified := Proof.Cast5.cfbDecryptFinal_keyed Proof.Cast5.Arm.cfbDecryptFinal_framed }
    Scrub.cfbDecryptFinalOut
    (scrubSideF_of Scrub.cfbDecryptFinal_code (by decide) _) cfbDecryptFinal_local

/-- `vg_cast5_ofb`. -/
theorem ofb :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.ofb
      (Spec.Cast5.ofbContract (abi.withConsts Impl.Cast5.ecbConsts) (336 + 16)) 0 :=
  framedAll (api := Spec.Cast5.ofbApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.ofb
      verified := Proof.Cast5.ofb_keyed Proof.Cast5.Arm.ofb_framed }
    Scrub.ofbOut
    (scrubSideF_of Scrub.ofb_code (by decide) _) ofb_local

/-- `vg_cast5_ofb_final`. -/
theorem ofbFinal :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.ofbFinal
      (Spec.Cast5.ofbFinalContract (abi.withConsts Impl.Cast5.ecbConsts) (336 + 16)) 0 :=
  framedAll (api := Spec.Cast5.ofbFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.ofbFinal
      verified := Proof.Cast5.ofbFinal_keyed Proof.Cast5.Arm.ofbFinal_framed }
    Scrub.ofbFinalOut
    (scrubSideF_of Scrub.ofbFinal_code (by decide) _) ofbFinal_local

end VG.Proof.Cast5.Arm.Fn
