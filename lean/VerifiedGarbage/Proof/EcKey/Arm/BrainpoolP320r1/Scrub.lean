module

import VerifiedGarbage.Proof.Framework.Arm.KeepFp
public import VerifiedGarbage.Impl.EcKey.BrainpoolP320r1.Arm
public import VerifiedGarbage.Impl.EcKey.BrainpoolP320r1.ArmFn
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.ArmComb
public import VerifiedGarbage.Proof.EcKey.Arm.Main
public import VerifiedGarbage.Proof.EcKey.Compressed.Arm.BrainpoolP320r1
public import VerifiedGarbage.Proof.EcKey.Compressed.Arm.BrainpoolP320r1Decompress
public import VerifiedGarbage.Proof.EcKey.Local
public import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP320r1.CombGenerator
public import VerifiedGarbage.Proof.Ecdsa.Arm.OutCT
public import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
public import VerifiedGarbage.Proof.Framework.Arm.SlotFrame
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
public import VerifiedGarbage.Proof.Framework.Arm.Taint
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Weierstrass.MulContract
public import VerifiedGarbage.Spec.BrainpoolP320r1
public import VerifiedGarbage.Spec.EcKey.BrainpoolP320r1
public import VerifiedGarbage.Spec.EcKey.Generic
public import VerifiedGarbage.TCB.Arm.Isa
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.EcKey.Arm.BrainpoolP320r1.Lit
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP320r1.CombLit
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP320r1.Lit
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP320r1.Verified
import VerifiedGarbage.Proof.Ecdsa.Arm.SavedAbi
import VerifiedGarbage.Proof.Ecdsa.Arm.Setup
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.Lit
import VerifiedGarbage.Proof.Framework.Arm.TaintSym
import VerifiedGarbage.Proof.Framework.Arm.TaintUmaal
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Weierstrass.Arm.LadderP
import VerifiedGarbage.Proof.Weierstrass.Arm.TCombConsts
meta import VerifiedGarbage.Impl.EcKey.BrainpoolP320r1.Arm
meta import VerifiedGarbage.Impl.EcKey.BrainpoolP320r1.ArmFn
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.ArmComb
meta import VerifiedGarbage.Proof.EcKey.Arm.BrainpoolP320r1.Lit
meta import VerifiedGarbage.Proof.EcKey.Arm.Main
meta import VerifiedGarbage.Proof.EcKey.Compressed.Arm.BrainpoolP320r1
meta import VerifiedGarbage.Proof.EcKey.Compressed.Arm.BrainpoolP320r1Decompress
meta import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP320r1.CombLit
meta import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP320r1.Lit
meta import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP320r1.Verified
meta import VerifiedGarbage.Proof.Ecdsa.Arm.OutCT
meta import VerifiedGarbage.Proof.Ecdsa.Arm.Setup
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
meta import VerifiedGarbage.Proof.Framework.Arm.SlotFrame
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Arm.TaintSym
meta import VerifiedGarbage.Proof.Framework.Arm.TaintUmaal
meta import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.GetElem
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.PowLit
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Weierstrass.Arm.LadderP
meta import VerifiedGarbage.Proof.Weierstrass.MulContract
meta import VerifiedGarbage.Spec.BrainpoolP320r1
meta import VerifiedGarbage.Spec.EcKey.BrainpoolP320r1
meta import VerifiedGarbage.Spec.EcKey.Generic
meta import VerifiedGarbage.TCB.Arm.Isa

/-! ### `EcKey.Arm.BrainpoolP320r1.Verified`, which only this module used -/

section

/-! ### `EcKey.Arm.BrainpoolP320r1.Contract`, which this module and modules that import it used -/

section

/-!
# brainpoolP320r1 public keys on 32-bit ARM: the contract the proof is written against

The facts of `Spec.EcKey.BrainpoolP320r1.inst.publicKeyContract` for 32-bit ARM, by
name: `vg_ec_brainpoolp320r1_public_key(out, d, scratch)`, with the arguments in
`r0`–`r2` (AAPCS), the result in `r0` (the low word of `r1:r0`).
-/

@[expose] public section

namespace VG.Proof.EcKey.Arm.BrainpoolP320r1

open VG VG.Arm Spec.Weierstrass Spec.EcKey

/-- The public key of the private key at `d`, as the specification computes it. -/
abbrev pk (m : Mem) (d : Addr) : Option (Point Spec.BrainpoolP320r1.curve) :=
  publicKey Spec.BrainpoolP320r1.curve (ofBytes (bytesAt m d 40))

def pkArm : Contract Arm.isa where
  pre s :=
    let out : Region := ⟨State.addr (s.gpr .r0), 81⟩
    let d : Region := ⟨State.addr (s.gpr .r1), 40⟩
    let scratch : Region := ⟨State.addr (s.gpr .r2), 8192⟩
    s.rd = [d] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ d.Disjoint scratch ∧
      (s.gpr .r0).toNat + 81 ≤ 2 ^ 32 ∧ (s.gpr .r1).toNat + 40 ≤ 2 ^ 32 ∧ (s.gpr .r2).toNat + 8192 ≤ 2 ^ 32
  post s s' :=
    match pk s.mem (State.addr (s.gpr .r1)) with
    | some (.affine x y) => BitVec.setWidth 32 (s'.gpr .r1 ++ s'.gpr .r0) = 1 ∧
      bytesAt s'.mem (State.addr (s.gpr .r0)) 81 = encodePoint (.affine x y)
    | _ => BitVec.setWidth 32 (s'.gpr .r1 ++ s'.gpr .r0) = 0 ∧
      bytesAt s'.mem (State.addr (s.gpr .r0)) 81 = List.replicate 81 0
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧ s₁.gpr .r2 = s₂.gpr .r2

end VG.Proof.EcKey.Arm.BrainpoolP320r1

end

end

/-!
# brainpoolP320r1 public keys on 32-bit ARM: `Verified`

`publicKey_ok` for brainpoolP320r1 (`brainpoolp320r1_ok`, and `Law` for its group law, which the
registration file supplies) gives the contract's postcondition; `r4`–`r11`
and `lr` are restored and `sp` kept. Constant time by taint tracking from
the arguments' registers: the only branches are on loop counters, and every
address is `r12` (`scratch`) or `lr` (`out`) plus a constant or a counter.
-/

@[expose] public section

namespace VG.Proof.EcKey.Arm.BrainpoolP320r1

open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Proof.Ecdsa.Arm VG.Proof.Ecdsa.Arm.BrainpoolP320r1 Spec.Weierstrass

theorem post_of {u : Bool} {s s' : State} (h : PkPost (brainpoolp320r1With u) s s') : pkArm.post s s' := by
  unfold PkPost at h
  simp only [pkArm, BitVec.setWidth_append_eq_right]
  revert h
  generalize hq : pk s.mem (State.addr (s.gpr .r1)) = q
  rw [show Spec.EcKey.publicKey (brainpoolp320r1With u).C (dk (brainpoolp320r1With u) s) = pk s.mem (State.addr (s.gpr .r1)) from rfl,
    hq]
  rcases q with _ | _ | ⟨x, y⟩ <;> exact id

end VG.Proof.EcKey.Arm.BrainpoolP320r1

end

end

/-!
# brainpoolP320r1 public keys on 32-bit ARM with the generator comb

`vg_ec_brainpoolp320r1_public_key` with `[d]G` by the comb signing uses: the contract
with the comb's table, its constant time, and `Verified`.
-/

@[expose] public section
namespace VG.Proof.EcKey.Arm.BrainpoolP320r1
open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Impl.Weierstrass.Arm
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm.TComb
open VG.Proof.Ecdsa.Arm VG.Proof.Ecdsa.Arm.BrainpoolP320r1 VG.Proof.EcKey.Arm

/-- The tables the public key reads: the comb's, and the setup's constants. -/
abbrev combPkK (u : Bool) : List (String × List (BitVec 64)) := brainpoolp320r1CombConsts ++ (brainpoolp320r1With u).constsK

abbrev combPkSpec (u : Bool) (stack : Nat := 0) : Contract isa :=
  Spec.EcKey.BrainpoolP320r1.inst.publicKeyContract (abi.withConsts (combPkK u)) stack

def combPkPre (u : Bool) (s : State) : Prop :=
  PkPre (brainpoolp320r1With u) s (constRegs (combPkK u) s) ∧ ConstsOk (combPkK u) 0 s

theorem combPk_pre {u : Bool} {s : State} (h : (combPkSpec u).pre s) : combPkPre u s := by
  have hp : (Spec.EcKey.BrainpoolP320r1.inst.publicKeyContract abi).pre (stripConsts (combPkK u) s) ∧
      ConstsOk (combPkK u) 0 s := pre_consts.mp h
  obtain ⟨h₁, hk⟩ := hp
  sig_pre [Spec.EcKey.BrainpoolP320r1.inst,Spec.EcKey.Instance.publicKeyContract,Spec.EcKey.Instance.publicKeySig,
    Spec.BrainpoolP320r1.curve,Spec.EcKey.scratchWords,abi,argRegs,reduceClassify,Loc.val,State.addr] at h₁
  obtain ⟨_sp,rd,wr,_od,os,ds,fo,fd,fs⟩ := h₁
  refine ⟨⟨hk.rd_strip rd,wr,os,ds,fo,fd,fs,tbl_of_consts hk
    (List.mem_append_right _ (List.mem_singleton_self _)) ?_⟩,hk⟩
  rw [wr]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- The public key up to its result: `out` is in `lr`, and the rest writes the point. -/
theorem combPkUpTo_ok (hC : Law Spec.BrainpoolP320r1.curve) {u : Bool} {s₀ : State} (hp : combPkPre u s₀) :
    WP isa (piece (publicKeyBrainpoolP320r1CombWith u) 0) s₀ fun t => OutPub (ptr s₀ .r2) (s₀.gpr .r0) t ∧
      WP isa (piece (publicKeyBrainpoolP320r1CombWith u) 1) t fun t => PkKeep (brainpoolp320r1With u) s₀ t ∧ PkPost (brainpoolp320r1With u) s₀ t := by
  have member : (brainpoolp320r1Comb.tsym,brainpoolp320r1CombWords)∈combPkK u := List.mem_cons_self
  have ht := tableMem_of_consts hp.2 member
  have hd := table_disjoint_of_consts hp.2 member
    (show (⟨ptr s₀ .r2,8192⟩ : Region)∈s₀.wr by rw [hp.1.wr]; simp)
  exact publicKeyUpTo_ok (brainpoolp320r1With_ok u) hC hp.1 fun _ S sy => comb_generator_stage hC S sy ht rfl hd

theorem combPk_ok (hC : Law Spec.BrainpoolP320r1.curve) {u : Bool} {s₀ : State} (hp : combPkPre u s₀) :
    WP isa (publicKeyBrainpoolP320r1CombWith u) s₀ fun t => PkKeep (brainpoolp320r1With u) s₀ t ∧ PkPost (brainpoolp320r1With u) s₀ t :=
  WP.seq (WP.mono (combPkUpTo_ok hC hp) fun _ h => h.2)

def combPkPub (u : Bool) (s t : State) : Prop :=
  pkArm.pub s t ∧ s.syms brainpoolp320r1Comb.tsym=t.syms brainpoolp320r1Comb.tsym ∧ s.syms (brainpoolp320r1With u).constSym=t.syms (brainpoolp320r1With u).constSym

/-- The taint analysis's start, and the tables' addresses, agree in the two states. -/
theorem combPk_agree {u : Bool} {s t : State} (h : combPkPub u s t) :
    VG.Arm.Taint.Agree (Taint.ofRegs [.r0,.r1,.r2]) s t ∧
      ∀ n ∈ [brainpoolp320r1Comb.tsym,(brainpoolp320r1With u).constSym], s.syms n = t.syms n := by
  obtain ⟨⟨_,h0,h1,h2⟩,sy,sy'⟩ := h
  refine ⟨Taint.agree_ofRegs (fun r hr => ?_),fun n hn => ?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    exacts [h0,h1,h2]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    exacts [sy,sy']

theorem combPk_ct (hC : Law Spec.BrainpoolP320r1.curve) : ConstantTime isa (combPkPre false) (combPkPub false) publicKeyBrainpoolP320r1Comb :=
  constantTime_out (A := taintSym [brainpoolp320r1Comb.tsym,(brainpoolp320r1With false).constSym]) (Taint.ofRegs [.r0,.r1,.r2])
    (fun _ _ _ _ h => combPk_agree h) (fun _ _ h => ⟨congrArg State.addr h.1.2.2.2, h.1.2.1⟩) rfl
    (fun _ h => WP.mono (combPkUpTo_ok hC h) fun _ h => h.1) (by native_taint_decide) (by native_taint_decide)

theorem combPkU_ct (hC : Law Spec.BrainpoolP320r1.curve) : ConstantTime isa (combPkPre true) (combPkPub true) publicKeyBrainpoolP320r1CombU :=
  constantTime_out (A := taintSymU [brainpoolp320r1Comb.tsym,(brainpoolp320r1With true).constSym]) (Taint.ofRegs [.r0,.r1,.r2])
    (fun _ _ _ _ h => combPk_agree h) (fun _ _ h => ⟨congrArg State.addr h.1.2.2.2, h.1.2.1⟩) rfl
    (fun _ h => WP.mono (combPkUpTo_ok hC h) fun _ h => h.1) (by taint_decide) (by taint_decide)

open VG.Proof.BrainpoolP320r1.Arm in
/-- A state satisfying the precondition without the tables, which it holds
in `constMem`: the comb's at `0x100000`, then the setup's constants at
`0x110680`. -/
def combPkSat (u : Bool) : State := {combSatState with
  gpr := fun r => match r with | .r0 => 0x10000 | .r1 => 0x12000 | _ => 0
  mem := constMem ((0x100000 : BitVec 32).setWidth 64) (brainpoolp320r1CombWords ++ (brainpoolp320r1With u).constTbl)
  rd := [⟨0x12000,40⟩]
  wr := [⟨0x10000,81⟩,⟨0,8192⟩]
  syms := fun n => if n = (brainpoolp320r1With u).constSym then 0x110680 else 0x100000 }

open VG.Proof.BrainpoolP320r1.Arm in
theorem combPk_sat (u : Bool) : ∃ s, (combPkSpec u).pre s :=
  sat_consts (s := combPkSat u)
    (by
      cases u <;>
      (sig_pre [Spec.EcKey.BrainpoolP320r1.inst,Spec.EcKey.Instance.publicKeyContract,Spec.EcKey.Instance.publicKeySig,
    Spec.BrainpoolP320r1.curve,Spec.EcKey.scratchWords,abi,argRegs,reduceClassify,Loc.val,State.addr,combPkSat,combSatState]
       sig_and_intros
       all_goals first
         | rfl
         | decide
         | exact Region.disjoint_of_sep (by decide)))
    (constsOk_two _ (T := 0x100000) (T₂ := 0x110680) (by cases u <;> decide) (by cases u <;> decide)
      (by rw [comb_words_length]; decide) rfl (by cases u <;> decide) (by decide) (by decide)
      (by rw [comb_words_length]; cases u <;> decide) (by cases u <;> decide)
      (by rw [comb_words_length]; cases u <;> decide) (by cases u <;> decide))

def combPkLocal (u : Bool) : Contract isa where
  pre := combPkPre u
  post := PkPost (brainpoolp320r1With u)
  pub := combPkPub u

theorem combPkWith_verified (hC : Weierstrass.Law Spec.BrainpoolP320r1.curve) (u : Bool)
    (hct : ConstantTime isa (combPkPre u) (combPkPub u) (publicKeyBrainpoolP320r1CombWith u)) :
    Verified Arm.target (publicKeyBrainpoolP320r1CombWith u) (combPkSpec u) := by
  refine Verified.of_correct (k := combPkLocal u) (fun s hs => ?_) hct
    ⟨fun _ h => combPk_pre h,?_,?_,combPk_sat u⟩
  · obtain ⟨tr,t,exec,keep,post⟩ := combPk_ok hC hs
    exact ⟨tr,t,exec,VG.Proof.Ecdsa.Arm.abi_of_saved keep.saved (Exec.fp (by cases u <;> lit_decide) exec) keep.sp,post⟩
  · intro s t _ post
    sig_post [combPkSpec,Spec.EcKey.BrainpoolP320r1.inst,Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig,Spec.BrainpoolP320r1.curve,Spec.EcKey.scratchWords,abi,argRegs,reduceClassify,
      Loc.val,State.addr,Abi.withConsts]
    dsimp only [combPkLocal] at post
    have pp := post_of (u := u) post
    simp only [pkArm,pk,Spec.BrainpoolP320r1.curve,State.addr] at pp
    revert pp
    generalize Spec.EcKey.publicKey _ _=q
    rcases q with _|_|⟨x,y⟩ <;> exact id
  · intro s t _ _ pub
    obtain ⟨pub, sy⟩ := pub_consts.mp pub
    sig_pub [Spec.EcKey.BrainpoolP320r1.inst,Spec.EcKey.Instance.publicKeyContract,
      Spec.EcKey.Instance.publicKeySig,Spec.BrainpoolP320r1.curve,Spec.EcKey.scratchWords,abi,argRegs,reduceClassify,
      Loc.val,State.addr] at pub
    obtain ⟨sp,h0,h1,h2⟩ := pub
    exact ⟨⟨sp,h0,h1,h2⟩,symAddr_eq_iff.mp (sy (brainpoolp320r1Comb.tsym, brainpoolp320r1CombWords) List.mem_cons_self),
      symAddr_eq_iff.mp (sy ((brainpoolp320r1With u).constSym, (brainpoolp320r1With u).constTbl) (List.mem_cons_of_mem _ (List.mem_singleton_self _)))⟩

theorem combPk_verified (hC : Weierstrass.Law Spec.BrainpoolP320r1.curve) :
    Verified Arm.target publicKeyBrainpoolP320r1Comb (combPkSpec false) :=
  combPkWith_verified hC false (combPk_ct hC)

theorem combPkU_verified (hC : Weierstrass.Law Spec.BrainpoolP320r1.curve) :
    Verified Arm.target publicKeyBrainpoolP320r1CombU (combPkSpec true) :=
  combPkWith_verified hC true (combPkU_ct hC)

end VG.Proof.EcKey.Arm.BrainpoolP320r1

end

/-!
# brainpoolP320r1 public keys on 32-bit ARM, without secret residue

`vg_ec_brainpoolp320r1_public_key`, `_compress_public_key` and
`_decompress_public_key`, with and without `umaal`, have no frames: they keep
the registers they save in their scratch buffer, and the field functions they
call do too (`flat`, evaluated by `lit_decide` on their literals).
Each is emitted as the call of a body that both variants share, with its
cleanup (`Impl.EcKey.Arm.Fn`), and `Fn` below has the theorem of each that its
registrations bind: that it meets its contract, with the addresses of its field
operations public, and returns without secret residue (`Arm.Rec.framedSlots`).
-/

@[expose] public section

namespace VG.Proof.EcKey.Arm.BrainpoolP320r1.Scrub

open VG VG.Arm VG.Arm.Rec

theorem publicKeyF_flat : flat Impl.Ecdsa.Arm.publicKeyBrainpoolP320r1Comb = true := by lit_decide

theorem publicKeyU_flat : flat Impl.Ecdsa.Arm.publicKeyBrainpoolP320r1CombU = true := by lit_decide

theorem publicKey_flat (u : Bool) : flat (Impl.Ecdsa.Arm.publicKeyBrainpoolP320r1CombWith u) = true := by
  cases u <;> [exact publicKeyF_flat; exact publicKeyU_flat]

theorem compressF_flat : flat Proof.EcKey.Compressed.Arm.BrainpoolP320r1.code = true := by lit_decide

theorem compressU_flat : flat Compressed.Arm.BrainpoolP320r1.codeU = true := by lit_decide

theorem compress_flat (u : Bool) : flat (Impl.EcKey.Compressed.Arm.compress (Impl.Ecdsa.Arm.brainpoolp320r1With u)) = true := by
  cases u <;> [exact compressF_flat; exact compressU_flat]

theorem decompressF_flat : flat Proof.EcKey.Compressed.Arm.BrainpoolP320r1Decompress.code = true := by lit_decide

theorem decompressU_flat : flat Compressed.Arm.BrainpoolP320r1Decompress.codeU = true := by lit_decide

theorem decompress_flat (u : Bool) : flat (Impl.EcKey.Compressed.Arm.decompress (Impl.Ecdsa.Arm.brainpoolp320r1With u)) = true := by
  cases u <;> [exact decompressF_flat; exact decompressU_flat]

end VG.Proof.EcKey.Arm.BrainpoolP320r1.Scrub

namespace VG.Proof.EcKey.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec

/-- `vg_ec_brainpoolp320r1_public_key`, or with `u` `vg_ec_brainpoolp320r1_public_key_umaal`, given the group law. -/
theorem publicKeyBrainpoolP320r1 (hL : Proof.Weierstrass.Law Spec.BrainpoolP320r1.curve) (u : Bool) :
    VerifiedScrubbed target (Impl.EcKey.Arm.Fn.publicKeyBrainpoolP320r1 u)
      (Spec.EcKey.BrainpoolP320r1.inst.publicKeyContract ((abi.withConsts (Proof.EcKey.Arm.BrainpoolP320r1.combPkK u)).withFns
          (Impl.Ecdsa.Arm.brainpoolp320r1With u).fieldFns) 32) 32 :=
  framedSlots (K := fun n => Spec.EcKey.BrainpoolP320r1.inst.publicKeyContract ((abi.withConsts (Proof.EcKey.Arm.BrainpoolP320r1.combPkK
      u)).withFns (Impl.Ecdsa.Arm.brainpoolp320r1With u).fieldFns) n)
    (Proof.EcKey.publicKey_local _ _)
    (Verified.withFns _ _ (by cases u; exacts [Proof.EcKey.Arm.BrainpoolP320r1.combPk_verified hL,
        Proof.EcKey.Arm.BrainpoolP320r1.combPkU_verified hL]))
    (BrainpoolP320r1.Scrub.publicKey_flat u)
    (by
      change ∃ s, (Spec.EcKey.BrainpoolP320r1.inst.publicKeyContract (abi.withConsts (Proof.EcKey.Arm.BrainpoolP320r1.combPkK u)) 32).pre s
      cases u <;> arm_frame_sat tables (tablesOk_two (by decide) Proof.BrainpoolP320r1.Arm.comb_words_length
          (Proof.Ecdsa.Arm.constTbl_length _) (by decide)))
    (by
      change ∃ s, (Spec.EcKey.BrainpoolP320r1.inst.publicKeyContract (abi.withConsts (Proof.EcKey.Arm.BrainpoolP320r1.combPkK u)) 24).pre s
      cases u <;> arm_frame_sat tables (tablesOk_two (by decide) Proof.BrainpoolP320r1.Arm.comb_words_length
          (Proof.Ecdsa.Arm.constTbl_length _) (by decide)))
    (FrameAbi.fns' (FrameAbi.consts _ _ (by decide)) _ _) (by cases u <;> decide)

/-- `vg_ec_brainpoolp320r1_compress_public_key`, or with `u` its `_umaal` variant. -/
theorem compressBrainpoolP320r1 (u : Bool) :
    VerifiedScrubbed target (Impl.EcKey.Arm.Fn.compressBrainpoolP320r1 u)
      (Spec.EcKey.BrainpoolP320r1.inst.compressPublicKeyContract ((abi.withConsts (Impl.Ecdsa.Arm.brainpoolp320r1With u).constsK).withFns
          (Impl.Ecdsa.Arm.brainpoolp320r1With u).fieldFns) 32) 32 :=
  framedSlots (K := fun n => Spec.EcKey.BrainpoolP320r1.inst.compressPublicKeyContract ((abi.withConsts (Impl.Ecdsa.Arm.brainpoolp320r1With
      u).constsK).withFns (Impl.Ecdsa.Arm.brainpoolp320r1With u).fieldFns) n)
    (Proof.EcKey.compress_local _ _)
    (Verified.withFns _ _ (by cases u; exacts [Proof.EcKey.Compressed.Arm.BrainpoolP320r1.verified,
        Proof.EcKey.Compressed.Arm.BrainpoolP320r1.verifiedU]))
    (BrainpoolP320r1.Scrub.compress_flat u)
    (by
      change ∃ s, (Spec.EcKey.BrainpoolP320r1.inst.compressPublicKeyContract (abi.withConsts (Impl.Ecdsa.Arm.brainpoolp320r1With
          u).constsK) 32).pre s
      cases u <;> arm_frame_sat)
    (by
      change ∃ s, (Spec.EcKey.BrainpoolP320r1.inst.compressPublicKeyContract (abi.withConsts (Impl.Ecdsa.Arm.brainpoolp320r1With
          u).constsK) 24).pre s
      cases u <;> arm_frame_sat)
    (FrameAbi.fns' (FrameAbi.consts _ _ (by decide)) _ _) (by cases u <;> decide)

/-- `vg_ec_brainpoolp320r1_decompress_public_key`, or with `u` its `_umaal` variant, given the group law. -/
theorem decompressBrainpoolP320r1 (hL : Proof.Weierstrass.Law Spec.BrainpoolP320r1.curve) (u : Bool) :
    VerifiedScrubbed target (Impl.EcKey.Arm.Fn.decompressBrainpoolP320r1 u)
      (Spec.EcKey.BrainpoolP320r1.inst.decompressPublicKeyContract ((abi.withConsts (Impl.Ecdsa.Arm.brainpoolp320r1With u).constsK).withFns
          (Impl.Ecdsa.Arm.brainpoolp320r1With u).fieldFns) 32) 32 :=
  framedSlots (K := fun n => Spec.EcKey.BrainpoolP320r1.inst.decompressPublicKeyContract ((abi.withConsts
      (Impl.Ecdsa.Arm.brainpoolp320r1With u).constsK).withFns (Impl.Ecdsa.Arm.brainpoolp320r1With u).fieldFns) n)
    (Proof.EcKey.decompress_local _ _)
    (Verified.withFns _ _ (by cases u; exacts [Proof.EcKey.Compressed.Arm.BrainpoolP320r1Decompress.verified hL,
        Proof.EcKey.Compressed.Arm.BrainpoolP320r1Decompress.verifiedU hL]))
    (BrainpoolP320r1.Scrub.decompress_flat u)
    (by
      change ∃ s, (Spec.EcKey.BrainpoolP320r1.inst.decompressPublicKeyContract (abi.withConsts (Impl.Ecdsa.Arm.brainpoolp320r1With
          u).constsK) 32).pre s
      cases u <;> arm_frame_sat)
    (by
      change ∃ s, (Spec.EcKey.BrainpoolP320r1.inst.decompressPublicKeyContract (abi.withConsts (Impl.Ecdsa.Arm.brainpoolp320r1With
          u).constsK) 24).pre s
      cases u <;> arm_frame_sat)
    (FrameAbi.fns' (FrameAbi.consts _ _ (by decide)) _ _) (by cases u <;> decide)

end VG.Proof.EcKey.Arm.Fn
