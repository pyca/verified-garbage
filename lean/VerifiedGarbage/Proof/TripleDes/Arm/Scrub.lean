module

public import VerifiedGarbage.Impl.StackScratch.Arm
public import VerifiedGarbage.Impl.TripleDes.Arm.FbFinal
public import VerifiedGarbage.Impl.TripleDes.Arm.Fn
public import VerifiedGarbage.Impl.TripleDes.Arm.Wide
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.Taint
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Proof.Modes.Arm.Cbc
public import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
public import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
public import VerifiedGarbage.Proof.Modes.Cbc
public import VerifiedGarbage.Proof.Modes.CfbFinalScratch
public import VerifiedGarbage.Proof.Modes.Ctr
public import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.Verified
public import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.Wide
public import VerifiedGarbage.Proof.TripleDes.Arm.FbVerified
public import VerifiedGarbage.Proof.TripleDes.Arm.Frame
public import VerifiedGarbage.Proof.TripleDes.Arm.Key.Verified
public import VerifiedGarbage.Proof.TripleDes.Arm.ModeCore
public import VerifiedGarbage.Proof.TripleDes.Bitslice.Tdea
public import VerifiedGarbage.Proof.TripleDes.CbcScratch
public import VerifiedGarbage.Proof.TripleDes.FbScratch
public import VerifiedGarbage.Spec.TripleDes.Cbc
public import VerifiedGarbage.Spec.TripleDes.Cfb
public import VerifiedGarbage.Spec.TripleDes.CfbFinal
public import VerifiedGarbage.Spec.TripleDes.OfbFinal
public import VerifiedGarbage.TCB.Arm.Target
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
import VerifiedGarbage.Proof.Modes.Arm.CbcChained
import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
import VerifiedGarbage.Proof.Modes.CbcNext
import VerifiedGarbage.Proof.Modes.CfbDec
import VerifiedGarbage.Proof.Modes.Fb
import VerifiedGarbage.Proof.TripleDes.Arm.FunctionsLit
import VerifiedGarbage.Proof.TripleDes.CbcBlocks
import VerifiedGarbage.Proof.TripleDes.Scratch
meta import VerifiedGarbage.Impl.StackScratch.Arm
meta import VerifiedGarbage.Impl.TripleDes.Arm.FbFinal
meta import VerifiedGarbage.Impl.TripleDes.Arm.Fn
meta import VerifiedGarbage.Impl.TripleDes.Arm.Wide
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Arm.ArgTaint
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.Exec
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratch
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratchWipe
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.Scratch
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Modes.Arm.Cbc
meta import VerifiedGarbage.Proof.Modes.Arm.CbcChained
meta import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
meta import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
meta import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
meta import VerifiedGarbage.Proof.Modes.Cbc
meta import VerifiedGarbage.Proof.Modes.CbcNext
meta import VerifiedGarbage.Proof.Modes.CfbDec
meta import VerifiedGarbage.Proof.Modes.CfbFinalScratch
meta import VerifiedGarbage.Proof.Modes.Ctr
meta import VerifiedGarbage.Proof.Modes.Fb
meta import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.Verified
meta import VerifiedGarbage.Proof.TripleDes.Arm.Bitsliced.Wide
meta import VerifiedGarbage.Proof.TripleDes.Arm.FbVerified
meta import VerifiedGarbage.Proof.TripleDes.Arm.Frame
meta import VerifiedGarbage.Proof.TripleDes.Arm.FunctionsLit
meta import VerifiedGarbage.Proof.TripleDes.Arm.Key.Verified
meta import VerifiedGarbage.Proof.TripleDes.Arm.ModeCore
meta import VerifiedGarbage.Proof.TripleDes.Bitslice.Tdea
meta import VerifiedGarbage.Proof.TripleDes.CbcBlocks
meta import VerifiedGarbage.Proof.TripleDes.CbcScratch
meta import VerifiedGarbage.Proof.TripleDes.FbScratch
meta import VerifiedGarbage.Proof.TripleDes.Scratch
meta import VerifiedGarbage.Spec.TripleDes.Cbc
meta import VerifiedGarbage.Spec.TripleDes.Cfb
meta import VerifiedGarbage.Spec.TripleDes.CfbFinal
meta import VerifiedGarbage.Spec.TripleDes.OfbFinal
meta import VerifiedGarbage.TCB.Arm.Target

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
  obtain ⟨t, s', he, hp, out, ivo⟩ := wide_wp (fun h => cfbBatch_ok h) (wideC_fn hs)
  exact ⟨t, s', he, ⟨hp, Exec.sp he⟩, cfb_spec _ _ _ _ _ _ out ivo⟩

theorem cbc_ok (s : State) (hs : (wideC cbcPost).pre s) :
    ∃ t s', Exec isa cbcDecrypt s t s' ∧ abiPreserved s s' ∧ (wideC cbcPost).post s s' := by
  obtain ⟨t, s', he, hp, out, ivo⟩ := wide_wp (fun h => cbcBatch_ok h) (wideC_fn hs)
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
      ≤ 1024 ∧ noIcall (Impl.TripleDes.Arm.ecbCore .encrypt).code = true :=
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

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Proof.Modes.Arm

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
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cbcEncrypt (Spec.TripleDes.cbcEncryptChainedContract Arm.abi 1088) 0 :=
  verifiedScrubbedAll (api := Spec.TripleDes.cbcEncryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cbcEncryptChained
      verified := Proof.TripleDes.Arm.cbcEncryptChained_framed }
    Scrub.cbcEncryptOut
    (scrubSideF_of Scrub.cbcEncrypt_code (by decide) _)

/-- `vg_triple_des_cbc_decrypt_chained`. -/
theorem cbcDecrypt :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cbcDecrypt (Spec.TripleDes.cbcDecryptChainedContract Arm.abi 1040) 0 :=
  verifiedScrubbedAll (api := Spec.TripleDes.cbcDecryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 1040 0 Impl.TripleDes.Arm.Wide.cbcDecrypt
      verified := Proof.TripleDes.Arm.Bitsliced.cbcDecrypt_framed }
    Scrub.cbcDecryptOut
    (scrubSideF_of Scrub.cbcDecrypt_code (by decide) _)

/-- `vg_triple_des_cfb64_encrypt`. -/
theorem cfbEncrypt :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cfbEncrypt (Spec.TripleDes.cfbEncryptContract Arm.abi 1088) 0 :=
  verifiedScrubbedAll (api := Spec.TripleDes.cfbEncryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfbEncrypt
      verified := Proof.TripleDes.Arm.cfbEncrypt_framed }
    Scrub.cfbEncryptOut
    (scrubSideF_of Scrub.cfbEncrypt_code (by decide) _)

/-- `vg_triple_des_cfb64_decrypt`. -/
theorem cfbDecrypt :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cfbDecrypt (Spec.TripleDes.cfbDecryptContract Arm.abi 1040) 0 :=
  verifiedScrubbedAll (api := Spec.TripleDes.cfbDecryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 1040 0 Impl.TripleDes.Arm.Wide.cfbDecrypt
      verified := Proof.TripleDes.Arm.Bitsliced.cfbDecrypt_framed }
    Scrub.cfbDecryptOut
    (scrubSideF_of Scrub.cfbDecrypt_code (by decide) _)

/-- `vg_triple_des_cfb64_encrypt_final`. -/
theorem cfbEncryptFinal :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cfbEncryptFinal (Spec.TripleDes.cfbEncryptFinalContract Arm.abi 1088) 0 :=
  verifiedScrubbedAll (api := Spec.TripleDes.cfbEncryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfbEncryptFinal
      verified := Proof.TripleDes.Arm.cfbEncryptFinal_framed }
    Scrub.cfbEncryptFinalOut
    (scrubSideF_of Scrub.cfbEncryptFinal_code (by decide) _)

/-- `vg_triple_des_cfb64_decrypt_final`. -/
theorem cfbDecryptFinal :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cfbDecryptFinal (Spec.TripleDes.cfbDecryptFinalContract Arm.abi 1088) 0 :=
  verifiedScrubbedAll (api := Spec.TripleDes.cfbDecryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfbDecryptFinal
      verified := Proof.TripleDes.Arm.cfbDecryptFinal_framed }
    Scrub.cfbDecryptFinalOut
    (scrubSideF_of Scrub.cfbDecryptFinal_code (by decide) _)

/-- `vg_triple_des_cfb8_encrypt`. -/
theorem cfb8Encrypt :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cfb8Encrypt (Spec.TripleDes.cfb8EncryptContract Arm.abi 1088) 0 :=
  verifiedScrubbedAll (api := Spec.TripleDes.cfb8EncryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfb8Encrypt
      verified := Proof.TripleDes.Arm.cfb8Encrypt_framed }
    Scrub.cfb8EncryptOut
    (scrubSideF_of Scrub.cfb8Encrypt_code (by decide) _)

/-- `vg_triple_des_cfb8_decrypt`. -/
theorem cfb8Decrypt :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.cfb8Decrypt (Spec.TripleDes.cfb8DecryptContract Arm.abi 1088) 0 :=
  verifiedScrubbedAll (api := Spec.TripleDes.cfb8DecryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfb8Decrypt
      verified := Proof.TripleDes.Arm.cfb8Decrypt_framed }
    Scrub.cfb8DecryptOut
    (scrubSideF_of Scrub.cfb8Decrypt_code (by decide) _)

/-- `vg_triple_des_ofb`. -/
theorem ofb : VerifiedScrubbed target Impl.TripleDes.Arm.Fn.ofb (Spec.TripleDes.ofbContract Arm.abi 1088) 0 :=
  verifiedScrubbedAll (api := Spec.TripleDes.ofbApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.ofb
      verified := Proof.TripleDes.Arm.ofb_framed }
    Scrub.ofbOut
    (scrubSideF_of Scrub.ofb_code (by decide) _)

/-- `vg_triple_des_ofb_final`. -/
theorem ofbFinal :
    VerifiedScrubbed target Impl.TripleDes.Arm.Fn.ofbFinal (Spec.TripleDes.ofbFinalContract Arm.abi 1088) 0 :=
  verifiedScrubbedAll (api := Spec.TripleDes.ofbFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.ofbFinal
      verified := Proof.TripleDes.Arm.ofbFinal_framed }
    Scrub.ofbFinalOut
    (scrubSideF_of Scrub.ofbFinal_code (by decide) _)

end VG.Proof.TripleDes.Arm.Fn
