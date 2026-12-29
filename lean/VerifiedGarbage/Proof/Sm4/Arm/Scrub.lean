module

import VerifiedGarbage.Proof.Framework.Arm.KeepFp
public import VerifiedGarbage.Impl.Sm4.Arm.Cbc
public import VerifiedGarbage.Impl.Sm4.Arm.FbFinal
public import VerifiedGarbage.Impl.Sm4.Arm.Fn
public import VerifiedGarbage.Impl.Sm4.Arm.SerialCfb
public import VerifiedGarbage.Impl.StackScratch.Arm
public import VerifiedGarbage.Proof.Framework.Arm.CallF
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.Taint
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Modes.Arm.Core
public import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
public import VerifiedGarbage.Proof.Modes.CfbFinalScratch
public import VerifiedGarbage.Proof.Sm4.Arm.BatchPrologue
public import VerifiedGarbage.Proof.Sm4.Arm.BatchVerified
public import VerifiedGarbage.Proof.Sm4.Arm.CbcBatchVerified
public import VerifiedGarbage.Proof.Sm4.Arm.CfbBatchVerified
public import VerifiedGarbage.Proof.Sm4.Arm.CtrFinal
public import VerifiedGarbage.Proof.Sm4.Arm.Ecb
public import VerifiedGarbage.Proof.Sm4.Arm.KeyVerified
public import VerifiedGarbage.Proof.Sm4.Arm.PreparedVerified
public import VerifiedGarbage.Proof.Sm4.Arm.SerialCbcVerified
public import VerifiedGarbage.Proof.Sm4.Arm.SerialCfbHead
public import VerifiedGarbage.Proof.Sm4.Arm.SerialOfbVerified
public import VerifiedGarbage.Proof.Sm4.Contract
public import VerifiedGarbage.Proof.Sm4.FbScratch
public import VerifiedGarbage.Proof.Sm4.Prepared
public import VerifiedGarbage.Proof.Sm4.Scratch
public import VerifiedGarbage.Spec.Cfb
public import VerifiedGarbage.Spec.Sm4.Cbc
public import VerifiedGarbage.Spec.Sm4.Cfb
public import VerifiedGarbage.Spec.Sm4.CfbFinal
public import VerifiedGarbage.Spec.Sm4.Ctr
public import VerifiedGarbage.Spec.Sm4.OfbFinal
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Argon2.Arm.Push
import VerifiedGarbage.Proof.Framework.Arm.ArgTaint
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Frame
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Arm.StackScratch
import VerifiedGarbage.Proof.Framework.Arm.StackScratchWipe
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.MdStream.Arm.Common
import VerifiedGarbage.Proof.Modes.Arm.Cbc
import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
import VerifiedGarbage.Proof.Modes.Arm.Wrap
import VerifiedGarbage.Proof.Sm4.Arm.BatchChain
import VerifiedGarbage.Proof.Sm4.Arm.BatchHead
import VerifiedGarbage.Proof.Sm4.Arm.BatchTaint
import VerifiedGarbage.Proof.Sm4.Arm.Group
import VerifiedGarbage.Proof.Sm4.Arm.LayersLit
import VerifiedGarbage.Proof.Sm4.Arm.Lit
import VerifiedGarbage.Proof.Sm4.CbcScratch
import VerifiedGarbage.Proof.Sm4.CtrCipher
import VerifiedGarbage.Proof.Sm4.CtrFinal
meta import VerifiedGarbage.Impl.Sm4.Arm.Cbc
meta import VerifiedGarbage.Impl.Sm4.Arm.FbFinal
meta import VerifiedGarbage.Impl.Sm4.Arm.Fn
meta import VerifiedGarbage.Impl.Sm4.Arm.SerialCfb
meta import VerifiedGarbage.Impl.StackScratch.Arm
meta import VerifiedGarbage.Proof.Argon2.Arm.Push
meta import VerifiedGarbage.Proof.Framework.Arm.ArgTaint
meta import VerifiedGarbage.Proof.Framework.Arm.CallF
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.Exec
meta import VerifiedGarbage.Proof.Framework.Arm.Frame
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.RegUpd
meta import VerifiedGarbage.Proof.Framework.Arm.RelCT
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratch
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Scratch
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.MdStream.Arm.Common
meta import VerifiedGarbage.Proof.Modes.Arm.Cbc
meta import VerifiedGarbage.Proof.Modes.Arm.Core
meta import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
meta import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
meta import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
meta import VerifiedGarbage.Proof.Modes.Arm.Wrap
meta import VerifiedGarbage.Proof.Modes.CfbFinalScratch
meta import VerifiedGarbage.Proof.Sm4.Arm.BatchVerified
meta import VerifiedGarbage.Proof.Sm4.Arm.CbcBatchVerified
meta import VerifiedGarbage.Proof.Sm4.Arm.CfbBatchVerified
meta import VerifiedGarbage.Proof.Sm4.Arm.CtrFinal
meta import VerifiedGarbage.Proof.Sm4.Arm.Ecb
meta import VerifiedGarbage.Proof.Sm4.Arm.KeyVerified
meta import VerifiedGarbage.Proof.Sm4.Arm.LayersLit
meta import VerifiedGarbage.Proof.Sm4.Arm.Lit
meta import VerifiedGarbage.Proof.Sm4.Arm.SerialCbcVerified
meta import VerifiedGarbage.Proof.Sm4.Arm.SerialOfbVerified
meta import VerifiedGarbage.Proof.Sm4.CbcScratch
meta import VerifiedGarbage.Proof.Sm4.CtrCipher
meta import VerifiedGarbage.Proof.Sm4.CtrFinal
meta import VerifiedGarbage.Proof.Sm4.FbScratch
meta import VerifiedGarbage.Proof.Sm4.Scratch
meta import VerifiedGarbage.Spec.Sm4.Cbc
meta import VerifiedGarbage.Spec.Sm4.Cfb
meta import VerifiedGarbage.Spec.Sm4.CfbFinal
meta import VerifiedGarbage.Spec.Sm4.OfbFinal

/-!
# SM4 ECB on ARMv7 in either direction: `vg_sm4_ecb`

`ecbAny`, with its scratch buffer's address as a stack argument
(`ecbAnyArm`): the address to `r12`, then `ecbWith .r12 keysAny`
(`ecbWith_wp`, `keysAny_wp`).
-/

@[expose] public section

namespace VG.Proof.Sm4.Arm

open VG VG.Arm VG.Impl.Sm4.Arm
open VG.Proof.Sm4 (specDirArm)

/-- `vg_sm4_ecb` with its scratch buffer as a stack argument, as `sig_pre`
evaluates its contract. -/
def ecbAnyArm : Contract Arm.isa where
  pre s :=
    let sched : Region := ⟨State.addr (s.gpr .r0), 128⟩
    let data : Region := ⟨State.addr (s.gpr .r1), (s.gpr .r2).toNat * 16⟩
    let scr : Region := ⟨State.addr (stackArg s 0), 1456⟩
    let arg : Region := ⟨stackArgAddr s 0, 4⟩
    s.sp.toNat + 4 ≤ 2 ^ 32 ∧ s.rd = [sched, arg] ∧ s.wr = [data, scr] ∧ sched.Disjoint data ∧
      sched.Disjoint scr ∧ data.Disjoint scr ∧ data.Disjoint arg ∧ scr.Disjoint arg ∧
      (s.gpr .r0).toNat + 128 ≤ 2 ^ 32 ∧ (s.gpr .r1).toNat + (s.gpr .r2).toNat * 16 ≤ 2 ^ 32 ∧
      (stackArg s 0).toNat + 1456 ≤ 2 ^ 32
  post s s' :=
    Spec.Sm4.blocksAt s'.mem (State.addr (s.gpr .r1)) (s.gpr .r2).toNat =
      Spec.Sm4.ecb (Spec.Sm4.scheduleAt s.mem (State.addr (s.gpr .r0))) (specDirArm (dirOf (s.gpr .r3)))
        (Spec.Sm4.blocksAt s.mem (State.addr (s.gpr .r1)) (s.gpr .r2).toNat)
  pub s₁ s₂ :=
    s₁.sp = s₂.sp ∧ s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧ s₁.gpr .r2 = s₂.gpr .r2 ∧
      s₁.gpr .r3 = s₂.gpr .r3 ∧ stackArg s₁ 0 = stackArg s₂ 0

theorem ecbAny_wp {s₀ : State} (hp : ecbAnyArm.pre s₀) :
    WP isa ecbAny s₀ fun s' => (∀ i < 8, s'.gpr (sreg i) = s₀.gpr (sreg i)) ∧ ecbAnyArm.post s₀ s' := by
  obtain ⟨hspF, hrd, hwr, dKD, dKS, dDS, -, -, fitK, fitD, fitS⟩ := hp
  unfold ecbAny
  refine WP.seq (VG.Proof.MdStream.Arm.wp_ldrSp (a := stackArgAddr s₀ 0) (by decide) rfl
    ⟨_, List.mem_append_left _ (by rw [hrd]; simp), Region.contains_self _ _⟩ fun s₁ u₁ => WP.block_nil ?_)
  have h12 : s₁.gpr .r12 = stackArg s₀ 0 := u₁.gpr
  have g₁ : ∀ r, r ≠ .r12 → s₁.gpr r = s₀.gpr r := u₁.other
  have e0 : s₁.gpr .r0 = s₀.gpr .r0 := g₁ _ (by decide)
  have e1 : s₁.gpr .r1 = s₀.gpr .r1 := g₁ _ (by decide)
  have e2 : s₁.gpr .r2 = s₀.gpr .r2 := g₁ _ (by decide)
  have e3 : s₁.gpr .r3 = s₀.gpr .r3 := g₁ _ (by decide)
  have hslots : 4 * slots = 1456 := by rw [slots_eq]
  have hD : (⟨State.addr (s₁.gpr .r1), 16 * (s₁.gpr .r2).toNat⟩ : Region) =
      ⟨State.addr (s₀.gpr .r1), (s₀.gpr .r2).toNat * 16⟩ := by rw [e1, e2, Nat.mul_comm]
  have hS : (⟨State.addr (s₁.gpr .r12), 4 * slots⟩ : Region) = ⟨State.addr (stackArg s₀ 0), 1456⟩ := by
    rw [h12, hslots]
  refine WP.mono (ecbWith_wp .r12 keysAny (dirOf (s₀.gpr .r3)) (s₀ := s₁) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    fun s' ⟨hg, hpost⟩ => ⟨fun i hi => ?_, ?_⟩
  · rw [u₁.rd, e0, hrd]; simp
  · refine ⟨by rw [hS, u₁.wr, hwr]; simp, by rw [h12, slots_eq]; omega_using [fitS]⟩
  · rw [hD, u₁.wr, hwr]; simp
  · rw [hS, e0]; exact dKS
  · rw [hD, hS]; exact dDS
  · rw [e0]; exact fitK
  · rw [e1, e2]; omega_using [fitD]
  · intro s₂ hs₂ r12₂ g₂
    exact keysAny_wp hs₂ r12₂ ((g₂ .r3 (by decide) (by decide)).trans e3)
  · rw [hg i hi]; exact g₁ _ (by revert i; decide)
  · show Spec.Sm4.blocksAt s'.mem (State.addr (s₀.gpr .r1)) (s₀.gpr .r2).toNat = _
    rw [← e1, ← e2, hpost, e0, u₁.mem]

/-- The initial taint: the registers of the arguments and the stack argument
are public; the stack argument is the base of the scratch buffer, the
second writable region. -/
def ecbAnyTaint : VG.Arm.Taint.T :=
  { regs := .ofList [.r0, .r1, .r2, .r3], flags := false, lens := [0, 4 * slots], argLen := 4,
    argBases := [(0, 1)] }

theorem ecbAnyTaint_wf {s : State} (h : ecbAnyArm.pre s) : VG.Arm.Taint.Wf ecbAnyTaint s := by
  obtain ⟨hspF, -, hwr, -, -, dDS, dDA, dSA, -, fitD, fitS⟩ := h
  have hslots : 4 * slots = 1456 := by rw [slots_eq]
  have harg : (⟨stackArgAddr s 0, 4⟩ : Region) = ⟨State.addr s.sp, 4⟩ := by
    simp [stackArgAddr]
  refine ⟨fun _ => ⟨by simp [hwr, ecbAnyTaint, hslots], ?_, ?_⟩, fun p hp => by simp [ecbAnyTaint] at hp,
    fun _ => ⟨hspF, fun r hr => ?_⟩, fun p hp => ?_⟩
  · simp only [hwr, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil]
    exact ⟨dDS, fun _ h => h.elim, trivial⟩
  · simp only [hwr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> simp only [addr_toNat] <;> omega_arith
  · simp only [hwr, List.mem_cons, List.not_mem_nil, or_false] at hr
    show (⟨State.addr s.sp, 4⟩ : Region).Disjoint r
    rw [← harg]
    rcases hr with rfl | rfl
    · exact dDA.symm
    · exact dSA.symm
  · simp only [ecbAnyTaint, List.mem_singleton] at hp; subst hp
    refine ⟨by decide, ?_⟩
    simp [VG.Arm.Taint.region, hwr, stackArg, stackArgAddr]

theorem ecbAnyTaint_agree (s₁ s₂ : State) (h₁ : ecbAnyArm.pre s₁) (h₂ : ecbAnyArm.pre s₂)
    (hp : ecbAnyArm.pub s₁ s₂) : VG.Arm.Taint.Agree ecbAnyTaint s₁ s₂ := by
  obtain ⟨psp, p0, p1, p2, p3, pa⟩ := hp
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun _ => ?_, ecbAnyTaint_wf h₁, ecbAnyTaint_wf h₂,
    fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, fun _ => psp, ?_⟩
  · simp only [ecbAnyTaint, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> with_reducible assumption
  · rw [h₁.2.2.1, h₂.2.2.1, p1, p2, pa]
  · exact fun k hk => argMem_of (j := 1) psp (by simpa using h₁.1)
      (fun i hi => by obtain rfl : i = 0 := by omega_using [hi]
                      exact pa) k hk

theorem ecbAny_ct : ConstantTime isa ecbAnyArm.pre ecbAnyArm.pub ecbAny :=
  VG.Taint.constantTime (A := VG.Arm.taint) ecbAnyTaint ecbAnyTaint_agree (by taint_decide)

theorem ecbAny_correct (s : State) (hs : ecbAnyArm.pre s) :
    ∃ t s', Exec isa ecbAny s t s' ∧ abiPreserved s s' ∧ ecbAnyArm.post s s' := by
  obtain ⟨t, s', he, h₁, h₂⟩ := ecbAny_wp hs
  refine ⟨t, s', he, ⟨fun r hr => ?_, VG.Arm.Exec.sp he⟩, h₂⟩
  simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h₁ 0 (by omega_using [])
  · exact h₁ 1 (by omega_using [])
  · exact h₁ 2 (by omega_using [])
  · exact h₁ 3 (by omega_using [])
  · exact h₁ 4 (by omega_using [])
  · exact h₁ 5 (by omega_using [])
  · exact h₁ 6 (by omega_using [])
  · exact VG.Arm.Exec.fp (by lit_decide) he
  · exact h₁ 7 (by omega_using [])

/-- A state satisfying the precondition with the scratch buffer as an
argument: the schedule at `0x1000`, one block at `0x3000`, the buffer at 0
(the stack argument, which reads 0). -/
def ecbAnySat : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x3000 | .r2 => 1 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x1000, 128⟩, ⟨0x8000, 4⟩]
  wr := [⟨0x3000, 16⟩, ⟨0, 1456⟩]

theorem ecbAny_verified :
    Verified Arm.target ecbAny (Sig.scratchContract Arm.abi Proof.Sm4.ecbDirSig "scratch" .u64 182
      (Proof.Sm4.ecbDirPre Arm.abi.ptrBits) (Proof.Sm4.ecbDirPost Arm.abi.ptrBits) true 0) :=
  Verified.of_correct ecbAny_correct ecbAny_ct
    { pre := by
        sig_implies_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Proof.Sm4.ecbDirSig,
          Spec.Sm4.ecbSig, Proof.Sm4.ecbDirPre, Proof.Sm4.ecbDirPost, ecbAnyArm, Arm.abi, Arm.argRegs,
          Arm.reduceClassify, Arm.Loc.val, State.addr]
      post := by
        sig_implies_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Proof.Sm4.ecbDirSig,
          Spec.Sm4.ecbSig, Proof.Sm4.ecbDirPre, Proof.Sm4.ecbDirPost, ecbAnyArm, dirOf_eq, Arm.abi, Arm.argRegs,
          Arm.reduceClassify, Arm.Loc.val, State.addr]
      pub := by
        sig_implies_pub [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Proof.Sm4.ecbDirSig,
          Spec.Sm4.ecbSig, Proof.Sm4.ecbDirPre, Proof.Sm4.ecbDirPost, ecbAnyArm, Arm.abi, Arm.argRegs,
          Arm.reduceClassify, Arm.Loc.val, State.addr]
      sat := by
        refine ⟨ecbAnySat, ?_⟩
        sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Proof.Sm4.ecbDirSig,
          Spec.Sm4.ecbSig, Proof.Sm4.ecbDirPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
          State.addr]
        have hst : stackArg ecbAnySat 0 = 0 := by
          simp [stackArg, stackArgAddr, ecbAnySat, Mem.readW, Mem.read]
        have hsa : stackArgAddr ecbAnySat 0 = 32768 := by decide
        sig_and_intros
        all_goals (try simp only [hst, hsa])
        all_goals first | rfl | decide | (refine Region.disjoint_of_sep ?_; decide) | exact Nat.zero_le 1 }

/-- A state satisfying `vg_sm4_ecb`'s precondition: the schedule at
`0x1000`, one block at `0x3000`, encryption. -/
def ecbDirFrameSat : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x3000 | .r2 => 1 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x1000, 128⟩]
  wr := [⟨0x3000, 16⟩]

theorem ecbDirFrameSat_pre : ∃ s, (Proof.Sm4.ecbDirContract Arm.abi 1472).pre s := by
  refine ⟨ecbDirFrameSat, ?_⟩
  sig_pre [Proof.Sm4.ecbDirContract, Proof.Sm4.ecbDirSig, Spec.Sm4.ecbSig, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val, State.addr]
  sig_and_intros
  all_goals first | rfl | decide | (refine Region.disjoint_of_sep ?_; decide)

/-- `vg_sm4_ecb`: ECB in the direction `decrypt` selects, with its working
space on the stack. -/
theorem ecbAny_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 1472 0 ecbAny)
      (Proof.Sm4.ecbDirContract Arm.abi 1472) :=
  Arm.Verified.stackScratch (sig := Proof.Sm4.ecbDirSig) (nm := "scratch") (e := .u64) (n := 182)
    (pre := Proof.Sm4.ecbDirPre Arm.abi.ptrBits) (post := Proof.Sm4.ecbDirPost Arm.abi.ptrBits) (wa := true)
    (stack := 0) (m := 0) (bytes := 1472) ecbAny_verified (by decide) (by decide) (by decide) (by decide)
    (Proof.Sm4.ecbDirPre_local _) (Proof.Sm4.ecbDirPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.Sm4.ecbDirPostOut_local _ vs mm m₁ m₂ r hl) ecbDirFrameSat_pre

end VG.Proof.Sm4.Arm

end

/-!
# SM4 ECB on ARMv7: the functions of one direction

`vg_sm4_ecb_encrypt` and `vg_sm4_ecb_decrypt` (`ecbCall`) set `decrypt` and
call `vg_sm4_ecb` (`ecbAny_framed`), in a frame saving `r4` and `lr`, with
`lr` kept in `r4` across the call: 8 bytes of stack above the callee's 1472.
-/

@[expose] public section

namespace VG.Proof.Sm4.Arm

open VG VG.Arm VG.Impl.Sm4.Arm
open VG.Proof.Sm4 (specDirArm)

/-- The ECB contracts with `stack = 1480`, as `sig_pre` evaluates them. -/
def ecbCallArm (d : Dir) : Contract Arm.isa where
  pre s :=
    let sched : Region := ⟨State.addr (s.gpr .r0), 128⟩
    let data : Region := ⟨State.addr (s.gpr .r1), (s.gpr .r2).toNat * 16⟩
    let stk : Region := ⟨State.addr s.sp - BitVec.ofNat 64 1480, 1480⟩
    1480 ≤ s.sp.toNat ∧ s.rd = [sched] ∧ s.wr = [data] ∧ sched.Disjoint data ∧ stk.Disjoint sched ∧
      stk.Disjoint data ∧ (s.gpr .r0).toNat + 128 ≤ 2 ^ 32 ∧ (s.gpr .r1).toNat + (s.gpr .r2).toNat * 16 ≤ 2 ^ 32
  post s s' :=
    Spec.Sm4.blocksAt s'.mem (State.addr (s.gpr .r1)) (s.gpr .r2).toNat =
      Spec.Sm4.ecb (Spec.Sm4.scheduleAt s.mem (State.addr (s.gpr .r0))) (specDirArm d)
        (Spec.Sm4.blocksAt s.mem (State.addr (s.gpr .r1)) (s.gpr .r2).toNat)
  pub s₁ s₂ :=
    s₁.sp = s₂.sp ∧ s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧ s₁.gpr .r2 = s₂.gpr .r2

/-- The value `ecbCall d` sets `decrypt` to. -/
def dirFlag : Dir → Nat
  | .encrypt => 0
  | .decrypt => 1

theorem ecbCall_eq (d : Dir) :
    ecbCall d = .frame (.push [.r4, .lr])
      (.seq (.block [.mov .r4 (.reg .lr), .mov .r3 (.imm (BitVec.ofNat 32 (dirFlag d)))])
        (.seq (.call "vg_sm4_ecb" ecbAnyCode) (.block [.mov .lr (.reg .r4)])))
      (.pop .r4 (4 * [Reg.r4, .lr].length)) := by
  cases d <;> rfl

theorem ecbAnyCode_stack : VG.Arm.FrameStack.armStack ecbAnyCode ≤ 1472 := by decide +kernel

/-- The state the call is made from, `σ`: after the push of `s₀`'s `r4` and
`lr`, `lr` kept in `r4` and `decrypt` set. -/
structure Entry (d : Dir) (s₀ σ : State) : Prop where
  gpr : ∀ r, r ≠ .r4 → r ≠ .r3 → σ.gpr r = s₀.gpr r
  r4 : σ.gpr .r4 = s₀.gpr .lr
  r3 : σ.gpr .r3 = BitVec.ofNat 32 (dirFlag d)
  sp : σ.sp = s₀.sp - BitVec.ofNat 32 8
  mem : σ.mem = (pushed [.r4, .lr] s₀).mem
  rd : σ.rd = s₀.rd
  wr : σ.wr = ⟨State.addr (s₀.sp - BitVec.ofNat 32 8), 8⟩ :: s₀.wr

theorem movs_wp (d : Dir) (s₀ : State) :
    WP isa (.block [.mov .r4 (.reg .lr), .mov .r3 (.imm (BitVec.ofNat 32 (dirFlag d)))]) (pushed [.r4, .lr] s₀)
      (Entry d s₀) :=
  VG.Proof.MdStream.Arm.wp_mov (VG.Proof.MdStream.Arm.op2_reg _ _) fun σ₂ u₂ =>
    VG.Proof.MdStream.Arm.wp_mov (VG.Proof.MdStream.Arm.op2_imm (by cases d <;> decide)) fun σ₃ u₃ =>
      WP.block_nil
        { gpr := fun r h4 h3 => by rw [u₃.other r h3, u₂.other r h4, pushed_gpr]
          r4 := by rw [u₃.other _ (by decide), u₂.gpr, pushed_gpr]
          r3 := u₃.gpr
          sp := by rw [u₃.sp, u₂.sp, pushed_sp]; rfl
          mem := by rw [u₃.mem, u₂.mem]
          rd := by rw [u₃.rd, u₂.rd, pushed_rd]
          wr := by rw [u₃.wr, u₂.wr, pushed_wr]; rfl }

theorem entry_pre {d : Dir} {s₀ σ₃ : State} (hs : (ecbCallArm d).pre s₀) (e : Entry d s₀ σ₃) :
    (Proof.Sm4.ecbDirContract Arm.abi 1472).pre (σ₃.callEntry.withRegions s₀.rd s₀.wr) := by
  obtain ⟨hsp, hrd, hwr, dKD, sK, sD, fitK, fitD⟩ := hs
  obtain ⟨g₃, -, r3₃, sp₃, -, -, -⟩ := e
  have sp8 : (s₀.sp - BitVec.ofNat 32 8).toNat = s₀.sp.toNat - 8 := FrameStack.sub_toNat' (by omega_arith)
  sig_pre [Proof.Sm4.ecbDirContract, Proof.Sm4.ecbDirSig, Spec.Sm4.ecbSig, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val]
  have e0 := g₃ .r0 (by decide) (by decide)
  have e1 := g₃ .r1 (by decide) (by decide)
  have e2 := g₃ .r2 (by decide) (by decide)
  have stS : Region.Sub (Argon2.Arm.stkR σ₃.sp 1472) ⟨State.addr s₀.sp - BitVec.ofNat 64 1480, 1480⟩ := by
    rw [sp₃]; exact Argon2.Arm.stkR_inner (by omega_arith) hsp
  rw [e0, e1, e2, r3₃]
  exact ⟨by rw [sp₃, sp8]; omega_arith, by have := σ₃.sp.isLt; omega_arith, hrd, hwr, dKD, sK.sub_left stS,
    sD.sub_left stS, fitK, fitD, by cases d <;> decide⟩

theorem entry_covers {d : Dir} {s₀ σ₃ : State} (e : Entry d s₀ σ₃) :
    Covers (s₀.rd ++ s₀.wr) (σ₃.rd ++ σ₃.wr) ∧ Covers s₀.wr σ₃.wr := by
  refine ⟨fun a n ⟨r, hr, hc⟩ => ⟨r, ?_, hc⟩, fun a n ⟨r, hr, hc⟩ => ⟨r, ?_, hc⟩⟩
  · rw [e.rd, e.wr]
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ hr
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
  · rw [e.wr]; exact List.mem_cons_of_mem _ hr

theorem ecbCall_correct (d : Dir) (s₀ : State) (hs : (ecbCallArm d).pre s₀) :
    ∃ t s', Exec isa (ecbCall d) s₀ t s' ∧ abiPreserved s₀ s' ∧ (ecbCallArm d).post s₀ s' := by
  obtain ⟨hsp, hrd, hwr, dKD, sK, sD, fitK, fitD⟩ := hs
  -- The frame's 8 bytes, below the stack the contract reserves.
  have frSub : Region.Sub (Argon2.Arm.stkR s₀.sp 8) ⟨State.addr s₀.sp - BitVec.ofNat 64 1480, 1480⟩ :=
    Argon2.Arm.stkR_sub (by omega_arith) hsp
  have hfr : Frame [Argon2.Arm.stkR s₀.sp 8] s₀.mem (pushed [.r4, .lr] s₀).mem :=
    Argon2.Arm.pushed_stk (rs := [.r4, .lr]) (by simp; omega_arith)
  have hsch : Spec.Sm4.scheduleAt (pushed [.r4, .lr] s₀).mem (State.addr (s₀.gpr .r0)) =
      Spec.Sm4.scheduleAt s₀.mem (State.addr (s₀.gpr .r0)) :=
    Proof.Sm4.scheduleAt_frame hfr fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact (sK.sub_left frSub).symm
  have hblk : Spec.Sm4.blocksAt (pushed [.r4, .lr] s₀).mem (State.addr (s₀.gpr .r1)) (s₀.gpr .r2).toNat =
      Spec.Sm4.blocksAt s₀.mem (State.addr (s₀.gpr .r1)) (s₀.gpr .r2).toNat := by
    have hfit : (s₀.gpr .r2).toNat * 16 ≤ 2 ^ 64 := by omega_arith
    exact Proof.Sm4.blocksAt_frame hfr (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      simpa [State.addr] using (sD.sub_left frSub).symm) hfit
  rw [ecbCall_eq]
  have hn8 : 4 * [Reg.r4, .lr].length ≤ s₀.sp.toNat := by simp; omega_arith
  refine (WP.frame (rs := [.r4, .lr]) (r := .r4) (by decide) hn8 (by decide) ?_).elim
    fun t ⟨s', he, hq⟩ => ⟨t, s', he, hq⟩
  refine WP.seq (WP.mono (movs_wp d s₀) fun σ₃ e => ?_)
  have ⟨pre₃, cov₃⟩ := And.intro (entry_pre ⟨hsp, hrd, hwr, dKD, sK, sD, fitK, fitD⟩ e) (entry_covers e)
  obtain ⟨g₃, r4₃, r3₃, sp₃, mem₃, rd₃, wr₃⟩ := e
  have sp8 : (s₀.sp - BitVec.ofNat 32 8).toNat = s₀.sp.toNat - 8 := FrameStack.sub_toNat' (by omega_arith)
  refine WP.seq (FrameStack.WP.callF (k := Proof.Sm4.ecbDirContract Arm.abi 1472) ecbAny_framed.1
    (rd := s₀.rd) (wr := s₀.wr) ?_ ?_ ?_ ?_ ?_)
  · exact pre₃
  · exact cov₃.1
  · exact cov₃.2
  · rw [sp₃, sp8]; have := ecbAnyCode_stack; unfold ecbAnyCode at this; omega_arith
  · intro s' rd' wr' sp' fr' pres' post'
    refine VG.Proof.MdStream.Arm.wp_mov (VG.Proof.MdStream.Arm.op2_reg _ _) fun σ₄ u₄ => WP.block_nil ?_
    have r4' : s'.gpr .r4 = s₀.gpr .lr := by rw [pres' .r4 (by decide) (by decide), r4₃]
    have sp4 : σ₄.sp = s₀.sp - BitVec.ofNat 32 8 := by rw [u₄.sp, sp', sp₃]
    have hsp8 : 8 ≤ s₀.sp.toNat := by omega_arith
    -- The word `r4` was pushed to, in the frame below the stack the contract reserves.
    have hsub4 : Region.Sub ⟨State.addr (s₀.sp - BitVec.ofNat 32 8), 4⟩
        ⟨State.addr s₀.sp - BitVec.ofNat 64 1480, 1480⟩ := by
      refine fun x hx => frSub x ?_
      rw [FrameStack.addr_sub' hsp8] at hx
      have := Offset.sub_base (State.addr s₀.sp - BitVec.ofNat 64 8) (d := 0) (n := 4) (k := 8) (by omega_arith)
      simp only [BitVec.add_zero] at this
      exact this x hx
    have hw4 : s'.mem.readW (State.addr (s₀.sp - BitVec.ofNat 32 8)) 32 = s₀.gpr .r4 := by
      rw [fr'.readW (r := ⟨State.addr (s₀.sp - BitVec.ofNat 32 8), 4⟩) (Region.contains_self _ _) ?_
        (by decide), mem₃]
      · have := Argon2.Arm.storeWords_readW s₀.mem (s₀.sp - BitVec.ofNat 32 8) [s₀.gpr .r4, s₀.gpr .lr]
          (by rw [sp8]; have := s₀.sp.isLt; simp; omega_arith) (i := 0) (by simp)
        simpa [pushed] using this
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · rw [hwr, List.mem_singleton] at hr; subst hr; exact sD.sub_left hsub4
        · rw [List.mem_singleton] at hr; subst hr
          rw [sp₃]
          simp only [FrameStack.belowA]
          rw [FrameStack.addr_sub' (x := s₀.sp - BitVec.ofNat 32 8)
            (by rw [sp8]; have := ecbAnyCode_stack; unfold ecbAnyCode at this; omega_arith)]
          exact Offset.base_disjoint_below _ (by
            have := ecbAnyCode_stack; unfold ecbAnyCode at this; omega_arith)
    intro ml ul hfl
    have hfl' : Frame [Argon2.Arm.stkR s₀.sp 8] σ₄.mem ml := by
      rw [show 4 * [Reg.r4, Reg.lr].length = 8 from rfl, FrameStack.addr_sub' hsp8] at hfl; exact hfl
    refine ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩ <;> dsimp only
    · by_cases h4 : r = .r4
      · subst h4
        show (σ₄.setReg .r4 (σ₄.mem.readW (State.addr σ₄.sp) 32)).gpr .r4 = _
        rw [RegUpd.gpr_setReg_self, sp4, u₄.mem]; exact hw4
      · rw [popped_gpr h4]
        by_cases hl : r = .lr
        · subst hl; rw [u₄.gpr, r4']
        · have h3 : r ≠ .r3 := by rintro rfl; revert hr; decide
          rw [u₄.other r hl, pres' r hr hl, g₃ r h4 h3]
    · rw [popped_sp, sp4]; exact BitVec.sub_add_cancel _ _
    · sig_post [Proof.Sm4.ecbDirContract, Proof.Sm4.ecbDirSig, Spec.Sm4.ecbSig, Arm.abi, Arm.argRegs,
        Arm.reduceClassify, Arm.Loc.val] at post'
      have hd' : Proof.Sm4.directionOf (BitVec.ofNat 32 (dirFlag d)).toNat = specDirArm d := by cases d <;> rfl
      rw [g₃ .r0 (by decide) (by decide), g₃ .r1 (by decide) (by decide), g₃ .r2 (by decide) (by decide),
        r3₃, hd', mem₃] at post'
      simp only [State.addr] at hsch hblk
      rw [hsch, hblk] at post'
      show Spec.Sm4.blocksAt ml _ _ = _
      rw [Proof.Sm4.blocksAt_frame hfl' (fun r hr => by
          rw [List.mem_singleton] at hr; subst hr
          simpa [State.addr] using (sD.sub_left frSub).symm) (by omega_arith),
        u₄.mem]
      exact post'

/-- Nothing public: the moves around the call leak nothing. -/
def τ0 : VG.Arm.Taint.T := { regs := .ofList [], flags := false }

theorem τ0_wf (s : State) : VG.Arm.Taint.Wf τ0 s :=
  ⟨fun h => (h rfl).elim, fun _ h => (List.not_mem_nil h).elim, fun h => (Nat.lt_irrefl _ h).elim,
    fun _ h => (List.not_mem_nil h).elim⟩

theorem τ0_agree (s₁ s₂ : State) : VG.Arm.Taint.Agree τ0 s₁ s₂ :=
  ⟨⟨fun r hr => by simp [τ0] at hr, fun h => nomatch h⟩, fun h => (h rfl).elim, τ0_wf s₁, τ0_wf s₂,
    fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun h => (Nat.lt_irrefl _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem entry_pub {d : Dir} {s₁ s₂ σ₁ σ₂ : State} (hp : (ecbCallArm d).pub s₁ s₂)
    (e₁ : Entry d s₁ σ₁) (e₂ : Entry d s₂ σ₂) {rd wr : List Region} :
    (Proof.Sm4.ecbDirContract Arm.abi 1472).pub (σ₁.callEntry.withRegions rd wr) (σ₂.callEntry.withRegions rd wr) := by
  sig_pub [Proof.Sm4.ecbDirContract, Proof.Sm4.ecbDirSig, Spec.Sm4.ecbSig, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val]
  obtain ⟨psp, p0, p1, p2⟩ := hp
  exact ⟨by rw [e₁.sp, e₂.sp, psp], by rw [e₁.gpr _ (by decide) (by decide), e₂.gpr _ (by decide) (by decide), p0],
    by rw [e₁.gpr _ (by decide) (by decide), e₂.gpr _ (by decide) (by decide), p1],
    by rw [e₁.gpr _ (by decide) (by decide), e₂.gpr _ (by decide) (by decide), p2], by rw [e₁.r3, e₂.r3]⟩

theorem movs_rel (d : Dir) {P : State → State → Prop} :
    RelCT isa P (.block [.mov .r4 (.reg .lr), .mov .r3 (.imm (BitVec.ofNat 32 (dirFlag d)))]) fun _ _ => True := by
  cases d <;> exact RelCT.taint (A := VG.Arm.taint) τ0 (fun _ _ _ => τ0_agree _ _) (by taint_decide)

theorem ecbCall_ct (d : Dir) :
    ConstantTime isa (ecbCallArm d).pre (ecbCallArm d).pub (ecbCall d) := by
  rw [ecbCall_eq]
  refine RelCT.constantTime (RelCT.frame (fun s₁ s₂ h => h.2.2.1) ?_)
  refine RelCT.mono (P := fun a b => ∃ p : State × State, ((ecbCallArm d).pre p.1 ∧ (ecbCallArm d).pre p.2 ∧
      (ecbCallArm d).pub p.1 p.2) ∧ a = pushed [.r4, .lr] p.1 ∧ b = pushed [.r4, .lr] p.2) ?_
    (fun a b ⟨s₁, s₂, hp, pa, pb⟩ => ⟨(s₁, s₂), hp, Argon2.Arm.push_eq (by decide) pa,
      Argon2.Arm.push_eq (by decide) pb⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun ⟨s₁, s₂⟩ => ?_
  let H := (ecbCallArm d).pre s₁ ∧ (ecbCallArm d).pre s₂ ∧ (ecbCallArm d).pub s₁ s₂
  refine RelCT.seq (RelCT.wp (F₁ := fun σ => H ∧ Entry d s₁ σ) (F₂ := Entry d s₂)
    (movs_rel d) fun a b ⟨h, ha, hb⟩ =>
      ⟨ha ▸ WP.mono (movs_wp d s₁) fun _ e => ⟨h, e⟩, hb ▸ movs_wp d s₂⟩) ?_
  refine RelCT.seq (RelCT.call ecbAny_framed.1 ecbAny_framed.2.1 s₁.rd s₁.wr
    fun σ₁ σ₂ ⟨_, ⟨⟨h₁, h₂, hp⟩, e₁⟩, e₂⟩ => ?_)
    (RelCT.taint (A := VG.Arm.taint) τ0 (fun _ _ _ => τ0_agree _ _) (by taint_decide))
  have hrd : s₂.rd = s₁.rd := by rw [h₁.2.1, h₂.2.1, hp.2.1]
  have hwr : s₂.wr = s₁.wr := by rw [h₁.2.2.1, h₂.2.2.1, hp.2.2.1, hp.2.2.2]
  have p₂ := entry_pre h₂ e₂
  rw [hrd, hwr] at p₂
  have c₂ := entry_covers e₂
  rw [hrd, hwr] at c₂
  exact ⟨entry_pre h₁ e₁, p₂, entry_pub hp e₁ e₂, (entry_covers e₁).1, (entry_covers e₁).2, c₂.1, c₂.2⟩

/-- A state satisfying the ECB functions' precondition: the schedule at
`0x1000`, one block at `0x3000`. -/
def ecbCallSat : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x3000 | .r2 => 1 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x1000, 128⟩]
  wr := [⟨0x3000, 16⟩]

/-- `vg_sm4_ecb_encrypt` and `vg_sm4_ecb_decrypt`: 1480 bytes of stack. -/
theorem ecbCall_verified (d : Dir) :
    Verified Arm.target (ecbCall d) (Spec.Sm4.ecbContract Arm.abi (specDirArm d) 1480) :=
  Verified.of_correct (ecbCall_correct d) (ecbCall_ct d) (by
    sig_implies [Spec.Sm4.ecbContract, Spec.Sm4.ecbSig, Spec.Sm4.ecbPost, ecbCallArm, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val, State.addr] [ecbCallSat] using ecbCallSat)

end VG.Proof.Sm4.Arm

end

/-!
# SM4-CFB128 and SM4-OFB of a message's last piece on ARMv7 meet their contracts

The generic CFB and OFB over a message's last piece (`Proof.Modes.Arm.seqFinal_verified`)
over Sm4's ECB function (`ecbSpec .encrypt`) meet the contracts with a scratch
buffer of 9 words, with the 1480 bytes of stack the ECB function uses, with
the specification's results (`Proof.Modes.Arm.cfbEncFinal_post`, …,
`Proof.Modes.Arm.ofbFinal_post`); the
`_framed` theorems keep the buffer on the stack, 80 bytes more, which the
functions' cleanup zeroes.
-/

@[expose] public section

namespace VG.Proof.Sm4.Arm

open VG VG.Arm VG.Impl.Sm4.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm

open VG.Spec.Aes (bytesAt)
open VG.Proof.Modes (blocksOf)

/-- The cipher of a direction, on blocks as lists. -/
def dirCipher : Dir → Spec.Sm4.Schedule → Spec.Cbc.Cipher
  | .encrypt => Spec.Sm4.cipher
  | .decrypt => Spec.Sm4.invCipher

theorem blocksOf_eq (m : Mem) (p : Addr) (n : Nat) :
    blocksOf 16 m p n = (Spec.Sm4.blocksAt m p n).map Vector.toList := by
  simp only [VG.Proof.Modes.blocksOf, Spec.Sm4.blocksAt, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  apply List.ext_getElem (by simp [bytesAt])
  intro j h₁ _
  simp [bytesAt, Spec.Sm4.blockAt]

theorem ofFn_getD (v : Spec.Sm4.Block) : (Vector.ofFn fun i : Fin 16 => v.toList.getD i.val 0) = v := by
  apply Vector.ext; intro i hi; simp [List.getD_eq_getElem?_getD]

/-- The block function of a direction. -/
def dirBlock : Dir → Spec.Sm4.Schedule → Spec.Sm4.Block → Spec.Sm4.Block
  | .encrypt => Spec.Sm4.encryptBlock
  | .decrypt => Spec.Sm4.decryptBlock

theorem dirCipher_toList (dir : Dir) (k : Spec.Sm4.Schedule) (v : Spec.Sm4.Block) :
    dirCipher dir k v.toList = (dirBlock dir k v).toList := by
  cases dir <;> simp only [dirCipher, dirBlock, Spec.Sm4.cipher, Spec.Sm4.invCipher, ofFn_getD]

theorem ecb_dir (dir : Dir) (k : Spec.Sm4.Schedule) (xs : List Spec.Sm4.Block) :
    Spec.Sm4.ecb k (specDirArm dir) xs = xs.map (dirBlock dir k) := by
  cases dir <;> rfl

theorem ecb_stack (dir : Dir) : VG.Arm.FrameStack.armStack (ecbCall dir) ≤ 1480 := by
  cases dir <;> decide +kernel

/-- SM4's ECB function in the direction `dir`, as the modes' core. -/
def ecbSpec (dir : Dir) : CoreSpec (ecbCore dir) where
  keyLen := 128
  stack := 1480
  ciphAt m K _ := dirCipher dir (Spec.Sm4.scheduleAt m K)
  contract := Spec.Sm4.ecbContract Arm.abi (specDirArm dir) 1480
  correct := (ecbCall_verified dir).1
  ct := (ecbCall_verified dir).2.1
  depth := ecb_stack dir
  pre_of _ s h := by
    obtain ⟨stk, rd, wr, kd, bk, bd, fK, fD, -⟩ := h
    sig_pre [Spec.Sm4.ecbContract, Spec.Sm4.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    exact ⟨stk, by have := s.sp.isLt; omega_using [], rd, wr, kd, bk, bd, fK, fD⟩
  post_of _ s s' _ h := by
    sig_post [Spec.Sm4.ecbContract, Spec.Sm4.ecbSig, Spec.Sm4.ecbPost, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] at h
    show blocksOf 16 _ _ _ = (blocksOf 16 _ _ _).map _
    rw [show (ecbCore dir).dReg = .r1 from rfl, show (ecbCore dir).nReg = .r2 from rfl]
    simp only [State.addr]
    rw [blocksOf_eq, blocksOf_eq, h, ecb_dir, List.map_map, List.map_map]
    exact List.map_congr_left fun v _ => (dirCipher_toList dir _ v).symm
  pub_of _ s₁ s₂ h0 h1 h2 h3 _ := by
    sig_pub [Spec.Sm4.ecbContract, Spec.Sm4.ecbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    exact ⟨h0, h1, h2, h3⟩
  ciphAt_congr h := by simp only [Proof.Sm4.scheduleAt_congr h]
  ciphAt_R _ _ _ _ _ := rfl
  cipher_len m K _ b _ := by cases dir <;> (simp [dirCipher, Spec.Sm4.cipher, Spec.Sm4.invCipher]; rfl)
  bw_pos := by cases dir <;> decide
  bw_le := by cases dir <;> decide
  bs_enc := by cases dir <;> decide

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
  rd := [⟨0x1000, 128⟩, ⟨0x8000, 4⟩]
  wr := [⟨0x2000, 16⟩, ⟨0x3000, len⟩, ⟨0, 72⟩]

/-- A state satisfying the functions' precondition. -/
def fbFrameSat (len : Nat) : State := { fbSat len with rd := [⟨0x1000, 128⟩], wr := [⟨0x2000, 16⟩, ⟨0x3000, len⟩] }

/-- Sm4's cipher of the schedule at `k`. -/
abbrev ciphAt (m : Mem) (k : Addr) : Spec.Cbc.Cipher := Spec.Sm4.cipher (Spec.Sm4.scheduleAt m k)

/-- The final functions' signature. -/
abbrev finalSig : Sig := Proof.Modes.finalSig "schedule" .u8 128 16

theorem ciphAt_congr {m₁ m₂ : Mem} {k : Addr}
    (h : ∀ i < 128 * Elem.size .u8, m₂ (k + BitVec.ofNat 64 i) = m₁ (k + BitVec.ofNat 64 i)) :
    ciphAt m₂ k = ciphAt m₁ k := by
  simp only [ciphAt, Proof.Sm4.scheduleAt_congr (m := m₁) (m' := m₂) h]

theorem cfbEncryptFinalTaint : FinalTaint (ecbCore .encrypt) cfbEnc :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cfbEncryptFinal_implies : (seqFinalArm (ecbCore .encrypt) (ecbSpec .encrypt) cfbEnc).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 9 (Curry.const (fun _ => True) _)
      (Proof.Modes.encFinalPost ciphAt 16 Arm.abi.ptrBits) true 1480) where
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
      (Proof.Modes.encFinalPost ciphAt 16 Arm.abi.ptrBits) true 1480) :=
  seqFinal_verified (ecbSpec .encrypt) (cfbEnc_finalOk _ (by decide) (by decide) (by decide)) cfbEncryptFinalTaint
    cfbEncryptFinal_implies

theorem cfbDecryptFinalTaint : FinalTaint (ecbCore .encrypt) cfbDecF :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem cfbDecryptFinal_implies : (seqFinalArm (ecbCore .encrypt) (ecbSpec .encrypt) cfbDecF).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 9 (Curry.const (fun _ => True) _)
      (Proof.Modes.decFinalPost ciphAt 16 Arm.abi.ptrBits) true 1480) where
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
      (Proof.Modes.decFinalPost ciphAt 16 Arm.abi.ptrBits) true 1480) :=
  seqFinal_verified (ecbSpec .encrypt) (cfbDecF_finalOk _ (by decide) (by decide) (by decide)) cfbDecryptFinalTaint
    cfbDecryptFinal_implies

theorem cfbEncryptFinalFrameSat : ∃ s, (Spec.Sm4.cfbEncryptFinalContract Arm.abi 1560).pre s := by
  implies_sat [Spec.Sm4.cfbEncryptFinalContract, Spec.Sm4.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `cfbEncryptFinal`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cfbEncryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 80 0 cfbEncryptFinal)
      (Spec.Sm4.cfbEncryptFinalContract Arm.abi 1560) :=
  Arm.Verified.stackScratch (sig := Spec.Sm4.cfbFinalSig) (nm := "scratch") (e := .u64) (n := 9)
    (post := Proof.Modes.encFinalPost ciphAt 16 Arm.abi.ptrBits) (wa := true) (stack := 1480) (m := 0) (bytes := 80)
    cfbEncryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.encFinalPostIn_local _ ciphAt_congr)
    (fun vs mm m₁ m₂ r hl _ => Proof.Modes.encFinalPost_local _ vs mm m₁ m₂ r hl) cfbEncryptFinalFrameSat

theorem cfbDecryptFinalFrameSat : ∃ s, (Spec.Sm4.cfbDecryptFinalContract Arm.abi 1560).pre s := by
  implies_sat [Spec.Sm4.cfbDecryptFinalContract, Spec.Sm4.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `cfbDecryptFinal`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem cfbDecryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 80 0 cfbDecryptFinal)
      (Spec.Sm4.cfbDecryptFinalContract Arm.abi 1560) :=
  Arm.Verified.stackScratch (sig := Spec.Sm4.cfbFinalSig) (nm := "scratch") (e := .u64) (n := 9)
    (post := Proof.Modes.decFinalPost ciphAt 16 Arm.abi.ptrBits) (wa := true) (stack := 1480) (m := 0) (bytes := 80)
    cfbDecryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.decFinalPostIn_local _ ciphAt_congr)
    (fun vs mm m₁ m₂ r hl _ => Proof.Modes.decFinalPost_local _ vs mm m₁ m₂ r hl) cfbDecryptFinalFrameSat

/-! ## OFB of a message's last piece -/

theorem ofbFinalTaint : FinalTaint (ecbCore .encrypt) VG.Impl.Modes.Arm.ofb :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem ofbFinal_implies : (seqFinalArm (ecbCore .encrypt) (ecbSpec .encrypt) VG.Impl.Modes.Arm.ofb).Implies
    (Sig.scratchContract Arm.abi finalSig "scratch" .u64 9 (Curry.const (fun _ => True) _)
      (Proof.Modes.ofbFinalPost ciphAt 16 Arm.abi.ptrBits) true 1480) where
  pre s h := seqArm_pre_rw (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm) (by
    sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h)
  post s s' _ h := by
    sig_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.ofbFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := ofbFinal_post h fun b => by
      show _ = 16
      simp [ecbSpec, dirCipher, Spec.Sm4.cipher]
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
      (Proof.Modes.ofbFinalPost ciphAt 16 Arm.abi.ptrBits) true 1480) :=
  seqFinal_verified (ecbSpec .encrypt) (ofb_finalOk _ (by decide) (by decide) (by decide)) ofbFinalTaint
    ofbFinal_implies

theorem ofbFinalFrameSat : ∃ s, (Spec.Sm4.ofbFinalContract Arm.abi 1560).pre s := by
  implies_sat [Spec.Sm4.ofbFinalContract, Spec.Sm4.ofbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-- `ofbFinal`, with its scratch buffer on the stack (which its function's cleanup zeroes). -/
theorem ofbFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 80 0 ofbFinal)
      (Spec.Sm4.ofbFinalContract Arm.abi 1560) :=
  Arm.Verified.stackScratch (sig := Spec.Sm4.ofbFinalSig) (nm := "scratch") (e := .u64) (n := 9)
    (post := Proof.Modes.ofbFinalPost ciphAt 16 Arm.abi.ptrBits) (wa := true) (stack := 1480) (m := 0) (bytes := 80)
    ofbFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Modes.ofbFinalPostIn_local _ ciphAt_congr)
    (fun vs mm m₁ m₂ r hl _ => Proof.Modes.ofbFinalPost_local _ vs mm m₁ m₂ r hl) ofbFinalFrameSat

end VG.Proof.Sm4.Arm

end

/-! ### `Sm4.Arm.SerialCfbTaint`, which only this module used -/

section

/-! # Constant-time input filling and encryption for CFB encryption -/

@[expose] public section
namespace VG.Proof.Sm4.Arm.SerialCfbTaint
open VG VG.Arm VG.Impl.Sm4.Arm

theorem groupHead_check : ∃ h, (taint.check (Taint.ofRegs [.r6, .r7, .r8])
    (.seq SerialCfb.count (.seq BatchCfb.fill BatchCtr.crypt)) h).isSome = true := ⟨_, by taint_decide⟩

theorem groupTail_check : ∃ h, (taint.check (Taint.ofRegs [.r6, .r7, .r8, .r10])
    (.seq BatchCtr.xorGroup (.seq (.block SerialCfb.saveCipher)
      (.block [.subs .r7 .r7 (.reg .r10)]))) h).isSome = true := ⟨_, by taint_decide⟩

end VG.Proof.Sm4.Arm.SerialCfbTaint

end

end

/-! ### `Sm4.Arm.SerialCfbBody`, which only this module used -/

section

/-! # Functional composition of the prepared, serial SM4-CFB encryption implementation -/

@[expose] public section

namespace VG.Proof.Sm4.Arm.SerialCfbBody

open VG VG.Arm VG.Impl.Sm4.Arm VG.Proof.Sm4.Arm
open VG.Impl.Aes.Arm (sb movR)
open VG.Proof.Sm4.Arm.BatchXor
open VG.Proof.Sm4.Arm.BatchFill VG.Proof.Sm4.Arm.BatchEntry VG.Proof.Sm4.Arm.BatchChain
open VG.Proof.Sm4.Arm.BatchPrologue VG.Proof.Sm4.Arm.SerialCfbLoop VG.Proof.Sm4.Arm.BatchGroup
open VG.Spec.Aes (bytesAt)

structure Post (s₀ s : State) : Prop where
  regs : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  data : Spec.Cbc.blocksAt s.mem (State.addr (Dp s₀)) (N s₀) =
    Spec.Cfb.encrypt (Spec.Sm4.cipher (Spec.Sm4.scheduleAt s₀.mem (State.addr (Kp s₀))))
      (bytesAt s₀.mem (State.addr (Iv s₀)) 16) (Spec.Cbc.blocksAt s₀.mem (State.addr (Dp s₀)) (N s₀))
  iv : bytesAt s.mem (State.addr (Iv s₀)) 16 =
    Spec.Cbc.next (bytesAt s₀.mem (State.addr (Iv s₀)) 16)
      (Spec.Cfb.encrypt (Spec.Sm4.cipher (Spec.Sm4.scheduleAt s₀.mem (State.addr (Kp s₀))))
        (bytesAt s₀.mem (State.addr (Iv s₀)) 16)
        (Spec.Cbc.blocksAt s₀.mem (State.addr (Dp s₀)) (N s₀)))
  sp : s.sp = s₀.sp

theorem body_wp {s₀ : State} (hp : Pre s₀) : WP isa SerialCfb.encrypt s₀ (Post s₀) := by
  refine WP.of_fp (by lit_decide) ?_
  have hw := hp.writable (r := wsR s₀) (by simp)
  have hd := hp.writable (r := dataR s₀) (by simp)
  have hi := hp.writable (r := ivR s₀) (by simp)
  refine WP.seq (WP.mono (prologue_wp hp) fun s₁ p => ?_)
  have blocks₁ : Spec.Cbc.blocksAt s₁.mem (State.addr (Dp s₀)) (N s₀) =
      Spec.Cbc.blocksAt s₀.mem (State.addr (Dp s₀)) (N s₀) := by
    unfold Spec.Cbc.blocksAt
    apply List.map_congr_left
    intro j hj
    apply bytes_frame (P := dataAddr (Dp s₀) j) p.frame
    intro r hr
    simp only [List.mem_singleton] at hr; subst hr
    exact hp.ds.sub_left (Offset.sub_base _ (by have := List.mem_range.mp hj; change 16 * j + 16 ≤ 16 * N s₀; omega_using [this]))
  refine WP.seq (WP.mono (loopOrEmpty_wp (s₀.gpr .r3).isLt p.base p.data p.left p.z hp.fitB hp.fitD
    (by rw [p.wr]; exact hw) (by rw [p.wr]; exact hd) hp.ds p.table p.counter) fun s₂ l => ?_)
  have base₂ : s₂.gpr sb = Sc s₀ := (l.regs _ (by simp [sb])).trans p.base
  have iv₂ : s₂.gpr .r5 = Iv s₀ := (l.regs _ (by simp)).trans p.iv
  have saved₂ := p.saved.frame mode_slots l.frame (fun r hr => by
    simp only [batchRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact Offset.disjoint_base _ (d := 1456) (n := 36) (k := 4 * slots) (by decide) (by decide)
    · exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)
    · exact hp.ds.symm.sub_left (Offset.sub_base _ (by decide)))
  have cp : ChainPre s₂ (Sc s₀) (Iv s₀) :=
    ⟨base₂, iv₂, hp.fitB, hp.fitI, by rw [l.wr, p.wr]; exact hw,
      by rw [l.wr, p.wr]; exact hi, hp.ivs⟩
  have output := loop_output l
  rw [blocks₁] at output
  apply (WP.block_append_iff (M := isa) (l₁ := BatchCtr.copyCounterOut)
    (l₂ := ([movR .r12 sb] : List Instr) ++ BatchCtr.restore)).mpr
  refine WP.mono (counterOut_wp cp) fun s₃ c => ?_
  have saved₃ := saved₂.frame mode_slots c.frame (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact hp.ivs.symm.sub_left (Offset.sub_base _ (by decide)))
  have blocks₃ : Spec.Cbc.blocksAt s₃.mem (State.addr (Dp s₀)) (N s₀) =
      Spec.Cbc.blocksAt s₂.mem (State.addr (Dp s₀)) (N s₀) := by
    unfold Spec.Cbc.blocksAt
    apply List.map_congr_left
    intro j hj
    apply bytes_frame (P := dataAddr (Dp s₀) j) c.frame
    intro r hr
    simp only [List.mem_singleton] at hr; subst hr
    exact hp.id.symm.sub_left (Offset.sub_base _ (by have := List.mem_range.mp hj; change 16 * j + 16 ≤ 16 * N s₀; omega_using [this]))
  refine WP.mono (restore_wp ((c.regs _ (by decide) (by decide)).trans base₂) hp.fitB
    (by rw [c.wr, l.wr, p.wr]; exact hw) saved₃) fun s₄ ⟨regs, mem, _, _, sp⟩ fp => ?_
  refine ⟨regs fp, ?_, ?_, sp.trans (c.sp.trans (l.sp.trans p.sp))⟩
  · rw [mem, blocks₃]; exact output
  · rw [mem, c.block, l.counter, chain_next, blocks₁]

end VG.Proof.Sm4.Arm.SerialCfbBody

end

end

/-! ### `Sm4.Arm.SerialCfbCT`, which only this module used -/

section

/-! # Constant-time composition for prepared-key SM4-CFB encryption -/

@[expose] public section
namespace VG.Proof.Sm4.Arm.SerialCfbCT

open VG VG.Arm VG.Impl.Sm4.Arm VG.Proof.Sm4.Arm
open VG.Impl.Aes.Arm (sb)
open VG.Proof.Sm4.Arm.SerialCfbHead VG.Proof.Sm4.Arm.SerialCfbLoop
open VG.Proof.Sm4.Arm.BatchPrologue VG.Proof.Sm4.Arm.BatchFill
open VG.Proof.Sm4.Arm.BatchHead (proHead_wp)
open VG.Proof.Sm4.Arm.SerialCfbGroup

theorem append_eq {a b c d : List Leak} (h : a = b) (h' : c = d) : a ++ c = b ++ d := by rw [h, h']

/-- Functional postconditions hold of any execution, by determinism. -/
theorem result {c : Prog isa} {s s' : State} {t : List Leak} {Q : State → Prop}
    (h : WP isa c s Q) (e : Exec isa c s t s') : Q s' := by
  obtain ⟨_, _, e', h'⟩ := h
  obtain ⟨_, rfl⟩ := Exec.det e e'
  exact h'

theorem checked {rs : List Reg} {c : Prog isa}
    (hc : ∃ h, (taint.check (Taint.ofRegs rs) c h).isSome = true)
    {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak}
    (hag : ∀ r ∈ rs, s₁.gpr r = s₂.gpr r)
    (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂') : t₁ = t₂ := by
  obtain ⟨_, hc⟩ := hc
  exact ((RelCT.taint (A := taint) (P := fun a b => ∀ r ∈ rs, a.gpr r = b.gpr r)
    (Taint.ofRegs rs) (fun _ _ h => Taint.agree_ofRegs h) hc) _ _ _ _ _ _ hag e₁ e₂).1

/-- Reassociate the existing group at the point where the helper returns. -/
theorem group_split {s s' : State} {t : List Leak} (e : Exec isa SerialCfb.group s t s') :
    ∃ m th tt, Exec isa groupHead s th m ∧ Exec isa groupTail m tt s' ∧ t = th ++ tt := by
  cases e with | seq a b =>
    cases b with | seq c d =>
      cases c with | seq f g =>
        cases g with | seq k x =>
          exact ⟨_, _, _, .seq a (.seq f k), .seq x d, by simp only [List.append_assoc]⟩

theorem group_ct {B D : BitVec 32} {n : Nat} (hn : 1 ≤ n) (hn32 : n < 2 ^ 32)
    {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak}
    (h₁ : HeadPre B D n s₁) (h₂ : HeadPre B D n s₂) (hd : s₁.gpr .r6 = s₂.gpr .r6)
    (e₁ : Exec isa SerialCfb.group s₁ t₁ s₁') (e₂ : Exec isa SerialCfb.group s₂ t₂ s₂') : t₁ = t₂ := by
  obtain ⟨m₁, th₁, tt₁, eh₁, et₁, tr₁⟩ := group_split e₁
  obtain ⟨m₂, th₂, tt₂, eh₂, et₂, tr₂⟩ := group_split e₂
  have ht : th₁ = th₂ := checked SerialCfbTaint.groupHead_check (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hd
    · rw [h₁.left, h₂.left]
    · exact h₁.base.trans h₂.base.symm) eh₁ eh₂
  have p₁ := result (head_wp hn hn32 h₁) eh₁
  have p₂ := result (head_wp hn hn32 h₂) eh₂
  have tt : tt₁ = tt₂ := checked SerialCfbTaint.groupTail_check (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [p₁.regs _ (by simp), p₂.regs _ (by simp), hd]
    · rw [p₁.regs _ (by simp), p₂.regs _ (by simp), h₁.left, h₂.left]
    · rw [p₁.regs _ (by simp), p₂.regs _ (by simp)]; exact h₁.base.trans h₂.base.symm
    · rw [p₁.group, p₂.group]) et₁ et₂
  rw [tr₁, tr₂, ht, tt]

section
variable {s₀ s₀' : State} {B D : BitVec 32} {K K' : Spec.Sm4.Schedule} {t t' : List Byte} {n : Nat}
    (hn32 : n < 2 ^ 32) (hB : s₀.gpr sb = B) (hB' : s₀'.gpr sb = B)
    (fitB : B.toNat + 4 * BatchCtr.totalSlots ≤ 2 ^ 32) (fitD : D.toNat + 16 * n ≤ 2 ^ 32)
    (hw : Covers [⟨State.addr B, 4 * BatchCtr.totalSlots⟩] s₀.wr)
    (hw' : Covers [⟨State.addr B, 4 * BatchCtr.totalSlots⟩] s₀'.wr)
    (wd : Covers [⟨State.addr D, 16 * n⟩] s₀.wr)
    (wd' : Covers [⟨State.addr D, 16 * n⟩] s₀'.wr)
    (sep : Region.Disjoint ⟨State.addr D, 16 * n⟩ ⟨State.addr B, 4 * BatchCtr.totalSlots⟩)

def LoopRel (s₀ s₀' : State) (B D : BitVec 32) (K K' : Spec.Sm4.Schedule) (t t' : List Byte)
    (n m : Nat) (a b : State) : Prop :=
  ∃ i, m = n - i ∧ i < n ∧ LoopInv s₀ B D K t n i a ∧ LoopInv s₀' B D K' t' n i b

include hn32 hB hB' fitB fitD hw hw' wd wd' sep in
 theorem loop_ct (m : Nat) :
    RelCT isa (LoopRel s₀ s₀' B D K K' t t' n m) (.loop SerialCfb.group .ne)
      (fun a b => LoopInv s₀ B D K t n n a ∧ LoopInv s₀' B D K' t' n n b) := by
  refine RelCT.loop (M := isa) (LoopRel s₀ s₀' B D K K' t t' n) (fun m => ?_) m
  intro a b ta tb a' b' ⟨i, hm, hi, l, l'⟩ ea eb
  have p := loop_pre hn32 hi hB fitB fitD hw wd sep l
  have p' := loop_pre hn32 hi hB' fitB fitD hw' wd' sep l'
  have eqtr := group_ct (by omega_using [hi]) (by omega_using [hn32]) p p' (by rw [l.data, l'.data]) ea eb
  obtain ⟨la, za⟩ := result (loopInv_step hn32 hi hB fitB fitD hw wd sep l) ea
  obtain ⟨lb, zb⟩ := result (loopInv_step hn32 hi hB' fitB fitD hw' wd' sep l') eb
  have evA : isa.eval .ne a' = some !decide (i + 1 = n) := by
    change some (!a'.z) = _; rw [za]
  have evB : isa.eval .ne b' = some !decide (i + 1 = n) := by
    change some (!b'.z) = _; rw [zb]
  refine ⟨eqtr, by rw [evA, evB], ?_, ?_⟩
  · intro h
    rw [evA] at h
    have he : i + 1 = n := by simpa using h
    rw [he] at la lb
    exact ⟨la, lb⟩
  · intro h
    rw [evA] at h
    have he : i + 1 ≠ n := by simpa using h
    refine ⟨n - (i + 1), by omega_using [hm, hi], i + 1, rfl, ?_, la, lb⟩
    have := la.bound
    omega_using [hi, he]

include hn32 hB hB' fitB fitD hw hw' wd wd' sep in
 theorem dataLoop_ct :
    RelCT isa (fun a b => LoopInv s₀ B D K t n 0 a ∧ LoopInv s₀' B D K' t' n 0 b ∧
      a.z = decide (n = 0) ∧ b.z = decide (n = 0)) SerialCfb.dataLoop (fun _ _ => True) := by
  have ev {a : State} (h : a.z = decide (n = 0)) : isa.eval .eq a = some (decide (n = 0)) := by
    change some a.z = _; rw [h]
  refine RelCT.ite (fun a b h => by rw [ev h.2.2.1, ev h.2.2.2]) ?_ ?_
  · obtain ⟨_, hc⟩ := BatchTaint.nil_check
    exact RelCT.taint (A := taint) (Taint.ofRegs []) (fun _ _ _ => Taint.agree_ofRegs (fun r hr => by simp at hr)) hc
  · refine (loop_ct (K := K) (K' := K') (t := t) (t' := t') hn32 hB hB' fitB fitD hw hw' wd wd' sep n).mono (fun a b h => ?_) (fun _ _ _ => trivial)
    have he := h.2
    rw [ev h.1.2.2.1] at he
    have hn : 0 < n := by
      have : n ≠ 0 := by simpa using he
      omega_using [this]
    exact ⟨0, by omega_using [], hn, h.1.1, h.1.2.1⟩

end

def Pub (s s' : State) : Prop :=
  s.sp = s'.sp ∧ s.gpr .r0 = s'.gpr .r0 ∧ s.gpr .r1 = s'.gpr .r1 ∧
  s.gpr .r2 = s'.gpr .r2 ∧ s.gpr .r3 = s'.gpr .r3 ∧ Sc s = Sc s'

theorem arg_wf {s : State} (h : Pre s) :
    s.sp.toNat + 4 ≤ 2 ^ 32 ∧ ∀ r ∈ s.wr, Region.Disjoint ⟨State.addr s.sp, 4⟩ r := by
  refine ⟨h.spFit, ?_⟩
  intro r hr
  have he : (⟨State.addr s.sp, 4⟩ : Region) = argR s := by simp [argR, stackArgAddr]
  rw [he, h.wr] at *
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [h.ia.symm, h.da.symm, h.sa.symm]

theorem prologue_ct {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak}
    (h₁ : Pre s₁) (h₂ : Pre s₂) (hq : Pub s₁ s₂)
    (e₁ : Exec isa BatchCtr.prologue s₁ t₁ s₁') (e₂ : Exec isa BatchCtr.prologue s₂ t₂ s₂') : t₁ = t₂ := by
  cases e₁ with | seq a b =>
    cases b with | seq p u =>
      cases e₂ with | seq a' b' =>
        cases b' with | seq p' u' =>
          have eh := Exec.seq a p
          have eh' := Exec.seq a' p'
          have hag : VG.Arm.Taint.Agree (argTaint [.r0, .r1, .r2, .r3] 4) s₁ s₂ :=
            agree_argTaint (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl
              exacts [hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1]) hq.1 (arg_wf h₁) (arg_wf h₂)
              (argMem_of (j := 1) hq.1 h₁.spFit (fun i hi => by
                have he : i = 0 := by omega_using [hi]
                subst i
                exact hq.2.2.2.2.2))
          obtain ⟨_, hc⟩ := BatchTaint.proHead_check
          have heq := ((RelCT.taint (A := taint) (P := fun a b => VG.Arm.Taint.Agree (argTaint [.r0, .r1, .r2, .r3] 4) a b)
            (argTaint [.r0, .r1, .r2, .r3] 4) (fun _ _ h => h) hc) _ _ _ _ _ _ hag eh eh').1
          obtain ⟨i, n, b⟩ := result (proHead_wp h₁) eh
          obtain ⟨i', n', b'⟩ := result (proHead_wp h₂) eh'
          have heq' := checked BatchTaint.setup_check (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · rw [i, i']; exact hq.2.2.1
            · rw [n, n']; unfold N; rw [hq.2.2.2.2.1]
            · exact b.trans (hq.2.2.2.2.2.trans b'.symm)) u u'
          simpa only [List.append_assoc] using append_eq heq heq'

theorem initial {s : State} {B D : BitVec 32} {K : Spec.Sm4.Schedule} {t : List Byte} {n : Nat}
    (hD : s.gpr .r6 = D) (hN : s.gpr .r7 = BitVec.ofNat 32 n)
    (hH : Proof.Sm4.Prepared.Holds layout s.mem (State.addr B) K .encrypt)
    (hC : Spec.Aes.bytesAt s.mem (counterAddr B) 16 = t) : LoopInv s B D K t n 0 s :=
  ⟨fun _ _ => rfl, by simpa only [Nat.mul_zero, BitVec.add_zero] using hD,
    by simpa only [Nat.sub_zero] using hN, by omega_using [], rfl, rfl, rfl, Frame.refl _ _, hH,
    by change Spec.Aes.bytesAt s.mem (counterAddr B) 16 = t; exact hC, fun _ h => by omega⟩

theorem cfb_ct : ConstantTime isa Pre Pub SerialCfb.encrypt := by
  intro s₁ s₂ tr₁ tr₂ s₁' s₂' hp₁ hp₂ hq e₁ e₂
  have eB : Sc s₂ = Sc s₁ := hq.2.2.2.2.2.symm
  have eD : Dp s₂ = Dp s₁ := hq.2.2.2.1.symm
  have eN : N s₂ = N s₁ := by unfold N; rw [hq.2.2.2.2.1]
  have hw₁ := hp₁.writable (r := wsR s₁) (by simp)
  have hw₂ := hp₂.writable (r := wsR s₂) (by simp)
  have wd₁ := hp₁.writable (r := dataR s₁) (by simp)
  have wd₂ := hp₂.writable (r := dataR s₂) (by simp)
  cases e₁ with | seq pro rest =>
    cases rest with | seq dl fin =>
      cases e₂ with | seq pro' rest' =>
        cases rest' with | seq dl' fin' =>
          have eqP := prologue_ct hp₁ hp₂ hq pro pro'
          have p := result (prologue_wp hp₁) pro
          have p' := result (prologue_wp hp₂) pro'
          have pb' := p'.base
          have pd' := p'.data
          have pn' := p'.left
          have pt' := p'.table
          have pc' := p'.counter
          have pz' := p'.z
          rw [eB] at pb' pt' pc'
          rw [eD] at pd'
          rw [eN] at pn' pz'
          have ib := initial p.data p.left p.table p.counter
          have ib' := initial pd' pn' pt' pc'
          have w₁ := hw₁
          have w₂ := hw₂
          have d₁ := wd₁
          have d₂ := wd₂
          rw [← p.wr] at w₁ d₁
          rw [← p'.wr] at w₂ d₂
          change Covers [⟨State.addr (Sc s₂), 4 * BatchCtr.totalSlots⟩] _ at w₂
          change Covers [⟨State.addr (Dp s₂), 16 * N s₂⟩] _ at d₂
          rw [eB] at w₂
          rw [eD, eN] at d₂
          have rel := dataLoop_ct (K := Spec.Sm4.scheduleAt s₁.mem (State.addr (Kp s₁)))
            (K' := Spec.Sm4.scheduleAt s₂.mem (State.addr (Kp s₂)))
            (t := Spec.Aes.bytesAt s₁.mem (State.addr (Iv s₁)) 16)
            (t' := Spec.Aes.bytesAt s₂.mem (State.addr (Iv s₂)) 16)
            (s₁.gpr .r3).isLt p.base pb' hp₁.fitB hp₁.fitD w₁ w₂ d₁ d₂ hp₁.ds
          have eqL := (rel _ _ _ _ _ _ ⟨ib, ib', p.z, pz'⟩ dl dl').1
          have l := result (loopOrEmpty_wp (s₁.gpr .r3).isLt p.base p.data p.left p.z hp₁.fitB hp₁.fitD w₁ d₁ hp₁.ds p.table p.counter) dl
          have l' := result (loopOrEmpty_wp (s₁.gpr .r3).isLt pb' pd' pn' pz' hp₁.fitB hp₁.fitD w₂ d₂ hp₁.ds pt' pc') dl'
          have eqF := checked BatchTaint.finish_check (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · rw [l.regs _ (by simp), l'.regs _ (by simp), p.iv, p'.iv]; exact hq.2.2.1
            · rw [l.regs _ (by simp), l'.regs _ (by simp)]
              exact p.base.trans pb'.symm) fin fin'
          exact append_eq eqP (append_eq eqL eqF)

end VG.Proof.Sm4.Arm.SerialCfbCT

end

end

/-! # Serial ARMv7 SM4-CFB encryption meets the public, wiped-stack contract -/

@[expose] public section
namespace VG.Proof.Sm4.Arm.SerialCfbVerified

open VG VG.Arm VG.Impl.Sm4.Arm
open VG.Proof.Sm4.Arm.BatchPrologue VG.Proof.Sm4.Arm.SerialCfbBody VG.Proof.Sm4.Arm.SerialCfbCT

def cfbArm : Contract isa where
  pre := Pre
  post := Post
  pub := Pub

theorem correct (s : State) (h : cfbArm.pre s) :
    ∃ t s', Exec isa SerialCfb.encrypt s t s' ∧ abiPreserved s s' ∧ cfbArm.post s s' := by
  obtain ⟨t, s', e, p⟩ := body_wp h
  exact ⟨t, s', e, ⟨p.regs, p.sp⟩, p⟩

def satState : State where
  gpr r := match r with | .r0 => 0x1000 | .r1 => 0x2000 | .r2 => 0x3000 | .r3 => 1 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x1000, 128⟩, ⟨0x8000, 4⟩]
  wr := [⟨0x2000, 16⟩, ⟨0x3000, 16⟩, ⟨0, 1512⟩]

theorem implies : cfbArm.Implies (Proof.Sm4.fbScratchContract Arm.abi 189 Proof.Sm4.cfbEncPost 0) where
  pre s h := by
    sig_pre [Proof.Sm4.fbScratchContract, Proof.Sm4.fbScratchSig, Spec.Sm4.ofbSig,
      Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    rcases h with ⟨sp, rd, wr, ki, kd, ks, id, ivs, ia, ds, da, sa, fk, fi, fd, fb⟩
    rw [Nat.mul_comm] at wr kd id ds da fd
    exact ⟨sp, rd, wr, ki, kd, ks, id, ivs, ds, ia, da, sa, fk, fi, fd, fb⟩
  post s s' _ h := by
    sig_post [Proof.Sm4.fbScratchContract, Proof.Sm4.fbScratchSig, Proof.Sm4.cfbEncPost, Spec.Sm4.ofbSig,
      Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    exact ⟨h.data, h.iv⟩
  pub s₁ s₂ _ _ h := by
    sig_pub [Proof.Sm4.fbScratchContract, Proof.Sm4.fbScratchSig, Spec.Sm4.ofbSig,
      Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact h
  sat := by
    sig_implies_sat [Proof.Sm4.fbScratchContract, Proof.Sm4.fbScratchSig, Spec.Sm4.ofbSig,
      Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, State.addr]
      [satState, stackArg, stackArgAddr, Mem.readW, Mem.read] using satState

theorem verified : Verified Arm.target SerialCfb.encrypt (Proof.Sm4.fbScratchContract Arm.abi 189 Proof.Sm4.cfbEncPost 0) :=
  Verified.of_correct correct cfb_ct implies

def frameState : State := { satState with rd := [⟨0x1000, 128⟩], wr := [⟨0x2000, 16⟩, ⟨0x3000, 16⟩] }

theorem frameSat : ∃ s, (Spec.Sm4.cfbEncryptContract Arm.abi 1520).pre s := by
  implies_sat [Spec.Sm4.cfbEncryptContract, Spec.Sm4.ofbSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, State.addr] [frameState, satState] using frameState

theorem framed : Verified Arm.target
    (Impl.StackScratch.Arm.withStackScratch 1520 0 SerialCfb.encrypt)
    (Spec.Sm4.cfbEncryptContract Arm.abi 1520) :=
  Arm.Verified.stackScratch (sig := Spec.Sm4.cfbSig) (nm := "scratch") (e := .u64) (n := 189)
    (post := Proof.Sm4.cfbEncPost Arm.abi.ptrBits) (wa := true) (stack := 0) (m := 0) (bytes := 1520)
    verified (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Sm4.cfbEncPost_local _)
    (fun vs mm m₁ m₂ r hl _ => Proof.Sm4.cfbEncPostOut_local _ vs mm m₁ m₂ r hl) frameSat

end VG.Proof.Sm4.Arm.SerialCfbVerified

end

/-!
# SM4's key expansion, ECB and modes on ARMv7, as emitted

Each function is its code with its cleanup (`Impl.Sm4.Arm.Fn`): the stack
its contract reserves zeroed in a loop (`Impl.Scrub.Arm.scrubAll`), and the
registers a callee may change set to constants. `Fn` below has the theorem of
each: it meets its contract in constant time and returns without secret
residue (`VerifiedScrubbed`), from `Arm.Scrub.verifiedScrubbedAll`, given
that its frames are within that stack (`CodeOk`), which is what its
registration binds.

The postconditions read the memory on return only within their buffers
(`Arm.Scrub.PostOut`, from the lemmas of `Proof/Sm4/Scratch.lean` and its
neighbours, which RISC-V's uses too). ECB's contract reserves 1480 bytes, the
key expansion's 1464 and the final CFB and OFB functions' 1560, which are no
frame size of the model (`FrameOk`): they are proven with 1488, 1472 and 1568
(`Arm.Scrub.Verified.stack_le`).
-/

@[expose] public section

namespace VG.Proof.Sm4.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Impl.StackScratch.Arm

/-! ## The stack, rounded up to a frame of the model -/

theorem ecbSat (d : Impl.Sm4.Arm.Dir) :
    ∃ s, (Spec.Sm4.ecbContract Arm.abi (specDirArm d) 1488).pre s := by
  cases d <;>
  sig_implies_sat [Spec.Sm4.ecbContract, Spec.Sm4.ecbSig, specDirArm, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val, State.addr] [ecbCallSat] using ecbCallSat

theorem ecb_verified (d : Impl.Sm4.Arm.Dir) :
    Verified Arm.target (Impl.Sm4.Arm.ecbCall d) (Spec.Sm4.ecbContract Arm.abi (specDirArm d) 1488) :=
  Verified.stack_le (by decide) (ecbCall_verified d) (ecbSat d)

theorem cfbEncryptFinalSat : ∃ s, (Spec.Sm4.cfbEncryptFinalContract Arm.abi 1568).pre s := by
  implies_sat [Spec.Sm4.cfbEncryptFinalContract, Spec.Sm4.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

theorem cfbDecryptFinalSat : ∃ s, (Spec.Sm4.cfbDecryptFinalContract Arm.abi 1568).pre s := by
  implies_sat [Spec.Sm4.cfbDecryptFinalContract, Spec.Sm4.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

theorem ofbFinalSat : ∃ s, (Spec.Sm4.ofbFinalContract Arm.abi 1568).pre s := by
  implies_sat [Spec.Sm4.ofbFinalContract, Spec.Sm4.ofbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [fbFrameSat, fbSat] using fbFrameSat 1

/-! ## The key expansion, a call of `vg_sm4_expand_key_core`

`vg_sm4_expand_key` (`expandKeyCall`) calls the key expansion's code with its
working space on the stack (`expandKey_framedU`), the internal
`vg_sm4_expand_key_core` that SM4-GCM's functions call too, in a frame saving
`r4` and `lr`, with `lr` kept in `r4` across the call (`WrapEntry`): 8 bytes
of stack above the callee's 1456, so 1464, proven as 1472, a frame size of
the model. -/

section

open VG.Proof.Modes.Arm (WrapEntry wrapMov_wp wrap_covers wrapMov_rel wrapRet_rel)

/-- The key expansion's contract with `stack = 1464`, as `sig_pre` evaluates it. -/
def keyCallArm : Contract Arm.isa where
  pre s :=
    let key : Region := ⟨State.addr (s.gpr .r0), 16⟩
    let sch : Region := ⟨State.addr (s.gpr .r1), 128⟩
    let stk : Region := ⟨State.addr s.sp - BitVec.ofNat 64 1464, 1464⟩
    1464 ≤ s.sp.toNat ∧ s.rd = [key] ∧ s.wr = [sch] ∧ key.Disjoint sch ∧ stk.Disjoint key ∧
      stk.Disjoint sch ∧ (s.gpr .r0).toNat + 16 ≤ 2 ^ 32 ∧ (s.gpr .r1).toNat + 128 ≤ 2 ^ 32
  post s s' :=
    Spec.Sm4.scheduleAt s'.mem (State.addr (s.gpr .r1)) =
      Spec.Sm4.expandKey (Spec.Sm4.blockAt s.mem (State.addr (s.gpr .r0)))
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1

theorem keyCode_stack : armStack (withRegScratch 1456 .r2 Impl.Sm4.Arm.expandKey) ≤ 1456 := by decide +kernel

private theorem keyEntry_pre {s₀ σ : State} (hs : keyCallArm.pre s₀) (e : WrapEntry s₀ σ) :
    (Spec.Sm4.expandKeyContract Arm.abi 1456).pre (σ.callEntry.withRegions s₀.rd s₀.wr) := by
  obtain ⟨hsp, hrd, hwr, dKS, sK, sS, fitK, fitS⟩ := hs
  have sp8 : (s₀.sp - BitVec.ofNat 32 8).toNat = s₀.sp.toNat - 8 := sub_toNat' (by omega_arith)
  sig_pre [Spec.Sm4.expandKeyContract, Spec.Sm4.expandKeySig, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val]
  have stS : Region.Sub (Argon2.Arm.stkR σ.sp 1456) ⟨State.addr s₀.sp - BitVec.ofNat 64 1464, 1464⟩ := by
    rw [e.sp]; exact Argon2.Arm.stkR_inner (by omega_arith) hsp
  rw [e.gpr .r0 (by decide), e.gpr .r1 (by decide)]
  exact ⟨by rw [e.sp, sp8]; omega_arith, by have := σ.sp.isLt; omega_arith, hrd, hwr, dKS, sK.sub_left stS,
    sS.sub_left stS, fitK, fitS⟩

theorem keyCall_correct (s₀ : State) (hs : keyCallArm.pre s₀) :
    ∃ t s', Exec isa Impl.Sm4.Arm.expandKeyCall s₀ t s' ∧ abiPreserved s₀ s' ∧ keyCallArm.post s₀ s' := by
  obtain ⟨hsp, hrd, hwr, dKS, sK, sS, fitK, fitS⟩ := hs
  -- The frame's 8 bytes, below the stack the contract reserves.
  have frSub : Region.Sub (Argon2.Arm.stkR s₀.sp 8) ⟨State.addr s₀.sp - BitVec.ofNat 64 1464, 1464⟩ :=
    Argon2.Arm.stkR_sub (by omega_arith) hsp
  have hfr : Frame [Argon2.Arm.stkR s₀.sp 8] s₀.mem (pushed [.r4, .lr] s₀).mem :=
    Argon2.Arm.pushed_stk (rs := [.r4, .lr]) (by simp; omega_arith)
  have hkey : Spec.Sm4.blockAt (pushed [.r4, .lr] s₀).mem (State.addr (s₀.gpr .r0)) =
      Spec.Sm4.blockAt s₀.mem (State.addr (s₀.gpr .r0)) := by
    apply Vector.ext; intro i hi
    simp only [Spec.Sm4.blockAt, Vector.getElem_ofFn]
    exact hfr.bytes (R := ⟨State.addr (s₀.gpr .r0), 16⟩) (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact (sK.sub_left frSub).symm) (by show 16 ≤ 2 ^ 64; decide) hi
  unfold Impl.Sm4.Arm.expandKeyCall
  have hn8 : 4 * [Reg.r4, .lr].length ≤ s₀.sp.toNat := by simp; omega_arith
  refine (WP.frame (rs := [.r4, .lr]) (r := .r4) (by decide) hn8 (by decide) ?_).elim
    fun t ⟨s', he, hq⟩ => ⟨t, s', he, hq⟩
  refine WP.seq (WP.mono (wrapMov_wp s₀) fun σ₃ e => ?_)
  have pre₃ := keyEntry_pre ⟨hsp, hrd, hwr, dKS, sK, sS, fitK, fitS⟩ e
  have cov₃ := wrap_covers e
  have sp8 : (s₀.sp - BitVec.ofNat 32 8).toNat = s₀.sp.toNat - 8 := sub_toNat' (by omega_arith)
  refine WP.seq (FrameStack.WP.callF (k := Spec.Sm4.expandKeyContract Arm.abi 1456) Proof.Sm4.Arm.expandKey_framedU.1
    (rd := s₀.rd) (wr := s₀.wr) pre₃ cov₃.1 cov₃.2 (by rw [e.sp, sp8]; have := keyCode_stack; omega_arith) ?_)
  intro s' rd' wr' sp' fr' pres' post'
  refine VG.Proof.MdStream.Arm.wp_mov (VG.Proof.MdStream.Arm.op2_reg _ _) fun σ₄ u₄ => WP.block_nil ?_
  have r4' : s'.gpr .r4 = s₀.gpr .lr := by rw [pres' .r4 (by decide) (by decide), e.r4]
  have sp4 : σ₄.sp = s₀.sp - BitVec.ofNat 32 8 := by rw [u₄.sp, sp', e.sp]
  have hsp8 : 8 ≤ s₀.sp.toNat := by omega_arith
  -- The word `r4` was pushed to, in the frame below the stack the contract reserves.
  have hsub4 : Region.Sub ⟨State.addr (s₀.sp - BitVec.ofNat 32 8), 4⟩
      ⟨State.addr s₀.sp - BitVec.ofNat 64 1464, 1464⟩ := by
    refine fun x hx => frSub x ?_
    rw [FrameStack.addr_sub' hsp8] at hx
    have := Offset.sub_base (State.addr s₀.sp - BitVec.ofNat 64 8) (d := 0) (n := 4) (k := 8) (by omega_arith)
    simp only [BitVec.add_zero] at this
    exact this x hx
  have hw4 : s'.mem.readW (State.addr (s₀.sp - BitVec.ofNat 32 8)) 32 = s₀.gpr .r4 := by
    rw [fr'.readW (r := ⟨State.addr (s₀.sp - BitVec.ofNat 32 8), 4⟩) (Region.contains_self _ _) ?_
      (by decide), e.mem]
    · have := Argon2.Arm.storeWords_readW s₀.mem (s₀.sp - BitVec.ofNat 32 8) [s₀.gpr .r4, s₀.gpr .lr]
        (by rw [sp8]; have := s₀.sp.isLt; simp; omega_arith) (i := 0) (by simp)
      simpa [pushed] using this
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · rw [hwr, List.mem_singleton] at hr; subst hr; exact sS.sub_left hsub4
      · rw [List.mem_singleton] at hr; subst hr
        rw [e.sp]
        simp only [FrameStack.belowA]
        have := keyCode_stack
        rw [FrameStack.addr_sub' (x := s₀.sp - BitVec.ofNat 32 8) (by rw [sp8]; omega_arith)]
        exact Offset.base_disjoint_below _ (by omega_arith)
  intro ml ul hfl
  have hfl' : Frame [Argon2.Arm.stkR s₀.sp 8] σ₄.mem ml := by
    rw [show 4 * [Reg.r4, Reg.lr].length = 8 from rfl, FrameStack.addr_sub' hsp8] at hfl; exact hfl
  refine ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩ <;> dsimp only
  · by_cases h4 : r = .r4
    · subst h4
      show (σ₄.setReg .r4 (σ₄.mem.readW (State.addr σ₄.sp) 32)).gpr .r4 = _
      rw [RegUpd.gpr_setReg_self, sp4, u₄.mem]; exact hw4
    · rw [popped_gpr h4]
      by_cases hl : r = .lr
      · subst hl; rw [u₄.gpr, r4']
      · rw [u₄.other r hl, pres' r hr hl, e.gpr r h4]
  · rw [popped_sp, sp4]; exact BitVec.sub_add_cancel _ _
  · sig_post [Spec.Sm4.expandKeyContract, Spec.Sm4.expandKeySig, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val] at post'
    rw [e.gpr .r0 (by decide), e.gpr .r1 (by decide), e.mem] at post'
    simp only [State.addr] at hkey
    rw [hkey] at post'
    show Spec.Sm4.scheduleAt ml _ = _
    rw [Proof.Sm4.scheduleAt_frame hfl' (fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        simpa [State.addr] using (sS.sub_left frSub).symm),
      u₄.mem]
    exact post'

private theorem keyEntry_pub {s₁ s₂ σ₁ σ₂ : State} (hp : keyCallArm.pub s₁ s₂)
    (e₁ : WrapEntry s₁ σ₁) (e₂ : WrapEntry s₂ σ₂) {rd wr : List Region} :
    (Spec.Sm4.expandKeyContract Arm.abi 1456).pub (σ₁.callEntry.withRegions rd wr)
      (σ₂.callEntry.withRegions rd wr) := by
  sig_pub [Spec.Sm4.expandKeyContract, Spec.Sm4.expandKeySig, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val]
  obtain ⟨psp, p0, p1⟩ := hp
  exact ⟨by rw [e₁.sp, e₂.sp, psp], by rw [e₁.gpr _ (by decide), e₂.gpr _ (by decide), p0],
    by rw [e₁.gpr _ (by decide), e₂.gpr _ (by decide), p1]⟩

theorem keyCall_ct : ConstantTime isa keyCallArm.pre keyCallArm.pub Impl.Sm4.Arm.expandKeyCall := by
  unfold Impl.Sm4.Arm.expandKeyCall
  refine RelCT.constantTime (RelCT.frame (fun s₁ s₂ h => h.2.2.1) ?_)
  refine RelCT.mono (P := fun a b => ∃ p : State × State, (keyCallArm.pre p.1 ∧ keyCallArm.pre p.2 ∧
      keyCallArm.pub p.1 p.2) ∧ a = pushed [.r4, .lr] p.1 ∧ b = pushed [.r4, .lr] p.2) ?_
    (fun a b ⟨s₁, s₂, hp, pa, pb⟩ => ⟨(s₁, s₂), hp, Argon2.Arm.push_eq (by decide) pa,
      Argon2.Arm.push_eq (by decide) pb⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun ⟨s₁, s₂⟩ => ?_
  let H := keyCallArm.pre s₁ ∧ keyCallArm.pre s₂ ∧ keyCallArm.pub s₁ s₂
  refine RelCT.seq (RelCT.wp (F₁ := fun σ => H ∧ WrapEntry s₁ σ) (F₂ := WrapEntry s₂)
    wrapMov_rel fun a b ⟨h, ha, hb⟩ =>
      ⟨ha ▸ WP.mono (wrapMov_wp s₁) fun _ e => ⟨h, e⟩, hb ▸ wrapMov_wp s₂⟩) ?_
  refine RelCT.seq (RelCT.call Proof.Sm4.Arm.expandKey_framedU.1 Proof.Sm4.Arm.expandKey_framedU.2.1 s₁.rd s₁.wr
    fun σ₁ σ₂ ⟨_, ⟨⟨h₁, h₂, hp⟩, e₁⟩, e₂⟩ => ?_) wrapRet_rel
  have hrd : s₂.rd = s₁.rd := by rw [h₁.2.1, h₂.2.1, hp.2.1]
  have hwr : s₂.wr = s₁.wr := by rw [h₁.2.2.1, h₂.2.2.1, hp.2.2]
  have p₂ := keyEntry_pre h₂ e₂
  rw [hrd, hwr] at p₂
  have c₂ := wrap_covers e₂
  rw [hrd, hwr] at c₂
  exact ⟨keyEntry_pre h₁ e₁, p₂, keyEntry_pub hp e₁ e₂, (wrap_covers e₁).1, (wrap_covers e₁).2, c₂.1, c₂.2⟩

/-- `vg_sm4_expand_key`: 1464 bytes of stack. -/
theorem keyCall_verified :
    Verified Arm.target Impl.Sm4.Arm.expandKeyCall (Spec.Sm4.expandKeyContract Arm.abi 1464) :=
  Verified.of_correct keyCall_correct keyCall_ct (by
    sig_implies [Spec.Sm4.expandKeyContract, Spec.Sm4.expandKeySig, keyCallArm, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val, State.addr] [Proof.Sm4.Arm.expandKeyFrameSat] using
      Proof.Sm4.Arm.expandKeyFrameSat)

theorem expandKeySat : ∃ s, (Spec.Sm4.expandKeyContract Arm.abi 1472).pre s := by
  implies_sat [Spec.Sm4.expandKeyContract, Spec.Sm4.expandKeySig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, Arm.State.addr] [Proof.Sm4.Arm.expandKeyFrameSat] using Proof.Sm4.Arm.expandKeyFrameSat

theorem expandKey_verified :
    Verified Arm.target Impl.Sm4.Arm.expandKeyCall (Spec.Sm4.expandKeyContract Arm.abi 1472) :=
  Verified.stack_le (by decide) keyCall_verified expandKeySat

end

/-! ## The stack the functions zeroed in a loop use

The frames of the key expansion and of the modes over whole blocks, which
`scrubAll` zeroes (`Arm.Scrub.CodeOk`). -/

theorem expandKeyCore_code : CodeOk (withRegScratch 1456 .r2 Impl.Sm4.Arm.expandKey) 1456 := by lit_decide
theorem cbcEncryptChained_code : CodeOk (withStackScratch 1520 0 Impl.Sm4.Arm.SerialCbc.encrypt) 1520 := by
  lit_decide
theorem cbcDecryptChained_code : CodeOk (withStackScratch 1520 0 Impl.Sm4.Arm.BatchCbc.decrypt) 1520 := by
  lit_decide
theorem cfbEncrypt_code : CodeOk (withStackScratch 1520 0 Impl.Sm4.Arm.SerialCfb.encrypt) 1520 := by lit_decide
theorem cfbDecrypt_code : CodeOk (withStackScratch 1520 0 Impl.Sm4.Arm.BatchCfb.decrypt) 1520 := by lit_decide
theorem ctr_code : CodeOk (withStackScratch 1520 0 Impl.Sm4.Arm.BatchCtr.ctr) 1520 := by lit_decide
theorem ofb_code : CodeOk (withStackScratch 1520 0 Impl.Sm4.Arm.SerialOfb.crypt) 1520 := by lit_decide

/-! ## The stack of ECB and of the modes over a message's last piece

ECB calls `vg_sm4_ecb` in a frame of 8 bytes, the final CFB and OFB call
ECB's code (`ecbCore`), and the final CTR CTR's, in frames of their own of
80 and 64 bytes: `scrubAll` zeroes the stack of all of them. -/

private theorem blk (is : List Instr) (n : Nat)
    (h : fpOk (.block is) = true := by block_fp) : CodeOk (.block is) n :=
  (CodeOk.block is h).mono (Nat.zero_le n)

private theorem stackScratch_code {b m n : Nat} {c : Prog isa} (h : CodeOk c n) :
    CodeOk (withStackScratch b m c) (n + b) :=
  CodeOk.alloc (CodeOk.seq (blk _ _) h)

theorem ecbAny_code : CodeOk Impl.Sm4.Arm.ecbAnyCode 1472 := by unfold Impl.Sm4.Arm.ecbAnyCode; lit_decide

theorem expandKey_code : CodeOk Impl.Sm4.Arm.expandKeyCall 1472 :=
  CodeOk.push (n := 1464) (CodeOk.seq (blk _ _) (CodeOk.seq (CodeOk.call (expandKeyCore_code.mono (by decide)))
    (blk _ _)))

theorem ecb_code (d : Impl.Sm4.Arm.Dir) : CodeOk (Impl.Sm4.Arm.ecbCall d) 1488 :=
  CodeOk.push (n := 1480) (CodeOk.seq (blk _ _) (CodeOk.seq (CodeOk.call (ecbAny_code.mono (by decide))) (blk _ _)))

private theorem ecbCore_code :
    armStack (Impl.Sm4.Arm.ecbCore .encrypt).code + Proof.Modes.Arm.callExtraArm (Impl.Sm4.Arm.ecbCore .encrypt)
      ≤ 1488 ∧ calleeOk (Impl.Sm4.Arm.ecbCore .encrypt).code = true :=
  ⟨by rw [show Proof.Modes.Arm.callExtraArm (Impl.Sm4.Arm.ecbCore .encrypt) = 0 from rfl, Nat.add_zero]
      exact (ecb_code .encrypt).1, (ecb_code .encrypt).2⟩

theorem cfbEncryptFinal_code : CodeOk (withStackScratch 80 0 Impl.Sm4.Arm.cfbEncryptFinal) 1568 :=
  stackScratch_code (Proof.Modes.Arm.seqFinal_scrubArm ecbCore_code _)
theorem cfbDecryptFinal_code : CodeOk (withStackScratch 80 0 Impl.Sm4.Arm.cfbDecryptFinal) 1568 :=
  stackScratch_code (Proof.Modes.Arm.seqFinal_scrubArm ecbCore_code _)
theorem ofbFinal_code : CodeOk (withStackScratch 80 0 Impl.Sm4.Arm.ofbFinal) 1568 :=
  stackScratch_code (Proof.Modes.Arm.seqFinal_scrubArm ecbCore_code _)

private theorem ctrCall_code : CodeOk Impl.Sm4.Arm.ctrCall 1520 := CodeOk.call ctr_code

theorem ctrFinal_code : CodeOk (withStackScratch 64 0 Impl.Sm4.Arm.ctrFinal) 1584 :=
  stackScratch_code (CodeOk.seq (blk _ _) (CodeOk.seq ctrCall_code (CodeOk.seq (blk _ _)
    (CodeOk.seq (CodeOk.ite (blk _ _) (CodeOk.seq (blk _ _) (CodeOk.seq ctrCall_code
      (CodeOk.seq (blk _ _) (CodeOk.loop (blk _ _)))))) (blk _ _)))))

end VG.Proof.Sm4.Arm.Scrub

/-! ## The memory the contracts read

Each contract reads only the memory that its signature lists, so it survives moving the arguments into a frame
(`Proof/Framework/Arm/FramedScrub.lean`). -/

namespace VG.Proof.Sm4.Arm

open VG.Proof VG.Spec.Sm4

theorem expandKey_local :
    LocalContract Arm.abi Spec.Sm4.expandKeySig fun n => Spec.Sm4.expandKeyContract Arm.abi n := by
  arm_entry_local [Spec.Sm4.expandKeySig]

theorem cbcEncryptChained_local :
    LocalContract Arm.abi Spec.Sm4.cbcChainedSig fun n => Spec.Sm4.cbcEncryptChainedContract Arm.abi n := by
  arm_entry_local [Spec.Sm4.cbcChainedSig]

theorem ofb_local :
    LocalContract Arm.abi Spec.Sm4.ofbSig fun n => Spec.Sm4.ofbContract Arm.abi n := by
  arm_entry_local [Spec.Sm4.ofbSig]

theorem ofbFinal_local :
    LocalContract Arm.abi Spec.Sm4.ofbFinalSig fun n => Spec.Sm4.ofbFinalContract Arm.abi n := by
  arm_entry_local [Spec.Sm4.ofbFinalSig]

theorem cfbEncrypt_local :
    LocalContract Arm.abi Spec.Sm4.cfbSig fun n => Spec.Sm4.cfbEncryptContract Arm.abi n := by
  arm_entry_local [Spec.Sm4.cfbSig]

theorem cfbEncryptFinal_local :
    LocalContract Arm.abi Spec.Sm4.cfbFinalSig fun n => Spec.Sm4.cfbEncryptFinalContract Arm.abi n := by
  arm_entry_local [Spec.Sm4.cfbFinalSig]

theorem cfbDecryptFinal_local :
    LocalContract Arm.abi Spec.Sm4.cfbFinalSig fun n => Spec.Sm4.cfbDecryptFinalContract Arm.abi n := by
  arm_entry_local [Spec.Sm4.cfbFinalSig]

theorem ecb_local {direction : Direction} :
    LocalContract Arm.abi Spec.Sm4.ecbSig fun n => Spec.Sm4.ecbContract Arm.abi direction n := by
  arm_entry_local [Spec.Sm4.ecbSig]

theorem cbcDecryptChained_local :
    LocalContract Arm.abi Spec.Sm4.cbcChainedSig fun n => Spec.Sm4.cbcDecryptChainedContract Arm.abi n := by
  arm_entry_local [Spec.Sm4.cbcChainedSig]

theorem cfbDecrypt_local :
    LocalContract Arm.abi Spec.Sm4.cfbSig fun n => Spec.Sm4.cfbDecryptContract Arm.abi n := by
  arm_entry_local [Spec.Sm4.cfbSig]

theorem ctr_local :
    LocalContract Arm.abi Spec.Sm4.ctrSig fun n => Spec.Sm4.ctrContract Arm.abi n := by
  arm_entry_local [Spec.Sm4.ctrSig]

theorem ctrFinal_local :
    LocalContract Arm.abi Spec.Sm4.ctrFinalSig fun n => Spec.Sm4.ctrFinalContract Arm.abi n := by
  arm_entry_local [Spec.Sm4.ctrFinalSig]

end VG.Proof.Sm4.Arm

namespace VG.Proof.Sm4.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Impl.StackScratch.Arm VG.Arm.Rec

/-- `vg_sm4_expand_key`. -/
theorem expandKey :
    VerifiedScrubbed target Impl.Sm4.Arm.Fn.expandKey (Spec.Sm4.expandKeyContract abi (1472 + 8)) 0 :=
  framedAll (api := Spec.Sm4.expandKeyApi)
    { code := Impl.Sm4.Arm.expandKeyCall
      verified := Scrub.expandKey_verified }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.expandKeyPostOut_local _))
    (scrubSideF_of Scrub.expandKey_code (by decide) _) expandKey_local

/-- `vg_sm4_ecb_encrypt`. -/
theorem ecbEncrypt :
    VerifiedScrubbed target Impl.Sm4.Arm.Fn.ecbEncrypt (Spec.Sm4.ecbContract abi .encrypt (1488 + 8)) 0 :=
  framedAll (api := Spec.Sm4.ecbEncryptApi)
    { code := Impl.Sm4.Arm.ecbCall .encrypt, verified := Scrub.ecb_verified .encrypt }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.ecbPostOut_local _ .encrypt))
    (scrubSideF_of (Scrub.ecb_code .encrypt) (by decide) _) (ecb_local (direction := .encrypt))

/-- `vg_sm4_ecb_decrypt`. -/
theorem ecbDecrypt :
    VerifiedScrubbed target Impl.Sm4.Arm.Fn.ecbDecrypt (Spec.Sm4.ecbContract abi .decrypt (1488 + 8)) 0 :=
  framedAll (api := Spec.Sm4.ecbDecryptApi)
    { code := Impl.Sm4.Arm.ecbCall .decrypt, verified := Scrub.ecb_verified .decrypt }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.ecbPostOut_local _ .decrypt))
    (scrubSideF_of (Scrub.ecb_code .decrypt) (by decide) _) (ecb_local (direction := .decrypt))

/-- `vg_sm4_cbc_encrypt_chained`. -/
theorem cbcEncryptChained :
    VerifiedScrubbed target Impl.Sm4.Arm.Fn.cbcEncryptChained
      (Spec.Sm4.cbcEncryptChainedContract abi (1520 + 8)) 0 :=
  framedAll (api := Spec.Sm4.cbcEncryptChainedApi)
    { code := withStackScratch 1520 0 Impl.Sm4.Arm.SerialCbc.encrypt
      verified := Proof.Sm4.Arm.SerialCbcVerified.framed }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.cbcEncChainedPostOut_local _))
    (scrubSideF_of Scrub.cbcEncryptChained_code (by decide) _) cbcEncryptChained_local

/-- `vg_sm4_cbc_decrypt_chained`. -/
theorem cbcDecryptChained :
    VerifiedScrubbed target Impl.Sm4.Arm.Fn.cbcDecryptChained
      (Spec.Sm4.cbcDecryptChainedContract abi (1520 + 8)) 0 :=
  framedAll (api := Spec.Sm4.cbcDecryptChainedApi)
    { code := withStackScratch 1520 0 Impl.Sm4.Arm.BatchCbc.decrypt
      verified := Proof.Sm4.Arm.CbcBatchVerified.framed }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.cbcDecChainedPostOut_local _))
    (scrubSideF_of Scrub.cbcDecryptChained_code (by decide) _) cbcDecryptChained_local

/-- `vg_sm4_cfb128_encrypt`. -/
theorem cfbEncrypt :
    VerifiedScrubbed target Impl.Sm4.Arm.Fn.cfbEncrypt (Spec.Sm4.cfbEncryptContract abi (1520 + 8)) 0 :=
  framedAll (api := Spec.Sm4.cfbEncryptApi)
    { code := withStackScratch 1520 0 Impl.Sm4.Arm.SerialCfb.encrypt
      verified := Proof.Sm4.Arm.SerialCfbVerified.framed }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.cfbEncPostOut_local _))
    (scrubSideF_of Scrub.cfbEncrypt_code (by decide) _) cfbEncrypt_local

/-- `vg_sm4_cfb128_decrypt`. -/
theorem cfbDecrypt :
    VerifiedScrubbed target Impl.Sm4.Arm.Fn.cfbDecrypt (Spec.Sm4.cfbDecryptContract abi (1520 + 8)) 0 :=
  framedAll (api := Spec.Sm4.cfbDecryptApi)
    { code := withStackScratch 1520 0 Impl.Sm4.Arm.BatchCfb.decrypt
      verified := Proof.Sm4.Arm.CfbBatchVerified.framed }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.cfbDecPostOut_local _))
    (scrubSideF_of Scrub.cfbDecrypt_code (by decide) _) cfbDecrypt_local

/-- `vg_sm4_cfb128_encrypt_final`. -/
theorem cfbEncryptFinal :
    VerifiedScrubbed target Impl.Sm4.Arm.Fn.cfbEncryptFinal (Spec.Sm4.cfbEncryptFinalContract abi (1568 + 8)) 0 :=
  framedAll (api := Spec.Sm4.cfbEncryptFinalApi)
    { code := withStackScratch 80 0 Impl.Sm4.Arm.cfbEncryptFinal
      verified := Verified.stack_le (by decide) Proof.Sm4.Arm.cfbEncryptFinal_framed Scrub.cfbEncryptFinalSat }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.encFinalPost_local _))
    (scrubSideF_of Scrub.cfbEncryptFinal_code (by decide) _) cfbEncryptFinal_local

/-- `vg_sm4_cfb128_decrypt_final`. -/
theorem cfbDecryptFinal :
    VerifiedScrubbed target Impl.Sm4.Arm.Fn.cfbDecryptFinal (Spec.Sm4.cfbDecryptFinalContract abi (1568 + 8)) 0 :=
  framedAll (api := Spec.Sm4.cfbDecryptFinalApi)
    { code := withStackScratch 80 0 Impl.Sm4.Arm.cfbDecryptFinal
      verified := Verified.stack_le (by decide) Proof.Sm4.Arm.cfbDecryptFinal_framed Scrub.cfbDecryptFinalSat }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.decFinalPost_local _))
    (scrubSideF_of Scrub.cfbDecryptFinal_code (by decide) _) cfbDecryptFinal_local

/-- `vg_sm4_ctr`. -/
theorem ctr : VerifiedScrubbed target Impl.Sm4.Arm.Fn.ctr (Spec.Sm4.ctrContract abi (1520 + 8)) 0 :=
  framedAll (api := Spec.Sm4.ctrApi)
    { code := withStackScratch 1520 0 Impl.Sm4.Arm.BatchCtr.ctr
      verified := Proof.Sm4.Arm.BatchVerified.framedU }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.ctrPostOut_local _))
    (scrubSideF_of Scrub.ctr_code (by decide) _) ctr_local

/-- `vg_sm4_ctr_final`. -/
theorem ctrFinal :
    VerifiedScrubbed target Impl.Sm4.Arm.Fn.ctrFinal (Spec.Sm4.ctrFinalContract abi (1584 + 8)) 0 :=
  framedAll (api := Spec.Sm4.ctrFinalApi)
    { code := withStackScratch 64 0 Impl.Sm4.Arm.ctrFinal
      verified := Proof.Sm4.Arm.CtrFinal.ctrFinal_framed }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.ctrFinalPostOut_local _))
    (scrubSideF_of Scrub.ctrFinal_code (by decide) _) ctrFinal_local

/-- `vg_sm4_ofb`. -/
theorem ofb : VerifiedScrubbed target Impl.Sm4.Arm.Fn.ofb (Spec.Sm4.ofbContract abi (1520 + 8)) 0 :=
  framedAll (api := Spec.Sm4.ofbApi)
    { code := withStackScratch 1520 0 Impl.Sm4.Arm.SerialOfb.crypt
      verified := Proof.Sm4.Arm.SerialOfbVerified.framed }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm4.ofbPostOut_local _))
    (scrubSideF_of Scrub.ofb_code (by decide) _) ofb_local

/-- `vg_sm4_ofb_final`. -/
theorem ofbFinal :
    VerifiedScrubbed target Impl.Sm4.Arm.Fn.ofbFinal (Spec.Sm4.ofbFinalContract abi (1568 + 8)) 0 :=
  framedAll (api := Spec.Sm4.ofbFinalApi)
    { code := withStackScratch 80 0 Impl.Sm4.Arm.ofbFinal
      verified := Verified.stack_le (by decide) Proof.Sm4.Arm.ofbFinal_framed Scrub.ofbFinalSat }
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.ofbFinalPost_local _))
    (scrubSideF_of Scrub.ofbFinal_code (by decide) _) ofbFinal_local

end VG.Proof.Sm4.Arm.Fn
