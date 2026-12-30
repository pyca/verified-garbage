module

import VerifiedGarbage.Proof.Framework.Arm.KeepFp
public import VerifiedGarbage.Impl.Ecdh.BrainpoolP224r1.Arm
public import VerifiedGarbage.Impl.Ecdh.BrainpoolP224r1.ArmFn
public import VerifiedGarbage.Proof.EcKey.Local
public import VerifiedGarbage.Proof.Ecdh.Arm.Main
public import VerifiedGarbage.Proof.Ecdsa.Arm.OutCT
public import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.SlotFrame
public import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
public import VerifiedGarbage.Proof.Framework.Arm.Taint
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Spec.BrainpoolP224r1
public import VerifiedGarbage.Spec.EcKey.BrainpoolP224r1
public import VerifiedGarbage.Spec.EcKey.Generic
public import VerifiedGarbage.Spec.Ecdh
public import VerifiedGarbage.Spec.Ecdh.BrainpoolP224r1
public import VerifiedGarbage.Spec.Ecdh.Generic
public import VerifiedGarbage.TCB.Arm.Isa
import VerifiedGarbage.Proof.Ecdh.Arm.BrainpoolP224r1.Lit
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.Lit
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.Verified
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
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Family
meta import VerifiedGarbage.Impl.Ecdh.BrainpoolP224r1.Arm
meta import VerifiedGarbage.Impl.Ecdh.BrainpoolP224r1.ArmFn
meta import VerifiedGarbage.Proof.Ecdh.Arm.BrainpoolP224r1.Lit
meta import VerifiedGarbage.Proof.Ecdh.Arm.Main
meta import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.Lit
meta import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.Verified
meta import VerifiedGarbage.Proof.Ecdsa.Arm.OutCT
meta import VerifiedGarbage.Proof.Ecdsa.Arm.SavedAbi
meta import VerifiedGarbage.Proof.Ecdsa.Arm.Setup
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.SlotFrame
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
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
meta import VerifiedGarbage.Spec.BrainpoolP224r1
meta import VerifiedGarbage.Spec.EcKey.BrainpoolP224r1
meta import VerifiedGarbage.Spec.EcKey.Generic
meta import VerifiedGarbage.Spec.Ecdh
meta import VerifiedGarbage.Spec.Ecdh.BrainpoolP224r1
meta import VerifiedGarbage.Spec.Ecdh.Generic
meta import VerifiedGarbage.TCB.Arm.Isa

/-! ### `Ecdh.Arm.BrainpoolP224r1.Contract`, which only this module used -/

section

/-!
# ECDH over brainpoolP224r1 on 32-bit ARM: the contract the proof is written against

The facts of `Spec.Ecdh.BrainpoolP224r1.inst.exchangeContract` for 32-bit ARM, by
name: `vg_ecdh_brainpoolp224r1(out, d, peer, scratch)`, with the arguments in `r0`–`r3`
(AAPCS), the result in `r0` (the low word of `r1:r0`).
-/

@[expose] public section

namespace VG.Proof.Ecdh.Arm.BrainpoolP224r1

open VG VG.Arm Spec.Weierstrass Spec.EcKey

/-- The shared secret of the private key at `d` and the public key at
`peer`, as the specification computes it. -/
abbrev ex (m : Mem) (d peer : Addr) : Option (List Byte) :=
  Spec.Ecdh.exchange Spec.BrainpoolP224r1.curve (ofBytes (bytesAt m d 28)) (bytesAt m peer 57)

def ecdhArm : Contract Arm.isa where
  pre s :=
    let out : Region := ⟨State.addr (s.gpr .r0), 28⟩
    let d : Region := ⟨State.addr (s.gpr .r1), 28⟩
    let peer : Region := ⟨State.addr (s.gpr .r2), 57⟩
    let scratch : Region := ⟨State.addr (s.gpr .r3), 8192⟩
    s.rd = [d, peer] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧ d.Disjoint scratch ∧
      peer.Disjoint scratch ∧ (s.gpr .r0).toNat + 28 ≤ 2 ^ 32 ∧ (s.gpr .r1).toNat + 28 ≤ 2 ^ 32 ∧
      (s.gpr .r2).toNat + 57 ≤ 2 ^ 32 ∧ (s.gpr .r3).toNat + 8192 ≤ 2 ^ 32
  post s s' :=
    match ex s.mem (State.addr (s.gpr .r1)) (State.addr (s.gpr .r2)) with
    | some z => BitVec.setWidth 32 (s'.gpr .r1 ++ s'.gpr .r0) = 1 ∧
      bytesAt s'.mem (State.addr (s.gpr .r0)) 28 = z
    | none => BitVec.setWidth 32 (s'.gpr .r1 ++ s'.gpr .r0) = 0 ∧
      bytesAt s'.mem (State.addr (s.gpr .r0)) 28 = List.replicate 28 0
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧
    s₁.gpr .r2 = s₂.gpr .r2 ∧ s₁.gpr .r3 = s₂.gpr .r3

end VG.Proof.Ecdh.Arm.BrainpoolP224r1

end

end

/-!
# ECDH over brainpoolP224r1 on 32-bit ARM: `Verified`

`exchange_ok` for brainpoolP224r1 (`brainpoolp224r1_ok`, and `Law` for its group law, which the
registration file supplies: `Proof.BrainpoolP224r1.law`) gives the contract's
postcondition; `r4`–`r11` and `lr` are restored and `sp` kept. Constant time
by taint tracking from the arguments' registers, as for the public key
(`Proof/EcKey/Arm/P256/Comb.lean`): the only branches are on loop counters,
and every address is `r12` (`scratch`), `lr` (`out`) or `r2` (`peer`) plus a
constant or a counter.
-/

@[expose] public section

namespace VG.Proof.Ecdh.Arm.BrainpoolP224r1

open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Impl.Ecdh.Arm VG.Proof.Ecdsa.Arm VG.Proof.Ecdsa.Arm.BrainpoolP224r1 Spec.Weierstrass

/-- The contract with the table of constants (`Cfg.constsK`), as the proof states it. -/
abbrev ecdhAC (u : Bool) : Contract isa := ecdhArm.withTablesArm (brainpoolp224r1With u).constsK

theorem pre_of {u : Bool} {s : State} (h : ecdhArm.pre (stripConsts (brainpoolp224r1With u).constsK s))
    (hk : ConstsOk (brainpoolp224r1With u).constsK 0 s) : EPre (brainpoolp224r1With u) s (constRegs (brainpoolp224r1With u).constsK s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨hk.rd_strip h1, h2, h3, h4, h5, h6, h7, h8, h9, tbl_of_consts hk (List.mem_singleton_self _)
    (show (⟨ptr s .r3, 8192⟩ : Region) ∈ (stripConsts (brainpoolp224r1With u).constsK s).wr by
      rw [h2]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩

theorem post_of {u : Bool} {s s' : State} (h : EPost (brainpoolp224r1With u) s s') : ecdhArm.post s s' := by
  unfold EPost at h
  simp only [ecdhArm, BitVec.setWidth_append_eq_right]
  revert h
  generalize hq : ex s.mem (State.addr (s.gpr .r1)) (State.addr (s.gpr .r2)) = q
  rw [show Spec.Ecdh.exchange (brainpoolp224r1With u).C (dk (brainpoolp224r1With u) s)
      (Spec.Ecdsa.bytesAt s.mem (ptr s .r2) (1 + 2 * (brainpoolp224r1With u).C.len)) =
        ex s.mem (State.addr (s.gpr .r1)) (State.addr (s.gpr .r2)) from rfl, hq]
  rcases q with _ | z <;> exact id

theorem ecdh_arm (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) (u : Bool) (s : State) (hs : (ecdhAC u).pre s) :
    ∃ t s', Exec isa (exchangeBrainpoolP224r1With u) s t s' ∧ abiPreserved s s' ∧ (ecdhAC u).post s s' := by
  obtain ⟨hp, hk⟩ := hs
  obtain ⟨t, s', he, K, hpost⟩ := exchange_ok (brainpoolp224r1With_ok u) hL (pre_of hp hk)
  exact ⟨t, s', he, abi_of_saved K.saved (Exec.fp (by family_decide (cases u) => lit_decide) he) K.sp, post_of hpost⟩

/-- The taint analysis starts with the arguments' registers public. -/
def τ₀ : VG.Arm.Taint.T := { regs := .ofList [.r0, .r1, .r2, .r3], flags := false }

/-- The taint analysis's start agrees in the two states. -/
theorem agree_τ₀ {s t : State} (h : ecdhArm.pub s t) : VG.Arm.Taint.Agree τ₀ s t := by
  obtain ⟨_, h0, h1, h2, h3⟩ := h
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun h => absurd rfl h,
    ⟨fun h => absurd rfl h, fun _ h => (List.not_mem_nil h).elim, fun h => absurd h (by decide),
      fun _ h => (List.not_mem_nil h).elim⟩,
    ⟨fun h => absurd rfl h, fun _ h => (List.not_mem_nil h).elim, fun h => absurd h (by decide),
      fun _ h => (List.not_mem_nil h).elim⟩,
    fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun h => absurd h (Nat.lt_irrefl 0), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  simp only [τ₀, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The taint analysis's start, and the table's address, agree in the two states. -/
theorem agreeC {u : Bool} {s t : State} (h : (ecdhAC u).pub s t) :
    VG.Arm.Taint.Agree τ₀ s t ∧ ∀ n ∈ (brainpoolp224r1With u).constsK.map Prod.fst, s.syms n = t.syms n :=
  ⟨agree_τ₀ h.1, withTablesArm_syms h⟩

theorem ecdh_ct (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) : ConstantTime isa (ecdhAC false).pre (ecdhAC false).pub exchangeBrainpoolP224r1 :=
  constantTime_out (A := taintSym [(brainpoolp224r1With false).constSym]) τ₀ (fun _ _ _ _ h => agreeC h)
    (fun _ _ h => ⟨congrArg State.addr h.1.2.2.2.2, h.1.2.1⟩) rfl
    (fun _ h => WP.mono (exchangeUpTo_ok (brainpoolp224r1With_ok false) hL (pre_of h.1 h.2)) fun _ h => h.1)
    (by native_taint_decide) (by native_taint_decide)

theorem ecdhU_ct (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) : ConstantTime isa (ecdhAC true).pre (ecdhAC true).pub exchangeBrainpoolP224r1U :=
  constantTime_out (A := taintSymU [(brainpoolp224r1With true).constSym]) τ₀ (fun _ _ _ _ h => agreeC h)
    (fun _ _ h => ⟨congrArg State.addr h.1.2.2.2.2, h.1.2.1⟩) rfl
    (fun _ h => WP.mono (exchangeUpTo_ok (brainpoolp224r1With_ok true) hL (pre_of h.1 h.2)) fun _ h => h.1)
    (by native_taint_decide) (by native_taint_decide)

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x2000 | .r2 => 0x3000 | .r3 => 0x8000 | _ => 0
  sp := 0x20000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x2000, 28⟩, ⟨0x3000, 57⟩]
  wr := [⟨0x1000, 28⟩, ⟨0x8000, 8192⟩]

/-- The contract as the proof states it implies the exchange's (without the table). -/
theorem ecdhArm_implies :
    ecdhArm.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP224r1.inst Arm.abi) :=
    { pre := by
        sig_implies_pre [Spec.EcKey.BrainpoolP224r1.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.BrainpoolP224r1.curve, Spec.EcKey.scratchWords, ecdhArm, ex, Arm.abi,
          Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
      post := by
        intro s s' _ h
        sig_post [Spec.EcKey.BrainpoolP224r1.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.BrainpoolP224r1.curve, Spec.EcKey.scratchWords, ecdhArm, ex, Arm.abi,
          Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
        simp only [ecdhArm, ex, Spec.BrainpoolP224r1.curve, Arm.State.addr] at h
        revert h
        generalize Spec.Ecdh.exchange _ _ _ = q
        rcases q with _ | z <;> exact id
      pub := by
        sig_implies_pub [Spec.EcKey.BrainpoolP224r1.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.BrainpoolP224r1.curve, Spec.EcKey.scratchWords, ecdhArm, ex, Arm.abi,
          Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
      sat := by
        sig_implies_sat [Spec.EcKey.BrainpoolP224r1.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.BrainpoolP224r1.curve, Spec.EcKey.scratchWords, ecdhArm, ex, Arm.abi,
          Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
          [satState, Arm.stackArg, Arm.stackArgAddr, Mem.readW, Mem.read] using satState }

/-- `satState`, holding the table at `0x100000`. -/
def satStateC (u : Bool) : State := { satState with
  mem := constMem ((0x100000 : BitVec 32).setWidth 64) (brainpoolp224r1With u).constTbl
  syms := fun _ => 0x100000 }

theorem satC (u : Bool) :
    ∃ s, (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP224r1.inst (Arm.abi.withConsts (brainpoolp224r1With u).constsK)).pre s :=
  sat_consts (s := satStateC u)
    (by cases u <;> sig_sat_check [Spec.EcKey.BrainpoolP224r1.inst, Spec.Ecdh.Instance.exchangeContract,
          Spec.Ecdh.Instance.exchangeSig, Spec.BrainpoolP224r1.curve, Spec.EcKey.scratchWords, ecdhArm, ex, Arm.abi,
          Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr])
    (constsOk_tbl _ (T := 0x100000) rfl rfl (by cases u <;> decide) (by decide) (by cases u <;> decide)
      (by cases u <;> decide))

theorem ecdhAC_implies (u : Bool) :
    (ecdhAC u).Implies
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP224r1.inst (Arm.abi.withConsts (brainpoolp224r1With u).constsK)) :=
  withTables_implies ecdhArm_implies (satC u)

theorem ecdhWith_verified (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) (u : Bool)
    (hct : ConstantTime isa (ecdhAC u).pre (ecdhAC u).pub (exchangeBrainpoolP224r1With u)) :
    Verified Arm.target (exchangeBrainpoolP224r1With u)
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP224r1.inst (Arm.abi.withConsts (brainpoolp224r1With u).constsK)) :=
  Verified.of_correct (ecdh_arm hL u) hct (ecdhAC_implies u)

theorem ecdh_verified (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) :
    Verified Arm.target exchangeBrainpoolP224r1
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP224r1.inst (Arm.abi.withConsts (brainpoolp224r1With false).constsK)) :=
  ecdhWith_verified hL false (ecdh_ct hL)

theorem ecdhU_verified (hL : Weierstrass.Law Spec.BrainpoolP224r1.curve) :
    Verified Arm.target exchangeBrainpoolP224r1U
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP224r1.inst (Arm.abi.withConsts (brainpoolp224r1With true).constsK)) :=
  ecdhWith_verified hL true (ecdhU_ct hL)

end VG.Proof.Ecdh.Arm.BrainpoolP224r1

end

/-!
# ECDH over brainpoolP224r1 on 32-bit ARM, without secret residue

`vg_ecdh_brainpoolp224r1`, with either multiplication of the field, has no
frames: it keeps the registers it saves in its scratch space, a buffer
(`flat`, evaluated by `lit_decide` on its literal). It is emitted as the call of a
body that both variants share, with its cleanup (`Impl.Ecdh.Arm.Fn`), and `Fn` below has
the theorem that each variant's registration binds: it meets its contract, with
the addresses of its field operations public, and returns without secret residue
(`Arm.Rec.framedSlots`).
-/

@[expose] public section

namespace VG.Proof.Ecdh.Arm.BrainpoolP224r1.Scrub

open VG VG.Arm VG.Arm.Rec

theorem exchangeF_flat : flat Impl.Ecdh.Arm.exchangeBrainpoolP224r1 = true := by lit_decide

theorem exchangeU_flat : flat Impl.Ecdh.Arm.exchangeBrainpoolP224r1U = true := by lit_decide

theorem exchange_flat (u : Bool) : flat (Impl.Ecdh.Arm.exchangeBrainpoolP224r1With u) = true := by
  cases u <;> [exact exchangeF_flat; exact exchangeU_flat]

end VG.Proof.Ecdh.Arm.BrainpoolP224r1.Scrub

namespace VG.Proof.Ecdh.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec

/-- `vg_ecdh_brainpoolp224r1`, or with `u` `vg_ecdh_brainpoolp224r1_umaal`, given the group law. -/
theorem exchangeBrainpoolP224r1 (hC : Weierstrass.Law Spec.BrainpoolP224r1.curve) (u : Bool) :
    VerifiedScrubbed target (Impl.Ecdh.Arm.Fn.exchangeBrainpoolP224r1 u)
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP224r1.inst
        ((abi.withConsts (Impl.Ecdsa.Arm.brainpoolp224r1With u).constsK).withFns (Impl.Ecdsa.Arm.brainpoolp224r1With u).fieldFns) 32) 32 :=
  framedSlots (K := fun n => Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP224r1.inst
      ((abi.withConsts (Impl.Ecdsa.Arm.brainpoolp224r1With u).constsK).withFns (Impl.Ecdsa.Arm.brainpoolp224r1With u).fieldFns) n)
    (Proof.EcKey.exchange_local _ _ _)
    (Verified.withFns _ _ (by cases u; exacts [VG.Proof.Ecdh.Arm.BrainpoolP224r1.ecdh_verified hC, VG.Proof.Ecdh.Arm.BrainpoolP224r1.ecdhU_verified hC]))
    (BrainpoolP224r1.Scrub.exchange_flat u)
    (by
      change ∃ s, (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP224r1.inst
        (abi.withConsts (Impl.Ecdsa.Arm.brainpoolp224r1With u).constsK) 32).pre s
      cases u <;> arm_frame_sat)
    (by
      change ∃ s, (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.BrainpoolP224r1.inst
        (abi.withConsts (Impl.Ecdsa.Arm.brainpoolp224r1With u).constsK) 24).pre s
      cases u <;> arm_frame_sat)
    (FrameAbi.fns' (FrameAbi.consts _ _ (by decide)) _ _) (by cases u <;> decide)

end VG.Proof.Ecdh.Arm.Fn
