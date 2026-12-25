module

public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.GoScratch
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.KeepFp
import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTDefs
public import VerifiedGarbage.Impl.Rsa.X86_64.Fn
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.Bignum.X86_64.PrivPre.Verified
public import VerifiedGarbage.Proof.Rsa.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.ForwardSlotsG
public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
import VerifiedGarbage.Proof.Framework.X86_64.SlottedTac
import VerifiedGarbage.Proof.Framework.ForallLength
import VerifiedGarbage.Proof.Ffdh.X86_64.Scrub
public import VerifiedGarbage.Proof.Bignum.X86_64.CrtContract
public import VerifiedGarbage.Proof.Rsa.Contract
import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTCode
public import VerifiedGarbage.Impl.Rsa.X86_64.CrtIfma
import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.Terms
import VerifiedGarbage.Proof.Rsa.X86_64.CvCTCode
public import VerifiedGarbage.Proof.Framework.Sig
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Rsa.X86_64.CvCode
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Impl.Rsa.X86_64.CheckKey
public import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Spec.Rsa.Contract
import VerifiedGarbage.Proof.Rsa.X86_64.KeyCTCode
public import VerifiedGarbage.Proof.Rsa.X86_64.KeyCode
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Bignum.X86_64.PubVerified
import Aesop.BuiltinRules
import VerifiedGarbage.Proof.Bignum.X86_64.CrtExp
import VerifiedGarbage.Proof.Rsa.X86_64.Calls
public import VerifiedGarbage.Proof.Rsa.X86_64.InvInstance
import VerifiedGarbage.Proof.Rsa.X86_64.Rd.Verified
public import VerifiedGarbage.Impl.Rsa.X86_64.RecoverDet
public import VerifiedGarbage.Spec.Rsa.RecoverDet
public import VerifiedGarbage.Impl.Bignum.X86_64.R2Adx
import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTExpL
import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.Main
import VerifiedGarbage.Proof.Rsa.X86_64.IfmaLit
public import VerifiedGarbage.Proof.Rsa.X86_64.CallMont
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Framework.Nf
public import VerifiedGarbage.Impl.Rsa.X86_64.KeyCalls
import VerifiedGarbage.Proof.Bignum.X86_64.CallPost
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub

/-! ### `Rsa.X86_64.CvVerified`, which only this module used -/

section

/-!
# `vg_rsa_crt_values` on x86-64: verified against the shared contract

`cvContract` states the shared contract on the registers and the stack
(`cv_implies`); with correctness (`cvCode_correct`) and constant time
(`cvCode_constantTime`) of its inlined form, the code as emitted
(`KeyCalls.CrtValues.codeCall`), which inlined is that code up to how its
sequences nest (`cv_nf`), is verified
(`cv_verified`).
-/

@[expose] public section

namespace VG.Proof.Rsa.X86_64

open VG VG.X86_64 VG.Impl.Rsa.X86_64.Keys

theorem stackArgs_ten (s : State) :
    List.map (stackArg s) (List.range 10) = [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3,
      stackArg s 4, stackArg s 5, stackArg s 6, stackArg s 7, stackArg s 8, stackArg s 9] := rfl

/-- A state meeting `cvContract.pre`: a 512-bit modulus, one-byte factors
and exponent, and the stack arguments at `0x6008`. -/
def cvSatState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 1 | .rdx => 0x1100 | .rcx => 1 | .r8 => 0x1200 | .r9 => 1
    | .rsp => 0x6000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := bif Nat.beq a.toNat 0x6050 then 0x20
    else bif Nat.beq a.toNat 0x6009 then 0x20 else bif Nat.beq a.toNat 0x6010 then 0x40
    else bif Nat.beq a.toNat 0x6019 then 0x30 else bif Nat.beq a.toNat 0x6020 then 1
    else bif Nat.beq a.toNat 0x6029 then 0x31 else bif Nat.beq a.toNat 0x6030 then 1
    else bif Nat.beq a.toNat 0x6039 then 0x32 else bif Nat.beq a.toNat 0x6040 then 1
    else bif Nat.beq a.toNat 0x6049 then 0x80 else bif Nat.beq a.toNat 0x6051 then 0x04 else 0
  rd := [⟨0x2000, 64⟩, ⟨0x3000, 1⟩, ⟨0x3100, 1⟩, ⟨0x3200, 1⟩, ⟨0x6008, 80⟩]
  wr := [⟨0x1000, 1⟩, ⟨0x1100, 1⟩, ⟨0x1200, 1⟩, ⟨0x8000, 8448⟩]

theorem cv_implies : cvContract.Implies (Spec.Rsa.crtValuesContract abi 24) where
  pre := by
    intro s h
    sig_pre [Spec.Rsa.crtValuesContract, Spec.Rsa.crtValuesSig, abi, argRegs, cvContract, stackArgs_ten, List.append_eq, List.range, List.range.loop] at h
    sig_split h
    sig_reduce [Spec.Rsa.crtValuesContract, Spec.Rsa.crtValuesSig, abi, argRegs, cvContract, stackArgs_ten, List.append_eq, List.range, List.range.loop]
    sig_and_intros
    sig_close
    all_goals with_reducible assumption
  post := by sig_implies_post [Spec.Rsa.crtValuesContract, Spec.Rsa.crtValuesSig, abi, argRegs, cvContract, stackArgs_ten, List.append_eq, List.range, List.range.loop]
  pub := by
    rintro s₁ s₂ - - h
    sig_pub [Spec.Rsa.crtValuesContract, Spec.Rsa.crtValuesSig, abi, argRegs, cvContract, stackArgs_ten, List.append_eq, List.range, List.range.loop] at h
    obtain ⟨hsp, hl, hdi, hsi, hdx, hcx, h8, h9, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
    refine ⟨?_, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hdi, hsi, hdx, hcx, h8, h9, hsp⟩
  sat := by sig_implies_sat [Spec.Rsa.crtValuesContract, Spec.Rsa.crtValuesSig, abi, argRegs, cvContract, stackArgs_ten, List.append_eq] [cvSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using cvSatState

theorem cv_patch (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : cvContract.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 3) s) (hp : cvContract.post s b) :
    cvContract.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  simp only [cvContract] at hs
  sig_split hs
  rename_i hsp hrd hwr d12 d13 d1n d1p d1q d1d d1s d1a d23 d2n d2p d2q d2d d2s d2a d3n d3p d3q d3d
    d3s d3a dns dps dqs dds dsa dR1 dR2 dR3 dRn dRp dRq dRd dRs dRa w1 w2 w3 wN wP wQ wD wS hk hpl1
    hpl2 hql1 hql2 hsi hr9 hcx hdl1 hdl2
  refine VG.Proof.Bignum.X86_64.writtenAll_patch hc (fun o ho => ?_) hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rw [hwr]
  rcases ho with rfl | rfl | rfl
  · rw [← hsi]; exact ⟨by simp, Nat.le_of_lt (BitVec.isLt _)⟩
  · rw [← hcx]; exact ⟨by simp, Nat.le_of_lt (BitVec.isLt _)⟩
  · rw [← hr9]; exact ⟨by simp, Nat.le_of_lt (BitVec.isLt _)⟩

/-- Inlined, with the code of its calls of `vg_divsteps14` in place, the code as
emitted is the code as proven, up to how its sequences nest. -/
theorem cv_nf : (Impl.Rsa.X86_64.KeyCalls.CrtValues.codeCall.joinCallsTo "vg_divsteps14").inlineAll.nf =
    CrtValues.code.nf := by kernel_rfl

/-- `vg_rsa_crt_values`, given the checks of its code that the registration file evaluates. -/
theorem cv_verified [InvLaw] (hc : Impl.Rsa.X86_64.KeyCalls.CrtValues.codeCall.InlineOkN 3 = true)
    (hmx : CrtValues.code.allInstrs (fun i => !loadsMxcsr i) = true) (hfp : noFp CrtValues.code = true) :
    Verified target Impl.Rsa.X86_64.KeyCalls.CrtValues.codeCall (Spec.Rsa.crtValuesContract abi 24) :=
  Verified.of_inlineAll hc (by decide)
    (fun s hs => let ⟨t, s', e, h⟩ := cvCode_correct hmx hfp s hs; ⟨t, s', Rd.exec_of_join_nf cv_nf e, h⟩)
    (ConstantTime.of_same (Rd.sameRuns_of_join_nf cv_nf)
      (fun s hs => let ⟨t, s', e, _⟩ := cvCode_correct hmx hfp s hs; ⟨t, s', e⟩) cvCode_constantTime) cv_implies
    (fun _ h => Sig.clearN_of_pre (d := 2) h)
    (fun s b hv u hs hp => cv_patch s b hv u (cv_implies.pre s hs) (Sig.clearN_of_pre (d := 2) hs) hp)
    (fun _ _ _ _ h => Sig.rsp_of_pub h)

end VG.Proof.Rsa.X86_64

end

end

/-! ### `Rsa.X86_64.KeyVerified`, which only this module used -/

section

/-! ### `Rsa.X86_64.KeyImplies`, which only this module used -/

section

/-! ### `Bignum.X86_64.CrtImplies`, which only this module used -/

section

/-!
# RSA with the CRT on x86-64: the shared contract

`crtContract` states the shared contract on the registers and the stack
(`crt_implies`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86_64

open VG VG.X86_64

theorem stackArgs_twelve (s : State) :
    List.map (stackArg s) (List.range 12) = [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3,
      stackArg s 4, stackArg s 5, stackArg s 6, stackArg s 7, stackArg s 8, stackArg s 9, stackArg s 10,
      stackArg s 11] := rfl

/-- A state meeting `crtContract.pre`: a 512-bit modulus, one-byte primes,
exponents and `qInv`, and the stack arguments at `0x6008`. -/
def crtSatState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 64 | .rdx => 0x2000 | .rcx => 64 | .r8 => 0x3000 | .r9 => 64
    | .rsp => 0x6000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := bif Nat.beq a.toNat 0x6060 then 0x20
    else bif Nat.beq a.toNat 0x6009 then 0x40 else bif Nat.beq a.toNat 0x6010 then 1
    else bif Nat.beq a.toNat 0x6019 then 0x41 else bif Nat.beq a.toNat 0x6020 then 1
    else bif Nat.beq a.toNat 0x6029 then 0x42 else bif Nat.beq a.toNat 0x6030 then 1
    else bif Nat.beq a.toNat 0x6039 then 0x43 else bif Nat.beq a.toNat 0x6040 then 1
    else bif Nat.beq a.toNat 0x6049 then 0x44 else bif Nat.beq a.toNat 0x6050 then 1
    else bif Nat.beq a.toNat 0x6059 then 0x80 else bif Nat.beq a.toNat 0x6061 then 0x04 else 0
  rd := [⟨0x2000, 64⟩, ⟨0x3000, 64⟩, ⟨0x4000, 1⟩, ⟨0x4100, 1⟩, ⟨0x4200, 1⟩, ⟨0x4300, 1⟩, ⟨0x4400, 1⟩,
    ⟨0x6008, 96⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x8000, 8448⟩]

theorem crt_implies : crtContract.Implies (Proof.Rsa.privateCrtContract abi) where
  pre := by
    intro s h
    sig_pre [Proof.Rsa.privateCrtContract, Proof.Rsa.privateCrtSig, abi, argRegs, crtContract, stackArgs_twelve, List.append_eq, List.range, List.range.loop] at h
    sig_split h
    sig_reduce [Proof.Rsa.privateCrtContract, Proof.Rsa.privateCrtSig, abi, argRegs, crtContract, stackArgs_twelve, List.append_eq, List.range, List.range.loop]
    sig_and_intros
    sig_close
  post := by sig_implies_post [Proof.Rsa.privateCrtContract, Proof.Rsa.privateCrtSig, abi, argRegs, crtContract, stackArgs_twelve, List.append_eq, List.range, List.range.loop]
  pub := by
    rintro s₁ s₂ - - h
    sig_pub [Proof.Rsa.privateCrtContract, Proof.Rsa.privateCrtSig, abi, argRegs, crtContract, stackArgs_twelve, List.append_eq, List.range, List.range.loop] at h
    obtain ⟨hsp, hl, hdi, hsi, hdx, hcx, h8, h9, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
    refine ⟨?_, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
      (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hdi, hsi, hdx, hcx, h8, h9, hsp⟩
  sat := by sig_implies_sat [Proof.Rsa.privateCrtContract, Proof.Rsa.privateCrtSig, abi, argRegs, crtContract, stackArgs_twelve, List.append_eq] [crtSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using crtSatState

end VG.Proof.Bignum.X86_64

end

end


/-!
# `vg_rsa_check_key` on x86-64: the shared contract

`keyContract` states the shared contract on the registers and the stack
(`key_implies`).
-/

@[expose] public section

namespace VG.Proof.Rsa.X86_64.Key

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64

/-- A state meeting `keyContract.pre`: a 512-bit modulus, one-byte `e`, `d`,
primes, exponents and `qInv`, and the stack arguments at `0x6008`. -/
def keySatState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 64 | .rdx => 0x2000 | .rcx => 1 | .r8 => 0x3000 | .r9 => 1
    | .rsp => 0x6000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := bif Nat.beq a.toNat 0x6060 then 0x20
    else bif Nat.beq a.toNat 0x6009 then 0x40 else bif Nat.beq a.toNat 0x6010 then 1
    else bif Nat.beq a.toNat 0x6019 then 0x41 else bif Nat.beq a.toNat 0x6020 then 1
    else bif Nat.beq a.toNat 0x6029 then 0x42 else bif Nat.beq a.toNat 0x6030 then 1
    else bif Nat.beq a.toNat 0x6039 then 0x43 else bif Nat.beq a.toNat 0x6040 then 1
    else bif Nat.beq a.toNat 0x6049 then 0x44 else bif Nat.beq a.toNat 0x6050 then 1
    else bif Nat.beq a.toNat 0x6059 then 0x80 else bif Nat.beq a.toNat 0x6061 then 0x04 else 0
  rd := [⟨0x1000, 64⟩, ⟨0x2000, 1⟩, ⟨0x3000, 1⟩, ⟨0x4000, 1⟩, ⟨0x4100, 1⟩, ⟨0x4200, 1⟩, ⟨0x4300, 1⟩,
    ⟨0x4400, 1⟩, ⟨0x6008, 96⟩]
  wr := [⟨0x8000, 8448⟩]

theorem key_implies : keyContract.Implies (Spec.Rsa.checkKeyContract abi 16) where
  pre := by
    intro s h
    sig_pre [Spec.Rsa.checkKeyContract, Spec.Rsa.checkKeySig, abi, argRegs, keyContract, stackArgs_twelve, List.append_eq, List.range, List.range.loop] at h
    sig_split h
    sig_reduce [Spec.Rsa.checkKeyContract, Spec.Rsa.checkKeySig, abi, argRegs, keyContract, stackArgs_twelve, List.append_eq, List.range, List.range.loop]
    sig_and_intros
    sig_close
  post := by sig_implies_post [Spec.Rsa.checkKeyContract, Spec.Rsa.checkKeySig, abi, argRegs, keyContract, keyOf, stackArgs_twelve, List.append_eq, List.range, List.range.loop]
  pub := by
    rintro s₁ s₂ - - h
    sig_pub [Spec.Rsa.checkKeyContract, Spec.Rsa.checkKeySig, abi, argRegs, keyContract, stackArgs_twelve, List.append_eq, List.range, List.range.loop] at h
    obtain ⟨hsp, hl, hdi, hsi, hdx, hcx, h8, h9, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
    obtain ⟨hn, he⟩ := leak_eq (by simp [Spec.Rsa.bytesAt, hsi]) hl
    refine ⟨?_, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hn, he⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hdi, hsi, hdx, hcx, h8, h9, hsp⟩
  sat := by sig_implies_sat [Spec.Rsa.checkKeyContract, Spec.Rsa.checkKeySig, abi, argRegs, keyContract, stackArgs_twelve, List.append_eq] [keySatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using keySatState

end VG.Proof.Rsa.X86_64.Key

end

end


/-!
# `vg_rsa_check_key` on x86-64: verified against the shared contract

Its inlined form is correct (`keyCode_correct`) and constant time
(`keyCode_constantTime`), and the contract on the registers and the stack
implies the shared one (`key_implies`), so the code as emitted
(`KeyCalls.CheckKey.codeCall`), which inlined is that code up to how its
sequences nest (`key_nf`), is verified
(`key_verified`).
-/

@[expose] public section

namespace VG.Proof.Rsa.X86_64.Key

open VG VG.X86_64 VG.Impl.Rsa.X86_64.CheckKey

/-- Inlined, the code as emitted is the code as proven, up to how its sequences nest. -/
theorem key_nf : Impl.Rsa.X86_64.KeyCalls.CheckKey.codeCall.inlineAll.nf = code.nf := by kernel_rfl

/-- `vg_rsa_check_key`, given the checks of its code that the registration file evaluates. -/
theorem key_verified (hc : Impl.Rsa.X86_64.KeyCalls.CheckKey.codeCall.InlineOkN 2 = true)
    (hmx : code.allInstrs (fun i => !loadsMxcsr i) = true) (hfp : noFp code = true) :
    Verified target Impl.Rsa.X86_64.KeyCalls.CheckKey.codeCall (Spec.Rsa.checkKeyContract abi 16) :=
  Verified.of_inlineAll hc (by decide)
    (fun s hs => let ⟨t, s', e, h⟩ := keyCode_correct hmx hfp s hs; ⟨t, s', (Exec.iff_of_nf_eq key_nf).mpr e, h⟩)
    (ConstantTime.of_nf_eq key_nf keyCode_constantTime)
    key_implies (fun _ h => Sig.clearN_of_pre (d := 1) h) (fun _ _ _ _ _ hp => hp) (fun _ _ _ _ h => Sig.rsp_of_pub h)

end VG.Proof.Rsa.X86_64.Key

end

end


/-!
# RSA on x86-64: the proofs `Artifacts/Rsa/X86_64.lean` registers

Each function's `Verified`, made from the proofs of its code and the checks
the kernel evaluates on it (that it inlines, and that every load of MXCSR
restores it).
-/

@[expose] public section

namespace VG.Proof.Rsa.X86_64.Instances

open VG.X86_64 VG.Proof.Rsa.X86_64

theorem precompute_verified :
    Verified target (Impl.Rsa.X86_64.Precompute.code Proof.Rsa.X86_64.CallMont.base.mm)
      (Spec.Rsa.publicPrecomputeContract abi 8) :=
  pc_call_verified Proof.Bignum.X86_64.Mont.fnBase (Proof.Bignum.X86_64.R2Impl.words _)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem precomputeAdx_verified :
    Verified target (Impl.Rsa.X86_64.Precompute.code Proof.Rsa.X86_64.CallMont.adx.mm
      (Impl.Bignum.X86_64.R2Adx.choice Proof.Rsa.X86_64.CallMont.adx.mm))
      (Spec.Rsa.publicPrecomputeContract abi 8) :=
  pc_call_verified Proof.Bignum.X86_64.Mont.fnAdx (Proof.Bignum.X86_64.R2Impl.adx _)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem crtValues_verified :
    Verified target (Impl.Rsa.X86_64.KeyCalls.CrtValues.codeCall)
      (Spec.Rsa.crtValuesContract abi 24) :=
  cv_verified (by lit_decide) (by decide +kernel) (by decide +kernel)

theorem checkKey_verified :
    Verified target (Impl.Rsa.X86_64.KeyCalls.CheckKey.codeCall)
      (Spec.Rsa.checkKeyContract abi 16) :=
  Key.key_verified (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `vg_rsa_recover_primes_det`, with the batched inverse's instance. -/
theorem recoverDet_verified :
    Verified target Impl.Rsa.X86_64.KeyCalls.RecoverDet.codeCall (Spec.Rsa.recoverPrimesDetContract abi 16) :=
  Rd.rd_verified (by decide +kernel) (by decide +kernel) (by decide +kernel)

end VG.Proof.Rsa.X86_64.Instances

/-! ## RSA's key functions, without secret residue

Each function as emitted (`Impl.Rsa.X86_64.Fn`), its whole stack wiped by its
cleanup (`X86_64.Scrub.verifiedScrubbedAll`): it meets its contract in
constant time and returns without secret residue. Their postconditions read
the memory on return only within their buffers (`Proof/Rsa/X86_64/Scrub.lean`).
-/

namespace VG.Proof.Rsa.X86_64.Scrubbed

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Rsa.X86_64

theorem publicPrecompute_codeSp :
    (Precompute.code Fn.mmBase).all (fun i => !isa.writesSp i) = true := by sp_safe

theorem publicPrecompute_scrubbed.body :
    VerifiedScrubbed target Fn.publicPrecompute.body (Spec.Rsa.publicPrecomputeApi.contract X86_64.abi 8) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.publicPrecomputeApi)
    { code := Precompute.code Fn.mmBase, stack := 8
      verified := Proof.Rsa.X86_64.Instances.precompute_verified, spSafe := publicPrecompute_codeSp }
    .sse (Proof.Rsa.X86_64.Scrub.publicPrecomputeOut 8)

/-- `publicPrecompute_scrubbed.body` in a frame with a record. -/
theorem publicPrecompute_scrubbed :
    VerifiedScrubbed target Fn.publicPrecompute (Spec.Rsa.publicPrecomputeApi.contract X86_64.abi (8 + 16)) 32 :=
  VG.X86_64.Scrub.framed_scrubKs (c := Precompute.code Fn.mmBase) (n := 8) publicPrecompute_scrubbed.body
    (Proof.Rsa.X86_64.Scrub.publicPrecomputeOut 8) publicPrecompute_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [0, 16, 0, 64, 0, 112] (by decide) (by decide) (by decide +kernel) (by exact ⟨⟨by decide, by decide⟩, by decide, by decide⟩))

theorem publicPrecompute_spSafe : Fn.publicPrecompute.all (fun i => !isa.writesSp i) = true := by
  unfold Fn.publicPrecompute
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Fn.publicPrecompute.body
  exact scrubKs_spSafe publicPrecompute_codeSp

theorem publicPrecomputeAdx_codeSp :
    (Precompute.code Fn.mmAdx (Impl.Bignum.X86_64.R2Adx.choice Fn.mmAdx)).all (fun i => !isa.writesSp i) = true := by
  sp_safe

theorem publicPrecomputeAdx_scrubbed.body :
    VerifiedScrubbed target Fn.publicPrecomputeAdx.body (Spec.Rsa.publicPrecomputeApi.contract X86_64.abi 8) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.publicPrecomputeApi)
    { code := Precompute.code Fn.mmAdx (Impl.Bignum.X86_64.R2Adx.choice Fn.mmAdx), stack := 8
      verified := Proof.Rsa.X86_64.Instances.precomputeAdx_verified, spSafe := publicPrecomputeAdx_codeSp }
    .sse (Proof.Rsa.X86_64.Scrub.publicPrecomputeOut 8)

/-- `publicPrecomputeAdx_scrubbed.body` in a frame with a record. -/
theorem publicPrecomputeAdx_scrubbed :
    VerifiedScrubbed target Fn.publicPrecomputeAdx (Spec.Rsa.publicPrecomputeApi.contract X86_64.abi (8 + 16)) 32 :=
  VG.X86_64.Scrub.framed_scrubKs (c := Precompute.code Fn.mmAdx (Impl.Bignum.X86_64.R2Adx.choice Fn.mmAdx)) (n := 8) publicPrecomputeAdx_scrubbed.body
    (Proof.Rsa.X86_64.Scrub.publicPrecomputeOut 8) publicPrecomputeAdx_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [0, 16, 0, 64, 0, 112] (by decide) (by decide) (by decide +kernel) (by exact ⟨⟨by decide, by decide⟩, by decide, by decide⟩))

theorem publicPrecomputeAdx_spSafe : Fn.publicPrecomputeAdx.all (fun i => !isa.writesSp i) = true := by
  unfold Fn.publicPrecomputeAdx
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Fn.publicPrecomputeAdx.body
  exact scrubKs_spSafe publicPrecomputeAdx_codeSp

/-- A state meeting `privatePrecomputeContract`'s precondition with the
stack its function as emitted uses: `ppSatState`. -/
theorem privatePrecompute_sat : ∃ s, (Spec.Rsa.privatePrecomputeContract abi 72).pre s := by
  sig_implies_sat [Spec.Rsa.privatePrecomputeContract, Spec.Rsa.privatePrecomputeSig, abi, argRegs,
    Proof.Bignum.X86_64.PrivPre.stackArgs_four, List.append_eq]
    [Proof.Bignum.X86_64.PrivPre.ppSatState, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using Proof.Bignum.X86_64.PrivPre.ppSatState

/-- The code `privatePrecomputeVia name body` calls is `PrivPre.code` over the
multiplication `name`, its calls made through the slot. -/
theorem privatePrecompute_slotted (name : String) (body : Prog isa) :
    Slotted (slotOffs 4 [name]) 0 (PrivPre.code (Impl.Bignum.X86_64.MontFn.call name body))
      (Fn.privatePrecomputeShared name body) := by
  unfold Fn.privatePrecomputeShared
  slotted

/-- `Spec.Rsa.privatePrecomputeApi`'s function as emitted over the Montgomery
multiplication `name` (code `body`), given `PrivPre.code` over it verified,
meets its contract in constant time and returns without secret residue. -/
theorem privatePrecomputeVia_scrubbed {name : String} {body : Prog isa}
    (h : Verified target (PrivPre.code (Impl.Bignum.X86_64.MontFn.call name body))
      (Spec.Rsa.privatePrecomputeContract abi 8))
    (hsp : (PrivPre.code (Impl.Bignum.X86_64.MontFn.call name body)).all (fun i => !isa.writesSp i) = true)
    (hside : calleeSide (PrivPre.code (Impl.Bignum.X86_64.MontFn.call name body)) Impl.Scrub.X86_64.VecLevel.sse.level 8 = true) :
    VerifiedScrubbed target (Fn.privatePrecomputeVia name body)
      (Spec.Rsa.privatePrecomputeApi.contract (X86_64.abi.withFns [name]) 72) 32 := by
  refine goVerifiedScrubbedSlottedG (sig := Spec.Rsa.privatePrecomputeSig) (stack := 8) (bytes := 40) .sse
    h (privatePrecompute_slotted name body) hsp hside (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide) ?_ ?_ ?_ privatePrecompute_sat ?_
  · intro vs m₁ m₂ hl _ _
    revert vs
    refine @(forall_length (n := 10) ?_)
    intro _ _ _ _ _ _ _ _ _ _ _ _ h
    exact h
  · intro vs m₁ m₂ m' r hl _ hb _ h
    revert vs
    refine @(forall_length (n := 10) ?_)
    intro pre preLen n nLen p pLen q qLen scratch scratchLen _ hb _ h
    simp only [Spec.Rsa.privatePrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    obtain ⟨-, bn, bp, bq, -⟩ := hb
    revert h
    show (match Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt m₁ n nLen.toNat) (Spec.Rsa.bytesAt m₁ p pLen.toNat)
          (Spec.Rsa.bytesAt m₁ q qLen.toNat) with
        | some ws => r = 1 ∧ Spec.Rsa.wordsAt m' pre preLen.toNat = ws
        | none => r = 0 ∧ Spec.Rsa.wordsAt m' pre preLen.toNat = List.replicate preLen.toNat 0) →
      (match Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt m₂ n nLen.toNat) (Spec.Rsa.bytesAt m₂ p pLen.toNat)
          (Spec.Rsa.bytesAt m₂ q qLen.toNat) with
        | some ws => r = 1 ∧ Spec.Rsa.wordsAt m' pre preLen.toNat = ws
        | none => r = 0 ∧ Spec.Rsa.wordsAt m' pre preLen.toNat = List.replicate preLen.toNat 0)
    rw [Proof.Ffdh.X86_64.Scrub.bytesAt_of bn, Proof.Ffdh.X86_64.Scrub.bytesAt_of bp,
      Proof.Ffdh.X86_64.Scrub.bytesAt_of bq]
    exact id
  · intro vs m m₁ m₂ r hl _ hb h
    revert vs
    refine @(forall_length (n := 10) ?_)
    intro pre preLen n nLen p pLen q qLen scratch scratchLen _ hb h
    simp only [Spec.Rsa.privatePrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    obtain ⟨bpre, -⟩ := hb
    revert h
    show (match Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt m n nLen.toNat) (Spec.Rsa.bytesAt m p pLen.toNat)
          (Spec.Rsa.bytesAt m q qLen.toNat) with
        | some ws => r = 1 ∧ Spec.Rsa.wordsAt m₁ pre preLen.toNat = ws
        | none => r = 0 ∧ Spec.Rsa.wordsAt m₁ pre preLen.toNat = List.replicate preLen.toNat 0) →
      (match Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt m n nLen.toNat) (Spec.Rsa.bytesAt m p pLen.toNat)
          (Spec.Rsa.bytesAt m q qLen.toNat) with
        | some ws => r = 1 ∧ Spec.Rsa.wordsAt m₂ pre preLen.toNat = ws
        | none => r = 0 ∧ Spec.Rsa.wordsAt m₂ pre preLen.toNat = List.replicate preLen.toNat 0)
    rw [Proof.Ffdh.X86_64.Scrub.wordsAt_of bpre (Nat.le_refl _)]
    exact id
  · intro f hf vs m₁ m₂ hl _ hb _
    obtain rfl := Option.some.inj hf
    revert vs
    refine @(forall_length (n := 10) ?_)
    intro pre preLen n nLen p pLen q qLen scratch scratchLen _ hb _
    simp only [Spec.Rsa.privatePrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    obtain ⟨-, bn, -⟩ := hb
    show (Spec.Rsa.bytesAt m₁ n nLen.toNat).map (·.toNat) = (Spec.Rsa.bytesAt m₂ n nLen.toNat).map (·.toNat)
    rw [Proof.Ffdh.X86_64.Scrub.bytesAt_of bn]

theorem privatePrecompute_codeSp : (PrivPre.code Fn.mmBase).all (fun i => !isa.writesSp i) = true := by sp_safe

theorem privatePrecompute_scrubbed :
    VerifiedScrubbed target Fn.privatePrecompute
      (Spec.Rsa.privatePrecomputeApi.contract (X86_64.abi.withFns ["vg_rsa_mont_mul"]) 72) 32 :=
  privatePrecomputeVia_scrubbed Proof.Bignum.X86_64.PrivPre.pp_verified privatePrecompute_codeSp (by lit_decide)

theorem privatePrecompute_spSafe : Fn.privatePrecompute.all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (forwardS_spSafeG ((privatePrecompute_slotted _ _).all (fun _ => rfl) privatePrecompute_codeSp))

theorem privatePrecomputeAdx_codeSp : (PrivPre.code Fn.mmAdx).all (fun i => !isa.writesSp i) = true := by sp_safe

theorem privatePrecomputeAdx_scrubbed :
    VerifiedScrubbed target Fn.privatePrecomputeAdx
      (Spec.Rsa.privatePrecomputeApi.contract (X86_64.abi.withFns ["vg_rsa_mont_mul_adx"]) 72) 32 :=
  privatePrecomputeVia_scrubbed Proof.Bignum.X86_64.PrivPre.ppAdx_verified privatePrecomputeAdx_codeSp (by lit_decide)

theorem privatePrecomputeAdx_spSafe : Fn.privatePrecomputeAdx.all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (forwardS_spSafeG ((privatePrecompute_slotted _ _).all (fun _ => rfl) privatePrecomputeAdx_codeSp))

theorem crtValues_codeSp : KeyCalls.CrtValues.codeCall.all (fun i => !isa.writesSp i) = true := by sp_safe

/-- `vg_rsa_crt_values`'s contract reads the memory on entry only within its buffers. -/
theorem crtValues_local :
    LocalContract X86_64.abi Spec.Rsa.crtValuesSig fun n => Spec.Rsa.crtValuesContract X86_64.abi n := by
  unfold Spec.Rsa.crtValuesContract
  entry_local [Spec.Rsa.crtValuesSig, Spec.Rsa.bytesAt, Spec.Rsa.wordsAt, abi]

theorem crtValues_sat :
    ∃ s, (Spec.Rsa.crtValuesContract abi (24 + 104 + 8 + 16)).pre s := by
  sig_implies_sat [Spec.Rsa.crtValuesContract, Spec.Rsa.crtValuesSig, abi, argRegs, cvContract, stackArgs_ten,
    List.append_eq] [cvSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using cvSatState

/-- `vg_rsa_crt_values`: its code called through a forwarding call inside a
frame record in Go's shape, then its cleanup. -/
theorem crtValues_scrubbed :
    VerifiedScrubbed target Fn.crtValues (Spec.Rsa.crtValuesApi.contract X86_64.abi (24 + 104 + 8 + 16)) 32 :=
  goVerifiedScrubbedForwardSideK (stack := 24) (bytes := 104) .sse crtValues_local
    Proof.Rsa.X86_64.Instances.crtValues_verified (by decide) (by decide) ⟨by decide, by decide, by decide⟩
    crtValues_codeSp (by lit_decide) crtValues_sat (by lit_decide)

theorem crtValues_spSafe : Fn.crtValues.all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (forward_spSafeG crtValues_codeSp))

theorem recoverPrimesDet_codeSp : KeyCalls.RecoverDet.codeCall.all (fun i => !isa.writesSp i) = true := by sp_safe

theorem recoverPrimesDet_local :
    LocalContract X86_64.abi Spec.Rsa.recoverPrimesDetSig
      fun n => Spec.Rsa.recoverPrimesDetContract X86_64.abi n := by
  unfold Spec.Rsa.recoverPrimesDetContract
  entry_local [Spec.Rsa.recoverPrimesDetSig, Spec.Rsa.bytesAt, Spec.Rsa.wordsAt, abi]

theorem recoverPrimesDet_sat :
    ∃ s, (Spec.Rsa.recoverPrimesDetContract abi (16 + 72 + 8 + 16)).pre s := by
  sig_implies_sat [Spec.Rsa.recoverPrimesDetContract, Spec.Rsa.recoverPrimesDetSig, abi, argRegs, Rd.rdContract,
    rpPre, Rd.stackArgs_six, List.append_eq] [Rd.rpSatState, stackArg, stackArgAddr, Mem.readW, Mem.read]
    using Rd.rpSatState

/-- `vg_rsa_recover_primes_det`, as `crtValues_scrubbed`. -/
theorem recoverPrimesDet_scrubbed :
    VerifiedScrubbed target Fn.recoverPrimesDet
      (Spec.Rsa.recoverPrimesDetApi.contract X86_64.abi (16 + 72 + 8 + 16)) 32 :=
  goVerifiedScrubbedForwardSideK (stack := 16) (bytes := 72) .sse recoverPrimesDet_local
    Proof.Rsa.X86_64.Instances.recoverDet_verified (by decide) (by decide) ⟨by decide, by decide, by decide⟩
    recoverPrimesDet_codeSp (by lit_decide) recoverPrimesDet_sat (by lit_decide)

theorem recoverPrimesDet_spSafe : Fn.recoverPrimesDet.all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (forward_spSafeG recoverPrimesDet_codeSp))

theorem checkKey_codeSp : KeyCalls.CheckKey.codeCall.all (fun i => !isa.writesSp i) = true := by sp_safe

theorem checkKey_local :
    LocalContract X86_64.abi Spec.Rsa.checkKeySig fun n => Spec.Rsa.checkKeyContract X86_64.abi n := by
  unfold Spec.Rsa.checkKeyContract
  entry_local [Spec.Rsa.checkKeySig, Spec.Rsa.bytesAt, Spec.Rsa.wordsAt, abi]

theorem checkKey_sat :
    ∃ s, (Spec.Rsa.checkKeyContract abi (16 + 104 + 8 + 16)).pre s := by
  sig_implies_sat [Spec.Rsa.checkKeyContract, Spec.Rsa.checkKeySig, abi, argRegs, Key.keyContract, VG.Proof.Bignum.X86_64.stackArgs_twelve,
    List.append_eq] [Key.keySatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using Key.keySatState

/-- `vg_rsa_check_key`, as `crtValues_scrubbed`. -/
theorem checkKey_scrubbed :
    VerifiedScrubbed target Fn.checkKey (Spec.Rsa.checkKeyApi.contract X86_64.abi (16 + 104 + 8 + 16)) 32 :=
  goVerifiedScrubbedForwardSideK (stack := 16) (bytes := 104) .sse checkKey_local
    Proof.Rsa.X86_64.Instances.checkKey_verified (by decide) (by decide) ⟨by decide, by decide, by decide⟩
    checkKey_codeSp (by lit_decide) checkKey_sat (by lit_decide)

theorem checkKey_spSafe : Fn.checkKey.all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (forward_spSafeG checkKey_codeSp))

end VG.Proof.Rsa.X86_64.Scrubbed
