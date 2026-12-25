module

public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Impl.Seed.X86_64.FbFinal
public import VerifiedGarbage.Impl.Seed.X86_64.Fn
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSel
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelAll
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.Modes.CfbFinalScratch
public import VerifiedGarbage.Proof.Modes.FbFinal
public import VerifiedGarbage.Proof.Seed.X86_64.CbcVerified
public import VerifiedGarbage.Proof.Seed.X86_64.FbVerified
public import VerifiedGarbage.Proof.Seed.X86_64.Frame
public import VerifiedGarbage.Proof.Seed.X86_64.ModeCore
public import VerifiedGarbage.Proof.Seed.X86_64.SharedLit
public import VerifiedGarbage.Spec.Seed.Cbc
public import VerifiedGarbage.Spec.Seed.Cfb
public import VerifiedGarbage.Spec.Seed.CfbFinal
public import VerifiedGarbage.Spec.Seed.Contract
public import VerifiedGarbage.Spec.Seed.Ofb
public import VerifiedGarbage.Spec.Seed.OfbFinal
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.CallRecut
import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
import VerifiedGarbage.Proof.Framework.X86_64.StackScratchWipe
import VerifiedGarbage.Proof.Framework.X86_64.TaintMono
import VerifiedGarbage.Proof.Modes.X86_64.FbFinal
import VerifiedGarbage.Proof.Modes.X86_64.KeepIv
import VerifiedGarbage.Proof.Seed.CbcScratch
import VerifiedGarbage.Proof.Seed.FbScratch
import VerifiedGarbage.Proof.Seed.Scratch
import VerifiedGarbage.Proof.Seed.X86_64.FbFinalLit
import VerifiedGarbage.Proof.Seed.X86_64.Lit
import VerifiedGarbage.Proof.Seed.X86_64.ModesLit
public import VerifiedGarbage.Proof.Framework.X86_64.FramedRec
public import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Impl.Seed.X86_64.FbFinal
meta import VerifiedGarbage.Impl.StackScratch.X86_64
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.Scratch
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.X86_64.Scrub
meta import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
meta import VerifiedGarbage.Proof.Framework.X86_64.StackScratchWipe
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintMono
meta import VerifiedGarbage.Proof.Modes.CfbFinalScratch
meta import VerifiedGarbage.Proof.Modes.FbFinal
meta import VerifiedGarbage.Proof.Modes.X86_64.FbFinal
meta import VerifiedGarbage.Proof.Modes.X86_64.KeepIv
meta import VerifiedGarbage.Proof.Seed.CbcScratch
meta import VerifiedGarbage.Proof.Seed.FbScratch
meta import VerifiedGarbage.Proof.Seed.Scratch
meta import VerifiedGarbage.Proof.Seed.X86_64.CbcVerified
meta import VerifiedGarbage.Proof.Seed.X86_64.FbFinalLit
meta import VerifiedGarbage.Proof.Seed.X86_64.FbVerified
meta import VerifiedGarbage.Proof.Seed.X86_64.Frame
meta import VerifiedGarbage.Proof.Seed.X86_64.Lit
meta import VerifiedGarbage.Proof.Seed.X86_64.ModeCore
meta import VerifiedGarbage.Proof.Seed.X86_64.ModesLit
meta import VerifiedGarbage.Proof.Seed.X86_64.SharedLit
meta import VerifiedGarbage.Spec.Seed.Cbc
meta import VerifiedGarbage.Spec.Seed.Cfb
meta import VerifiedGarbage.Spec.Seed.CfbFinal
meta import VerifiedGarbage.Spec.Seed.Contract
meta import VerifiedGarbage.Spec.Seed.Ofb
meta import VerifiedGarbage.Spec.Seed.OfbFinal
public meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelAll

/-!
# SEED-CFB128 and SEED-OFB of a message's last piece on x86-64 meet their contracts

`cfbEncryptFinal_wp`, `cfbDecryptFinal_wp`, `ofbFinal_wp`: the modes' CFB and
OFB over a message's last piece (`Proof.Modes.X86_64.fbFinal_wp`) over SEED's
core (`dirCoreSpec .encrypt`), with the specification's results
(`Proof.Modes.cfbEncFinal_of_bytes`, …, `Proof.Modes.ofbFinal_of_bytes`).
`cfbEncryptFinal_verified`, …: each is correct and constant time, by the taint
analysis, as the whole-block functions are (`FbVerified.lean`);
`cfbEncryptFinal_framed`, … run them with their working space on the stack,
zeroed on return.
-/

@[expose] public section

namespace VG.Proof.Seed.X86_64

open VG VG.X86_64 VG.Impl.Seed.X86_64

/-- The data's length, in bytes. -/
abbrev finalLen (s : State) : Nat := (s.gpr .rcx).toNat

/-- What the modes' OFB and CFB over a message's last piece give, for a mode
`mo`: each byte of the data that of `fbOut` of its block, and the IV
`fbNextF`, keeping the callee-saved registers. -/
theorem fbFinal_wp' (mo : Impl.Modes.FbMode) {s₀ : State} (hp : fbPre finalLen s₀) :
    WP isa ((dirCore .encrypt).fbFinal mo modeRegs) s₀ fun s' => gprPreserved s₀ s' ∧
      (∀ i < finalLen s₀, s'.mem (s₀.gpr .rdx + BitVec.ofNat 64 i) =
        (Modes.fbOut mo 16 (ciphOf s₀) s₀.mem (s₀.gpr .rdx) (ivOf s₀) (i / 16)).getD (i % 16) 0) ∧
      Spec.Aes.bytesAt s'.mem (s₀.gpr .rsi) 16 =
        Modes.fbNextF mo 16 (ciphOf s₀) s₀.mem (s₀.gpr .rdx) (ivOf s₀) (finalLen s₀) := by
  obtain ⟨hrd, hwr, dKV, dKD, dKS, dVD, dVS, dDS, dRV, dRD, dRS, dTV, dTD, dTS, hst, fitK, fitV, fitD, fitB⟩ := hp
  have hwS : (⟨s₀.gpr .r8, 8 * 192⟩ : Region) ∈ s₀.wr := by rw [hwr]; simp
  refine WP.mono (Proof.Modes.X86_64.fbFinal_wp (dirCoreSpec .encrypt) mo (r := modeRegs)
    ⟨by decide, by decide, by decide⟩ (by decide)
    (B := s₀.gpr .r8) (P := s₀.gpr .rsi) (D := s₀.gpr .rdx) (len := finalLen s₀)
    (k := Spec.Seed.scheduleAt s₀.mem (s₀.gpr .rdi)) rfl rfl rfl rfl ⟨hwS, fitB⟩
    (by rw [dirCore_bw, hwr]; exact List.mem_cons_self)
    (by rw [hwr]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    dVS dDS dVD fitD
    ⟨s₀.gpr .rdi, rfl, rfl, by rw [hrd]; simp, fitK, fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact dKS, hst, fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact dTS⟩ ⟨Modes.X86_64.keepsIv_of_ivSafe (by lit_decide),
      Modes.X86_64.keepsIv_of_ivSafe (by lit_decide)⟩ (hstk := stkOk hwr dTV dTD dTS hst .encrypt))
    fun s' ⟨hcs, hdata, hiv, hf, _, _⟩ =>
    ⟨⟨hcs, ?_⟩, by
      rw [dirCore_bw, show 8 * 2 = 16 from rfl, encCipher_eq] at hdata hiv; exact ⟨hdata, hiv⟩⟩
  exact ret_frame hf dRS dRD dRV

theorem cipher_length (k : Spec.Seed.Schedule) (x : List Byte) : (Spec.Seed.cipher k x).length = 16 := by
  simp [Spec.Seed.cipher]

/-- The final encryption's contract on x86-64: the data `len = rcx` bytes
long, and the data and the IV as `Spec.Cfb.EncryptFinal` says. -/
def cfbEncFinalX86_64 : Contract isa where
  pre := fbPre finalLen
  post s s' := Spec.Cfb.EncryptFinal (ciphOf s) 16 s.mem s'.mem (s.gpr .rsi) (s.gpr .rdx) (finalLen s)
  pub := fbPub

/-- The final decryption's contract on x86-64. -/
def cfbDecFinalX86_64 : Contract isa where
  pre := fbPre finalLen
  post s s' := Spec.Cfb.DecryptFinal (ciphOf s) 16 s.mem s'.mem (s.gpr .rsi) (s.gpr .rdx) (finalLen s)
  pub := fbPub

theorem cfbEncryptFinal_wp {s₀ : State} (hp : cfbEncFinalX86_64.pre s₀) :
    WP isa cfbEncryptFinal s₀ fun s' => gprPreserved s₀ s' ∧ cfbEncFinalX86_64.post s₀ s' :=
  WP.mono (fbFinal_wp' .cfbEnc hp) fun s' ⟨hg, hd, hv⟩ => by
    obtain ⟨h1, h2⟩ := Modes.cfbEncFinal_of_bytes (by decide) (cipher_length _) hd
    exact ⟨hg, h1, hv.trans h2⟩

theorem cfbDecryptFinal_wp {s₀ : State} (hp : cfbDecFinalX86_64.pre s₀) :
    WP isa cfbDecryptFinal s₀ fun s' => gprPreserved s₀ s' ∧ cfbDecFinalX86_64.post s₀ s' :=
  WP.mono (fbFinal_wp' .cfbDec hp) fun s' ⟨hg, hd, hv⟩ => by
    obtain ⟨h1, h2⟩ := Modes.cfbDecFinal_of_bytes (by decide) (cipher_length _) hd
    exact ⟨hg, h1, hv.trans h2⟩

/-! ## Verified -/

theorem finalLen_congr : ∀ s t : State, s.gpr .rcx = t.gpr .rcx → finalLen s = finalLen t := fun _ _ h => by
  simp only [finalLen, h]

/-- A state satisfying the precondition (one byte). -/
def finalSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 1 | .r8 => 0x4000 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 128⟩]
  wr := [⟨0x2000, 16⟩, ⟨0x3000, 1⟩, ⟨0x4000, 8 * 192⟩]

/-- SEED's cipher of the schedule at `k`. -/
abbrev ciphAt (m : Mem) (k : Addr) : Spec.Cbc.Cipher := Spec.Seed.cipher (Spec.Seed.scheduleAt m k)

/-- The final functions' signature. -/
abbrev finalSig : Sig := Proof.Modes.finalSig "schedule" .u8 128 16

theorem cfbEncryptFinal_ct : ConstantTime isa cfbEncFinalX86_64.pre cfbEncFinalX86_64.pub cfbEncryptFinal :=
  let ⟨_, h⟩ := (by taint_decide_sum [fbRoundSum] : ∃ h, (taintS.check fbTaint cfbEncryptFinal h).isSome = true)
  VG.Taint.constantTime (A := taintS) fbTaint (fbTaint_agree finalLen_congr) h

theorem cfbEncryptFinal_verified :
    Verified X86_64.target cfbEncryptFinal (Sig.scratchContract X86_64.abi finalSig "scratch" .u64 192
      (Curry.const (fun _ => True) _) (Proof.Modes.encFinalPost ciphAt 16 X86_64.abi.ptrBits) true 8) :=
  Verified.of_correct (k := cfbEncFinalX86_64) (fun s hs => by
      obtain ⟨t, s', he, hg, hpost⟩ := cfbEncryptFinal_wp hs
      exact ⟨t, s', he, abiPreserved_of_exec (c := cfbEncryptFinal) (by lit_decide) he hg, hpost⟩)
    cfbEncryptFinal_ct (by
    sig_implies [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.encFinalPost, cfbEncFinalX86_64, fbPre, fbPub, X86_64.abi, X86_64.argRegs] [finalSat]
      using finalSat)

theorem cfbDecryptFinal_ct : ConstantTime isa cfbDecFinalX86_64.pre cfbDecFinalX86_64.pub cfbDecryptFinal :=
  let ⟨_, h⟩ := (by taint_decide_sum [fbRoundSum] : ∃ h, (taintS.check fbTaint cfbDecryptFinal h).isSome = true)
  VG.Taint.constantTime (A := taintS) fbTaint (fbTaint_agree finalLen_congr) h

theorem cfbDecryptFinal_verified :
    Verified X86_64.target cfbDecryptFinal (Sig.scratchContract X86_64.abi finalSig "scratch" .u64 192
      (Curry.const (fun _ => True) _) (Proof.Modes.decFinalPost ciphAt 16 X86_64.abi.ptrBits) true 8) :=
  Verified.of_correct (k := cfbDecFinalX86_64) (fun s hs => by
      obtain ⟨t, s', he, hg, hpost⟩ := cfbDecryptFinal_wp hs
      exact ⟨t, s', he, abiPreserved_of_exec (c := cfbDecryptFinal) (by lit_decide) he hg, hpost⟩)
    cfbDecryptFinal_ct (by
    sig_implies [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.decFinalPost, cfbDecFinalX86_64, fbPre, fbPub, X86_64.abi, X86_64.argRegs] [finalSat]
      using finalSat)

/-- The final CFB128 encryption with its working space on the stack. -/
theorem cfbEncryptFinal_framed :
    Verified X86_64.target (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Shared.cfbEncryptFinal Impl.Seed.X86_64.Shared.roundCall))
      (Spec.Seed.cfbEncryptFinalContract X86_64.abi 1560) :=
  X86_64.Verified.stackScratchRecut (sig := Spec.Seed.cfbFinalSig) (nm := "scratch") (e := .u64)
    (n := 192) (post := Proof.Modes.encFinalPost ciphAt 16 X86_64.abi.ptrBits) (wa := true) (stack := 8)
    (bytes := 1544) (old := Shared.cfbEncryptFinal id) (d := 1)
    (by lit_decide) (by lit_decide) Shared.cfbEncryptFinal_inlineAll (Verified.of_merge Shared.cfbEncryptFinal_merge cfbEncryptFinal_verified) (by decide) (by decide) (by decide) (by decide)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide)
    (Proof.Modes.encFinalPost_local _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

/-- The final CFB128 decryption with its working space on the stack. -/
theorem cfbDecryptFinal_framed :
    Verified X86_64.target (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Shared.cfbDecryptFinal Impl.Seed.X86_64.Shared.roundCall))
      (Spec.Seed.cfbDecryptFinalContract X86_64.abi 1560) :=
  X86_64.Verified.stackScratchRecut (sig := Spec.Seed.cfbFinalSig) (nm := "scratch") (e := .u64)
    (n := 192) (post := Proof.Modes.decFinalPost ciphAt 16 X86_64.abi.ptrBits) (wa := true) (stack := 8)
    (bytes := 1544) (old := Shared.cfbDecryptFinal id) (d := 1)
    (by lit_decide) (by lit_decide) Shared.cfbDecryptFinal_inlineAll (Verified.of_merge Shared.cfbDecryptFinal_merge cfbDecryptFinal_verified) (by decide) (by decide) (by decide) (by decide)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide)
    (Proof.Modes.decFinalPost_local _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

/-! ## OFB of a message's last piece -/

/-- The final OFB function's contract on x86-64: the data `len = rcx` bytes
long, and the data and the IV as `Spec.Ofb.CryptFinal` says. -/
def ofbFinalX86_64 : Contract isa where
  pre := fbPre finalLen
  post s s' := Spec.Ofb.CryptFinal (ciphOf s) 16 s.mem s'.mem (s.gpr .rsi) (s.gpr .rdx) (finalLen s)
  pub := fbPub

theorem ofbFinal_wp {s₀ : State} (hp : ofbFinalX86_64.pre s₀) :
    WP isa ofbFinal s₀ fun s' => gprPreserved s₀ s' ∧ ofbFinalX86_64.post s₀ s' :=
  WP.mono (fbFinal_wp' .ofb hp) fun s' ⟨hg, hd, hv⟩ => by
    obtain ⟨h1, h2⟩ := Modes.ofbFinal_of_bytes (by decide) (cipher_length _) hd
    exact ⟨hg, h1, hv.trans h2⟩

theorem ofbFinal_ct : ConstantTime isa ofbFinalX86_64.pre ofbFinalX86_64.pub ofbFinal :=
  let ⟨_, h⟩ := (by taint_decide_sum [fbRoundSum] : ∃ h, (taintS.check fbTaint ofbFinal h).isSome = true)
  VG.Taint.constantTime (A := taintS) fbTaint (fbTaint_agree finalLen_congr) h

theorem ofbFinal_verified :
    Verified X86_64.target ofbFinal (Sig.scratchContract X86_64.abi finalSig "scratch" .u64 192
      (Curry.const (fun _ => True) _) (Proof.Modes.ofbFinalPost ciphAt 16 X86_64.abi.ptrBits) true 8) :=
  Verified.of_correct (k := ofbFinalX86_64) (fun s hs => by
      obtain ⟨t, s', he, hg, hpost⟩ := ofbFinal_wp hs
      exact ⟨t, s', he, abiPreserved_of_exec (c := ofbFinal) (by lit_decide) he hg, hpost⟩)
    ofbFinal_ct (by
    sig_implies [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.ofbFinalPost, ofbFinalX86_64, fbPre, fbPub, X86_64.abi, X86_64.argRegs] [finalSat]
      using finalSat)

/-- The final OFB function with its working space on the stack. -/
theorem ofbFinal_framed :
    Verified X86_64.target (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Shared.ofbFinal Impl.Seed.X86_64.Shared.roundCall))
      (Spec.Seed.ofbFinalContract X86_64.abi 1560) :=
  X86_64.Verified.stackScratchRecut (sig := Spec.Seed.ofbFinalSig) (nm := "scratch") (e := .u64)
    (n := 192) (post := Proof.Modes.ofbFinalPost ciphAt 16 X86_64.abi.ptrBits) (wa := true) (stack := 8)
    (bytes := 1544) (old := Shared.ofbFinal id) (d := 1)
    (by lit_decide) (by lit_decide) Shared.ofbFinal_inlineAll (Verified.of_merge Shared.ofbFinal_merge ofbFinal_verified) (by decide) (by decide) (by decide) (by decide)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide)
    (Proof.Modes.ofbFinalPost_local _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

end VG.Proof.Seed.X86_64

end

/-!
# SEED on x86-64, without secret residue

Key expansion and the ECB, CBC, CFB128 and OFB functions, each followed by
`Impl.Scrub.X86_64.scrubSel` (`X86_64.Scrub.verifiedScrubbedSel`), which clears every
caller-saved register and the granules of its stack that the residue analysis
(`X86_64.RTaint`) finds may hold secrets. Their postconditions read the
memory on return only within the buffers (`X86_64.Scrub.PostOut`), as the
frames that keep their working space on the stack already show
(`X86_64.Verified.stackScratch`'s `hpost`).
-/

@[expose] public section

namespace VG.Proof.Seed.X86_64.Scrub

open VG.X86_64 VG.X86_64.Scrub

/-! ## Postconditions -/

theorem expandKeyOut : PostOut (Spec.Seed.expandKeyContract X86_64.abi 1064) (Spec.Seed.expandKeySig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Seed.expandKeyPostOut_local _)

theorem ecbEncryptOut : PostOut (Spec.Seed.ecbContract X86_64.abi .encrypt 1112) (Spec.Seed.ecbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Seed.ecbPostOut_local _ .encrypt)

theorem ecbDecryptOut : PostOut (Spec.Seed.ecbContract X86_64.abi .decrypt 1112) (Spec.Seed.ecbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Seed.ecbPostOut_local _ .decrypt)

theorem cbcEncryptOut : PostOut (Spec.Seed.cbcEncryptChainedContract X86_64.abi 1560) (Spec.Seed.cbcChainedSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Seed.cbcEncChainedPostOut_local _)

theorem cbcDecryptOut : PostOut (Spec.Seed.cbcDecryptChainedContract X86_64.abi 1560) (Spec.Seed.cbcChainedSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Seed.cbcDecChainedPostOut_local _)

theorem cfbEncryptOut : PostOut (Spec.Seed.cfbEncryptContract X86_64.abi 1560) (Spec.Seed.cfbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Seed.cfbEncPostOut_local _)

theorem cfbEncryptFinalOut : PostOut (Spec.Seed.cfbEncryptFinalContract X86_64.abi 1560) (Spec.Seed.cfbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.encFinalPost_local _)

theorem cfbDecryptOut : PostOut (Spec.Seed.cfbDecryptContract X86_64.abi 1560) (Spec.Seed.cfbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Seed.cfbDecPostOut_local _)

theorem cfbDecryptFinalOut : PostOut (Spec.Seed.cfbDecryptFinalContract X86_64.abi 1560) (Spec.Seed.cfbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.decFinalPost_local _)

theorem ofbOut : PostOut (Spec.Seed.ofbContract X86_64.abi 1560) (Spec.Seed.ofbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Seed.ofbPostOut_local _)

theorem ofbFinalOut : PostOut (Spec.Seed.ofbFinalContract X86_64.abi 1560) (Spec.Seed.ofbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Modes.ofbFinalPost_local _)

/-! ## The registrations -/

/-- `vg_seed_expand_key`'s code. -/
abbrev expandKeyCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 1064 .rdx Impl.Seed.X86_64.expandKey

/-- `vg_seed_ecb_encrypt`'s code. -/
abbrev ecbEncryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 1096 .rcx (Impl.Seed.X86_64.Shared.blockCall Impl.Seed.X86_64.Shared.roundCall .encrypt)

/-- `vg_seed_ecb_decrypt`'s code. -/
abbrev ecbDecryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 1096 .rcx (Impl.Seed.X86_64.Shared.blockCall Impl.Seed.X86_64.Shared.roundCall .decrypt)

/-- `vg_seed_cbc_encrypt_chained`'s code. -/
abbrev cbcEncryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cbcEncryptChained Impl.Seed.X86_64.Shared.roundCall)

/-- `vg_seed_cbc_decrypt_chained`'s code. -/
abbrev cbcDecryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cbcDecryptChained Impl.Seed.X86_64.Shared.roundCall)

/-- `vg_seed_cfb128_encrypt`'s code. -/
abbrev cfbEncryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cfbEncrypt Impl.Seed.X86_64.Shared.roundCall)

/-- `vg_seed_cfb128_encrypt_final`'s code. -/
abbrev cfbEncryptFinalCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cfbEncryptFinal Impl.Seed.X86_64.Shared.roundCall)

/-- `vg_seed_cfb128_decrypt`'s code. -/
abbrev cfbDecryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cfbDecrypt Impl.Seed.X86_64.Shared.roundCall)

/-- `vg_seed_cfb128_decrypt_final`'s code. -/
abbrev cfbDecryptFinalCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cfbDecryptFinal Impl.Seed.X86_64.Shared.roundCall)

/-- `vg_seed_ofb`'s code. -/
abbrev ofbCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.ofb Impl.Seed.X86_64.Shared.roundCall)

/-- `vg_seed_ofb_final`'s code. -/
abbrev ofbFinalCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.ofbFinal Impl.Seed.X86_64.Shared.roundCall)

/-! ## The functions as emitted -/

theorem expandKey_codeSp : (Impl.StackScratch.X86_64.withStackScratch 1064 .rdx Impl.Seed.X86_64.expandKey).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- The residue analyses of the functions' code, in one kernel evaluation
(`taint_decide_sels`), which analyses the code they share once. -/
theorem residue :
    SelResidue Spec.Seed.expandKeyApi.sig 1064 [] [(0, 67)] expandKeyCode ∧
    SelResidue Spec.Seed.ecbEncryptApi.sig 1112 [] [(16, 69)] ecbEncryptCode ∧
    SelResidue Spec.Seed.ecbDecryptApi.sig 1112 [] [(16, 69)] ecbDecryptCode ∧
    SelResidue Spec.Seed.cbcEncryptChainedApi.sig 1560 [] [(16, 97)] cbcEncryptCode ∧
    SelResidue Spec.Seed.cbcDecryptChainedApi.sig 1560 [] [(16, 97)] cbcDecryptCode ∧
    SelResidue Spec.Seed.cfbEncryptApi.sig 1560 [] [(16, 97)] cfbEncryptCode ∧
    SelResidue Spec.Seed.cfbEncryptFinalApi.sig 1560 [] [(16, 97)] cfbEncryptFinalCode ∧
    SelResidue Spec.Seed.cfbDecryptApi.sig 1560 [] [(16, 97)] cfbDecryptCode ∧
    SelResidue Spec.Seed.cfbDecryptFinalApi.sig 1560 [] [(16, 97)] cfbDecryptFinalCode ∧
    SelResidue Spec.Seed.ofbApi.sig 1560 [] [(16, 97)] ofbCode ∧
    SelResidue Spec.Seed.ofbFinalApi.sig 1560 [] [(16, 97)] ofbFinalCode := by
  taint_decide_sels

/-- `Spec.Seed.expandKeyApi`'s function as emitted (`Impl.Seed.X86_64.Fn.expandKey`) meets its contract in
constant time and returns without secret residue. -/
theorem expandKey_scrubbed :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.expandKey (Spec.Seed.expandKeyApi.contract X86_64.abi 1064) 0 :=
  verifiedScrubbedSel (api := Spec.Seed.expandKeyApi)
    { code := expandKeyCode
      stack := 1064
      verified := Proof.Seed.X86_64.expandKey_framed
      spSafe := expandKey_codeSp }
    .sse [(0, 67)] expandKeyOut (RScrub.pubOk_nil _) residue.1.choose_spec

theorem expandKey_spSafe : Impl.Seed.X86_64.Fn.expandKey.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  scrubKs_spSafe expandKey_codeSp

theorem ecbEncrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 1096 .rcx (Impl.Seed.X86_64.Shared.blockCall Impl.Seed.X86_64.Shared.roundCall .encrypt)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Seed.ecbEncryptApi`'s function as emitted (`Impl.Seed.X86_64.Fn.ecbEncrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem ecbEncrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.ecbEncrypt.body (Spec.Seed.ecbEncryptApi.contract X86_64.abi 1112) 0 :=
  verifiedScrubbedSel (api := Spec.Seed.ecbEncryptApi)
    { code := ecbEncryptCode
      stack := 1112
      verified := Proof.Seed.X86_64.ecbCall_framed .encrypt
      spSafe := ecbEncrypt_codeSp }
    .sse [(16, 69)] ecbEncryptOut (RScrub.pubOk_nil _) residue.2.1.choose_spec

/-- `ecbEncrypt_scrubbed.body` in a frame with a record. -/
theorem ecbEncrypt_local : LocalContract X86_64.abi Spec.Seed.ecbSig fun n => Spec.Seed.ecbEncryptContract X86_64.abi n := by
  unfold Spec.Seed.ecbEncryptContract
  entry_local [Spec.Seed.ecbSig, X86_64.abi, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem ecbEncrypt_scrubbed :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.ecbEncrypt (Spec.Seed.ecbEncryptContract X86_64.abi (1112 + 8 * 1 + 16)) 0 :=
  VG.X86_64.Scrub.framedRec_scrubKs (Kf := fun n => Spec.Seed.ecbEncryptContract X86_64.abi n) (c := ecbEncryptCode) (n := 1112) 1 []
    ecbEncrypt_local ecbEncrypt_scrubbed.body ecbEncrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide) (by lit_decide)
    (by unfold Spec.Seed.ecbEncryptContract; (try unfold Spec.Seed.ecbContract); exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem ecbEncrypt_spSafe : Impl.Seed.X86_64.Fn.ecbEncrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framedRec_spSafe (scrubKs_spSafe ecbEncrypt_codeSp)

theorem ecbDecrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 1096 .rcx (Impl.Seed.X86_64.Shared.blockCall Impl.Seed.X86_64.Shared.roundCall .decrypt)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Seed.ecbDecryptApi`'s function as emitted (`Impl.Seed.X86_64.Fn.ecbDecrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem ecbDecrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.ecbDecrypt.body (Spec.Seed.ecbDecryptApi.contract X86_64.abi 1112) 0 :=
  verifiedScrubbedSel (api := Spec.Seed.ecbDecryptApi)
    { code := ecbDecryptCode
      stack := 1112
      verified := Proof.Seed.X86_64.ecbCall_framed .decrypt
      spSafe := ecbDecrypt_codeSp }
    .sse [(16, 69)] ecbDecryptOut (RScrub.pubOk_nil _) residue.2.2.1.choose_spec

/-- `ecbDecrypt_scrubbed.body` in a frame with a record. -/
theorem ecbDecrypt_local : LocalContract X86_64.abi Spec.Seed.ecbSig fun n => Spec.Seed.ecbDecryptContract X86_64.abi n := by
  unfold Spec.Seed.ecbDecryptContract
  entry_local [Spec.Seed.ecbSig, X86_64.abi, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem ecbDecrypt_scrubbed :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.ecbDecrypt (Spec.Seed.ecbDecryptContract X86_64.abi (1112 + 8 * 1 + 16)) 0 :=
  VG.X86_64.Scrub.framedRec_scrubKs (Kf := fun n => Spec.Seed.ecbDecryptContract X86_64.abi n) (c := ecbDecryptCode) (n := 1112) 1 []
    ecbDecrypt_local ecbDecrypt_scrubbed.body ecbDecrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide) (by lit_decide)
    (by unfold Spec.Seed.ecbDecryptContract; (try unfold Spec.Seed.ecbContract); exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem ecbDecrypt_spSafe : Impl.Seed.X86_64.Fn.ecbDecrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framedRec_spSafe (scrubKs_spSafe ecbDecrypt_codeSp)

theorem cbcEncrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cbcEncryptChained Impl.Seed.X86_64.Shared.roundCall)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Seed.cbcEncryptChainedApi`'s function as emitted (`Impl.Seed.X86_64.Fn.cbcEncrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cbcEncrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.cbcEncrypt.body (Spec.Seed.cbcEncryptChainedApi.contract X86_64.abi 1560) 0 :=
  verifiedScrubbedSel (api := Spec.Seed.cbcEncryptChainedApi)
    { code := cbcEncryptCode
      stack := 1560
      verified := Proof.Seed.X86_64.cbcEncryptChained_framed
      spSafe := cbcEncrypt_codeSp }
    .sse [(16, 97)] cbcEncryptOut (RScrub.pubOk_nil _) residue.2.2.2.1.choose_spec

/-- `cbcEncrypt_scrubbed.body` in a frame with a record. -/
theorem cbcEncrypt_local : LocalContract X86_64.abi Spec.Seed.cbcChainedSig fun n => Spec.Seed.cbcEncryptChainedContract X86_64.abi n := by
  unfold Spec.Seed.cbcEncryptChainedContract
  entry_local [Spec.Seed.cbcChainedSig, X86_64.abi, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem cbcEncrypt_scrubbed :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.cbcEncrypt (Spec.Seed.cbcEncryptChainedContract X86_64.abi (1560 + 8 * 1 + 16)) 0 :=
  VG.X86_64.Scrub.framedRec_scrubKs (Kf := fun n => Spec.Seed.cbcEncryptChainedContract X86_64.abi n) (c := cbcEncryptCode) (n := 1560) 1 []
    cbcEncrypt_local cbcEncrypt_scrubbed.body cbcEncrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide) (by lit_decide)
    (by unfold Spec.Seed.cbcEncryptChainedContract; (try unfold Spec.Seed.ecbContract); exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cbcEncrypt_spSafe : Impl.Seed.X86_64.Fn.cbcEncrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framedRec_spSafe (scrubKs_spSafe cbcEncrypt_codeSp)

theorem cbcDecrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cbcDecryptChained Impl.Seed.X86_64.Shared.roundCall)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Seed.cbcDecryptChainedApi`'s function as emitted (`Impl.Seed.X86_64.Fn.cbcDecrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cbcDecrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.cbcDecrypt.body (Spec.Seed.cbcDecryptChainedApi.contract X86_64.abi 1560) 0 :=
  verifiedScrubbedSel (api := Spec.Seed.cbcDecryptChainedApi)
    { code := cbcDecryptCode
      stack := 1560
      verified := Proof.Seed.X86_64.cbcDecryptChained_framed
      spSafe := cbcDecrypt_codeSp }
    .sse [(16, 97)] cbcDecryptOut (RScrub.pubOk_nil _) residue.2.2.2.2.1.choose_spec

/-- `cbcDecrypt_scrubbed.body` in a frame with a record. -/
theorem cbcDecrypt_local : LocalContract X86_64.abi Spec.Seed.cbcChainedSig fun n => Spec.Seed.cbcDecryptChainedContract X86_64.abi n := by
  unfold Spec.Seed.cbcDecryptChainedContract
  entry_local [Spec.Seed.cbcChainedSig, X86_64.abi, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem cbcDecrypt_scrubbed :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.cbcDecrypt (Spec.Seed.cbcDecryptChainedContract X86_64.abi (1560 + 8 * 1 + 16)) 0 :=
  VG.X86_64.Scrub.framedRec_scrubKs (Kf := fun n => Spec.Seed.cbcDecryptChainedContract X86_64.abi n) (c := cbcDecryptCode) (n := 1560) 1 []
    cbcDecrypt_local cbcDecrypt_scrubbed.body cbcDecrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide) (by lit_decide)
    (by unfold Spec.Seed.cbcDecryptChainedContract; (try unfold Spec.Seed.ecbContract); exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cbcDecrypt_spSafe : Impl.Seed.X86_64.Fn.cbcDecrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framedRec_spSafe (scrubKs_spSafe cbcDecrypt_codeSp)

theorem cfbEncrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cfbEncrypt Impl.Seed.X86_64.Shared.roundCall)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Seed.cfbEncryptApi`'s function as emitted (`Impl.Seed.X86_64.Fn.cfbEncrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbEncrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.cfbEncrypt.body (Spec.Seed.cfbEncryptApi.contract X86_64.abi 1560) 0 :=
  verifiedScrubbedSel (api := Spec.Seed.cfbEncryptApi)
    { code := cfbEncryptCode
      stack := 1560
      verified := Proof.Seed.X86_64.cfbEncrypt_framed
      spSafe := cfbEncrypt_codeSp }
    .sse [(16, 97)] cfbEncryptOut (RScrub.pubOk_nil _) residue.2.2.2.2.2.1.choose_spec

/-- `cfbEncrypt_scrubbed.body` in a frame with a record. -/
theorem cfbEncrypt_local : LocalContract X86_64.abi Spec.Seed.cfbSig fun n => Spec.Seed.cfbEncryptContract X86_64.abi n := by
  unfold Spec.Seed.cfbEncryptContract
  entry_local [Spec.Seed.cfbSig, X86_64.abi, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem cfbEncrypt_scrubbed :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.cfbEncrypt (Spec.Seed.cfbEncryptContract X86_64.abi (1560 + 8 * 1 + 16)) 0 :=
  VG.X86_64.Scrub.framedRec_scrubKs (Kf := fun n => Spec.Seed.cfbEncryptContract X86_64.abi n) (c := cfbEncryptCode) (n := 1560) 1 []
    cfbEncrypt_local cfbEncrypt_scrubbed.body cfbEncrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide) (by lit_decide)
    (by unfold Spec.Seed.cfbEncryptContract; (try unfold Spec.Seed.ecbContract); exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cfbEncrypt_spSafe : Impl.Seed.X86_64.Fn.cfbEncrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framedRec_spSafe (scrubKs_spSafe cfbEncrypt_codeSp)

theorem cfbEncryptFinal_codeSp : (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cfbEncryptFinal Impl.Seed.X86_64.Shared.roundCall)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Seed.cfbEncryptFinalApi`'s function as emitted (`Impl.Seed.X86_64.Fn.cfbEncryptFinal`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbEncryptFinal_scrubbed.body :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.cfbEncryptFinal.body (Spec.Seed.cfbEncryptFinalApi.contract X86_64.abi 1560) 0 :=
  verifiedScrubbedSel (api := Spec.Seed.cfbEncryptFinalApi)
    { code := cfbEncryptFinalCode
      stack := 1560
      verified := Proof.Seed.X86_64.cfbEncryptFinal_framed
      spSafe := cfbEncryptFinal_codeSp }
    .sse [(16, 97)] cfbEncryptFinalOut (RScrub.pubOk_nil _) residue.2.2.2.2.2.2.1.choose_spec

/-- `cfbEncryptFinal_scrubbed.body` in a frame with a record. -/
theorem cfbEncryptFinal_local : LocalContract X86_64.abi Spec.Seed.cfbFinalSig fun n => Spec.Seed.cfbEncryptFinalContract X86_64.abi n := by
  unfold Spec.Seed.cfbEncryptFinalContract
  entry_local [Spec.Seed.cfbFinalSig, X86_64.abi, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem cfbEncryptFinal_scrubbed :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.cfbEncryptFinal (Spec.Seed.cfbEncryptFinalContract X86_64.abi (1560 + 8 * 1 + 16)) 0 :=
  VG.X86_64.Scrub.framedRec_scrubKs (Kf := fun n => Spec.Seed.cfbEncryptFinalContract X86_64.abi n) (c := cfbEncryptFinalCode) (n := 1560) 1 []
    cfbEncryptFinal_local cfbEncryptFinal_scrubbed.body cfbEncryptFinal_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide) (by lit_decide)
    (by unfold Spec.Seed.cfbEncryptFinalContract; (try unfold Spec.Seed.ecbContract); exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cfbEncryptFinal_spSafe : Impl.Seed.X86_64.Fn.cfbEncryptFinal.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framedRec_spSafe (scrubKs_spSafe cfbEncryptFinal_codeSp)

theorem cfbDecrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cfbDecrypt Impl.Seed.X86_64.Shared.roundCall)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Seed.cfbDecryptApi`'s function as emitted (`Impl.Seed.X86_64.Fn.cfbDecrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbDecrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.cfbDecrypt.body (Spec.Seed.cfbDecryptApi.contract X86_64.abi 1560) 0 :=
  verifiedScrubbedSel (api := Spec.Seed.cfbDecryptApi)
    { code := cfbDecryptCode
      stack := 1560
      verified := Proof.Seed.X86_64.cfbDecrypt_framed
      spSafe := cfbDecrypt_codeSp }
    .sse [(16, 97)] cfbDecryptOut (RScrub.pubOk_nil _) residue.2.2.2.2.2.2.2.1.choose_spec

/-- `cfbDecrypt_scrubbed.body` in a frame with a record. -/
theorem cfbDecrypt_local : LocalContract X86_64.abi Spec.Seed.cfbSig fun n => Spec.Seed.cfbDecryptContract X86_64.abi n := by
  unfold Spec.Seed.cfbDecryptContract
  entry_local [Spec.Seed.cfbSig, X86_64.abi, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem cfbDecrypt_scrubbed :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.cfbDecrypt (Spec.Seed.cfbDecryptContract X86_64.abi (1560 + 8 * 1 + 16)) 0 :=
  VG.X86_64.Scrub.framedRec_scrubKs (Kf := fun n => Spec.Seed.cfbDecryptContract X86_64.abi n) (c := cfbDecryptCode) (n := 1560) 1 []
    cfbDecrypt_local cfbDecrypt_scrubbed.body cfbDecrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide) (by lit_decide)
    (by unfold Spec.Seed.cfbDecryptContract; (try unfold Spec.Seed.ecbContract); exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cfbDecrypt_spSafe : Impl.Seed.X86_64.Fn.cfbDecrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framedRec_spSafe (scrubKs_spSafe cfbDecrypt_codeSp)

theorem cfbDecryptFinal_codeSp : (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cfbDecryptFinal Impl.Seed.X86_64.Shared.roundCall)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Seed.cfbDecryptFinalApi`'s function as emitted (`Impl.Seed.X86_64.Fn.cfbDecryptFinal`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbDecryptFinal_scrubbed.body :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.cfbDecryptFinal.body (Spec.Seed.cfbDecryptFinalApi.contract X86_64.abi 1560) 0 :=
  verifiedScrubbedSel (api := Spec.Seed.cfbDecryptFinalApi)
    { code := cfbDecryptFinalCode
      stack := 1560
      verified := Proof.Seed.X86_64.cfbDecryptFinal_framed
      spSafe := cfbDecryptFinal_codeSp }
    .sse [(16, 97)] cfbDecryptFinalOut (RScrub.pubOk_nil _) residue.2.2.2.2.2.2.2.2.1.choose_spec

/-- `cfbDecryptFinal_scrubbed.body` in a frame with a record. -/
theorem cfbDecryptFinal_local : LocalContract X86_64.abi Spec.Seed.cfbFinalSig fun n => Spec.Seed.cfbDecryptFinalContract X86_64.abi n := by
  unfold Spec.Seed.cfbDecryptFinalContract
  entry_local [Spec.Seed.cfbFinalSig, X86_64.abi, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem cfbDecryptFinal_scrubbed :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.cfbDecryptFinal (Spec.Seed.cfbDecryptFinalContract X86_64.abi (1560 + 8 * 1 + 16)) 0 :=
  VG.X86_64.Scrub.framedRec_scrubKs (Kf := fun n => Spec.Seed.cfbDecryptFinalContract X86_64.abi n) (c := cfbDecryptFinalCode) (n := 1560) 1 []
    cfbDecryptFinal_local cfbDecryptFinal_scrubbed.body cfbDecryptFinal_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide) (by lit_decide)
    (by unfold Spec.Seed.cfbDecryptFinalContract; (try unfold Spec.Seed.ecbContract); exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cfbDecryptFinal_spSafe : Impl.Seed.X86_64.Fn.cfbDecryptFinal.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framedRec_spSafe (scrubKs_spSafe cfbDecryptFinal_codeSp)

theorem ofb_codeSp : (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.ofb Impl.Seed.X86_64.Shared.roundCall)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Seed.ofbApi`'s function as emitted (`Impl.Seed.X86_64.Fn.ofb`) meets its contract in
constant time and returns without secret residue. -/
theorem ofb_scrubbed.body :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.ofb.body (Spec.Seed.ofbApi.contract X86_64.abi 1560) 0 :=
  verifiedScrubbedSel (api := Spec.Seed.ofbApi)
    { code := ofbCode
      stack := 1560
      verified := Proof.Seed.X86_64.ofb_framed
      spSafe := ofb_codeSp }
    .sse [(16, 97)] ofbOut (RScrub.pubOk_nil _) residue.2.2.2.2.2.2.2.2.2.1.choose_spec

/-- `ofb_scrubbed.body` in a frame with a record. -/
theorem ofb_local : LocalContract X86_64.abi Spec.Seed.ofbSig fun n => Spec.Seed.ofbContract X86_64.abi n := by
  unfold Spec.Seed.ofbContract
  entry_local [Spec.Seed.ofbSig, X86_64.abi, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem ofb_scrubbed :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.ofb (Spec.Seed.ofbContract X86_64.abi (1560 + 8 * 1 + 16)) 0 :=
  VG.X86_64.Scrub.framedRec_scrubKs (Kf := fun n => Spec.Seed.ofbContract X86_64.abi n) (c := ofbCode) (n := 1560) 1 []
    ofb_local ofb_scrubbed.body ofb_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide) (by lit_decide)
    (by unfold Spec.Seed.ofbContract; (try unfold Spec.Seed.ecbContract); exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem ofb_spSafe : Impl.Seed.X86_64.Fn.ofb.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framedRec_spSafe (scrubKs_spSafe ofb_codeSp)

theorem ofbFinal_codeSp : (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.ofbFinal Impl.Seed.X86_64.Shared.roundCall)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Seed.ofbFinalApi`'s function as emitted (`Impl.Seed.X86_64.Fn.ofbFinal`) meets its contract in
constant time and returns without secret residue. -/
theorem ofbFinal_scrubbed.body :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.ofbFinal.body (Spec.Seed.ofbFinalApi.contract X86_64.abi 1560) 0 :=
  verifiedScrubbedSel (api := Spec.Seed.ofbFinalApi)
    { code := ofbFinalCode
      stack := 1560
      verified := Proof.Seed.X86_64.ofbFinal_framed
      spSafe := ofbFinal_codeSp }
    .sse [(16, 97)] ofbFinalOut (RScrub.pubOk_nil _) residue.2.2.2.2.2.2.2.2.2.2.choose_spec

/-- `ofbFinal_scrubbed.body` in a frame with a record. -/
theorem ofbFinal_local : LocalContract X86_64.abi Spec.Seed.ofbFinalSig fun n => Spec.Seed.ofbFinalContract X86_64.abi n := by
  unfold Spec.Seed.ofbFinalContract
  entry_local [Spec.Seed.ofbFinalSig, X86_64.abi, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem ofbFinal_scrubbed :
    VerifiedScrubbed target Impl.Seed.X86_64.Fn.ofbFinal (Spec.Seed.ofbFinalContract X86_64.abi (1560 + 8 * 1 + 16)) 0 :=
  VG.X86_64.Scrub.framedRec_scrubKs (Kf := fun n => Spec.Seed.ofbFinalContract X86_64.abi n) (c := ofbFinalCode) (n := 1560) 1 []
    ofbFinal_local ofbFinal_scrubbed.body ofbFinal_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide) (by lit_decide)
    (by unfold Spec.Seed.ofbFinalContract; (try unfold Spec.Seed.ecbContract); exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem ofbFinal_spSafe : Impl.Seed.X86_64.Fn.ofbFinal.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framedRec_spSafe (scrubKs_spSafe ofbFinal_codeSp)
end VG.Proof.Seed.X86_64.Scrub
