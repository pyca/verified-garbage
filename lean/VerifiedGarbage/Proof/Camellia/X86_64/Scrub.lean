module

import VerifiedGarbage.Proof.Modes.X86_64.KeepIv
public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Impl.Camellia.X86_64.FbFinal
public import VerifiedGarbage.Impl.Camellia.X86_64.Fn
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Proof.Camellia.CfbFinalScratch
public import VerifiedGarbage.Proof.Camellia.Scratch
public import VerifiedGarbage.Proof.Camellia.X86_64.CbcVerified
public import VerifiedGarbage.Proof.Camellia.X86_64.CtrFinal
public import VerifiedGarbage.Proof.Camellia.X86_64.CtrVerified
public import VerifiedGarbage.Proof.Camellia.X86_64.Ecb
public import VerifiedGarbage.Proof.Camellia.X86_64.FbVerified
public import VerifiedGarbage.Proof.Camellia.X86_64.KeyVerified
public import VerifiedGarbage.Proof.Camellia.X86_64.SharedLit
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSel
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelAll
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.Framework.X86_64.TaintMono
public import VerifiedGarbage.Proof.Modes.FbFinal
public import VerifiedGarbage.Spec.Camellia.Cbc
public import VerifiedGarbage.Spec.Camellia.Cfb
public import VerifiedGarbage.Spec.Camellia.CfbFinal
public import VerifiedGarbage.Spec.Camellia.Contract
public import VerifiedGarbage.Spec.Camellia.Ctr
public import VerifiedGarbage.Spec.Camellia.CtrFinal
public import VerifiedGarbage.Spec.Camellia.Ofb
public import VerifiedGarbage.Spec.Camellia.OfbFinal
import VerifiedGarbage.Proof.Camellia.CbcScratch
import VerifiedGarbage.Proof.Camellia.FbScratch
import VerifiedGarbage.Proof.Camellia.ScrubLocal
import VerifiedGarbage.Proof.Camellia.X86_64.FbFinalLit
import VerifiedGarbage.Proof.Camellia.X86_64.Lit
import VerifiedGarbage.Proof.Camellia.X86_64.ModeCore
import VerifiedGarbage.Proof.Camellia.X86_64.ModesLit
import VerifiedGarbage.Proof.Camellia.X86_64.PairSum
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.CallRecut
import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
import VerifiedGarbage.Proof.Modes.X86_64.FbFinal
import VerifiedGarbage.Proof.Framework.Family
meta import VerifiedGarbage.Impl.Camellia.X86_64.FbFinal
meta import VerifiedGarbage.Impl.StackScratch.X86_64
meta import VerifiedGarbage.Proof.Camellia.CbcScratch
meta import VerifiedGarbage.Proof.Camellia.CfbFinalScratch
meta import VerifiedGarbage.Proof.Camellia.FbScratch
meta import VerifiedGarbage.Proof.Camellia.Scratch
meta import VerifiedGarbage.Proof.Camellia.ScrubLocal
meta import VerifiedGarbage.Proof.Camellia.X86_64.CbcVerified
meta import VerifiedGarbage.Proof.Camellia.X86_64.CtrFinal
meta import VerifiedGarbage.Proof.Camellia.X86_64.CtrVerified
meta import VerifiedGarbage.Proof.Camellia.X86_64.Ecb
meta import VerifiedGarbage.Proof.Camellia.X86_64.FbFinalLit
meta import VerifiedGarbage.Proof.Camellia.X86_64.FbVerified
meta import VerifiedGarbage.Proof.Camellia.X86_64.KeyVerified
meta import VerifiedGarbage.Proof.Camellia.X86_64.Lit
meta import VerifiedGarbage.Proof.Camellia.X86_64.ModeCore
meta import VerifiedGarbage.Proof.Camellia.X86_64.ModesLit
meta import VerifiedGarbage.Proof.Camellia.X86_64.PairSum
meta import VerifiedGarbage.Proof.Camellia.X86_64.SharedLit
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.Scratch
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.X86_64.Scrub
meta import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintMono
meta import VerifiedGarbage.Proof.Modes.FbFinal
meta import VerifiedGarbage.Proof.Modes.X86_64.FbFinal
meta import VerifiedGarbage.Spec.Camellia.Cbc
meta import VerifiedGarbage.Spec.Camellia.Cfb
meta import VerifiedGarbage.Spec.Camellia.CfbFinal
meta import VerifiedGarbage.Spec.Camellia.Contract
meta import VerifiedGarbage.Spec.Camellia.Ctr
meta import VerifiedGarbage.Spec.Camellia.CtrFinal
meta import VerifiedGarbage.Spec.Camellia.Ofb
meta import VerifiedGarbage.Spec.Camellia.OfbFinal
public meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelAll

/-!
# Camellia-CFB128 and Camellia-OFB of a message's last piece on x86-64 meet their contracts

`cfbEncryptFinal_wp`, `cfbDecryptFinal_wp`, `ofbFinal_wp`: the modes' CFB and
OFB over a message's last piece (`Proof.Modes.X86_64.fbFinal_wp`) over
Camellia's core, with the specification's results
(`Proof.Modes.cfbEncFinal_of_bytes`, …, `Proof.Modes.ofbFinal_of_bytes`).
`cfbEncryptFinal_verified`, …: each is correct and constant time, by the taint
analysis, as the whole-block functions are (`FbVerified.lean`);
`cfbEncryptFinal_framed`, … run them with their working space on the stack,
zeroed on return, and give the specification's contracts on every key whose
subkeys are at `schedule` (`Proof.Camellia.cfbEncryptFinal_of_sk`, …).
-/

@[expose] public section

namespace VG.Proof.Camellia.X86_64

open VG VG.X86_64 VG.Impl.Camellia.X86_64

/-- The data's length, in bytes. -/
abbrev finalLen (s : State) : Nat := (s.gpr .r8).toNat

/-- What the modes' OFB and CFB over a message's last piece give, for a mode
`mo`: each byte of the data that of `fbOut` of its block, and the IV
`fbNextF`, keeping the callee-saved registers. -/
theorem fbFinal_wp' (mo : Impl.Modes.FbMode) {s₀ : State} (hp : fbPre finalLen s₀) :
    WP isa ((dirCore .encrypt).fbFinal mo ⟨.rdx, .rcx, .r8, .r9⟩) s₀ fun s' => gprPreserved s₀ s' ∧
      (∀ i < finalLen s₀, s'.mem (s₀.gpr .rcx + BitVec.ofNat 64 i) =
        (Modes.fbOut mo 16 (ciphOf s₀) s₀.mem (s₀.gpr .rcx) (ivOf s₀) (i / 16)).getD (i % 16) 0) ∧
      Spec.Aes.bytesAt s'.mem (s₀.gpr .rdx) 16 =
        Modes.fbNextF mo 16 (ciphOf s₀) s₀.mem (s₀.gpr .rcx) (ivOf s₀) (finalLen s₀) := by
  obtain ⟨hrd, hwr, dKV, dKD, dKS, dVD, dVS, dDS, dRV, dRD, dRS, dTV, dTD, dTS, hst, fitK, fitV, fitD, fitB, hR⟩ :=
    hp
  have hwS : (⟨s₀.gpr .r9, 8 * 409⟩ : Region) ∈ s₀.wr := by rw [hwr]; simp
  refine WP.mono (Proof.Modes.X86_64.fbFinal_wp ((dirCoreSpec .encrypt).toBlock rfl) mo (r := ⟨.rdx, .rcx, .r8, .r9⟩)
    ⟨by decide, by decide, by decide⟩ (by decide)
    (B := s₀.gpr .r9) (P := s₀.gpr .rdx) (D := s₀.gpr .rcx) (len := finalLen s₀)
    (k := ((s₀.gpr .rsi).toNat, schedWords s₀.mem (s₀.gpr .rdi) (s₀.gpr .rsi).toNat))
    rfl rfl rfl rfl ⟨hwS, fitB⟩
    (by rw [hwr]; simp) (by rw [hwr]; simp) dVS dDS dVD fitD
    ⟨s₀.gpr .rdi, rfl, by apply BitVec.eq_of_toNat_eq; simp, hR, rfl, by rw [hrd]; simp, fitK,
      fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact dKS, hst, fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact dTS⟩
    ⟨Modes.X86_64.keepsIv_of_ivSafe (by lit_decide), Modes.X86_64.keepsIv_of_ivSafe (by lit_decide)⟩
    (hstk := .inr ⟨hst, fun w hw => by
      rw [hwr] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact dTV
      · exact dTD
      · exact dTS⟩))
    fun s' ⟨hcs, hdata, hiv, hf, _, _⟩ =>
    ⟨⟨hcs, ?_⟩, by rw [encCipher_eq] at hdata hiv; exact ⟨hdata, hiv⟩⟩
  rw [stkList_dirCore] at hf
  refine hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact dRS
  · exact dRD
  · exact dRV
  · exact VG.Offset.base_disjoint_below _ (by decide)

theorem cipher_length (s : State) (x : List Byte) : (ciphOf s x).length = 16 := by
  have := ((dirCoreSpec .encrypt).toBlock rfl).cipher_len ((s.gpr .rsi).toNat, schedWords s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) x
  rw [encCipher_eq] at this
  exact this

/-- The final encryption's contract on x86-64: the data `len = r8` bytes
long, and the data and the IV as `Spec.Cfb.EncryptFinal` says. -/
def cfbEncFinalX86_64 : Contract isa where
  pre := fbPre finalLen
  post s s' := Spec.Cfb.EncryptFinal (ciphOf s) 16 s.mem s'.mem (s.gpr .rdx) (s.gpr .rcx) (finalLen s)
  pub := fbPub

/-- The final decryption's contract on x86-64. -/
def cfbDecFinalX86_64 : Contract isa where
  pre := fbPre finalLen
  post s s' := Spec.Cfb.DecryptFinal (ciphOf s) 16 s.mem s'.mem (s.gpr .rdx) (s.gpr .rcx) (finalLen s)
  pub := fbPub

theorem cfbEncryptFinal_wp {s₀ : State} (hp : cfbEncFinalX86_64.pre s₀) :
    WP isa cfbEncryptFinal s₀ fun s' => gprPreserved s₀ s' ∧ cfbEncFinalX86_64.post s₀ s' :=
  WP.mono (fbFinal_wp' .cfbEnc hp) fun s' ⟨hg, hd, hv⟩ => by
    obtain ⟨h1, h2⟩ := Modes.cfbEncFinal_of_bytes (by decide) (cipher_length s₀) hd
    exact ⟨hg, h1, hv.trans h2⟩

theorem cfbDecryptFinal_wp {s₀ : State} (hp : cfbDecFinalX86_64.pre s₀) :
    WP isa cfbDecryptFinal s₀ fun s' => gprPreserved s₀ s' ∧ cfbDecFinalX86_64.post s₀ s' :=
  WP.mono (fbFinal_wp' .cfbDec hp) fun s' ⟨hg, hd, hv⟩ => by
    obtain ⟨h1, h2⟩ := Modes.cfbDecFinal_of_bytes (by decide) (cipher_length s₀) hd
    exact ⟨hg, h1, hv.trans h2⟩

/-! ## Verified -/

theorem finalLen_congr : ∀ s t : State, s.gpr .r8 = t.gpr .r8 → finalLen s = finalLen t := fun _ _ h => by
  simp only [finalLen, h]

/-- A state satisfying the precondition (one byte). -/
def finalSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 18 | .rdx => 0x2000 | .rcx => 0x3000 | .r8 => 1 | .r9 => 0x4000
    | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 272⟩]
  wr := [⟨0x2000, 16⟩, ⟨0x3000, 1⟩, ⟨0x4000, 8 * 409⟩]

/-- A state satisfying the precondition of the contracts on the stack. -/
def finalFrameSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 18 | .rdx => 0x2000 | .rcx => 0x3000 | .r8 => 1 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 272⟩]
  wr := [⟨0x2000, 16⟩, ⟨0x3000, 1⟩]

theorem cfbEncryptFinal_ct : ConstantTime isa cfbEncFinalX86_64.pre cfbEncFinalX86_64.pub cfbEncryptFinal :=
  VG.Taint.constantTime (A := taint) fbTaint (fbTaint_agree finalLen_congr) (by taint_decide)

theorem cfbEncryptFinal_verified :
    Verified X86_64.target cfbEncryptFinal (Proof.Camellia.cfbEncFinalScratchContract X86_64.abi 409 8) :=
  Verified.of_correct (k := cfbEncFinalX86_64) (fun s hs => by
      obtain ⟨t, s', he, hg, hpost⟩ := cfbEncryptFinal_wp hs
      exact ⟨t, s', he, abiPreserved_of_exec (c := cfbEncryptFinal) (by lit_decide) he hg, hpost⟩)
    cfbEncryptFinal_ct (by
    sig_implies [Proof.Camellia.cfbEncFinalScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Curry.app, Spec.Camellia.cfbFinalSig, Spec.Camellia.cfbFinalPre, Proof.Camellia.cfbEncryptFinalPostSk, cfbEncFinalX86_64, fbPre,
      fbPub, X86_64.abi, X86_64.argRegs, slots, tailSlot, endSlot, keySlot] [finalSat] using finalSat)

theorem cfbEncryptFinalFrameSat_pre : ∃ s, (Proof.Camellia.cfbEncryptFinalContractSk X86_64.abi 3296).pre s := by
  implies_sat [Proof.Camellia.cfbEncryptFinalContractSk, Spec.Camellia.cfbFinalSig, Spec.Camellia.cfbFinalPre,
    Proof.Camellia.cfbEncryptFinalPostSk, X86_64.abi, X86_64.argRegs] [finalFrameSat] using finalFrameSat

/-- `cfbEncryptFinalFrameSat_pre` with the 16 bytes of a frame record. -/
theorem cfbEncryptFinalFrameSat_pre16 : ∃ s, (Proof.Camellia.cfbEncryptFinalContractSk X86_64.abi (3296 + 16)).pre s := by
  implies_sat [Proof.Camellia.cfbEncryptFinalContractSk, Spec.Camellia.cfbFinalSig, Spec.Camellia.cfbFinalPre,
    Proof.Camellia.cfbEncryptFinalPostSk, X86_64.abi, X86_64.argRegs] [finalFrameSat] using finalFrameSat

/-- The final CFB128 encryption with its working space on the stack. -/
theorem cfbEncryptFinal_framed :
    Verified X86_64.target (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Shared.cfbEncryptFinal Shared.callAs))
      (Spec.Camellia.cfbEncryptFinalContract X86_64.abi 3296) :=
  Proof.Camellia.cfbEncryptFinal_of_sk <|
  X86_64.Verified.stackScratchRecut (sig := Spec.Camellia.cfbFinalSig) (nm := "scratch") (e := .u64)
    (n := 409) (pre := Spec.Camellia.cfbFinalPre X86_64.abi.ptrBits)
    (post := Proof.Camellia.cfbEncryptFinalPostSk X86_64.abi.ptrBits) (wa := true) (stack := 8)
    (bytes := 3280) (old := Shared.cfbEncryptFinal Shared.inline) (d := 1)
    (by lit_decide) (by lit_decide) Shared.cfbEncryptFinal_inlineAll (Verified.of_merge Shared.cfbEncryptFinal_merge cfbEncryptFinal_verified)
    (by decide) (by decide) (by decide) (by decide) (Code.all_of_spTest (by lit_decide))
    (by lit_decide) (Proof.Camellia.cfbEncryptFinalPostOut_local _) cfbEncryptFinalFrameSat_pre

theorem cfbDecryptFinal_ct : ConstantTime isa cfbDecFinalX86_64.pre cfbDecFinalX86_64.pub cfbDecryptFinal :=
  VG.Taint.constantTime (A := taint) fbTaint (fbTaint_agree finalLen_congr) (by taint_decide)

theorem cfbDecryptFinal_verified :
    Verified X86_64.target cfbDecryptFinal (Proof.Camellia.cfbDecFinalScratchContract X86_64.abi 409 8) :=
  Verified.of_correct (k := cfbDecFinalX86_64) (fun s hs => by
      obtain ⟨t, s', he, hg, hpost⟩ := cfbDecryptFinal_wp hs
      exact ⟨t, s', he, abiPreserved_of_exec (c := cfbDecryptFinal) (by lit_decide) he hg, hpost⟩)
    cfbDecryptFinal_ct (by
    sig_implies [Proof.Camellia.cfbDecFinalScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Curry.app, Spec.Camellia.cfbFinalSig, Spec.Camellia.cfbFinalPre, Proof.Camellia.cfbDecryptFinalPostSk, cfbDecFinalX86_64, fbPre,
      fbPub, X86_64.abi, X86_64.argRegs, slots, tailSlot, endSlot, keySlot] [finalSat] using finalSat)

theorem cfbDecryptFinalFrameSat_pre : ∃ s, (Proof.Camellia.cfbDecryptFinalContractSk X86_64.abi 3296).pre s := by
  implies_sat [Proof.Camellia.cfbDecryptFinalContractSk, Spec.Camellia.cfbFinalSig, Spec.Camellia.cfbFinalPre,
    Proof.Camellia.cfbDecryptFinalPostSk, X86_64.abi, X86_64.argRegs] [finalFrameSat] using finalFrameSat

/-- `cfbDecryptFinalFrameSat_pre` with the 16 bytes of a frame record. -/
theorem cfbDecryptFinalFrameSat_pre16 : ∃ s, (Proof.Camellia.cfbDecryptFinalContractSk X86_64.abi (3296 + 16)).pre s := by
  implies_sat [Proof.Camellia.cfbDecryptFinalContractSk, Spec.Camellia.cfbFinalSig, Spec.Camellia.cfbFinalPre,
    Proof.Camellia.cfbDecryptFinalPostSk, X86_64.abi, X86_64.argRegs] [finalFrameSat] using finalFrameSat

/-- The final CFB128 decryption with its working space on the stack. -/
theorem cfbDecryptFinal_framed :
    Verified X86_64.target (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Shared.cfbDecryptFinal Shared.callAs))
      (Spec.Camellia.cfbDecryptFinalContract X86_64.abi 3296) :=
  Proof.Camellia.cfbDecryptFinal_of_sk <|
  X86_64.Verified.stackScratchRecut (sig := Spec.Camellia.cfbFinalSig) (nm := "scratch") (e := .u64)
    (n := 409) (pre := Spec.Camellia.cfbFinalPre X86_64.abi.ptrBits)
    (post := Proof.Camellia.cfbDecryptFinalPostSk X86_64.abi.ptrBits) (wa := true) (stack := 8)
    (bytes := 3280) (old := Shared.cfbDecryptFinal Shared.inline) (d := 1)
    (by lit_decide) (by lit_decide) Shared.cfbDecryptFinal_inlineAll (Verified.of_merge Shared.cfbDecryptFinal_merge cfbDecryptFinal_verified)
    (by decide) (by decide) (by decide) (by decide) (Code.all_of_spTest (by lit_decide))
    (by lit_decide) (Proof.Camellia.cfbDecryptFinalPostOut_local _) cfbDecryptFinalFrameSat_pre

/-! ## OFB of a message's last piece -/

/-- The final OFB function's contract on x86-64: the data `len = r8` bytes
long, and the data and the IV as `Spec.Ofb.CryptFinal` says. -/
def ofbFinalX86_64 : Contract isa where
  pre := fbPre finalLen
  post s s' := Spec.Ofb.CryptFinal (ciphOf s) 16 s.mem s'.mem (s.gpr .rdx) (s.gpr .rcx) (finalLen s)
  pub := fbPub

theorem ofbFinal_wp {s₀ : State} (hp : ofbFinalX86_64.pre s₀) :
    WP isa ofbFinal s₀ fun s' => gprPreserved s₀ s' ∧ ofbFinalX86_64.post s₀ s' :=
  WP.mono (fbFinal_wp' .ofb hp) fun s' ⟨hg, hd, hv⟩ => by
    obtain ⟨h1, h2⟩ := Modes.ofbFinal_of_bytes (by decide) (cipher_length s₀) hd
    exact ⟨hg, h1, hv.trans h2⟩

theorem ofbFinal_ct : ConstantTime isa ofbFinalX86_64.pre ofbFinalX86_64.pub ofbFinal :=
  VG.Taint.constantTime (A := taint) fbTaint (fbTaint_agree finalLen_congr) (by taint_decide)

theorem ofbFinal_verified :
    Verified X86_64.target ofbFinal (Proof.Camellia.ofbFinalScratchContract X86_64.abi 409 8) :=
  Verified.of_correct (k := ofbFinalX86_64) (fun s hs => by
      obtain ⟨t, s', he, hg, hpost⟩ := ofbFinal_wp hs
      exact ⟨t, s', he, abiPreserved_of_exec (c := ofbFinal) (by lit_decide) he hg, hpost⟩)
    ofbFinal_ct (by
    sig_implies [Proof.Camellia.ofbFinalScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Curry.app, Spec.Camellia.ofbFinalSig, Spec.Camellia.ofbFinalPre, Proof.Camellia.ofbFinalPostSk, ofbFinalX86_64, fbPre,
      fbPub, X86_64.abi, X86_64.argRegs, slots, tailSlot, endSlot, keySlot] [finalSat] using finalSat)

theorem ofbFinalFrameSat_pre : ∃ s, (Proof.Camellia.ofbFinalContractSk X86_64.abi 3296).pre s := by
  implies_sat [Proof.Camellia.ofbFinalContractSk, Spec.Camellia.ofbFinalSig, Spec.Camellia.ofbFinalPre,
    Proof.Camellia.ofbFinalPostSk, X86_64.abi, X86_64.argRegs] [finalFrameSat] using finalFrameSat

/-- `ofbFinalFrameSat_pre` with the 16 bytes of a frame record. -/
theorem ofbFinalFrameSat_pre16 : ∃ s, (Proof.Camellia.ofbFinalContractSk X86_64.abi (3296 + 16)).pre s := by
  implies_sat [Proof.Camellia.ofbFinalContractSk, Spec.Camellia.ofbFinalSig, Spec.Camellia.ofbFinalPre,
    Proof.Camellia.ofbFinalPostSk, X86_64.abi, X86_64.argRegs] [finalFrameSat] using finalFrameSat

/-- The final OFB function with its working space on the stack. -/
theorem ofbFinal_framed :
    Verified X86_64.target (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Shared.ofbFinal Shared.callAs))
      (Spec.Camellia.ofbFinalContract X86_64.abi 3296) :=
  Proof.Camellia.ofbFinal_of_sk <|
  X86_64.Verified.stackScratchRecut (sig := Spec.Camellia.ofbFinalSig) (nm := "scratch") (e := .u64)
    (n := 409) (pre := Spec.Camellia.ofbFinalPre X86_64.abi.ptrBits)
    (post := Proof.Camellia.ofbFinalPostSk X86_64.abi.ptrBits) (wa := true) (stack := 8)
    (bytes := 3280) (old := Shared.ofbFinal Shared.inline) (d := 1)
    (by lit_decide) (by lit_decide) Shared.ofbFinal_inlineAll (Verified.of_merge Shared.ofbFinal_merge ofbFinal_verified)
    (by decide) (by decide) (by decide) (by decide) (Code.all_of_spTest (by lit_decide))
    (by lit_decide) (Proof.Camellia.ofbFinalPostOut_local _) ofbFinalFrameSat_pre

/-- The key schedule as emitted, calling its parts (`Shared.expandKey Shared.callAs`), with its
working space on the stack: inlined, it is the code proven but for how it is cut into blocks
(`Shared.expandKey_inlineAll`, `Shared.expandKey_merge`), and the calls take the 8 bytes of
their return address below the frame. -/
theorem expandKey_framed :
    Verified X86_64.target
      (Impl.StackScratch.X86_64.withStackScratch 3216 .rcx (Shared.expandKey Shared.callAs))
      (Spec.Camellia.expandKeyContract X86_64.abi 3224) :=
  X86_64.Verified.stackScratchRecut (sig := Spec.Camellia.expandKeySig) (nm := "scratch") (e := .u64)
    (n := 401) (pre := Spec.Camellia.expandKeyPre X86_64.abi.ptrBits)
    (post := Spec.Camellia.expandKeyPost X86_64.abi.ptrBits) (wa := false) (stack := 0)
    (bytes := 3216) (old := Shared.expandKey Shared.inline) (d := 0)
    (by lit_decide) (by lit_decide) Shared.expandKey_inlineAll
    (by rw [← Proof.Camellia.expandKeyScratchContract_eq]
        exact Verified.of_merge Shared.expandKey_merge expandKey_verified)
    (by decide) (by decide) (by decide) (by decide) (Code.all_of_spTest (by lit_decide))
    (by lit_decide) (Proof.Camellia.expandKeyPostOut_local _) expandKeyFrameSat_pre

end VG.Proof.Camellia.X86_64

end

/-!
# Camellia ECB on x86-64 meets its contracts

`ecb_verified`: `ecb dir` is correct (`ecb_wp`) and constant time, by the
taint analysis: the pointers, `rounds`, `n` and the stack pointer are
public, and so is everything the code computes from them, which it keeps
in registers or, while `crypt8` runs, in public slots of the scratch
buffer (the data pointer, the blocks left and the postwhitening's address).
`ecb_framed` runs it with its working space on the stack, zeroed on return:
3216 bytes, the 401 words of the scratch buffer and 8 more.
-/

@[expose] public section

namespace VG.Proof.Camellia.X86_64

open VG VG.X86_64 VG.Impl.Camellia.X86_64

def ecbTaint : X86_64.Taint.T :=
  { regs := .ofList [.rdi, .rsi, .rdx, .rcx, .r8, .rsp], flags := false,
    lens := [0, 8 * slots], bases := [(.r8, 1, 0)] }

theorem ecbTaint_wf (dir : Dir) (s : State) (hs : (ecbX86_64 dir).pre s) : Taint.Wf ecbTaint s := by
  obtain ⟨_, hwr, _, _, dDS, _, _, _, _, fitB, _⟩ := hs
  refine ⟨fun _ => ?_, ?_⟩
  · rw [hwr]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Forall₂.cons (by change 0 ≤ 16 * (s.gpr .rcx).toNat; omega_using [])
        (List.Forall₂.cons (by change 8 * slots ≤ 8 * slots; omega_using []) List.Forall₂.nil)
    · exact List.Pairwise.cons
        (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact dDS)
        (List.Pairwise.cons (by simp) List.Pairwise.nil)
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · change 16 * (s.gpr .rcx).toNat ≤ 2 ^ 64
        have := (s.gpr .rdx).isLt; omega_arith
      · change 8 * slots ≤ 2 ^ 64; omega_using [fitB]
  · intro p hp
    simp only [ecbTaint, List.mem_singleton] at hp
    subst p
    unfold Taint.region
    rw [hwr]
    change s.gpr .r8 = s.gpr .r8 + (0 : BitVec 64)
    exact (BitVec.add_zero _).symm

theorem ecbTaint_agree (dir : Dir) (s t : State) (hs : (ecbX86_64 dir).pre s) (ht : (ecbX86_64 dir).pre t)
    (hp : (ecbX86_64 dir).pub s t) : X86_64.Taint.Agree ecbTaint s t := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  refine ⟨?_, ?_, ecbTaint_wf dir s hs, ecbTaint_wf dir t ht, ?_, ?_, ?_, X86_64.Taint.noXr, X86_64.Taint.noKr⟩
  · constructor
    · intro r hr
      simp only [ecbTaint, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [p1, p2, p3, p4, p5, p6]
    · intro h
      change false = true at h
      contradiction
  · intro _
    rw [hs.2.1, ht.2.1, p3, p4, p5]
  · intro slot hslot
    change slot ∈ ([] : List (Nat × Nat × Nat)) at hslot
    exact False.elim (List.not_mem_nil hslot)
  · intro slot hslot
    change slot ∈ ([] : List (Nat × Nat × Nat)) at hslot
    exact False.elim (List.not_mem_nil hslot)
  · intro r hr
    simp only [ecbTaint, RegSet.not_mem_empty] at hr

theorem ecb_taint (dir : Dir) : ∃ h, (taintS.check ecbTaint (ecb dir) h).isSome = true := by
  cases dir
  · taint_decide_sum [pairSum]
  · taint_decide_sum [pairSum]

theorem ecb_ct (dir : Dir) : ConstantTime isa (ecbX86_64 dir).pre (ecbX86_64 dir).pub (ecb dir) :=
  let ⟨_, h⟩ := ecb_taint dir
  VG.Taint.constantTime (A := taintS) ecbTaint (ecbTaint_agree dir) h

theorem ecb_correct (dir : Dir) (s : State) (hs : (ecbX86_64 dir).pre s) :
    ∃ t s', Exec isa (ecb dir) s t s' ∧ abiPreserved s s' ∧ (ecbX86_64 dir).post s s' := by
  obtain ⟨t, s', he, hg, hpost⟩ := ecb_wp dir hs
  refine ⟨t, s', he, abiPreserved_of_exec (c := ecb dir) ?_ he hg, hpost⟩
  family_decide (cases dir) => lit_decide

/-- A state satisfying the precondition (one block, 18 rounds). -/
def ecbSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 18 | .rdx => 0x3000 | .rcx => 1 | .r8 => 0x4000
    | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 272⟩]
  wr := [⟨0x3000, 16⟩, ⟨0x4000, 8 * 401⟩]

theorem ecb_verified (dir : Dir) :
    Verified X86_64.target (ecb dir) (Proof.Camellia.ecbScratchContract X86_64.abi (specDir dir) slots) :=
  Verified.of_correct (ecb_correct dir) (ecb_ct dir) (by
    cases dir <;>
    sig_implies [Proof.Camellia.ecbScratchContract, Proof.Camellia.ecbScratchSig, Spec.Camellia.ecbSig,
      Spec.Camellia.ecbPre, Proof.Camellia.ecbPostSk, ecbX86_64, specDir, X86_64.abi, X86_64.argRegs, slots,
      tailSlot, endSlot, keySlot] [ecbSat] using ecbSat)

/-- A state satisfying the ECB functions' precondition: the schedule at
`0x1000`, one block at `0x3000`, 18 rounds. -/
def ecbFrameSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 18 | .rdx => 0x3000 | .rcx => 1 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 272⟩]
  wr := [⟨0x3000, 16⟩]

theorem ecbFrameSat_pre (d : Spec.Camellia.Direction) :
    ∃ s, (Proof.Camellia.ecbContractSk X86_64.abi d 3232).pre s := by
  implies_sat [Proof.Camellia.ecbContractSk, Spec.Camellia.ecbSig, Spec.Camellia.ecbPre,
    Proof.Camellia.ecbPostSk, X86_64.abi, X86_64.argRegs] [ecbFrameSat] using ecbFrameSat

/-- `ecbFrameSat_pre` with the 16 bytes of a frame record. -/
theorem ecbFrameSat_pre16 (d : Spec.Camellia.Direction) :
    ∃ s, (Proof.Camellia.ecbContractSk X86_64.abi d (3232 + 16)).pre s := by
  implies_sat [Proof.Camellia.ecbContractSk, Spec.Camellia.ecbSig, Spec.Camellia.ecbPre,
    Proof.Camellia.ecbPostSk, X86_64.abi, X86_64.argRegs] [ecbFrameSat] using ecbFrameSat

/-- ECB in the direction `dir`, with its working space on the stack. -/
theorem ecb_framed (dir : Dir) :
    Verified X86_64.target (Impl.StackScratch.X86_64.withStackScratch 3216 .r8 (Shared.ecb Shared.callAs dir))
      (Spec.Camellia.ecbContract X86_64.abi (specDir dir) 3232) :=
  Proof.Camellia.ecb_of_sk <|
  X86_64.Verified.stackScratchRecut (sig := Spec.Camellia.ecbSig) (nm := "scratch") (e := .u64)
    (n := 401) (pre := Spec.Camellia.ecbPre X86_64.abi.ptrBits)
    (post := Proof.Camellia.ecbPostSk (specDir dir) X86_64.abi.ptrBits) (wa := false) (stack := 0)
    (bytes := 3216) (old := Shared.ecb Shared.inline dir) (d := 1)
    (by family_decide (cases dir) => lit_decide) (by family_decide (cases dir) => lit_decide) (Shared.ecb_inlineAll dir)
    (by rw [← Proof.Camellia.ecbScratchContract_eq]; exact Verified.of_merge (Shared.ecb_merge dir) (ecb_verified dir))
    (by decide) (by decide) (by decide) (by decide) (Code.all_of_spTest (by family_decide (cases dir) => lit_decide))
    (by family_decide (cases dir) => lit_decide) (Proof.Camellia.ecbPostOut_local _ _) (ecbFrameSat_pre _)

end VG.Proof.Camellia.X86_64

end

/-!
# Camellia on x86-64, without secret residue

Key expansion and the ECB, CBC, CFB128, OFB and CTR functions, each followed by
`Impl.Scrub.X86_64.scrubAll` (`X86_64.Scrub.verifiedScrubbedAll`), which clears every
caller-saved register and every granule of its stack, the working space
among them. Their postconditions read the
memory on return only within the buffers (`X86_64.Scrub.PostOut`), as the
frames that keep their working space on the stack already show
(`X86_64.Verified.stackScratch`'s `hpost`).

`vg_camellia_ctr_final` calls `vg_camellia_ctr`'s code as the internal
`vg_camellia_ctr_core` (`Impl.Camellia.X86_64.ctrFramed`), without a cleanup of its
own.
-/

@[expose] public section

namespace VG.Proof.Camellia.X86_64.Scrub

open VG.X86_64 VG.X86_64.Scrub VG.Spec.Camellia VG.Proof.Camellia.ScrubLocal

/-! ## Postconditions -/
theorem len_le (x : BitVec 64) (k : Nat) : ((ArgWord.int abi.ptrBits).ofRaw x).toNat * k ≤ x.toNat * k :=
  Nat.le_refl _

theorem len_le1 (x : BitVec 64) : ((ArgWord.int abi.ptrBits).ofRaw x).toNat ≤ x.toNat * Elem.u8.size :=
  Nat.le_of_eq (Nat.mul_one _).symm

theorem expandKeyOut : PostOut (expandKeyContract X86_64.abi 3224) (expandKeySig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Camellia.expandKeyPostOut_local _)

theorem ecbOut (d : Direction) (stack : Nat) : PostOut (ecbContract X86_64.abi d stack) (ecbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, dt, ln], _ =>
      simp only [ecbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → blocksAt m₂ dt _ = _
      intro key hk
      rw [blocksAt_of hb.2 (len_le ln 16)]
      exact h key hk

theorem cbcEncryptOut (stack : Nat) :
    PostOut (cbcEncryptChainedContract X86_64.abi stack) (cbcChainedSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [cbcChainedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [cbcBlocksAt_of hb.2.2 (len_le ln 16), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cbcDecryptOut (stack : Nat) :
    PostOut (cbcDecryptChainedContract X86_64.abi stack) (cbcChainedSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [cbcChainedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [cbcBlocksAt_of hb.2.2 (len_le ln 16), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbEncryptOut (stack : Nat) : PostOut (cfbEncryptContract X86_64.abi stack) (cfbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [cfbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [cbcBlocksAt_of hb.2.2 (len_le ln 16), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbDecryptOut (stack : Nat) : PostOut (cfbDecryptContract X86_64.abi stack) (cfbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [cfbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [cbcBlocksAt_of hb.2.2 (len_le ln 16), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ofbOut (stack : Nat) : PostOut (ofbContract X86_64.abi stack) (ofbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [ofbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [cbcBlocksAt_of hb.2.2 (len_le ln 16), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbEncryptFinalOut (stack : Nat) :
    PostOut (cfbEncryptFinalContract X86_64.abi stack) (cfbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [cfbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [aesBytesAt_of hb.2.2 (len_le1 ln), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbDecryptFinalOut (stack : Nat) :
    PostOut (cfbDecryptFinalContract X86_64.abi stack) (cfbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [cfbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [aesBytesAt_of hb.2.2 (len_le1 ln), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ofbFinalOut (stack : Nat) : PostOut (ofbFinalContract X86_64.abi stack) (ofbFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [ofbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [aesBytesAt_of hb.2.2 (len_le1 ln), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ctrOut (stack : Nat) : PostOut (ctrContract X86_64.abi stack) (ctrSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, ct, dt, ln], _ =>
      simp only [ctrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ ct 16 = _
      intro key hk
      rw [cbcBlocksAt_of hb.2.2 (len_le ln 16), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ctrFinalOut (stack : Nat) :
    PostOut (ctrFinalContract X86_64.abi stack) (ctrFinalSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sch, rd, ct, dt, ln], _ =>
      simp only [ctrFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ ct 16 = _
      intro key hk
      rw [aesBytesAt_of hb.2.2 (len_le1 ln), aesBytesAt_of (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

/-! ## The registrations -/

/-- `vg_camellia_expand_key`'s code. -/
abbrev expandKeyCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3216 .rcx
    (Impl.Camellia.X86_64.Shared.expandKey Impl.Camellia.X86_64.Shared.callAs)

/-- `vg_camellia_ecb_encrypt`'s code. -/
abbrev ecbEncryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3216 .r8 (Impl.Camellia.X86_64.Shared.ecb Impl.Camellia.X86_64.Shared.callAs .encrypt)

/-- `vg_camellia_ecb_decrypt`'s code. -/
abbrev ecbDecryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3216 .r8 (Impl.Camellia.X86_64.Shared.ecb Impl.Camellia.X86_64.Shared.callAs .decrypt)

/-- `vg_camellia_cbc_encrypt_chained`'s code. -/
abbrev cbcEncryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cbcEncryptChained Impl.Camellia.X86_64.Shared.callAs)

/-- `vg_camellia_cbc_decrypt_chained`'s code. -/
abbrev cbcDecryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cbcDecryptChained Impl.Camellia.X86_64.Shared.callAs)

/-- `vg_camellia_cfb128_encrypt`'s code. -/
abbrev cfbEncryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cfbEncrypt Impl.Camellia.X86_64.Shared.callAs)

/-- `vg_camellia_cfb128_encrypt_final`'s code. -/
abbrev cfbEncryptFinalCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cfbEncryptFinal Impl.Camellia.X86_64.Shared.callAs)

/-- `vg_camellia_cfb128_decrypt`'s code. -/
abbrev cfbDecryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cfbDecrypt Impl.Camellia.X86_64.Shared.callAs)

/-- `vg_camellia_cfb128_decrypt_final`'s code. -/
abbrev cfbDecryptFinalCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cfbDecryptFinal Impl.Camellia.X86_64.Shared.callAs)

/-- `vg_camellia_ofb`'s code. -/
abbrev ofbCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.ofb Impl.Camellia.X86_64.Shared.callAs)

/-- `vg_camellia_ofb_final`'s code. -/
abbrev ofbFinalCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.ofbFinal Impl.Camellia.X86_64.Shared.callAs)

/-- `vg_camellia_ctr`'s code. -/
abbrev ctrCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.ctr Impl.Camellia.X86_64.Shared.callAs)

/-! ## The functions as emitted -/

theorem expandKey_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3216 .rcx
    (Impl.Camellia.X86_64.Shared.expandKey Impl.Camellia.X86_64.Shared.callAs)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Camellia.expandKeyApi`'s function as emitted (`Impl.Camellia.X86_64.Fn.expandKey`) meets its contract in
constant time and returns without secret residue. -/
theorem expandKey_scrubbed.body :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.expandKey.body (Spec.Camellia.expandKeyApi.contract X86_64.abi 3224) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.expandKeyApi)
    { code := expandKeyCode
      stack := 3224
      verified := Proof.Camellia.X86_64.expandKey_framed
      spSafe := expandKey_codeSp }
    .sse expandKeyOut

/-- `expandKey_scrubbed.body` in a frame with a record. -/
theorem expandKey_scrubbed :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.expandKey (Spec.Camellia.expandKeyApi.contract X86_64.abi 3240) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := expandKeyCode) (n := 3224) expandKey_scrubbed.body expandKeyOut
    expandKey_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact expandKeyFrameSat_pre16)

theorem expandKey_spSafe : Impl.Camellia.X86_64.Fn.expandKey.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe expandKey_codeSp)

theorem ecbEncrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3216 .r8 (Impl.Camellia.X86_64.Shared.ecb Impl.Camellia.X86_64.Shared.callAs .encrypt)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Camellia.ecbEncryptApi`'s function as emitted (`Impl.Camellia.X86_64.Fn.ecbEncrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem ecbEncrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.ecbEncrypt.body (Spec.Camellia.ecbEncryptApi.contract X86_64.abi 3232) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.ecbEncryptApi)
    { code := ecbEncryptCode
      stack := 3232
      verified := Proof.Camellia.X86_64.ecb_framed .encrypt
      spSafe := ecbEncrypt_codeSp }
    .sse (ecbOut .encrypt _)

/-- `ecbEncrypt_scrubbed.body` in a frame with a record. -/
theorem ecbEncrypt_scrubbed :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.ecbEncrypt (Spec.Camellia.ecbEncryptApi.contract X86_64.abi 3248) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := ecbEncryptCode) (n := 3232) ecbEncrypt_scrubbed.body (ecbOut .encrypt _)
    ecbEncrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact ecbFrameSat_pre16 .encrypt)

theorem ecbEncrypt_spSafe : Impl.Camellia.X86_64.Fn.ecbEncrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe ecbEncrypt_codeSp)

theorem ecbDecrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3216 .r8 (Impl.Camellia.X86_64.Shared.ecb Impl.Camellia.X86_64.Shared.callAs .decrypt)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Camellia.ecbDecryptApi`'s function as emitted (`Impl.Camellia.X86_64.Fn.ecbDecrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem ecbDecrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.ecbDecrypt.body (Spec.Camellia.ecbDecryptApi.contract X86_64.abi 3232) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.ecbDecryptApi)
    { code := ecbDecryptCode
      stack := 3232
      verified := Proof.Camellia.X86_64.ecb_framed .decrypt
      spSafe := ecbDecrypt_codeSp }
    .sse (ecbOut .decrypt _)

/-- `ecbDecrypt_scrubbed.body` in a frame with a record. -/
theorem ecbDecrypt_scrubbed :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.ecbDecrypt (Spec.Camellia.ecbDecryptApi.contract X86_64.abi 3248) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := ecbDecryptCode) (n := 3232) ecbDecrypt_scrubbed.body (ecbOut .decrypt _)
    ecbDecrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact ecbFrameSat_pre16 .decrypt)

theorem ecbDecrypt_spSafe : Impl.Camellia.X86_64.Fn.ecbDecrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe ecbDecrypt_codeSp)

theorem cbcEncrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cbcEncryptChained Impl.Camellia.X86_64.Shared.callAs)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Camellia.cbcEncryptChainedApi`'s function as emitted (`Impl.Camellia.X86_64.Fn.cbcEncrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cbcEncrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.cbcEncrypt.body (Spec.Camellia.cbcEncryptChainedApi.contract X86_64.abi 3296) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.cbcEncryptChainedApi)
    { code := cbcEncryptCode
      stack := 3296
      verified := Proof.Camellia.X86_64.cbcEncryptChained_framed
      spSafe := cbcEncrypt_codeSp }
    .sse (cbcEncryptOut _)

/-- `cbcEncrypt_scrubbed.body` in a frame with a record. -/
theorem cbcEncrypt_scrubbed :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.cbcEncrypt (Spec.Camellia.cbcEncryptChainedApi.contract X86_64.abi 3312) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cbcEncryptCode) (n := 3296) cbcEncrypt_scrubbed.body (cbcEncryptOut _)
    cbcEncrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact cbcEncFrameSat_pre16)

theorem cbcEncrypt_spSafe : Impl.Camellia.X86_64.Fn.cbcEncrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cbcEncrypt_codeSp)

theorem cbcDecrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cbcDecryptChained Impl.Camellia.X86_64.Shared.callAs)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Camellia.cbcDecryptChainedApi`'s function as emitted (`Impl.Camellia.X86_64.Fn.cbcDecrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cbcDecrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.cbcDecrypt.body (Spec.Camellia.cbcDecryptChainedApi.contract X86_64.abi 3296) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.cbcDecryptChainedApi)
    { code := cbcDecryptCode
      stack := 3296
      verified := Proof.Camellia.X86_64.cbcDecryptChained_framed
      spSafe := cbcDecrypt_codeSp }
    .sse (cbcDecryptOut _)

/-- `cbcDecrypt_scrubbed.body` in a frame with a record. -/
theorem cbcDecrypt_scrubbed :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.cbcDecrypt (Spec.Camellia.cbcDecryptChainedApi.contract X86_64.abi 3312) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cbcDecryptCode) (n := 3296) cbcDecrypt_scrubbed.body (cbcDecryptOut _)
    cbcDecrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact cbcDecFrameSat_pre16)

theorem cbcDecrypt_spSafe : Impl.Camellia.X86_64.Fn.cbcDecrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cbcDecrypt_codeSp)

theorem cfbEncrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cfbEncrypt Impl.Camellia.X86_64.Shared.callAs)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Camellia.cfbEncryptApi`'s function as emitted (`Impl.Camellia.X86_64.Fn.cfbEncrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbEncrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.cfbEncrypt.body (Spec.Camellia.cfbEncryptApi.contract X86_64.abi 3296) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.cfbEncryptApi)
    { code := cfbEncryptCode
      stack := 3296
      verified := Proof.Camellia.X86_64.cfbEncrypt_framed
      spSafe := cfbEncrypt_codeSp }
    .sse (cfbEncryptOut _)

/-- `cfbEncrypt_scrubbed.body` in a frame with a record. -/
theorem cfbEncrypt_scrubbed :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.cfbEncrypt (Spec.Camellia.cfbEncryptApi.contract X86_64.abi 3312) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cfbEncryptCode) (n := 3296) cfbEncrypt_scrubbed.body (cfbEncryptOut _)
    cfbEncrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact cfbEncryptFrameSat_pre16)

theorem cfbEncrypt_spSafe : Impl.Camellia.X86_64.Fn.cfbEncrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cfbEncrypt_codeSp)

theorem cfbEncryptFinal_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cfbEncryptFinal Impl.Camellia.X86_64.Shared.callAs)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Camellia.cfbEncryptFinalApi`'s function as emitted (`Impl.Camellia.X86_64.Fn.cfbEncryptFinal`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbEncryptFinal_scrubbed.body :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.cfbEncryptFinal.body (Spec.Camellia.cfbEncryptFinalApi.contract X86_64.abi 3296) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.cfbEncryptFinalApi)
    { code := cfbEncryptFinalCode
      stack := 3296
      verified := Proof.Camellia.X86_64.cfbEncryptFinal_framed
      spSafe := cfbEncryptFinal_codeSp }
    .sse (cfbEncryptFinalOut _)

/-- `cfbEncryptFinal_scrubbed.body` in a frame with a record. -/
theorem cfbEncryptFinal_scrubbed :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.cfbEncryptFinal (Spec.Camellia.cfbEncryptFinalApi.contract X86_64.abi 3312) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cfbEncryptFinalCode) (n := 3296) cfbEncryptFinal_scrubbed.body (cfbEncryptFinalOut _)
    cfbEncryptFinal_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact cfbEncryptFinalFrameSat_pre16)

theorem cfbEncryptFinal_spSafe : Impl.Camellia.X86_64.Fn.cfbEncryptFinal.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cfbEncryptFinal_codeSp)

theorem cfbDecrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cfbDecrypt Impl.Camellia.X86_64.Shared.callAs)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Camellia.cfbDecryptApi`'s function as emitted (`Impl.Camellia.X86_64.Fn.cfbDecrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbDecrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.cfbDecrypt.body (Spec.Camellia.cfbDecryptApi.contract X86_64.abi 3296) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.cfbDecryptApi)
    { code := cfbDecryptCode
      stack := 3296
      verified := Proof.Camellia.X86_64.cfbDecrypt_framed
      spSafe := cfbDecrypt_codeSp }
    .sse (cfbDecryptOut _)

/-- `cfbDecrypt_scrubbed.body` in a frame with a record. -/
theorem cfbDecrypt_scrubbed :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.cfbDecrypt (Spec.Camellia.cfbDecryptApi.contract X86_64.abi 3312) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cfbDecryptCode) (n := 3296) cfbDecrypt_scrubbed.body (cfbDecryptOut _)
    cfbDecrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact cfbDecryptFrameSat_pre16)

theorem cfbDecrypt_spSafe : Impl.Camellia.X86_64.Fn.cfbDecrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cfbDecrypt_codeSp)

theorem cfbDecryptFinal_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cfbDecryptFinal Impl.Camellia.X86_64.Shared.callAs)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Camellia.cfbDecryptFinalApi`'s function as emitted (`Impl.Camellia.X86_64.Fn.cfbDecryptFinal`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbDecryptFinal_scrubbed.body :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.cfbDecryptFinal.body (Spec.Camellia.cfbDecryptFinalApi.contract X86_64.abi 3296) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.cfbDecryptFinalApi)
    { code := cfbDecryptFinalCode
      stack := 3296
      verified := Proof.Camellia.X86_64.cfbDecryptFinal_framed
      spSafe := cfbDecryptFinal_codeSp }
    .sse (cfbDecryptFinalOut _)

/-- `cfbDecryptFinal_scrubbed.body` in a frame with a record. -/
theorem cfbDecryptFinal_scrubbed :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.cfbDecryptFinal (Spec.Camellia.cfbDecryptFinalApi.contract X86_64.abi 3312) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cfbDecryptFinalCode) (n := 3296) cfbDecryptFinal_scrubbed.body (cfbDecryptFinalOut _)
    cfbDecryptFinal_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact cfbDecryptFinalFrameSat_pre16)

theorem cfbDecryptFinal_spSafe : Impl.Camellia.X86_64.Fn.cfbDecryptFinal.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cfbDecryptFinal_codeSp)

theorem ofb_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.ofb Impl.Camellia.X86_64.Shared.callAs)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Camellia.ofbApi`'s function as emitted (`Impl.Camellia.X86_64.Fn.ofb`) meets its contract in
constant time and returns without secret residue. -/
theorem ofb_scrubbed.body :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.ofb.body (Spec.Camellia.ofbApi.contract X86_64.abi 3296) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.ofbApi)
    { code := ofbCode
      stack := 3296
      verified := Proof.Camellia.X86_64.ofb_framed
      spSafe := ofb_codeSp }
    .sse (ofbOut _)

/-- `ofb_scrubbed.body` in a frame with a record. -/
theorem ofb_scrubbed :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.ofb (Spec.Camellia.ofbApi.contract X86_64.abi 3312) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := ofbCode) (n := 3296) ofb_scrubbed.body (ofbOut _)
    ofb_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact ofbFrameSat_pre16)

theorem ofb_spSafe : Impl.Camellia.X86_64.Fn.ofb.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe ofb_codeSp)

theorem ofbFinal_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.ofbFinal Impl.Camellia.X86_64.Shared.callAs)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Camellia.ofbFinalApi`'s function as emitted (`Impl.Camellia.X86_64.Fn.ofbFinal`) meets its contract in
constant time and returns without secret residue. -/
theorem ofbFinal_scrubbed.body :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.ofbFinal.body (Spec.Camellia.ofbFinalApi.contract X86_64.abi 3296) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.ofbFinalApi)
    { code := ofbFinalCode
      stack := 3296
      verified := Proof.Camellia.X86_64.ofbFinal_framed
      spSafe := ofbFinal_codeSp }
    .sse (ofbFinalOut _)

/-- `ofbFinal_scrubbed.body` in a frame with a record. -/
theorem ofbFinal_scrubbed :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.ofbFinal (Spec.Camellia.ofbFinalApi.contract X86_64.abi 3312) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := ofbFinalCode) (n := 3296) ofbFinal_scrubbed.body (ofbFinalOut _)
    ofbFinal_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact ofbFinalFrameSat_pre16)

theorem ofbFinal_spSafe : Impl.Camellia.X86_64.Fn.ofbFinal.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe ofbFinal_codeSp)

theorem ctr_codeSp : (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.ctr Impl.Camellia.X86_64.Shared.callAs)).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Camellia.ctrApi`'s function as emitted (`Impl.Camellia.X86_64.Fn.ctr`) meets its contract in
constant time and returns without secret residue. -/
theorem ctr_scrubbed.body :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.ctr.body (Spec.Camellia.ctrApi.contract X86_64.abi 3296) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.ctrApi)
    { code := ctrCode
      stack := 3296
      verified := Proof.Camellia.X86_64.ctr_framed
      spSafe := ctr_codeSp }
    .sse (ctrOut _)

/-- `ctr_scrubbed.body` in a frame with a record. -/
theorem ctr_scrubbed :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.ctr (Spec.Camellia.ctrApi.contract X86_64.abi 3312) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := ctrCode) (n := 3296) ctr_scrubbed.body (ctrOut _)
    ctr_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact ctrFrameSat_pre16)

theorem ctr_spSafe : Impl.Camellia.X86_64.Fn.ctr.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe ctr_codeSp)

theorem ctrFinal_codeSp : (Impl.StackScratch.X86_64.withStackScratch 72 .r9 Impl.Camellia.X86_64.ctrFinal).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Camellia.ctrFinalApi`'s function as emitted (`Impl.Camellia.X86_64.Fn.ctrFinal`) meets its contract in
constant time and returns without secret residue. -/
theorem ctrFinal_scrubbed.body :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.ctrFinal.body (Spec.Camellia.ctrFinalApi.contract X86_64.abi 3376) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.ctrFinalApi)
    { code := Impl.StackScratch.X86_64.withStackScratch 72 .r9 Impl.Camellia.X86_64.ctrFinal
      stack := 3376
      verified := Proof.Camellia.X86_64.ctrFinal_framed
      spSafe := ctrFinal_codeSp }
    .sse (ctrFinalOut _)

/-- `ctrFinal_scrubbed.body` in a frame with a record. -/
theorem ctrFinal_scrubbed :
    VerifiedScrubbed target Impl.Camellia.X86_64.Fn.ctrFinal (Spec.Camellia.ctrFinalApi.contract X86_64.abi 3392) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := (Impl.StackScratch.X86_64.withStackScratch 72 .r9 Impl.Camellia.X86_64.ctrFinal)) (n := 3376) ctrFinal_scrubbed.body (ctrFinalOut _)
    ctrFinal_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact ctrFinalFrameSat_pre16)

theorem ctrFinal_spSafe : Impl.Camellia.X86_64.Fn.ctrFinal.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe ctrFinal_codeSp)
end VG.Proof.Camellia.X86_64.Scrub
