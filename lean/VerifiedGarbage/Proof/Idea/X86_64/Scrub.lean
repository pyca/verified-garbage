module

public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Impl.Idea.X86_64.FbFinal
public import VerifiedGarbage.Impl.Idea.X86_64.Fn
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.Linear
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSel
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelAll
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.Idea.CbcScratch
public import VerifiedGarbage.Proof.Idea.Inverse
public import VerifiedGarbage.Proof.Idea.X86_64.Block
public import VerifiedGarbage.Proof.Idea.X86_64.FbVerified
public import VerifiedGarbage.Proof.Idea.X86_64.SharedLit
public import VerifiedGarbage.Proof.Idea.X86_64.Verified
public import VerifiedGarbage.Proof.Modes.CfbFinalScratch
public import VerifiedGarbage.Proof.Modes.FbFinal
public import VerifiedGarbage.Spec.Idea.Cbc
public import VerifiedGarbage.Spec.Idea.Cfb
public import VerifiedGarbage.Spec.Idea.CfbFinal
public import VerifiedGarbage.Spec.Idea.Contract
public import VerifiedGarbage.Spec.Idea.Ofb
public import VerifiedGarbage.Spec.Idea.OfbFinal
public import VerifiedGarbage.TCB.X86_64.Target
import Batteries.Data.List.Lemmas
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.TaintSum
import VerifiedGarbage.Proof.Framework.X86_64.CallRecut
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
import VerifiedGarbage.Proof.Framework.X86_64.StackScratchWipe
import VerifiedGarbage.Proof.Idea.Arith
import VerifiedGarbage.Proof.Idea.KeyBits
import VerifiedGarbage.Proof.Idea.KeyLit
import VerifiedGarbage.Proof.Idea.Memory
import VerifiedGarbage.Proof.Idea.ModeBytes
import VerifiedGarbage.Proof.Idea.ScrubLocal
import VerifiedGarbage.Proof.Idea.X86_64.FbFinalLit
import VerifiedGarbage.Proof.Idea.X86_64.Lit
import VerifiedGarbage.Proof.Idea.X86_64.ModesLit
import VerifiedGarbage.Proof.Modes.X86_64.CbcDecChained
import VerifiedGarbage.Proof.Modes.X86_64.CbcEncChained
import VerifiedGarbage.Proof.Modes.X86_64.FbFinal
meta import Batteries.Data.List.Lemmas
meta import VerifiedGarbage.Impl.Idea.X86_64.FbFinal
meta import VerifiedGarbage.Impl.StackScratch.X86_64
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.Scratch
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.TaintSum
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.Linear
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.X86_64.Scrub
meta import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
meta import VerifiedGarbage.Proof.Framework.X86_64.StackScratchWipe
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Idea.Arith
meta import VerifiedGarbage.Proof.Idea.CbcScratch
meta import VerifiedGarbage.Proof.Idea.Inverse
meta import VerifiedGarbage.Proof.Idea.KeyBits
meta import VerifiedGarbage.Proof.Idea.KeyLit
meta import VerifiedGarbage.Proof.Idea.Memory
meta import VerifiedGarbage.Proof.Idea.ModeBytes
meta import VerifiedGarbage.Proof.Idea.ScrubLocal
meta import VerifiedGarbage.Proof.Idea.X86_64.Block
meta import VerifiedGarbage.Proof.Idea.X86_64.FbFinalLit
meta import VerifiedGarbage.Proof.Idea.X86_64.FbVerified
meta import VerifiedGarbage.Proof.Idea.X86_64.Lit
meta import VerifiedGarbage.Proof.Idea.X86_64.ModesLit
meta import VerifiedGarbage.Proof.Idea.X86_64.SharedLit
meta import VerifiedGarbage.Proof.Idea.X86_64.Verified
meta import VerifiedGarbage.Proof.Modes.CfbFinalScratch
meta import VerifiedGarbage.Proof.Modes.FbFinal
meta import VerifiedGarbage.Proof.Modes.X86_64.CbcDecChained
meta import VerifiedGarbage.Proof.Modes.X86_64.CbcEncChained
meta import VerifiedGarbage.Proof.Modes.X86_64.FbFinal
meta import VerifiedGarbage.Spec.Idea.Cbc
meta import VerifiedGarbage.Spec.Idea.Cfb
meta import VerifiedGarbage.Spec.Idea.CfbFinal
meta import VerifiedGarbage.Spec.Idea.Contract
meta import VerifiedGarbage.Spec.Idea.Ofb
meta import VerifiedGarbage.Spec.Idea.OfbFinal
meta import VerifiedGarbage.TCB.X86_64.Target
public meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelAll

/-!
# IDEA-CBC on x86-64 meets its contracts

`cbcEncryptChained_wp`, `cbcDecryptChained_wp`: the modes' CBC that updates
the chaining value over IDEA's core (`Proof.Modes.X86_64.cbcEncryptChained_wp`
and `cbcDecryptChained_wp` with `modeCoreSpec`; decryption is the same code
under the decryption subkeys), with the feedback modes' precondition
(`fbPre`, as the IV is written too); encryption keeps the IV's address in
`xmm15`, which the core's scalar code leaves alone, as those modes do.
`cbcEncryptChained_verified`, `cbcDecryptChained_verified`: each is correct
and constant time, by the taint analysis: the pointers, `n` and the stack
pointer are public, and so is everything the code computes from them; the
IV is secret. `cbcEncryptChained_framed` and `cbcDecryptChained_framed` run
them with their working space on the stack, zeroed on return: 184 bytes, the
22 words of the scratch buffer and 8 more.
-/

@[expose] public section

namespace VG.Proof.Idea.X86_64

open VG VG.X86_64 VG.Impl.Idea.X86_64

/-- CBC decryption on x86-64 that updates the chaining value. -/
def cbcDecX86_64 : Contract isa where
  pre := fbPre blkLen
  post s s' := blocksOf s s'.mem =
      Spec.Cbc.decrypt (Spec.Idea.cipher (Spec.Idea.scheduleAt s.mem (s.gpr .rdi))) (ivOf s)
        (blocksOf s s.mem) ∧
    Spec.Aes.bytesAt s'.mem (s.gpr .rsi) 8 = Spec.Cbc.next (ivOf s) (blocksOf s s.mem)
  pub := fbPub

/-- CBC encryption on x86-64 that updates the chaining value. -/
def cbcEncX86_64 : Contract isa where
  pre := fbPre blkLen
  post s s' := blocksOf s s'.mem = Spec.Cbc.encrypt (ciphOf s) (ivOf s) (blocksOf s s.mem) ∧
    Spec.Aes.bytesAt s'.mem (s.gpr .rsi) 8 =
      Spec.Cbc.next (ivOf s) (Spec.Cbc.encrypt (ciphOf s) (ivOf s) (blocksOf s s.mem))
  pub := fbPub

theorem cbcDecryptChained_wp {s₀ : State} (hp : cbcDecX86_64.pre s₀) :
    WP isa cbcDecryptChained s₀ fun s' => gprPreserved s₀ s' ∧ cbcDecX86_64.post s₀ s' := by
  obtain ⟨hrd, hwr, dKV, dKD, dKS, dVD, dVS, dDS, dRV, dRD, dRS, fitK, fitV, fitD, fitB⟩ := hp
  have hwS : (⟨s₀.gpr .r8, 8 * 22⟩ : Region) ∈ s₀.wr := by rw [hwr]; simp
  refine WP.mono (Proof.Modes.X86_64.cbcDecryptChained_wp modeCoreSpec (r := modeRegs)
    ⟨by decide, by decide, by decide⟩ (by decide)
    (B := s₀.gpr .r8) (P := s₀.gpr .rsi) (D := s₀.gpr .rdx) (n := (s₀.gpr .rcx).toNat)
    (k := Spec.Idea.scheduleAt s₀.mem (s₀.gpr .rdi)) rfl rfl rfl rfl ⟨hwS, fitB⟩
    (by rw [hwr]; simp) (by rw [hwr]; simp [Nat.mul_comm]) dVS dDS dVD fitD
    ⟨s₀.gpr .rdi, rfl, rfl, by rw [hrd]; simp, fitK, fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact dKS
      · exact dKV⟩) fun s' ⟨hcs, hdata, hiv, hf, _, _⟩ => ⟨⟨hcs, ?_⟩, ?_⟩
  · rw [VG.Proof.Modes.X86_64.stkList_eq_nil rfl, List.append_nil] at hf
    refine hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact dRS
    · exact dRD
    · exact dRV
  · rw [modeCore_bw, Nat.mul_one] at hdata hiv
    refine ⟨?_, ?_⟩
    · change Spec.Idea.cbcBlocksAt _ _ _ = Spec.Cbc.decrypt _ _ (Spec.Idea.cbcBlocksAt _ _ _)
      rw [cbcBlocksAt_eq, cbcBlocksAt_eq]; exact hdata
    · change _ = Spec.Cbc.next _ (Spec.Idea.cbcBlocksAt _ _ _)
      rw [cbcBlocksAt_eq]; exact hiv

theorem cbcDecryptChained_verified :
    Verified X86_64.target cbcDecryptChained (Proof.Idea.cbcDecChainedScratchContract X86_64.abi 22) :=
  Verified.of_correct (fun s hs => by
      obtain ⟨t, s', he, hg, hpost⟩ := cbcDecryptChained_wp hs
      exact ⟨t, s', he, abiPreserved_of_exec (c := cbcDecryptChained) (by lit_decide) he hg, hpost⟩)
    (VG.Taint.constantTime (A := taint) fbTaint (fbTaint_agree blkLen_congr) (by taint_decide)) (by
    sig_implies [Proof.Idea.cbcDecChainedScratchContract, Proof.Idea.cbcChainedScratchSig,
      Spec.Idea.cbcChainedSig, Proof.Idea.cbcDecChainedPost, cbcDecX86_64, fbPre, fbPub, X86_64.abi,
      X86_64.argRegs] [fbSat] using fbSat)

/-- CBC decryption with its working space on the stack. -/
theorem cbcDecryptChained_framed :
    Verified X86_64.target (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Shared.cbcDecryptChained)
      (Spec.Idea.cbcDecryptChainedContract X86_64.abi 192) :=
  X86_64.Verified.stackScratchWipedRecut (sig := Spec.Idea.cbcChainedSig) (nm := "scratch") (e := .u64)
    (n := 22) (post := Proof.Idea.cbcDecChainedPost X86_64.abi.ptrBits) (wa := true) (stack := 0)
    (bytes := 184) (old := cbcDecryptChained)
    (d := 0) (by lit_decide) (by lit_decide) Shared.cbcDecryptChained_inlineAll cbcDecryptChained_verified (by decide) (by decide) (by decide) (by decide)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by decide)
    (Proof.Idea.cbcDecChainedPostOut_local _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

/-! ## Encryption -/

theorem cbcEncryptChained_wp {s₀ : State} (hp : cbcEncX86_64.pre s₀) :
    WP isa cbcEncryptChained s₀ fun s' => gprPreserved s₀ s' ∧ cbcEncX86_64.post s₀ s' := by
  obtain ⟨hrd, hwr, dKV, dKD, dKS, dVD, dVS, dDS, dRV, dRD, dRS, fitK, fitV, fitD, fitB⟩ := hp
  have hwS : (⟨s₀.gpr .r8, 8 * 22⟩ : Region) ∈ s₀.wr := by rw [hwr]; simp
  refine WP.mono (Proof.Modes.X86_64.cbcEncryptChained_wp modeCoreSpec (r := modeRegs)
    ⟨by decide, by decide, by decide⟩ (by decide)
    (B := s₀.gpr .r8) (P := s₀.gpr .rsi) (D := s₀.gpr .rdx) (n := (s₀.gpr .rcx).toNat)
    (k := Spec.Idea.scheduleAt s₀.mem (s₀.gpr .rdi)) rfl rfl rfl rfl ⟨hwS, fitB⟩
    (by rw [hwr]; simp) (by rw [hwr]; simp [Nat.mul_comm]) dVS dDS dVD fitD
    ⟨s₀.gpr .rdi, rfl, rfl, by rw [hrd]; simp, fitK, fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact dKS
      · exact dKD⟩ ⟨Modes.X86_64.keepsIv_of_scal (by lit_decide), Modes.X86_64.keepsIv_of_scal (by lit_decide)⟩)
    fun s' ⟨hcs, hdata, hiv, hf, _, _⟩ => ⟨⟨hcs, ?_⟩, ?_⟩
  · rw [VG.Proof.Modes.X86_64.stkList_eq_nil rfl, List.append_nil] at hf
    refine hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact dRS
    · exact dRD
    · exact dRV
  · rw [modeCore_bw, Nat.mul_one] at hdata hiv
    refine ⟨?_, ?_⟩
    · change Spec.Idea.cbcBlocksAt _ _ _ = Spec.Cbc.encrypt _ _ (Spec.Idea.cbcBlocksAt _ _ _)
      rw [cbcBlocksAt_eq, cbcBlocksAt_eq]; exact hdata
    · change _ = Spec.Cbc.next _ (Spec.Cbc.encrypt _ _ (Spec.Idea.cbcBlocksAt _ _ _))
      rw [cbcBlocksAt_eq]; exact hiv

theorem cbcEncryptChained_verified :
    Verified X86_64.target cbcEncryptChained (Proof.Idea.cbcEncChainedScratchContract X86_64.abi 22) :=
  Verified.of_correct (fun s hs => by
      obtain ⟨t, s', he, hg, hpost⟩ := cbcEncryptChained_wp hs
      exact ⟨t, s', he, abiPreserved_of_exec (c := cbcEncryptChained) (by lit_decide) he hg, hpost⟩)
    (VG.Taint.constantTime (A := taint) fbTaint (fbTaint_agree blkLen_congr) (by taint_decide)) (by
    sig_implies [Proof.Idea.cbcEncChainedScratchContract, Proof.Idea.cbcChainedScratchSig,
      Spec.Idea.cbcChainedSig, Proof.Idea.cbcEncChainedPost, cbcEncX86_64, fbPre, fbPub, X86_64.abi,
      X86_64.argRegs] [fbSat] using fbSat)

/-- CBC encryption with its working space on the stack. -/
theorem cbcEncryptChained_framed :
    Verified X86_64.target (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Shared.cbcEncryptChained)
      (Spec.Idea.cbcEncryptChainedContract X86_64.abi 192) :=
  X86_64.Verified.stackScratchWipedRecut (sig := Spec.Idea.cbcChainedSig) (nm := "scratch") (e := .u64)
    (n := 22) (post := Proof.Idea.cbcEncChainedPost X86_64.abi.ptrBits) (wa := true) (stack := 0)
    (bytes := 184) (old := cbcEncryptChained)
    (d := 0) (by lit_decide) (by lit_decide) Shared.cbcEncryptChained_inlineAll cbcEncryptChained_verified (by decide) (by decide) (by decide) (by decide)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by decide)
    (Proof.Idea.cbcEncChainedPostOut_local _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

end VG.Proof.Idea.X86_64

end

/-!
# IDEA-CFB64 and IDEA-OFB of a message's last piece on x86-64 meet their contracts

`cfbEncryptFinal_wp`, `cfbDecryptFinal_wp`, `ofbFinal_wp`: the modes' CFB and
OFB over a message's last piece (`Proof.Modes.X86_64.fbFinal_wp`) over IDEA's
core (`modeCoreSpec`), with the specification's results
(`Proof.Modes.cfbEncFinal_of_bytes`, …, `Proof.Modes.ofbFinal_of_bytes`).
`cfbEncryptFinal_verified`, …: each is correct and constant time, by the taint
analysis, as the whole-block functions are (`FbVerified.lean`);
`cfbEncryptFinal_framed`, … run them with their working space on the stack,
zeroed on return.
-/

@[expose] public section

namespace VG.Proof.Idea.X86_64

open VG VG.X86_64 VG.Impl.Idea.X86_64

/-- The data's length, in bytes. -/
abbrev finalLen (s : State) : Nat := (s.gpr .rcx).toNat

/-- What the modes' OFB and CFB over a message's last piece give, for a mode
`mo`: each byte of the data that of `fbOut` of its block, and the IV
`fbNextF`, keeping the callee-saved registers. -/
theorem fbFinal_wp' (mo : Impl.Modes.FbMode) {s₀ : State} (hp : fbPre finalLen s₀) :
    WP isa (modeCore.fbFinal mo modeRegs) s₀ fun s' => gprPreserved s₀ s' ∧
      (∀ i < finalLen s₀, s'.mem (s₀.gpr .rdx + BitVec.ofNat 64 i) =
        (Modes.fbOut mo 8 (ciphOf s₀) s₀.mem (s₀.gpr .rdx) (ivOf s₀) (i / 8)).getD (i % 8) 0) ∧
      Spec.Aes.bytesAt s'.mem (s₀.gpr .rsi) 8 =
        Modes.fbNextF mo 8 (ciphOf s₀) s₀.mem (s₀.gpr .rdx) (ivOf s₀) (finalLen s₀) := by
  obtain ⟨hrd, hwr, dKV, dKD, dKS, dVD, dVS, dDS, dRV, dRD, dRS, fitK, fitV, fitD, fitB⟩ := hp
  have hwS : (⟨s₀.gpr .r8, 8 * 22⟩ : Region) ∈ s₀.wr := by rw [hwr]; simp
  refine WP.mono (Proof.Modes.X86_64.fbFinal_wp (modeCoreSpec) mo (r := modeRegs)
    ⟨by decide, by decide, by decide⟩ (by decide)
    (B := s₀.gpr .r8) (P := s₀.gpr .rsi) (D := s₀.gpr .rdx) (len := finalLen s₀)
    (k := Spec.Idea.scheduleAt s₀.mem (s₀.gpr .rdi)) rfl rfl rfl rfl ⟨hwS, fitB⟩
    (by rw [hwr]; simp) (by rw [hwr]; simp) dVS dDS dVD fitD
    ⟨s₀.gpr .rdi, rfl, rfl, by rw [hrd]; simp, fitK, fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact dKS⟩ ⟨Modes.X86_64.keepsIv_of_scal (by lit_decide),
        Modes.X86_64.keepsIv_of_scal (by lit_decide)⟩)
    fun s' ⟨hcs, hdata, hiv, hf, _, _⟩ =>
    ⟨⟨hcs, ?_⟩, by rw [modeCore_bw, Nat.mul_one] at hdata hiv; exact ⟨hdata, hiv⟩⟩
  rw [VG.Proof.Modes.X86_64.stkList_eq_nil rfl, List.append_nil] at hf
  refine hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact dRS
  · exact dRD
  · exact dRV

theorem cipher_length (k : Spec.Idea.Schedule) (b : List Byte) : (Spec.Idea.cipher k b).length = 8 := by
  simp [Spec.Idea.cipher]

/-- The final encryption's contract on x86-64: the data `len = rcx` bytes
long, and the data and the IV as `Spec.Cfb.EncryptFinal` says. -/
def cfbEncFinalX86_64 : Contract isa where
  pre := fbPre finalLen
  post s s' := Spec.Cfb.EncryptFinal (ciphOf s) 8 s.mem s'.mem (s.gpr .rsi) (s.gpr .rdx) (finalLen s)
  pub := fbPub

/-- The final decryption's contract on x86-64. -/
def cfbDecFinalX86_64 : Contract isa where
  pre := fbPre finalLen
  post s s' := Spec.Cfb.DecryptFinal (ciphOf s) 8 s.mem s'.mem (s.gpr .rsi) (s.gpr .rdx) (finalLen s)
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
  rd := [⟨0x1000, 104⟩]
  wr := [⟨0x2000, 8⟩, ⟨0x3000, 1⟩, ⟨0x4000, 8 * 22⟩]

/-- IDEA's cipher of the schedule at `k`. -/
abbrev ciphAt (m : Mem) (k : Addr) : Spec.Cbc.Cipher := Spec.Idea.cipher (Spec.Idea.scheduleAt m k)

/-- The final functions' signature. -/
abbrev finalSig : Sig := Proof.Modes.finalSig "schedule" .u8 104 8

theorem cfbEncryptFinal_verified :
    Verified X86_64.target cfbEncryptFinal (Sig.scratchContract X86_64.abi finalSig "scratch" .u64 22
      (Curry.const (fun _ => True) _) (Proof.Modes.encFinalPost ciphAt 8 X86_64.abi.ptrBits) true 0) :=
  Verified.of_correct (k := cfbEncFinalX86_64) (fun s hs => by
      obtain ⟨t, s', he, hg, hpost⟩ := cfbEncryptFinal_wp hs
      exact ⟨t, s', he, abiPreserved_of_exec (c := cfbEncryptFinal) (by lit_decide) he hg, hpost⟩)
    (VG.Taint.constantTime (A := taint) fbTaint (fbTaint_agree finalLen_congr) (by taint_decide)) (by
    sig_implies [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.encFinalPost, cfbEncFinalX86_64, fbPre, fbPub, X86_64.abi, X86_64.argRegs] [finalSat]
      using finalSat)

theorem cfbDecryptFinal_verified :
    Verified X86_64.target cfbDecryptFinal (Sig.scratchContract X86_64.abi finalSig "scratch" .u64 22
      (Curry.const (fun _ => True) _) (Proof.Modes.decFinalPost ciphAt 8 X86_64.abi.ptrBits) true 0) :=
  Verified.of_correct (k := cfbDecFinalX86_64) (fun s hs => by
      obtain ⟨t, s', he, hg, hpost⟩ := cfbDecryptFinal_wp hs
      exact ⟨t, s', he, abiPreserved_of_exec (c := cfbDecryptFinal) (by lit_decide) he hg, hpost⟩)
    (VG.Taint.constantTime (A := taint) fbTaint (fbTaint_agree finalLen_congr) (by taint_decide)) (by
    sig_implies [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.decFinalPost, cfbDecFinalX86_64, fbPre, fbPub, X86_64.abi, X86_64.argRegs] [finalSat]
      using finalSat)

/-- The final CFB64 encryption with its working space on the stack. -/
theorem cfbEncryptFinal_framed :
    Verified X86_64.target (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Shared.cfbEncryptFinal)
      (Spec.Idea.cfbEncryptFinalContract X86_64.abi 192) :=
  X86_64.Verified.stackScratchWipedRecut (sig := Spec.Idea.cfbFinalSig) (nm := "scratch") (e := .u64)
    (n := 22) (post := Proof.Modes.encFinalPost ciphAt 8 X86_64.abi.ptrBits) (wa := true) (stack := 0)
    (bytes := 184) (old := cfbEncryptFinal)
    (d := 0) (by lit_decide) (by lit_decide) Shared.cfbEncryptFinal_inlineAll cfbEncryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by decide)
    (Proof.Modes.encFinalPost_local _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

/-- The final CFB64 decryption with its working space on the stack. -/
theorem cfbDecryptFinal_framed :
    Verified X86_64.target (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Shared.cfbDecryptFinal)
      (Spec.Idea.cfbDecryptFinalContract X86_64.abi 192) :=
  X86_64.Verified.stackScratchWipedRecut (sig := Spec.Idea.cfbFinalSig) (nm := "scratch") (e := .u64)
    (n := 22) (post := Proof.Modes.decFinalPost ciphAt 8 X86_64.abi.ptrBits) (wa := true) (stack := 0)
    (bytes := 184) (old := cfbDecryptFinal)
    (d := 0) (by lit_decide) (by lit_decide) Shared.cfbDecryptFinal_inlineAll cfbDecryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by decide)
    (Proof.Modes.decFinalPost_local _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

/-! ## OFB of a message's last piece -/

/-- The final OFB function's contract on x86-64: the data `len = rcx` bytes
long, and the data and the IV as `Spec.Ofb.CryptFinal` says. -/
def ofbFinalX86_64 : Contract isa where
  pre := fbPre finalLen
  post s s' := Spec.Ofb.CryptFinal (ciphOf s) 8 s.mem s'.mem (s.gpr .rsi) (s.gpr .rdx) (finalLen s)
  pub := fbPub

theorem ofbFinal_wp {s₀ : State} (hp : ofbFinalX86_64.pre s₀) :
    WP isa ofbFinal s₀ fun s' => gprPreserved s₀ s' ∧ ofbFinalX86_64.post s₀ s' :=
  WP.mono (fbFinal_wp' .ofb hp) fun s' ⟨hg, hd, hv⟩ => by
    obtain ⟨h1, h2⟩ := Modes.ofbFinal_of_bytes (by decide) (cipher_length _) hd
    exact ⟨hg, h1, hv.trans h2⟩

theorem ofbFinal_verified :
    Verified X86_64.target ofbFinal (Sig.scratchContract X86_64.abi finalSig "scratch" .u64 22
      (Curry.const (fun _ => True) _) (Proof.Modes.ofbFinalPost ciphAt 8 X86_64.abi.ptrBits) true 0) :=
  Verified.of_correct (k := ofbFinalX86_64) (fun s hs => by
      obtain ⟨t, s', he, hg, hpost⟩ := ofbFinal_wp hs
      exact ⟨t, s', he, abiPreserved_of_exec (c := ofbFinal) (by lit_decide) he hg, hpost⟩)
    (VG.Taint.constantTime (A := taint) fbTaint (fbTaint_agree finalLen_congr) (by taint_decide)) (by
    sig_implies [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Proof.Modes.finalSig,
      Proof.Modes.ofbFinalPost, ofbFinalX86_64, fbPre, fbPub, X86_64.abi, X86_64.argRegs] [finalSat]
      using finalSat)

/-- The final OFB function with its working space on the stack. -/
theorem ofbFinal_framed :
    Verified X86_64.target (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Shared.ofbFinal)
      (Spec.Idea.ofbFinalContract X86_64.abi 192) :=
  X86_64.Verified.stackScratchWipedRecut (sig := Spec.Idea.ofbFinalSig) (nm := "scratch") (e := .u64)
    (n := 22) (post := Proof.Modes.ofbFinalPost ciphAt 8 X86_64.abi.ptrBits) (wa := true) (stack := 0)
    (bytes := 184) (old := ofbFinal)
    (d := 0) (by lit_decide) (by lit_decide) Shared.ofbFinal_inlineAll ofbFinal_verified (by decide) (by decide) (by decide) (by decide)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by decide)
    (Proof.Modes.ofbFinalPost_local _)
    (X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

end VG.Proof.Idea.X86_64

end

/-! ### `Idea.X86_64.Key`, which only this module used -/

section

/-!
# IDEA key expansion on x86-64

Each schedule quadword (`expandWord q`) is a fixed bit permutation of the
key's two quadwords, checked by evaluation over the lane domain
(`expand_check`, `Straight.linear_ok`): bit `p` of `rax` is the key bit
`expandSrc q p`. The quadwords are stored in turn (`words_run`), and every
subkey bit is then the key bit `Spec.Idea.expandKey` takes
(`expandKey_getLsbD`).
-/

@[expose] public section

namespace VG.Proof.Idea.X86_64

open VG VG.X86_64 VG.X86_64.Straight VG.Bitslice VG.Impl.Idea.X86_64 VG.Impl.Idea

/-- The key's two quadwords at `rdi`, no slots. -/
def eCfg : Cfg := { base := .rsi, slots := 0, ext := .rdi, exts := 2 }

/-- Bit `p` of quadword `q`: atom `64 j + t`, bit `t` of key quadword `j`. -/
def eG (q p : Nat) : List Nat := [64 * (expandSrc q p).1 + (expandSrc q p).2]

theorem expand_check : ∀ q < 13,
    check (lanes 64 7) eCfg (linExt 0) (expandWord q) (linEnv []) (linPost 7 [(.rax, eG q)]) = true := by
  lit_decide

/-- The registers `expandWord` keeps. -/
theorem expand_kept : ∀ q < 13, ∀ r ∈ [Reg.rdi, .rsi, .rsp, .rbx, .rbp, .r12, .r13, .r14, .r15],
    ((expandWord q).all fun i => i.dst != some r) = true := by
  lit_decide

theorem expandWord_run (q : Nat) (hq : q < 13) (s : State)
    (hk : ∀ j < 2, InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (8 * j)) 8) :
    ∃ s', runBlock isa (expandWord q) s = some s' ∧
      (∀ p < 64, (s'.gpr .rax).getLsbD p =
        (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (8 * (expandSrc q p).1)) 64).getLsbD
          (expandSrc q p).2) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.mem = s.mem ∧
      (∀ r ∈ [Reg.rdi, .rsi, .rsp, .rbx, .rbp, .r12, .r13, .r14, .r15], s'.gpr r = s.gpr r) := by
  have hok : Ok eCfg s := ⟨fun k hk' => absurd hk' (by simp [eCfg]), fun k hk' => hk k hk',
    by decide, fun k hk' => absurd hk' (by simp [eCfg])⟩
  obtain ⟨s', hs', hout, hrd, hwr, hoth, hfr⟩ := linear_ok (expand_check q hq) hok
    (fun i => s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (8 * i)) 64)
    (fun r i h => by simp at h) (fun j hj => by
      have hj' : j < 2 := hj
      refine ⟨by omega_using [hj'], ?_⟩
      simp only [Nat.zero_add, wordAddr]
      rfl)
  refine ⟨s', hs', fun p hp => ?_, hrd, hwr, ?_, fun r hr => hoth r (expand_kept q hq r hr)⟩
  · have src := keyLoc_spec (keyBit_lt (4 * q + p / 16) (p % 16))
    rw [hout .rax (eG q) (by simp) p hp]
    simp only [eG, xorBits_cons, xorBits_nil, Bool.xor_false]
    rw [bitOf_word _ _ _ (by simpa [expandSrc] using src.2.1)]
  · funext a
    exact hfr a fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; simp [slotRegion, eCfg, Region.Contains]

/-- After `q` quadwords: the schedule's first `q` quadwords hold their key bits,
nothing else is written, and the pointers and other registers are kept. -/
structure ExpInv (s₀ : State) (q : Nat) (t : State) : Prop where
  rdi : t.gpr .rdi = s₀.gpr .rdi
  rsi : t.gpr .rsi = s₀.gpr .rsi
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  regs : ∀ r ∈ [Reg.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15], t.gpr r = s₀.gpr r
  frame : Frame [⟨s₀.gpr .rsi, 8 * q⟩] s₀.mem t.mem
  words : ∀ i < q, ∀ p < 64, (t.mem.readW (s₀.gpr .rsi + BitVec.ofNat 64 (8 * i)) 64).getLsbD p =
    (Spec.Idea.keyValue (Spec.Idea.keyAt s₀.mem (s₀.gpr .rdi))).getLsbD (keyBit (4 * i + p / 16) (p % 16))

/-- What `vg_idea_expand_key` needs of its state: the key (16 bytes at `rdi`)
readable, the schedule (104 bytes at `rsi`) writable, apart. -/
structure ExpPre (s : State) : Prop where
  key : ⟨s.gpr .rdi, 16⟩ ∈ s.rd ++ s.wr
  sched : ⟨s.gpr .rsi, 104⟩ ∈ s.wr
  sep : (⟨s.gpr .rdi, 16⟩ : Region).Disjoint ⟨s.gpr .rsi, 104⟩

theorem words_run (s₀ : State) (hp : ExpPre s₀) : ∀ q ≤ 13, ∃ t,
    runBlock isa ((List.range q).flatMap fun q => expandWord q ++ ([.store (at_ .rsi (8 * q)) .rax] : List Instr)) s₀ =
      some t ∧ ExpInv s₀ q t
  | 0, _ => ⟨s₀, by simp [runBlock_nil], ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, Frame.refl _ _,
      fun i hi => absurd hi (by omega_using [])⟩⟩
  | q + 1, hq => by
    obtain ⟨t, ht, hi⟩ := words_run s₀ hp q (by omega_using [hq])
    obtain ⟨t₁, h₁, bits₁, rd₁, wr₁, mem₁, regs₁⟩ := expandWord_run q (by omega_using [hq]) t (fun j hj => by
      rw [hi.rd, hi.wr, hi.rdi]
      exact ⟨_, hp.key, Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])⟩)
    have hw : InRegions t₁.wr (t₁.ea (at_ .rsi (8 * q))) 8 := by
      rw [ea_at, regs₁ .rsi (by simp), wr₁, hi.wr, hi.rsi]
      exact ⟨_, hp.sched, Offset.contains_base _ (by omega_using [hq]) (by omega_using [hq])⟩
    have h₂ : runBlock isa [.store (at_ .rsi (8 * q)) .rax] t₁ =
        some { t₁ with mem := t₁.mem.writeW (t₁.ea (at_ .rsi (8 * q))) (t₁.gpr .rax) } := by
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.store64, isa, hw, ↓reduceIte]
    have ea₁ : t₁.ea (at_ .rsi (8 * q)) = s₀.gpr .rsi + BitVec.ofNat 64 (8 * q) := by
      rw [ea_at, regs₁ .rsi (by simp), hi.rsi]
    have sub : ∀ r ∈ [Reg.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15],
        r ∈ [Reg.rdi, .rsi, .rsp, .rbx, .rbp, .r12, .r13, .r14, .r15] := by decide
    refine ⟨{ t₁ with mem := t₁.mem.writeW (t₁.ea (at_ .rsi (8 * q))) (t₁.gpr .rax) }, ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact run_append ht (run_append h₁ h₂)
    · refine ⟨(regs₁ .rdi (by simp)).trans hi.rdi, (regs₁ .rsi (by simp)).trans hi.rsi,
        rd₁.trans hi.rd, wr₁.trans hi.wr,
        fun r hr => (regs₁ r (sub r hr)).trans (hi.regs r hr), ?_, ?_⟩
      · show Frame _ s₀.mem (t₁.mem.writeW _ _)
        rw [mem₁, ea₁]
        refine (hi.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩).writeW
          (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using []) (by omega_using [hq]))
        simp only [List.mem_singleton] at hr; subst hr
        exact Region.sub_prefix (by omega_using [])
      · intro i hiq p hp64
        show ((t₁.mem.writeW _ _).readW _ 64).getLsbD p = _
        rw [mem₁, ea₁]
        by_cases he : i = q
        · subst he
          rw [Mem.readW_writeW_self64, bits₁ p hp64]
          have src := keyLoc_spec (keyBit_lt (4 * i + p / 16) (p % 16))
          rw [readW_getLsbD _ _ (by simpa [expandSrc] using src.2.1), Offset.add_ofNat_add_ofNat,
            hi.rdi]
          simp only [expandSrc] at src ⊢
          rw [src.2.2.1, src.2.2.2, keyValue_getLsbD _ (keyBit_lt _ _), keyAt_getD _ _ (by omega_using [])]
          refine congrArg (fun b => BitVec.getLsbD b _) (hi.frame _ fun r hr hc => ?_)
          simp only [List.mem_singleton] at hr; subst hr
          exact hp.sep _ (Offset.contains_base _ (by omega_using []) (by omega_using []))
            (Region.sub_prefix (by omega_using [hq]) _ hc)
        · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [he]) (by omega_using [hq, hiq]) (by omega_using [hq])) (by decide)]
          exact hi.words i (by omega_using [hiq, he]) p hp64

theorem schedule_eq (s₀ t : State) (hi : ExpInv s₀ 13 t) :
    Spec.Idea.scheduleAt t.mem (s₀.gpr .rsi) = Spec.Idea.expandKey (Spec.Idea.keyAt s₀.mem (s₀.gpr .rdi)) := by
  apply Vector.ext
  intro n hn
  rw [← getD_lt _ 0 hn, ← getD_lt _ 0 hn]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [scheduleAt_getLsbD _ _ hn hb, hi.words (n / 4) (by omega_using [hn]) _ (by omega_using [hb]), expandKey_getLsbD _ hn hb,
    show 4 * (n / 4) + (16 * (n % 4) + b) / 16 = n by omega_using [hb], show (16 * (n % 4) + b) % 16 = b by omega_using [hb]]

/-- `vg_idea_expand_key` on x86-64. -/
def expandContract : Contract isa where
  pre s :=
    let key : Region := ⟨s.gpr .rdi, 16⟩
    let sched : Region := ⟨s.gpr .rsi, 104⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [key] ∧ s.wr = [sched] ∧ key.Disjoint sched ∧ ret.Disjoint sched
  post s s' := Spec.Idea.scheduleAt s'.mem (s.gpr .rsi) =
    Spec.Idea.expandKey (Spec.Idea.keyAt s.mem (s.gpr .rdi))
  pub := PublicRegs [.rdi, .rsi]

theorem expand_correct (s : State) (hs : expandContract.pre s) :
    ∃ t s', Exec isa expandKey s t s' ∧ abiPreserved s s' ∧ expandContract.post s s' := by
  obtain ⟨hrd, hwr, hsep, hret⟩ := hs
  obtain ⟨t, ht, hi⟩ := words_run s ⟨by rw [hrd]; simp, by rw [hwr]; simp, hsep⟩ 13 (by decide)
  obtain ⟨tr, s', he, hi⟩ : WP isa expandKey s (ExpInv s 13) := WP.of_runBlock ⟨t, ht, hi⟩
  refine ⟨tr, s', he, abiPreserved_of_exec (by lit_decide) he ⟨fun r hr => ?_, ?_⟩, schedule_eq s s' hi⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hi.regs _ (by decide)
  · exact hi.frame.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (by
      intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hret) (by decide)

def expandSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 16⟩]
  wr := [⟨0x2000, 104⟩]

theorem publicRegs_two (s₁ s₂ : State) : PublicRegs [.rdi, .rsi] s₁ s₂ ↔
    s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi := by
  simp [PublicRegs]

theorem expandKey_verified : Verified target expandKey (Spec.Idea.expandKeyContract abi) := by
  refine Verified.of_correct expand_correct (expandKey_constantTime _) ?_
  sig_implies [Spec.Idea.expandKeyContract, Spec.Idea.expandKeySig, Spec.Idea.expandKeyPost, abi,
    argRegs, expandContract, publicRegs_two] [expandSat] using expandSat

end VG.Proof.Idea.X86_64

end

end

/-! ### `Idea.X86_64.Invert`, which only this module used -/

section

/-!
# IDEA decryption subkeys on x86-64

Each decryption subkey is a copy, the negation or the inverse of an
encryption subkey (`invertKey_getD`, `Impl.Idea.invOp`), computed into
`rdx` (`invWord_ok`), placed in its 16 bits of `r10` (`invPlace`), and stored a
quadword at a time (`invQuad_ok`). The inverse (`inverse_ok`) is
`a ^ (2¹⁶ - 1)`, from `a ^ (2ⁿ - 1)` for `n` = 1, 2, 4, 8 (`dblLoop_ok`), each squared
`n` times (`sqLoop_ok`). The proofs run the code with the inverse's inline, and
`invertKey`, which calls it, meets its contract by `Verified.of_inlineAll_ct`.
-/

@[expose] public section

namespace VG.Proof.Idea.X86_64

open VG VG.X86_64 VG.Impl.Idea.X86_64 VG.Impl.Idea

/-- The registers computing a decryption subkey writes. -/
abbrev invWrites : List Reg := [.rax, .rcx, .rdx, .r9, .r11]

theorem loadKey_run (z : Spec.Idea.Schedule) (r : Reg) {k : Nat} (hk : k < 52) (t : State)
    (hz : KeyOk z t) :
    ∃ t', runBlock isa (loadKey r k) t = some t' ∧ (t'.gpr r).setWidth 16 = z.getD k 0 ∧
      Keep [r] t t' := by
  unfold loadKey
  split
  · rename_i h
    have k₁ := hz.low k h
    refine ⟨t.setReg r (t.mem.readW (t.ea (at_ .rdi (2 * k))) 64), ?_, ?_, ?_⟩
    · simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, State.load64, isa, k₁.1,
        ↓reduceIte, Option.map_some]
    · rw [RegUpd.gpr_setReg_self, k₁.2]
    · refine keep_reg_of (fun q hq => ?_) rfl rfl rfl
      simp only [List.mem_singleton] at hq
      exact RegUpd.gpr_setReg_of_ne _ _ hq
  · rename_i h
    have k₁ := hz.low 48 (by decide)
    simp only [Nat.reduceMul] at k₁
    have l := hz.last (k - 48) (by omega_using [hk])
    rw [show 48 + (k - 48) = k by omega_using [h]] at l
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execShift, readSrc, State.load64, isa,
      k₁.1, ↓reduceIte, Option.map_some, RegUpd.gpr_setReg_self, show 1 ≤ 16 * (k - 48) by omega_using [h],
      show 16 * (k - 48) ≤ 63 by omega_using [hk], and_self,
      Option.some.injEq, exists_eq_left', l, true_and]
    refine keep_reg_of (fun q hq => ?_) rfl rfl rfl
    simp only [List.mem_singleton] at hq
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hq, ite_false]

/-- The product `p` of two residues modulo 2¹⁶ + 1, as `mulRes` reduces it. -/
theorem reduceBorrow (p : Nat) (hp : p ≤ 2 ^ 32) :
    (BitVec.ofNat 64 p &&& (65535 : BitVec 64)) - BitVec.ofNat 64 p >>> 16 +
      ((0 - (BitVec.ofBool (decide ((BitVec.ofNat 64 p &&& (65535 : BitVec 64)).toNat <
        (BitVec.ofNat 64 p >>> 16).toNat))).setWidth 64) &&& (65537 : BitVec 64)) = BitVec.ofNat 64 (p % 65537) := by
  have hlo : (BitVec.ofNat 64 p &&& (65535 : BitVec 64)).toNat = p % 65536 := by
    rw [mask_toNat _ _ rfl, BitVec.toNat_ofNat]; omega_arith
  have hhi : (BitVec.ofNat 64 p >>> 16).toNat = p / 65536 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega_arith
  apply BitVec.eq_of_toNat_eq
  by_cases h : p % 65536 < p / 65536
  · rw [hlo, hhi, decide_eq_true h, show (0 - (BitVec.ofBool true).setWidth 64 : BitVec 64) &&& 65537 = 65537 from by decide,
      BitVec.toNat_add, BitVec.toNat_sub, hlo, hhi, BitVec.toNat_ofNat, show (65537 : BitVec 64).toNat = 65537 from rfl]
    have hd := Nat.div_add_mod p 65536
    have hH : p / 65536 ≤ 65536 := Nat.div_le_of_le_mul hp
    generalize p / 65536 = H at hd hH h ⊢
    generalize p % 65536 = L at hd h ⊢
    subst hd
    rw [show 65536 * H + L = 65537 * (H - 1) + (L + 65537 - H) by omega_using [h, hH], Nat.mul_add_mod,
      Nat.mod_eq_of_lt (show L + 65537 - H < 65537 by omega_using [h])]
    omega_using [h, hH]
  · rw [hlo, hhi, decide_eq_false h, show (0 - (BitVec.ofBool false).setWidth 64 : BitVec 64) &&& 65537 = 0 from by decide,
      show ∀ z : BitVec 64, z + 0 = z from BitVec.add_zero, BitVec.toNat_sub, hlo, hhi, BitVec.toNat_ofNat]
    omega_arith

theorem signExtend_fermat : BitVec.signExtend 64 (65537 : BitVec 32) = 65537 := by decide

theorem mulRes_run {src : Reg} {x y : Nat} (hx : x ≤ 65536) (hy : y ≤ 65536) (t : State)
    (hrdx : t.gpr .rdx = BitVec.ofNat 64 x) (hs : t.gpr src = BitVec.ofNat 64 y) :
    ∃ t', runBlock isa (mulRes src) t = some t' ∧ t'.gpr .rdx = BitVec.ofNat 64 (x * y % 65537) ∧
      Keep [.rax, .rdx] t t' := by
  simp only [mulRes, runBlock_cons, runStep_some, runBlock_nil, reduceExec, execAlu, execShift, execImul,
    readSrc, isa, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, RegUpd.cf_setReg, RegUpd.cf_arithFlags,
    ↓reduceIte, reduceCtorEq, Nat.reduceLeDiff, and_self, Option.map_some, signExtend_fermat,
    signExtend_mask, BitVec.ofInt_mul, BitVec.ofInt_toInt, Option.bind_some, Option.some.injEq, exists_eq_left',
    hrdx, hs, ← BitVec.ofNat_mul, BitVec.sub_self]
  refine ⟨reduceBorrow (x * y) (Nat.le_trans (Nat.mul_le_mul hx hy) (by decide)), fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr.1, hr.2, ite_false]

/-- `a ^ e` modulo 2¹⁶ + 1, for `a` a word's residue. -/
def pw (a : Spec.Idea.Word) (e : Nat) : Nat := Spec.Idea.residue a ^ e % 65537

theorem pw_le (a : Spec.Idea.Word) (e : Nat) : pw a e ≤ 65536 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem pw_mul (a : Spec.Idea.Word) (e f : Nat) : pw a e * pw a f % 65537 = pw a (e + f) := by
  rw [pw, pw, pw, ← Nat.mul_mod, ← Nat.pow_add]

theorem pw_inv (a : Spec.Idea.Word) : (BitVec.ofNat 64 (pw a (2 ^ 16 - 1))).setWidth 16 = Spec.Idea.inv a := by
  rw [Spec.Idea.inv, powMod_eq, show 2 ^ 16 + 1 = 65537 from rfl, pw]
  exact BitVec.setWidth_ofNat_of_le (by decide) _

/-- The registers `inverse` writes. -/
abbrev inverseWrites : List Reg := [.rax, .rcx, .rdx, .r9, .r11]

/-- `c` squarings remain of `n`, from `a ^ e`. -/
structure SqLoop (a : Spec.Idea.Word) (e n : Nat) (t₀ : State) (c : Nat) (t : State) : Prop where
  pos : 1 ≤ c
  le : c ≤ n
  r11 : t.gpr .r11 = BitVec.ofNat 64 c
  rdx : t.gpr .rdx = BitVec.ofNat 64 (pw a (e * 2 ^ (n - c)))
  keep : Keep [.rax, .rdx, .r11] t₀ t

theorem dec_run (t : State) :
    runBlock isa [.alu .sub .r11 (.imm 1)] t =
      some ((arithFlags t (t.gpr .r11 - 1) ((t.gpr .r11).toNat < 1) (subOverflow (t.gpr .r11) 1 (t.gpr .r11 - 1))).setReg .r11
        (t.gpr .r11 - 1)) := by
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, isa, Option.bind_some, signExtend_one]
  rfl

theorem sqLoop_ok (a : Spec.Idea.Word) (e n : Nat) (hn : n < 2 ^ 32) (t₀ : State) (c : Nat) (t : State)
    (hi : SqLoop a e n t₀ c t) :
    WP isa (.loop (.block (mulRes .rdx ++ ([.alu .sub .r11 (.imm 1)] : List Instr))) .ne) t (fun t' =>
      t'.gpr .rdx = BitVec.ofNat 64 (pw a (e * 2 ^ n)) ∧ Keep [.rax, .rdx, .r11] t₀ t') := by
  refine WP.loop (M := isa) (SqLoop a e n t₀) (fun c t hi => ?_) c t hi
  obtain ⟨t₁, h₁, v₁, e₁⟩ := mulRes_run (src := .rdx) (pw_le a _) (pw_le a _) t hi.rdx hi.rdx
  refine WP.of_runBlock ⟨_, run_append h₁ (dec_run t₁), ?_⟩
  have hpos := hi.pos; have hle := hi.le
  have r11₁ : t₁.gpr .r11 - 1 = BitVec.ofNat 64 (c - 1) := by
    rw [e₁.reg .r11 (by decide), hi.r11]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
    omega_arith
  have hv : t₁.gpr .rdx = BitVec.ofNat 64 (pw a (e * 2 ^ (n - c + 1))) := by
    rw [v₁, pw_mul, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
  have keep' : Keep [.rax, .rdx, .r11] t₀ ((arithFlags t₁ (t₁.gpr .r11 - 1) ((t₁.gpr .r11).toNat < 1)
      (subOverflow (t₁.gpr .r11) 1 (t₁.gpr .r11 - 1))).setReg .r11 (t₁.gpr .r11 - 1)) :=
    hi.keep.trans ((e₁.mono (by decide)).trans (keep_reg_of (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hq.2.2, ite_false]) rfl rfl rfl))
  rw [r11₁] at keep' ⊢
  simp only [eval, RegUpd.zf_setReg, RegUpd.zf_arithFlags, Option.map_some, Option.some.injEq]
  by_cases hlast : c = 1
  · left
    subst hlast
    refine ⟨by decide, ?_, keep'⟩
    rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), RegUpd.gpr_arithFlags, hv, show n - 1 + 1 = n by omega_using [hle]]
  · right
    refine ⟨?_, c - 1, by omega_using [hpos], by omega_using [hpos, hlast], by omega_using [hle], ?_, ?_, keep'⟩
    · have h : (BitVec.ofNat 64 (c - 1) == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at this
        omega_arith
      rw [h]; rfl
    · exact RegUpd.gpr_setReg_self _ _ _
    · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), RegUpd.gpr_arithFlags, hv,
        show n - c + 1 = n - (c - 1) by omega_using [hpos, hle]]

/-- `k` doublings of `n` done: `rcx` is `n = 2ᵏ`, and `rdx` is `a ^ (2ⁿ - 1)`. -/
structure DblLoop (a : Spec.Idea.Word) (t₀ : State) (c : Nat) (t : State) : Prop where
  pos : 1 ≤ c
  le : c ≤ 4
  rcx : t.gpr .rcx = BitVec.ofNat 64 (2 ^ (4 - c))
  rdx : t.gpr .rdx = BitVec.ofNat 64 (pw a (2 ^ 2 ^ (4 - c) - 1))
  keep : Keep inverseWrites t₀ t

theorem tail_dbl (t : State) :
    ∃ t', runBlock isa [.alu .add .rcx (.reg .rcx), .alu .cmp .rcx (.imm 16)] t = some t' ∧
      t'.gpr .rcx = t.gpr .rcx + t.gpr .rcx ∧ t'.zf = some (t.gpr .rcx + t.gpr .rcx - 16 == 0) ∧
      Keep [.rcx] t t' := by
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, isa, Option.bind_some,
    show BitVec.signExtend 64 (16 : BitVec 32) = 16 by decide, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
    RegUpd.zf_arithFlags, ↓reduceIte, Option.some.injEq, exists_eq_left', true_and]
  refine keep_reg_of (fun q hq => ?_) rfl rfl rfl
  simp only [List.mem_singleton] at hq
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hq, ite_false]

theorem two_pow_le : ∀ c < 5, 1 ≤ c → 2 ^ (4 - c) ≤ 8 ∧ 2 ^ (4 - c) + 2 ^ (4 - c) = 2 ^ (4 - (c - 1)) := by decide

theorem dblLoop_ok (a : Spec.Idea.Word) (t₀ : State) (c : Nat) (t : State) (hi : DblLoop a t₀ c t) :
    WP isa (.loop
        (.seq (.block [.mov .r9 (.reg .rdx), .mov .r11 (.reg .rcx)])
          (.seq (.loop (.block (mulRes .rdx ++ ([.alu .sub .r11 (.imm 1)] : List Instr))) .ne)
            (.block (mulRes .r9 ++ ([.alu .add .rcx (.reg .rcx), .alu .cmp .rcx (.imm 16)] : List Instr)))))
        .ne) t (fun t' =>
      t'.gpr .rdx = BitVec.ofNat 64 (pw a (2 ^ 16 - 1)) ∧ Keep inverseWrites t₀ t') := by
  refine WP.loop (M := isa) (DblLoop a t₀) (fun c t hi => ?_) c t hi
  obtain ⟨hn8, hnn⟩ := two_pow_le c (Nat.lt_succ_of_le hi.le) hi.pos
  have hpos := hi.pos; have hle := hi.le; have hrcx := hi.rcx; have hrdx := hi.rdx
  have hn0 := Nat.two_pow_pos (4 - c)
  generalize hn : 2 ^ (4 - c) = n at hn8 hnn hrcx hrdx hn0
  have hp1 := Nat.one_le_two_pow (n := n)
  have he : (2 ^ n - 1) * 2 ^ n + (2 ^ n - 1) = 2 ^ (n + n) - 1 := by
    rw [Nat.pow_add, Nat.sub_mul, Nat.one_mul]
    have := Nat.mul_le_mul_right (2 ^ n) hp1
    omega_using [this, hp1]
  apply WP.seq
  refine WP.of_runBlock ⟨(t.setReg .r9 (t.gpr .rdx)).setReg .r11 (t.gpr .rcx), by
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, isa, Option.map_some,
      RegUpd.gpr_setReg, reduceCtorEq, ↓reduceIte], ?_⟩
  apply WP.seq
  refine WP.mono (sqLoop_ok a (2 ^ n - 1) n (by omega_using [hn8]) _ n _ ⟨hn0, Nat.le_refl _, ?_, ?_,
    fun _ _ => rfl, rfl, rfl, rfl⟩) fun t₂ ⟨v₂, e₂⟩ => ?_
  · rw [RegUpd.gpr_setReg_self, hrcx]
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), RegUpd.gpr_setReg_of_ne _ _ (by decide), hrdx, Nat.sub_self,
      Nat.pow_zero, Nat.mul_one]
  obtain ⟨t₃, h₃, v₃, e₃⟩ := mulRes_run (src := .r9) (pw_le a _) (pw_le a (2 ^ n - 1)) t₂ v₂ (by
    rw [e₂.reg .r9 (by decide), RegUpd.gpr_setReg_of_ne _ _ (by decide), RegUpd.gpr_setReg_self, hrdx])
  obtain ⟨t₄, h₄, rcx₄, zf₄, e₄⟩ := tail_dbl t₃
  refine WP.of_runBlock ⟨t₄, run_append h₃ h₄, ?_⟩
  have rcx₃ : t₃.gpr .rcx + t₃.gpr .rcx = BitVec.ofNat 64 (n + n) := by
    rw [e₃.reg .rcx (by decide), e₂.reg .rcx (by decide), RegUpd.gpr_setReg_of_ne _ _ (by decide),
      RegUpd.gpr_setReg_of_ne _ _ (by decide), hrcx, BitVec.ofNat_add]
  have rdx₄ : t₄.gpr .rdx = BitVec.ofNat 64 (pw a (2 ^ (n + n) - 1)) := by
    rw [e₄.reg .rdx (by decide), v₃, pw_mul, he]
  have keep₁ : Keep inverseWrites t ((t.setReg .r9 (t.gpr .rdx)).setReg .r11 (t.gpr .rcx)) :=
    keep_reg_of (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [RegUpd.gpr_setReg_of_ne _ _ hq.2.2.2.2, RegUpd.gpr_setReg_of_ne _ _ hq.2.2.2.1]) rfl rfl rfl
  have keep' : Keep inverseWrites t₀ t₄ := hi.keep.trans (keep₁.trans ((e₂.mono (by decide)).trans
    ((e₃.mono (by decide)).trans (e₄.mono (by decide)))))
  rw [rcx₃] at rcx₄ zf₄
  rw [hnn] at rcx₄ zf₄ rdx₄
  clear he hnn hn hn0 hn8 hp1 hrcx hrdx v₂ e₂ v₃ e₃ h₃ h₄ rcx₃ e₄ keep₁
  by_cases hlast : c = 1
  · left
    subst hlast
    rw [show 2 ^ (4 - (1 - 1)) = 16 from rfl] at rdx₄
    exact ⟨by simp only [eval, zf₄]; decide, rdx₄, keep'⟩
  · right
    refine ⟨?_, c - 1, by omega_using [hpos], ⟨by omega_using [hpos, hlast], by omega_using [hle], rcx₄, rdx₄, keep'⟩⟩
    simp only [eval, zf₄]
    have : ∀ c < 5, 1 ≤ c → c ≠ 1 → (Option.map (!·) (some (BitVec.ofNat 64 (2 ^ (4 - (c - 1))) - 16 == 0))) = some true := by
      decide
    exact this c (Nat.lt_succ_of_le hle) hpos hlast

theorem inverse_ok (t : State) :
    WP isa inverse t (fun t' => t'.gpr .rdx = (Spec.Idea.inv ((t.gpr .rdx).setWidth 16)).setWidth 64 ∧
      Keep inverseWrites t t') := by
  obtain ⟨t₁, h₁, rdx₁, rcx₁, e₁⟩ : ∃ t₁, runBlock isa [.alu .sub .rdx (.imm 1), .alu .and .rdx (.imm 0xffff),
      .alu .add .rdx (.imm 1), .mov32 .rcx (.imm 1)] t = some t₁ ∧
      t₁.gpr .rdx = ((t.gpr .rdx - 1) &&& 65535) + 1 ∧ t₁.gpr .rcx = 1 ∧ Keep [.rcx, .rdx] t t₁ := by
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, readSrc32, isa, signExtend_one,
      signExtend_mask, Option.map_some, Option.bind_some, State.setReg32, RegUpd.gpr_setReg,
      reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left', true_and]
    refine ⟨by rfl, keep_reg_of (fun q hq => ?_) rfl rfl rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hq.1, hq.2, ite_false]
  apply WP.seq
  refine WP.of_runBlock ⟨t₁, h₁, ?_⟩
  apply WP.seq
  refine WP.mono (dblLoop_ok ((t.gpr .rdx).setWidth 16) t₁ 4 t₁ ⟨by decide, by decide, rcx₁, ?_,
    fun _ _ => rfl, rfl, rfl, rfl⟩) fun t₂ ⟨v₂, e₂⟩ => ?_
  · apply BitVec.eq_of_toNat_eq
    rw [rdx₁, prep_toNat _ _ rfl, BitVec.toNat_ofNat, show 2 ^ 2 ^ (4 - 4) - 1 = 1 from rfl, pw, Nat.pow_one]
    have := residue_le ((t.gpr .rdx).setWidth 16)
    omega_using [this]
  · refine WP.of_runBlock ⟨(arithFlags t₂ (t₂.gpr .rdx &&& 65535) false false).setReg .rdx (t₂.gpr .rdx &&& 65535), by
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, isa, Option.bind_some,
        signExtend_mask], ?_, ?_⟩
    · rw [RegUpd.gpr_setReg_self, mask_setWidth, v₂, pw_inv]
    · refine (e₁.mono (by decide)).trans (e₂.trans ⟨fun q hq => ?_, rfl, rfl, rfl⟩)
      rw [RegUpd.gpr_setReg_of_ne _ _ (by intro h; subst h; exact hq (by decide))]; rfl

theorem invWord_ok (z : Spec.Idea.Schedule) {n : Nat} (hn : n < 52) (t : State) (hz : KeyOk z t) :
    WP isa (invWord inverse n) t (fun t' =>
      t'.gpr .rdx = ((Spec.Idea.invertKey z).getD n 0).setWidth 64 ∧ Keep invWrites t t') := by
  rw [invertKey_getD z hn]
  have hk := invOp_lt hn
  unfold invWord
  rcases hop : invOp n with ⟨op, k⟩
  rw [hop] at hk
  cases op with
  | copy =>
    obtain ⟨t₁, h₁, v₁, e₁⟩ := loadKey_run z .rdx hk t hz
    refine WP.of_runBlock ⟨(arithFlags t₁ (t₁.gpr .rdx &&& 65535) false false).setReg .rdx
      (t₁.gpr .rdx &&& 65535), run_append h₁ (by
        simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, isa,
          Option.bind_some, signExtend_mask]), ?_, ?_⟩
    · rw [RegUpd.gpr_setReg_self, mask_setWidth, v₁]; rfl
    · refine (e₁.mono (by decide)).trans ⟨fun q hq => ?_, rfl, rfl, rfl⟩
      rw [RegUpd.gpr_setReg_of_ne _ _ (by intro h; subst h; exact hq (by decide))]; rfl
  | neg =>
    obtain ⟨t₁, h₁, v₁, e₁⟩ := loadKey_run z .r11 hk t hz
    obtain ⟨t₂, h₂, v₂, e₂⟩ : ∃ t₂, runBlock isa [.alu32 .xor .rdx (.reg .rdx), .alu .sub .rdx (.reg .r11),
        .alu .and .rdx (.imm 0xffff)] t₁ = some t₂ ∧
        t₂.gpr .rdx = (0 - t₁.gpr .r11) &&& 65535 ∧ Keep [.rdx] t₁ t₂ := by
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, RegUpd.execAlu32_xor_self, isa,
        Option.bind_some, signExtend_mask, State.setReg32, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
        reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left']
      refine ⟨by rfl, keep_reg_of (fun q hq => ?_) rfl rfl rfl⟩
      simp only [List.mem_singleton] at hq
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hq, ite_false]
    refine WP.of_runBlock ⟨t₂, run_append h₁ h₂, ?_, ?_⟩
    · rw [v₂, neg_mask, v₁]; rfl
    · exact (e₁.mono (by decide)).trans (e₂.mono (by decide))
  | inv =>
    apply WP.seq
    obtain ⟨t₁, h₁, v₁, e₁⟩ := loadKey_run z .rdx hk t hz
    refine WP.of_runBlock ⟨t₁, h₁, WP.mono (inverse_ok t₁) fun t₂ ⟨v₂, e₂⟩ => ⟨?_, ?_⟩⟩
    · rw [v₂, v₁]; rfl
    · exact (e₁.mono (by decide)).trans e₂

/-- Decryption subkey `n` of `z`. -/
abbrev dk (z : Spec.Idea.Schedule) (n : Nat) : Spec.Idea.Word := (Spec.Idea.invertKey z).getD n 0

/-- `r10` holds the first `i` decryption subkeys of quadword `q`, and zeros above. -/
def Acc (z : Spec.Idea.Schedule) (q i : Nat) (t : State) : Prop :=
  ∀ p < 64, (t.gpr .r10).getLsbD p =
    if p < 16 * i then (dk z (4 * q + p / 16)).getLsbD (p % 16) else false

theorem invPlace_run (z : Spec.Idea.Schedule) (q i : Nat) (hi : i < 4) (t : State)
    (hrdx : t.gpr .rdx = (dk z (4 * q + i)).setWidth 64) (hacc : i = 0 ∨ Acc z q i t) :
    ∃ t', runBlock isa (invPlace (4 * q + i)) t = some t' ∧ Acc z q (i + 1) t' ∧
      Keep [.rdx, .r10] t t' := by
  unfold invPlace
  split
  · rename_i h
    have hi0 : i = 0 := by omega_using [hi, h]
    subst hi0
    refine ⟨t.setReg .r10 (t.gpr .rdx), by
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, isa, Option.map_some], ?_, ?_⟩
    · intro p hp
      rw [RegUpd.gpr_setReg_self, hrdx, BitVec.getLsbD_setWidth, decide_eq_true hp, Bool.true_and,
        Nat.add_zero]
      by_cases hp16 : p < 16
      · rw [ite_eq_left (by omega_using [hp16]), Nat.div_eq_of_lt hp16, Nat.mod_eq_of_lt hp16, Nat.add_zero]
      · rw [ite_eq_right (by omega_using [hp16])]; exact BitVec.getLsbD_of_ge _ _ (by omega_using [hp16])
    · refine keep_reg_of (fun r hr => ?_) rfl rfl rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact RegUpd.gpr_setReg_of_ne _ _ hr.2
  · rename_i h
    have hi0 : i ≠ 0 := by omega_using [h]
    have hacc' := hacc.resolve_left hi0
    have hm : (4 * q + i) % 4 = i := by omega_using [hi]
    rw [hm]
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, execShift, readSrc, isa,
      Option.bind_some, show 1 ≤ 16 * i by omega_using [h], show 16 * i ≤ 63 by omega_using [hi], and_self, ↓reduceIte,
      RegUpd.gpr_setReg, RegUpd.gpr_setFlags, reduceCtorEq,
      Option.some.injEq, exists_eq_left']
    refine ⟨fun p hp => ?_, keep_reg_of (fun r hr => ?_) rfl rfl rfl⟩
    · rw [RegUpd.gpr_setReg_self, BitVec.getLsbD_or, hacc' p hp, hrdx, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth]
      by_cases h1 : p < 16 * i
      · simp [h1, show p < 16 * (i + 1) by omega_using [h1]]
      · by_cases h2 : p < 16 * (i + 1)
        · simp [h1, h2, hp, show p - 16 * i < 64 by omega_using [hp], show 4 * q + p / 16 = 4 * q + i by omega_using [h1, h2],
            show p % 16 = p - 16 * i by omega_using [h1, h2]]
        · simp only [h1, h2, ↓reduceIte, Bool.false_or]
          rw [BitVec.getLsbD_of_ge (dk z (4 * q + i)) _ (by omega_using [h2])]
          simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

/-- The registers computing a quadword of decryption subkeys writes. -/
abbrev quadWrites : List Reg := [.rax, .rcx, .rdx, .r9, .r10, .r11]

theorem quadWord_ok (z : Spec.Idea.Schedule) (q i : Nat) (hq : q < 13) (hi : i < 4) (t : State)
    (hz : KeyOk z t) (hacc : i = 0 ∨ Acc z q i t) {rest : Prog isa} {Q : State → Prop}
    (hrest : ∀ t', Acc z q (i + 1) t' → Keep quadWrites t t' → WP isa rest t' Q) :
    WP isa (.seq (invWord inverse (4 * q + i)) (.seq (.block (invPlace (4 * q + i))) rest)) t Q := by
  apply WP.seq
  refine WP.mono (invWord_ok z (by omega_using [hq, hi]) t hz) fun t₁ ⟨v₁, e₁⟩ => ?_
  apply WP.seq
  have hacc₁ : i = 0 ∨ Acc z q i t₁ := by
    rcases hacc with h | h
    · exact Or.inl h
    · right; intro p hp; rw [e₁.reg .r10 (by decide)]; exact h p hp
  obtain ⟨t₂, h₂, a₂, e₂⟩ := invPlace_run z q i hi t₁ v₁ hacc₁
  exact WP.of_runBlock ⟨t₂, h₂, hrest t₂ a₂ ((e₁.mono (by decide)).trans (e₂.mono (by decide)))⟩

/-- What `vg_idea_invert_key` needs of its state: the encryption subkeys (104
bytes at `rdi`) readable, the decryption subkeys (104 bytes at `rsi`)
writable, apart. -/
structure InvPre (s : State) : Prop where
  sched : ⟨s.gpr .rdi, 104⟩ ∈ s.rd ++ s.wr
  out : ⟨s.gpr .rsi, 104⟩ ∈ s.wr
  sep : (⟨s.gpr .rdi, 104⟩ : Region).Disjoint ⟨s.gpr .rsi, 104⟩

/-- After `q` quadwords of decryption subkeys. -/
structure QInv (s₀ : State) (q : Nat) (t : State) : Prop where
  rdi : t.gpr .rdi = s₀.gpr .rdi
  rsi : t.gpr .rsi = s₀.gpr .rsi
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  regs : ∀ r ∈ [Reg.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15], t.gpr r = s₀.gpr r
  frame : Frame [⟨s₀.gpr .rsi, 8 * q⟩] s₀.mem t.mem
  words : ∀ i < q, ∀ p < 64, (t.mem.readW (s₀.gpr .rsi + BitVec.ofNat 64 (8 * i)) 64).getLsbD p =
    (dk (Spec.Idea.scheduleAt s₀.mem (s₀.gpr .rdi)) (4 * i + p / 16)).getLsbD (p % 16)

theorem QInv.keyOk {s₀ t : State} {q : Nat} (hp : InvPre s₀) (hi : QInv s₀ q t) (hq : q ≤ 13) :
    KeyOk (Spec.Idea.scheduleAt s₀.mem (s₀.gpr .rdi)) t := by
  have h := keyOk_of t (by rw [hi.rdi, hi.rd, hi.wr]; exact hp.sched)
  rwa [hi.rdi, scheduleAt_congr (frame_bytes hi.frame (by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact hp.sep.sub_right (Region.sub_prefix (by omega_using [hq]))) (by decide))] at h

theorem invQuad_ok (s₀ : State) (hp : InvPre s₀) (q : Nat) (hq : q < 13) (t : State)
    (hi : QInv s₀ q t) : WP isa (invQuad inverse q) t (QInv s₀ (q + 1)) := by
  have hz := hi.keyOk hp (by omega_using [hq])
  simp only [invQuad, show List.range 4 = [0, 1, 2, 3] from rfl, List.foldr_cons, List.foldr_nil]
  refine quadWord_ok _ q 0 hq (by decide) t hz (Or.inl rfl) fun t₁ a₁ e₁ => ?_
  refine quadWord_ok _ q 1 hq (by decide) t₁ (hz.keep e₁ (by decide)) (Or.inr a₁) fun t₂ a₂ e₂ => ?_
  refine quadWord_ok _ q 2 hq (by decide) t₂ ((hz.keep e₁ (by decide)).keep e₂ (by decide)) (Or.inr a₂)
    fun t₃ a₃ e₃ => ?_
  refine quadWord_ok _ q 3 hq (by decide) t₃
    (((hz.keep e₁ (by decide)).keep e₂ (by decide)).keep e₃ (by decide)) (Or.inr a₃)
    fun t₄ a₄ e₄ => ?_
  have e := e₁.trans (e₂.trans (e₃.trans e₄))
  have hw : InRegions t₄.wr (t₄.ea (at_ .rsi (8 * q))) 8 := by
    rw [ea_at, e.reg .rsi (by decide), e.wr, hi.wr, hi.rsi]
    exact ⟨_, hp.out, Offset.contains_base _ (by omega_using [hq]) (by omega_using [hq])⟩
  have ea₄ : t₄.ea (at_ .rsi (8 * q)) = s₀.gpr .rsi + BitVec.ofNat 64 (8 * q) := by
    rw [ea_at, e.reg .rsi (by decide), hi.rsi]
  refine WP.of_runBlock ⟨{ t₄ with mem := t₄.mem.writeW (t₄.ea (at_ .rsi (8 * q))) (t₄.gpr .r10) },
    by simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.store64, isa, hw, ↓reduceIte],
    ?_⟩
  have sub : ∀ r ∈ [Reg.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15], r ∉ quadWrites := by decide
  refine ⟨(e.reg .rdi (by decide)).trans hi.rdi, (e.reg .rsi (by decide)).trans hi.rsi,
    e.rd.trans hi.rd, e.wr.trans hi.wr, fun r hr => (e.reg r (sub r hr)).trans (hi.regs r hr), ?_, ?_⟩
  · show Frame _ s₀.mem (t₄.mem.writeW _ _)
    rw [e.mem, ea₄]
    refine (hi.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩).writeW
      (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using []) (by omega_using [hq]))
    simp only [List.mem_singleton] at hr; subst hr
    exact Region.sub_prefix (by omega_using [])
  · intro i hiq p hp64
    show ((t₄.mem.writeW _ _).readW _ 64).getLsbD p = _
    rw [e.mem, ea₄]
    by_cases he : i = q
    · subst he
      rw [Mem.readW_writeW_self64, a₄ p hp64, ite_eq_left (by omega_using [hp64])]
    · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [he]) (by omega_using [hq, hiq]) (by omega_using [hq])) (by decide)]
      exact hi.words i (by omega_using [hiq, he]) p hp64

/-- Quadwords `q … q + n - 1`. -/
def quads (q n : Nat) : Prog isa :=
  (List.range' q n).foldr (fun q rest => .seq (invQuad inverse q) rest) (.block [])

theorem quads_ok (s₀ : State) (hp : InvPre s₀) :
    ∀ n q, q + n = 13 → ∀ t, QInv s₀ q t → WP isa (quads q n) t (QInv s₀ 13)
  | 0, q, h, t, hi => by
    rw [Nat.add_zero] at h; subst h
    exact WP.block_nil hi
  | n + 1, q, h, t, hi => by
    simp only [quads, List.range'_succ, List.foldr_cons]
    apply WP.seq
    exact WP.mono (invQuad_ok s₀ hp q (by omega_using [h]) t hi) fun t₁ h₁ =>
      quads_ok s₀ hp n (q + 1) (by omega_using [h]) t₁ h₁

theorem invertKey_inlineAll : invertKey.inlineAll = quads 0 13 := by kernel_rfl

/-- `vg_idea_invert_key` on x86-64. -/
def invertContract : Contract isa where
  pre s :=
    let sched : Region := ⟨s.gpr .rdi, 104⟩
    let out : Region := ⟨s.gpr .rsi, 104⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [sched] ∧ s.wr = [out] ∧ sched.Disjoint out ∧ ret.Disjoint out
  post s s' := Spec.Idea.scheduleAt s'.mem (s.gpr .rsi) =
    Spec.Idea.invertKey (Spec.Idea.scheduleAt s.mem (s.gpr .rdi))
  pub := PublicRegs [.rdi, .rsi, .rsp]

theorem invert_correct (s : State) (hs : invertContract.pre s) :
    ∃ t s', Exec isa invertKey.inlineAll s t s' ∧ abiPreserved s s' ∧ invertContract.post s s' := by
  obtain ⟨hrd, hwr, hsep, hret⟩ := hs
  have hp : InvPre s := ⟨by rw [hrd]; simp, by rw [hwr]; simp, hsep⟩
  obtain ⟨tr, s', he, hi⟩ := quads_ok s hp 13 0 rfl s ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl,
    Frame.refl _ _, fun i hi => absurd hi (by omega_using [])⟩
  rw [← invertKey_inlineAll] at he
  refine ⟨tr, s', he, abiPreserved_of_exec (by lit_decide) he ⟨fun r hr => ?_, ?_⟩, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hi.regs _ (by decide)
  · exact hi.frame.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (by
      intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hret) (by decide)
  · show Spec.Idea.scheduleAt s'.mem (s.gpr .rsi) = _
    apply Vector.ext
    intro n hn
    rw [← getD_lt _ 0 hn, ← getD_lt _ 0 hn]
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [scheduleAt_getLsbD _ _ hn hb, hi.words (n / 4) (by omega_using [hn]) _ (by omega_using [hb]),
      show 4 * (n / 4) + (16 * (n % 4) + b) / 16 = n by omega_using [hb],
      show (16 * (n % 4) + b) % 16 = b by omega_using [hb]]

def invertSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 104⟩]
  wr := [⟨0x2000, 104⟩]

theorem publicRegs_three (s₁ s₂ : State) : PublicRegs [.rdi, .rsi, .rsp] s₁ s₂ ↔
    s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rsp = s₂.gpr .rsp := by
  simp [PublicRegs]

theorem invert_implies : invertContract.Implies (Spec.Idea.invertKeyContract abi 8) := by
  sig_implies [Spec.Idea.invertKeyContract, Spec.Idea.invertKeySig, Spec.Idea.invertKeyPost, abi,
    argRegs, invertContract, publicRegs_three] [invertSat] using invertSat

theorem invertKey_verified : Verified target invertKey (Spec.Idea.invertKeyContract abi 8) :=
  Verified.of_inlineAll_ct (d := 1) (by lit_decide) (by decide) invert_correct (invertKey_constantTime _)
    invert_implies (fun _ h => Sig.clearN_of_pre (d := 0) h) (fun s b hv u hs hp => by
      obtain ⟨-, hwr, -, -⟩ := invert_implies.pre s hs
      have hc := Sig.clearN_of_pre (d := 0) hs
      refine Eq.trans (scheduleAt_congr fun i hi => ?_) hp
      have hn := hc ⟨s.gpr .rsi, 104⟩ (by rw [hwr]; simp) (s.gpr .rsi + BitVec.ofNat 64 i)
        (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))
      simp only [State.patch, overlay, hn, ite_false])

end VG.Proof.Idea.X86_64

end

end

/-!
# IDEA on x86-64, without secret residue

Key expansion and inversion and the ECB, CBC, CFB64 and OFB functions, each followed by
`Impl.Scrub.X86_64.scrubSel` (`X86_64.Scrub.verifiedScrubbedSel`), which clears every
caller-saved register and the granules of its stack that the residue analysis
(`X86_64.RTaint`) finds may hold secrets. Their postconditions read the
memory on return only within the buffers (`X86_64.Scrub.PostOut`): the
schedule (`scheduleAt_congr`), the blocks or bytes of the data and the
chaining value.
-/

@[expose] public section

namespace VG.Proof.Idea.X86_64.Scrub

open VG.Spec.Idea VG.X86_64 VG.X86_64.Scrub VG.Proof.Idea.ScrubLocal

/-! ## Postconditions -/
theorem len_le (ln : BitVec 64) (k : Nat) :
    ((ArgWord.int abi.ptrBits).ofRaw ln).toNat * k ≤ ln.toNat * k :=
  Nat.le_refl _

theorem len_le1 (ln : BitVec 64) : ((ArgWord.int abi.ptrBits).ofRaw ln).toNat ≤ ln.toNat * Elem.u8.size :=
  Nat.le_of_eq (Nat.mul_one _).symm

theorem expandKeyOut (stack : Nat) : PostOut (expandKeyContract X86_64.abi stack) (expandKeySig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 1) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [expandKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    show scheduleAt m₂ sc = _
    rw [scheduleAt_of hb.2]
    exact h

theorem invertKeyOut (stack : Nat) : PostOut (invertKeyContract X86_64.abi stack) (invertKeySig.retBits 64) :=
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

theorem ecbOut (stack : Nat) : PostOut (ecbContract X86_64.abi stack) (ecbSig.retBits 64) :=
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

theorem cbcEncryptOut (stack : Nat) : PostOut (cbcEncryptChainedContract X86_64.abi stack) (cbcChainedSig.retBits 64) :=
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

theorem cbcDecryptOut (stack : Nat) : PostOut (cbcDecryptChainedContract X86_64.abi stack) (cbcChainedSig.retBits 64) :=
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

theorem cfbEncryptOut (stack : Nat) : PostOut (cfbEncryptContract X86_64.abi stack) (cfbSig.retBits 64) :=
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

theorem cfbDecryptOut (stack : Nat) : PostOut (cfbDecryptContract X86_64.abi stack) (cfbSig.retBits 64) :=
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

theorem ofbOut (stack : Nat) : PostOut (ofbContract X86_64.abi stack) (ofbSig.retBits 64) :=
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

theorem cfbEncryptFinalOut (stack : Nat) : PostOut (cfbEncryptFinalContract X86_64.abi stack) (cfbFinalSig.retBits 64) :=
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

theorem cfbDecryptFinalOut (stack : Nat) : PostOut (cfbDecryptFinalContract X86_64.abi stack) (cfbFinalSig.retBits 64) :=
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

theorem ofbFinalOut (stack : Nat) : PostOut (ofbFinalContract X86_64.abi stack) (ofbFinalSig.retBits 64) :=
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

/-! ## The registrations -/

/-- `vg_idea_expand_key`'s code. -/
abbrev expandKeyCode : Prog isa :=
  Impl.Idea.X86_64.expandKey

/-- `vg_idea_invert_key`'s code. -/
abbrev invertKeyCode : Prog isa :=
  Impl.Idea.X86_64.invertKey

/-- `vg_idea_ecb`'s code. -/
abbrev ecbCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 24 .rcx Impl.Idea.X86_64.ecb

/-- `vg_idea_cbc_encrypt_chained`'s code. -/
abbrev cbcEncryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cbcEncryptChained

/-- `vg_idea_cbc_decrypt_chained`'s code. -/
abbrev cbcDecryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cbcDecryptChained

/-- `vg_idea_cfb64_encrypt`'s code. -/
abbrev cfbEncryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbEncrypt

/-- `vg_idea_cfb64_decrypt`'s code. -/
abbrev cfbDecryptCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbDecrypt

/-- `vg_idea_cfb64_encrypt_final`'s code. -/
abbrev cfbEncryptFinalCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbEncryptFinal

/-- `vg_idea_cfb64_decrypt_final`'s code. -/
abbrev cfbDecryptFinalCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbDecryptFinal

/-- `vg_idea_ofb`'s code. -/
abbrev ofbCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.ofb

/-- `vg_idea_ofb_final`'s code. -/
abbrev ofbFinalCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.ofbFinal

/-! ## The functions as emitted -/

theorem expandKey_codeSp : (Impl.Idea.X86_64.expandKey).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- The residue analyses of the functions' code, in one kernel evaluation
(`taint_decide_sels`), which analyses the code they share once. -/
theorem residue :
    SelResidue Spec.Idea.expandKeyApi.sig 0 [] [] expandKeyCode ∧
    SelResidue Spec.Idea.invertKeyApi.sig 8 [] [] invertKeyCode ∧
    SelResidue Spec.Idea.ecbApi.sig 24 [] [(0, 2)] ecbCode ∧
    SelResidue Spec.Idea.cbcEncryptChainedApi.sig 192 [] [(8, 1)] cbcEncryptCode ∧
    SelResidue Spec.Idea.cbcDecryptChainedApi.sig 192 [] [(8, 1)] cbcDecryptCode ∧
    SelResidue Spec.Idea.cfbEncryptApi.sig 192 [] [(8, 1)] cfbEncryptCode ∧
    SelResidue Spec.Idea.cfbDecryptApi.sig 192 [] [(8, 1)] cfbDecryptCode ∧
    SelResidue Spec.Idea.cfbEncryptFinalApi.sig 192 [] [(8, 1)] cfbEncryptFinalCode ∧
    SelResidue Spec.Idea.cfbDecryptFinalApi.sig 192 [] [(8, 1)] cfbDecryptFinalCode ∧
    SelResidue Spec.Idea.ofbApi.sig 192 [] [(8, 1)] ofbCode ∧
    SelResidue Spec.Idea.ofbFinalApi.sig 192 [] [(8, 1)] ofbFinalCode := by
  taint_decide_sels

/-- `Spec.Idea.expandKeyApi`'s function as emitted (`Impl.Idea.X86_64.Fn.expandKey`) meets its contract in
constant time and returns without secret residue. -/
theorem expandKey_scrubbed :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.expandKey (Spec.Idea.expandKeyApi.contract X86_64.abi 0) 0 :=
  verifiedScrubbedSel (api := Spec.Idea.expandKeyApi)
    { code := expandKeyCode
      stack := 0
      verified := Proof.Idea.X86_64.expandKey_verified
      spSafe := expandKey_codeSp }
    .sse [] (expandKeyOut _) (RScrub.pubOk_nil _) residue.1.choose_spec

theorem expandKey_spSafe : Impl.Idea.X86_64.Fn.expandKey.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  scrubKs_spSafe expandKey_codeSp

theorem invertKey_codeSp : (Impl.Idea.X86_64.invertKey).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Idea.invertKeyApi`'s function as emitted (`Impl.Idea.X86_64.Fn.invertKey`) meets its contract in
constant time and returns without secret residue. -/
theorem invertKey_scrubbed.body :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.invertKey.body (Spec.Idea.invertKeyApi.contract X86_64.abi 8) 0 :=
  verifiedScrubbedSel (api := Spec.Idea.invertKeyApi)
    { code := invertKeyCode
      stack := 8
      verified := Proof.Idea.X86_64.invertKey_verified
      spSafe := invertKey_codeSp }
    .sse [] (invertKeyOut _) (RScrub.pubOk_nil _) residue.2.1.choose_spec

/-- `invertKey_scrubbed.body` in a frame with a record. -/
theorem invertKey_scrubbed :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.invertKey (Spec.Idea.invertKeyApi.contract X86_64.abi 24) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := invertKeyCode) (n := 8) invertKey_scrubbed.body (invertKeyOut _)
    invertKey_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem invertKey_spSafe : Impl.Idea.X86_64.Fn.invertKey.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe invertKey_codeSp)

theorem ecb_codeSp : (Impl.StackScratch.X86_64.withStackScratch 24 .rcx Impl.Idea.X86_64.ecb).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Idea.ecbApi`'s function as emitted (`Impl.Idea.X86_64.Fn.ecb`) meets its contract in
constant time and returns without secret residue. -/
theorem ecb_scrubbed :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.ecb (Spec.Idea.ecbApi.contract X86_64.abi 24) 0 :=
  verifiedScrubbedSel (api := Spec.Idea.ecbApi)
    { code := ecbCode
      stack := 24
      verified := Proof.Idea.X86_64.ecb_framed
      spSafe := ecb_codeSp }
    .sse [(0, 2)] (ecbOut _) (RScrub.pubOk_nil _) residue.2.2.1.choose_spec

theorem ecb_spSafe : Impl.Idea.X86_64.Fn.ecb.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  scrubKs_spSafe ecb_codeSp

theorem cbcEncrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cbcEncryptChained).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Idea.cbcEncryptChainedApi`'s function as emitted (`Impl.Idea.X86_64.Fn.cbcEncrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cbcEncrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.cbcEncrypt.body (Spec.Idea.cbcEncryptChainedApi.contract X86_64.abi 192) 0 :=
  verifiedScrubbedSel (api := Spec.Idea.cbcEncryptChainedApi)
    { code := cbcEncryptCode
      stack := 192
      verified := Proof.Idea.X86_64.cbcEncryptChained_framed
      spSafe := cbcEncrypt_codeSp }
    .sse [(8, 1)] (cbcEncryptOut _) (RScrub.pubOk_nil _) residue.2.2.2.1.choose_spec

/-- `cbcEncrypt_scrubbed.body` in a frame with a record. -/
theorem cbcEncrypt_scrubbed :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.cbcEncrypt (Spec.Idea.cbcEncryptChainedApi.contract X86_64.abi 208) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cbcEncryptCode) (n := 192) cbcEncrypt_scrubbed.body (cbcEncryptOut _)
    cbcEncrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cbcEncrypt_spSafe : Impl.Idea.X86_64.Fn.cbcEncrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cbcEncrypt_codeSp)

theorem cbcDecrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cbcDecryptChained).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Idea.cbcDecryptChainedApi`'s function as emitted (`Impl.Idea.X86_64.Fn.cbcDecrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cbcDecrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.cbcDecrypt.body (Spec.Idea.cbcDecryptChainedApi.contract X86_64.abi 192) 0 :=
  verifiedScrubbedSel (api := Spec.Idea.cbcDecryptChainedApi)
    { code := cbcDecryptCode
      stack := 192
      verified := Proof.Idea.X86_64.cbcDecryptChained_framed
      spSafe := cbcDecrypt_codeSp }
    .sse [(8, 1)] (cbcDecryptOut _) (RScrub.pubOk_nil _) residue.2.2.2.2.1.choose_spec

/-- `cbcDecrypt_scrubbed.body` in a frame with a record. -/
theorem cbcDecrypt_scrubbed :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.cbcDecrypt (Spec.Idea.cbcDecryptChainedApi.contract X86_64.abi 208) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cbcDecryptCode) (n := 192) cbcDecrypt_scrubbed.body (cbcDecryptOut _)
    cbcDecrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cbcDecrypt_spSafe : Impl.Idea.X86_64.Fn.cbcDecrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cbcDecrypt_codeSp)

theorem cfbEncrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbEncrypt).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Idea.cfbEncryptApi`'s function as emitted (`Impl.Idea.X86_64.Fn.cfbEncrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbEncrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.cfbEncrypt.body (Spec.Idea.cfbEncryptApi.contract X86_64.abi 192) 0 :=
  verifiedScrubbedSel (api := Spec.Idea.cfbEncryptApi)
    { code := cfbEncryptCode
      stack := 192
      verified := Proof.Idea.X86_64.cfbEncrypt_framed
      spSafe := cfbEncrypt_codeSp }
    .sse [(8, 1)] (cfbEncryptOut _) (RScrub.pubOk_nil _) residue.2.2.2.2.2.1.choose_spec

/-- `cfbEncrypt_scrubbed.body` in a frame with a record. -/
theorem cfbEncrypt_scrubbed :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.cfbEncrypt (Spec.Idea.cfbEncryptApi.contract X86_64.abi 208) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cfbEncryptCode) (n := 192) cfbEncrypt_scrubbed.body (cfbEncryptOut _)
    cfbEncrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cfbEncrypt_spSafe : Impl.Idea.X86_64.Fn.cfbEncrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cfbEncrypt_codeSp)

theorem cfbDecrypt_codeSp : (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbDecrypt).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Idea.cfbDecryptApi`'s function as emitted (`Impl.Idea.X86_64.Fn.cfbDecrypt`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbDecrypt_scrubbed.body :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.cfbDecrypt.body (Spec.Idea.cfbDecryptApi.contract X86_64.abi 192) 0 :=
  verifiedScrubbedSel (api := Spec.Idea.cfbDecryptApi)
    { code := cfbDecryptCode
      stack := 192
      verified := Proof.Idea.X86_64.cfbDecrypt_framed
      spSafe := cfbDecrypt_codeSp }
    .sse [(8, 1)] (cfbDecryptOut _) (RScrub.pubOk_nil _) residue.2.2.2.2.2.2.1.choose_spec

/-- `cfbDecrypt_scrubbed.body` in a frame with a record. -/
theorem cfbDecrypt_scrubbed :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.cfbDecrypt (Spec.Idea.cfbDecryptApi.contract X86_64.abi 208) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cfbDecryptCode) (n := 192) cfbDecrypt_scrubbed.body (cfbDecryptOut _)
    cfbDecrypt_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cfbDecrypt_spSafe : Impl.Idea.X86_64.Fn.cfbDecrypt.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cfbDecrypt_codeSp)

theorem cfbEncryptFinal_codeSp : (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbEncryptFinal).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Idea.cfbEncryptFinalApi`'s function as emitted (`Impl.Idea.X86_64.Fn.cfbEncryptFinal`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbEncryptFinal_scrubbed.body :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.cfbEncryptFinal.body (Spec.Idea.cfbEncryptFinalApi.contract X86_64.abi 192) 0 :=
  verifiedScrubbedSel (api := Spec.Idea.cfbEncryptFinalApi)
    { code := cfbEncryptFinalCode
      stack := 192
      verified := Proof.Idea.X86_64.cfbEncryptFinal_framed
      spSafe := cfbEncryptFinal_codeSp }
    .sse [(8, 1)] (cfbEncryptFinalOut _) (RScrub.pubOk_nil _) residue.2.2.2.2.2.2.2.1.choose_spec

/-- `cfbEncryptFinal_scrubbed.body` in a frame with a record. -/
theorem cfbEncryptFinal_scrubbed :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.cfbEncryptFinal (Spec.Idea.cfbEncryptFinalApi.contract X86_64.abi 208) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cfbEncryptFinalCode) (n := 192) cfbEncryptFinal_scrubbed.body (cfbEncryptFinalOut _)
    cfbEncryptFinal_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cfbEncryptFinal_spSafe : Impl.Idea.X86_64.Fn.cfbEncryptFinal.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cfbEncryptFinal_codeSp)

theorem cfbDecryptFinal_codeSp : (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbDecryptFinal).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Idea.cfbDecryptFinalApi`'s function as emitted (`Impl.Idea.X86_64.Fn.cfbDecryptFinal`) meets its contract in
constant time and returns without secret residue. -/
theorem cfbDecryptFinal_scrubbed.body :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.cfbDecryptFinal.body (Spec.Idea.cfbDecryptFinalApi.contract X86_64.abi 192) 0 :=
  verifiedScrubbedSel (api := Spec.Idea.cfbDecryptFinalApi)
    { code := cfbDecryptFinalCode
      stack := 192
      verified := Proof.Idea.X86_64.cfbDecryptFinal_framed
      spSafe := cfbDecryptFinal_codeSp }
    .sse [(8, 1)] (cfbDecryptFinalOut _) (RScrub.pubOk_nil _) residue.2.2.2.2.2.2.2.2.1.choose_spec

/-- `cfbDecryptFinal_scrubbed.body` in a frame with a record. -/
theorem cfbDecryptFinal_scrubbed :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.cfbDecryptFinal (Spec.Idea.cfbDecryptFinalApi.contract X86_64.abi 208) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := cfbDecryptFinalCode) (n := 192) cfbDecryptFinal_scrubbed.body (cfbDecryptFinalOut _)
    cfbDecryptFinal_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem cfbDecryptFinal_spSafe : Impl.Idea.X86_64.Fn.cfbDecryptFinal.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe cfbDecryptFinal_codeSp)

theorem ofb_codeSp : (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.ofb).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Idea.ofbApi`'s function as emitted (`Impl.Idea.X86_64.Fn.ofb`) meets its contract in
constant time and returns without secret residue. -/
theorem ofb_scrubbed.body :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.ofb.body (Spec.Idea.ofbApi.contract X86_64.abi 192) 0 :=
  verifiedScrubbedSel (api := Spec.Idea.ofbApi)
    { code := ofbCode
      stack := 192
      verified := Proof.Idea.X86_64.ofb_framed
      spSafe := ofb_codeSp }
    .sse [(8, 1)] (ofbOut _) (RScrub.pubOk_nil _) residue.2.2.2.2.2.2.2.2.2.1.choose_spec

/-- `ofb_scrubbed.body` in a frame with a record. -/
theorem ofb_scrubbed :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.ofb (Spec.Idea.ofbApi.contract X86_64.abi 208) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := ofbCode) (n := 192) ofb_scrubbed.body (ofbOut _)
    ofb_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem ofb_spSafe : Impl.Idea.X86_64.Fn.ofb.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe ofb_codeSp)

theorem ofbFinal_codeSp : (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.ofbFinal).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Idea.ofbFinalApi`'s function as emitted (`Impl.Idea.X86_64.Fn.ofbFinal`) meets its contract in
constant time and returns without secret residue. -/
theorem ofbFinal_scrubbed.body :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.ofbFinal.body (Spec.Idea.ofbFinalApi.contract X86_64.abi 192) 0 :=
  verifiedScrubbedSel (api := Spec.Idea.ofbFinalApi)
    { code := ofbFinalCode
      stack := 192
      verified := Proof.Idea.X86_64.ofbFinal_framed
      spSafe := ofbFinal_codeSp }
    .sse [(8, 1)] (ofbFinalOut _) (RScrub.pubOk_nil _) residue.2.2.2.2.2.2.2.2.2.2.choose_spec

/-- `ofbFinal_scrubbed.body` in a frame with a record. -/
theorem ofbFinal_scrubbed :
    VerifiedScrubbed target Impl.Idea.X86_64.Fn.ofbFinal (Spec.Idea.ofbFinalApi.contract X86_64.abi 208) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := ofbFinalCode) (n := 192) ofbFinal_scrubbed.body (ofbFinalOut _)
    ofbFinal_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem ofbFinal_spSafe : Impl.Idea.X86_64.Fn.ofbFinal.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe ofbFinal_codeSp)
end VG.Proof.Idea.X86_64.Scrub
