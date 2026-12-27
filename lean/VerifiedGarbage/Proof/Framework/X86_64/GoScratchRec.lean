module

public import VerifiedGarbage.Impl.Scrub.X86_64.InRecord
public import VerifiedGarbage.Proof.Framework.X86_64.GoScratch
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-!
# A forwarding call in a Go-shaped frame record, wiped in `chunksRec` (x86-64)

`goVerifiedScrubbedForwardR` (`GoScratch.lean`) for code wiped with
`scrubAllRec` (`Impl/Scrub/X86_64/InRecord.lean`) instead of `scrubAll`,
whose 32-byte stores the record leaves where they were without it. Each
lemma is its `scrubAll` version over any chunks `cs` the wipe takes
(`litSideC`), with `scrubAllC` for `scrubKs`.
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.Scrub.X86_64 VG.Impl.Frame.X86_64 Scrub GoFramed

/-- `litSide` of the chunks `cs` of `n` bytes. -/
def litSideC (cs : List Nat) (n rb : Nat) : Bool :=
  decide (n + 8 < 2 ^ 64) && cs.sum == n &&
  cs.all (fun b => decide (0 < b ∧ b < 4096 ∧ b % 8 = 0)) && (decide (rb ≤ 32) || rb == 64)

/-- `verifiedScrubbedAllA` of the chunks `cs`. -/
theorem verifiedScrubbedAllC {A : Abi isa} (hA : ScrubAbiCore A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    {lm : Nat} {c : Prog isa} (v : VecLevel) {rb : Nat} {cs : List Nat}
    (h : Verified target c (sig.contract A pre post wa stack leak))
    (hpost : PostOut (sig.contract A pre post wa stack leak) rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hlv : c.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true) (hmx : MxSame c)
    (hin : ∀ s₁ s₂, (sig.contract A pre post wa stack leak).pub s₁ s₂ →
      ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n) (hfp : noFp c = true)
    (hb : sig.retBits A.ptrBits = rb) (hl : litSideC cs stack rb = true) :
    VerifiedScrubbed target (scrubAllC v rb cs c (lm := lm)) (sig.contract A pre post wa stack leak) rb := by
  subst hb
  have hl' := hl
  simp only [litSideC, Bool.and_eq_true, beq_iff_eq] at hl'
  simp only [litSideC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
  obtain ⟨⟨⟨hst, hcs⟩, hcv⟩, hrb⟩ := hl
  have hcv' : ∀ b ∈ cs, 0 < b ∧ b < 4096 ∧ b % 8 = 0 :=
    fun b hb => of_decide_eq_true (List.all_eq_true.mp hcv b hb)
  have hlv' : ∀ i ∈ instrs c, i.vecLevelR ≤ v.level := fun i hi => by
    simpa using List.all_eq_true.mp ((Code.allInstrs_eq _ c).symm.trans hlv) i hi
  let ks := wipeKs cs
  have hres : ResOk c (sig.contract A pre post wa stack leak) stack ks cs := by
    show ResOk c _ stack (wipeKs cs) cs
    rw [wipeKs_eq]
    exact RScrub.resOk_allC _ _ (fun b hb => (of_decide_eq_true (List.all_eq_true.mp hl'.1.2 b hb)).2.2)
      hl'.1.1.2
  have ht : TailOk (sig.retBits A.ptrBits) xregs (psOf ks) (gsAll ks) ks :=
    { x0 := fun _ => mem_xregs _
      r11 := fun hk => by simp [psOf, hk]
      psOk := fun q hq => by unfold psOf at hq; split at hq <;> simp_all [scratchRegs]
      gsOk := fun q hq => by
        unfold gsAll at hq; split at hq
        · exact hq
        · exact List.mem_of_mem_erase hq
      gne := by unfold gsAll; split <;> simp [scratchRegs] }
  have hgk : ∀ q ∈ scratchRegs, q ∉ gsAll ks → q ∉ psOf ks → ∀ i ∈ instrs c,
      Taint.clobbers i q = false := fun q hq hg hp =>
    ((gsAll_cover ks q hq).elim (fun h => absurd h hg) (fun h => absurd h hp))
  have key := Verified.scrubM (f := .avx) (lm := lm) hA h (SpSafe.of_all hsp) hd
    hcs hst hcv' hlv' (fun _ => hmx) hrb hpost hres ht (.inl mem_xregs)
    (fun _ => mem_xregs) (fun _ _ e => absurd e (by decide)) hgk
  exact VerifiedScrubbed.kSeq key.1 (key.2 hin)
    (fun ty _ h => by cases ty <;> cases h) hpost (scrubWith_fp _ _ _ _ _ _ _ ht.psOk ht.gsOk hfp)

/-- `scrubKs_depth` of `scrubAllC`. -/
theorem scrubAllC_depth {lm : Nat} {v : VecLevel} {rb n : Nat} {cs : List Nat} {c : Prog isa}
    (hd : c.x86_64Depth ≤ n) (hs : cs.sum = n) :
    (scrubAllC v rb cs c (lm := lm)).x86_64Depth ≤ n ∧
      UpperLock.inames (scrubAllC v rb cs c (lm := lm)) = UpperLock.inames c := by
  obtain ⟨h₁, h₂⟩ := kSeq_depth
    (scrubWith v rb xregs (psOf (wipeKs cs)) (gsAll (wipeKs cs)) (wipeKs cs) cs c .avx lm) (kRegsOf c)
  obtain ⟨h₃, h₄⟩ := wipe_depth lm ((gsAll (wipeKs cs)).contains .rcx) v.wide (wipeKs cs) cs
  unfold scrubAllC
  rw [h₁, h₂]
  simp only [scrubWith, scrubTail, Code.x86_64Depth, UpperLock.inames, mxFix, h₃, h₄, hs,
    List.append_nil]
  exact ⟨by omega, trivial⟩

/-- `scrubKs_spSafe` of `scrubAllC`. -/
theorem scrubAllC_spSafe {lm : Nat} {v : VecLevel} {rb : Nat} {cs : List Nat} {c : Prog isa}
    (h : c.all (fun i => !isa.writesSp i) = true) :
    (scrubAllC v rb cs c (lm := lm)).all (fun i => !isa.writesSp i) = true :=
  kSeq_spSafe _ <| scrubWith_spSafe v rb _ _ _ _ _
    (fun q hq => by unfold psOf at hq; split at hq <;> simp_all [scratchRegs])
    (fun q hq => by
      unfold gsAll at hq; split at hq
      · exact hq
      · exact List.mem_of_mem_erase hq) h

/-- `goFramed_scrubKsSP` of `scrubAllC`. -/
theorem goFramed_scrubAllCSP {K K' : Contract isa} {stack : Nat} {lm : Nat} {v : VecLevel} {rb n : Nat}
    {cs : List Nat} {c : Prog isa} (hP : GoPair K K' stack)
    (h : VerifiedScrubbed target (scrubAllC v rb cs c (lm := lm)) K' rb) (hpost : PostOut K' rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ n) (hs : cs.sum = n)
    (hn : n ≤ stack)
    (hcs : ∀ s₁ s₂, K.pub s₁ s₂ → ∀ f ∈ UpperLock.inames c, s₁.syms f = s₂.syms f)
    (hsat : ∃ s, K.pre s) (h64 : stack + 24 ≤ 2 ^ 64) :
    VerifiedScrubbed target (goFramed (scrubAllC v rb cs c (lm := lm))) K rb := by
  obtain ⟨hdep, hin⟩ := scrubAllC_depth (v := v) (rb := rb) (lm := lm) hd hs
  exact goFramed_scrubbedSP hP h (by rw [hin]; exact hcs) (SpSafe.of_all (scrubAllC_spSafe hsp))
    (Nat.le_trans hdep hn) hpost hsat h64

section

variable {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64} {wa : Bool}
  {stack bytes : Nat} {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

/-- `goVerifiedScrubbedFacts` of `scrubAllC`. -/
theorem goVerifiedScrubbedFactsC {lm : Nat} {C : Prog isa} (v : VecLevel) {S rb : Nat} {cs : List Nat}
    (hV : Verified target C (sig.contract (abiG 16) pre post wa S leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hspC : C.all (fun i => !isa.writesSp i) = true) (hdep : C.x86_64Depth ≤ S)
    (hlv : C.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true) (hmx : MxSame C)
    (hin : (UpperLock.inames C).isEmpty = true) (hfp : noFp C = true)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract abi pre post wa (S + 16) leak).pre s)
    (hrb : sig.retBits 64 = rb) (hl : litSideC cs S rb = true) (h64 : S + 24 ≤ 2 ^ 64) :
    VerifiedScrubbed target (goFramed (scrubAllC v rb cs C (lm := lm)))
      (sig.contract abi pre post wa (S + 16) leak) rb := by
  subst hrb
  have hnil : ∀ f ∈ UpperLock.inames C, False := by
    intro f hf'
    rw [List.isEmpty_iff] at hin
    rw [hin] at hf'
    exact absurd hf' List.not_mem_nil
  have hpo := postOut_of_local_preC (scrubAbiCore_abiG 16) (pre := pre) (post := post) (wa := wa)
    (stack := S) (leak := leak) hpostOut
  have hS := verifiedScrubbedAllC (lm := lm) (scrubAbiCore_abiG 16) v hV hpo hspC hdep hlv
    hmx (fun _ _ _ f hf' => (hnil f hf').elim) hfp rfl hl
  have hs : cs.sum = S := by
    simp only [litSideC, Bool.and_eq_true, beq_iff_eq] at hl
    exact hl.1.1.2
  exact goFramed_scrubAllCSP (goPair_args hk) hS hpo hspC hdep hs (Nat.le_refl _)
    (fun _ _ _ f hf' => (hnil f hf').elim) hsat h64

/-- `goVerifiedScrubbedForwardFacts` of `scrubAllC`. -/
theorem goVerifiedScrubbedForwardFactsC {lm : Nat} {c : Prog isa} {k : Nat} {cs : List Nat}
    {name : String} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract abi pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true)
    (hdep : c.x86_64Depth ≤ stack) (hin : (UpperLock.inames c).isEmpty = true)
    (hI : c.allInstrs (fun i => (decide (i.vecLevelR ≤ k) && !loadsMxcsr i) && !Taint.clobbers i .rbp) = true)
    (hkv : k ≤ v.level)
    (hL : EntryLocal 64 sig pre post leak)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hrb : sig.retBits 64 = rb)
    (hl : litSideC cs (stack + bytes + 8) rb = true)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64) :
    VerifiedScrubbed target
      (goFramed (scrubAllC v rb cs
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak) rb := by
  have hIF := forwardG_allInstrs (bytes := bytes) (g := 16) (m := nStack sig) (name := name)
    (fun j => by simp [Impl.ForwardCall.X86_64.copyDown, Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers, reduceDstOf])
    (by simp [Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers])
    (by simp [Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers]) hI
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level hkv hIF
  have hV := Verified.forwardGE (name := name) h hk hm hb hsp hdep hL hsat h64
  exact goVerifiedScrubbedFactsC v hV hk (forward_spSafeG hsp) (forwardG_depth hdep) hlv
    (mxSame_of_noLoad hmx) (by rw [forwardG_inames]; exact hin) hfp
    (fun vs m m₁ m₂ r hl hp hb => hL.onExit vs m m₁ m₂ r hl hb hp) hsat hrb hl h64

/-- `goVerifiedScrubbedForwardK` of `scrubAllC`. -/
theorem goVerifiedScrubbedForwardKC {lm : Nat} {c a : Prog isa} {ks k : Nat} {nf : String → Nat}
    {cs : List Nat} {name : String} {K : Nat → Contract isa} (v : VecLevel) {rb : Nat}
    (hL : LocalContract abi sig K)
    (h : Verified target c (K stack))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true)
    (hf : Fill k nf a c) (hks : ks ≤ k) (hkv : k ≤ v.level)
    (hsat : ∃ s, (K (stack + bytes + 8 + 16)).pre s)
    (hrb : sig.retBits 64 = rb)
    (ha : stubSide a ks nf stack [] = true)
    (hl : litSideC cs (stack + bytes + 8) rb = true)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64) :
    VerifiedScrubbed target
      (goFramed (scrubAllC v rb cs
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (K (stack + bytes + 8 + 16)) rb := by
  obtain ⟨pre, post, wa, leak, hK, hL⟩ := hL
  rw [hK] at h hsat ⊢
  obtain ⟨hdep, hin⟩ := fill_facts hf ha
  have hs := ha
  simp only [stubSide, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact goVerifiedScrubbedForwardFactsC v h hk hm hb hsp hdep hin (hf.side (side_mono hks hs.1.2)) hkv
    hL hsat hrb hl h64

end

/-- `goVerifiedScrubbedForwardR` with the wipe in `chunksRec` (`scrubAllRec`):
a registration's code `r.code` called by a forwarding call from inside a
Go-shaped frame record. -/
theorem goVerifiedScrubbedForwardRecR {api : Api} (r : Unscrubbed api target) (v : VecLevel) {a : Prog isa}
    {ks k : Nat} {n : String → Nat} {stack rb bytes : Nat} {name : String}
    (hL : LocalContract abi api.sig fun s => api.contract abi s)
    (hf : Fill k n a r.code) (hks : ks ≤ k) (hkv : k ≤ v.level)
    (hsat : ∃ s, (api.contract abi (stack + bytes + 8 + 16)).pre s)
    (hn : r.stack = stack := by rfl)
    (hc : r.contract = api.contract abi r.stack := by rfl)
    (hk : 6 ≤ (api.sig.words 64).length := by decide)
    (hm : 0 < nStack api.sig := by decide)
    (hb : 8 * nStack api.sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0 := by decide)
    (hrb : api.sig.retBits 64 = rb := by rfl)
    (ha : stubSide a ks n stack [] = true := by lit_decide)
    (hl : litSideC (chunksRec (stack + bytes + 8)) (stack + bytes + 8) rb = true := by decide)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAllRec v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack api.sig) name r.code)))
      (api.contract abi (stack + bytes + 8 + 16)) rb := by
  subst hn
  exact goVerifiedScrubbedForwardKC (K := fun s => api.contract abi s) v hL
    (hc ▸ r.verified) hk hm hb r.spSafe hf hks hkv hsat hrb ha hl h64

end VG.X86_64
