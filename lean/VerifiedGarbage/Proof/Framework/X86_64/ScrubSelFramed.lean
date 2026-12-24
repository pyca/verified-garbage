module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSel
import VerifiedGarbage.Proof.Framework.X86_64.KeepFp
public import VerifiedGarbage.Proof.Framework.X86_64.Framed

/-! # The cleanup `scrubSel` of code that saves a frame record (x86-64)

`SelScrub` asks of code that it never writes `rbp` (its kept registers,
`keptG`, include it), from which the cleanup's `FpSafe` follows. Code that
saves a frame record (`framed`) writes `rbp`, and restores it: `SelScrubF`
asks the same of the code but for `rbp`, and its `FpSafe` instructions
(`Code.fpSafe`) instead, and gives the same cleanup the same guarantees.
-/

@[expose] public section

namespace VG.X86_64.Scrub

open VG.Impl.Scrub.X86_64

/-- What `framed_scrubKs` needs of code from a cleanup's side check
(`scrubSideG`): its depth and that it calls nothing indirectly. -/
theorem scrubSideG_frameFacts {c : Prog isa} {n rb : Nat} {lv : VecLevel} {b : Bool} {ks : List Nat}
    {cs : List Nat} {gs : List Reg} (hs : scrubSideG c n rb lv b ks cs gs [] = true) :
    c.x86_64Depth ≤ n ∧ (UpperLock.inames c).isEmpty = true := by
  simp only [scrubSideG, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.ble_eq,
    depthK_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hall⟩ := hs
  obtain ⟨-, -, ht⟩ := of_sidesB hall
  refine ⟨hd, ?_⟩
  unfold tablesCall at ht
  cases h : UpperLock.inames c with
  | nil => rfl
  | cons f fs =>
    rw [h] at ht
    simp [tableFns] at ht

/-- What `framed_scrubKs` needs of code with the cleanup `SelScrub` checks:
its depth and that it calls nothing indirectly, from the side check. -/
theorem SelScrub.facts {sig : Sig} {n rb : Nat} {c : Prog isa} (a : SelScrub sig n rb c) :
    c.x86_64Depth ≤ n ∧ (UpperLock.inames c).isEmpty = true :=
  scrubSideG_frameFacts a.side

/-- The registers `keptG` keeps, but `rbp`. -/
def keptF (ks : List Nat) (gs : List Reg) : List Reg :=
  scratchRegs.filter fun r => !gs.contains r && !(psOf ks).contains r

/-- `scrubSideG`, with `rbp` among the registers the code may write. -/
noncomputable def scrubSideF (c : Prog isa) (stack rb : Nat) (v : VecLevel) (vec : Bool) (ks cs : List Nat)
    (gs : List Reg) (ts : List (String × List FnTable)) : Bool :=
  Nat.ble (depthK c) stack && decide (stack + 8 < 2 ^ 64) && cs.sum == stack &&
  cs.all (fun b => decide (0 < b ∧ b < 4096 ∧ b % 8 = 0)) &&
  (decide (rb ≤ 32) || rb == 64) && gs.all (scratchRegs.contains ·) && !gs.isEmpty &&
  (decide (v ≠ .evex) || vec) && sidesB v.level vec (keptF ks gs) (tableFns ts) c

/-- `sideI_facts` of `keptF`: all but `noFp`. -/
theorem sideI_factsF {c : Prog isa} {k : Nat} {vec : Bool} {ks : List Nat} {gs : List Reg} (rb : Nat)
    (hall : c.allInstrs (sideI k vec (keptF ks gs)) = true)
    (hgs : gs.all (scratchRegs.contains ·) = true) (hgne : (!gs.isEmpty) = true) :
    TailOk rb (xsFor vec ks) (psOf ks) gs ks ∧
      ((∀ x, x ∈ xsFor vec ks) ∨ ∀ i ∈ instrs c, writesVec i = false) ∧
      (∀ q ∈ scratchRegs, q ∉ gs → q ∉ psOf ks → ∀ i ∈ instrs c, Taint.clobbers i q = false) ∧
      (∀ i ∈ instrs c, i.vecLevelR ≤ k) := by
  have hI : ∀ i ∈ instrs c, sideI k vec (keptF ks gs) i = true :=
    fun i hi => List.all_eq_true.mp ((Code.allInstrs_eq _ c).symm.trans hall) i hi
  have hgs' : ∀ q ∈ gs, q ∈ scratchRegs := fun q hq => by
    simpa using List.all_eq_true.mp hgs q hq
  have hps : ∀ q ∈ psOf ks, q ∈ scratchRegs := fun q hq => by
    unfold psOf at hq; split at hq <;> simp_all [scratchRegs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      { x0 := fun hk => by
          unfold xsFor; split
          · exact mem_xregs _
          · simp
        r11 := fun hk => by simp [psOf, hk]
        psOk := hps
        gsOk := hgs'
        gne := by
          intro e; rw [e] at hgne; simp at hgne }
  · cases hvec : vec
    · refine .inr fun i hi => ?_
      have h1 := hI i hi
      simp only [sideI, sideOk_eq, hvec, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1.1.2
    · exact .inl fun x => by unfold xsFor; simp only [↓reduceIte]; exact mem_xregs x
  · intro q hq hng hnp i hi
    have h1 := hI i hi
    simp only [sideI, sideOk_eq, Bool.and_eq_true] at h1
    have hk : q ∈ keptF ks gs := List.mem_filter.mpr ⟨hq, by simp [hng, hnp]⟩
    simpa using List.all_eq_true.mp h1.2 q hk
  · intro i hi
    have h1 := hI i hi
    simp only [sideI, sideOk_eq, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1

/-- The clearing `scrubWith` adds after the code writes no `rbp`, so it keeps
the code's `Code.fpSafe`. -/
theorem scrubWith_fpSafe {c : Prog isa} (v : VecLevel) (rb : Nat) (xs : List XReg) (ps gs : List Reg)
    (ks cs : List Nat) {f : VecLevel} {lm : Nat} (hps : ∀ r ∈ ps, r ∈ scratchRegs) (hgs : ∀ r ∈ gs, r ∈ scratchRegs)
    (h : c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false) :
    (scrubWith v rb xs ps gs ks cs c f lm).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false := by
  have ht := scrubWith_fp v rb xs ps gs ks cs (c := .block []) (f := f) (lm := lm) hps hgs rfl
  unfold noFp at ht
  simp only [scrubWith] at ht
  refine ⟨h, Code.fpSafe_of_instrs fun i hi => ?_⟩
  have hi : Taint.clobbers i .rbp = false := by simpa using Code.all_instrs ht i hi
  exact ⟨keepsFp_of hi, savesFp_of hi⟩

/-- `VerifiedScrubbed.kSeq`, from `FpSafe` of the code rather than `noFp`. -/
theorem VerifiedScrubbed.kSeqF {c : Prog isa} {k : Contract isa} {rb : Nat} {kc : List KReg}
    (hv : Verified target c k) (hnr : NoResidueBut kc c k rb) (hret : RetAbi target c k) (hpost : PostOut k rb)
    (hfp : FpSafe isa c k) :
    VerifiedScrubbed target (Impl.Scrub.X86_64.kSeq c kc) k rb := by
  obtain ⟨hcor, hct, hsat⟩ := hv
  refine ⟨⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩, ?_, ?_,
    ⟨(kSeq_fpSafe kc).mpr hfp.sets, fun s t s' hs e => ?_⟩⟩
  · obtain ⟨t, u, he, ha, hq⟩ := hcor s hs
    refine ⟨t, kZeroed kc u, kSeq_of_exec kc he, ?_, ?_⟩
    · rw [kZeroed_eq]; exact ha
    · exact hpost s u _ hs hq (fun x _ => by rw [kZeroed_eq]) (by rw [kZeroed_eq])
  · obtain ⟨u₁, a₁, rfl⟩ := exec_kSeq e₁
    obtain ⟨u₂, a₂, rfl⟩ := exec_kSeq e₂
    exact hct _ _ _ _ _ _ h₁ h₂ hp a₁ a₂
  · show NoResidue _ k rb
    intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂
    obtain ⟨u₁, a₁, rfl⟩ := exec_kSeq e₁
    obtain ⟨u₂, a₂, rfl⟩ := exec_kSeq e₂
    obtain ⟨hout, hk, hf⟩ := hnr s₁ s₂ t₁ t₂ u₁ u₂ h₁ h₂ hp ho hu a₁ a₂
    refine ⟨?_, by rw [kZeroed_eq kc u₁]; exact hf⟩
    have hk' : (kZeroed kc u₁).kreg = (kZeroed kc u₂).kreg := funext fun q => by
      rw [kZeroed_kreg, kZeroed_kreg]
      by_cases hq : q ∈ kc
      · simp only [hq, ↓reduceIte]
      · simp only [hq, ↓reduceIte]; exact hk q hq
    rw [kZeroed_eq kc u₁, kZeroed_eq kc u₂] at hk' ⊢
    exact OutsideNK.withK (s₁ := { u₁ with kreg := (kZeroed kc u₁).kreg })
      (s₂ := { u₂ with kreg := (kZeroed kc u₂).kreg }) hout hk'
  · intro ty f h₁ h₂ s t s' hs e
    obtain ⟨u, a, rfl⟩ := exec_kSeq e
    rw [kZeroed_eq kc u]
    exact hret ty f h₁ h₂ s t u hs a
  · obtain ⟨u, a, rfl⟩ := exec_kSeq e
    rw [kZeroed_eq kc u]
    exact hfp.kept s t u hs a

section
open VG.Impl.Frame.X86_64 VG.X86_64.Framed

/-- A byte of the larger stack outside the record lies in the code's stack. -/
theorem framed_below {P x : Addr} {stack : Nat}
    (hx : (x - (P - BitVec.ofNat 64 (stack + 16))).toNat < stack + 16)
    (hin : ¬ (x - (P - 8 - 8)).toNat < 24) : (x - (P - 8 - 8 - BitVec.ofNat 64 stack)).toNat < stack := by
  bv_omega

theorem framed_base {P : Addr} {stack : Nat} :
    P - 8 - 8 - BitVec.ofNat 64 stack = P - BitVec.ofNat 64 (stack + 16) := by
  bv_omega

/-- `ResOk` of code in a frame with a record (`framed`), from the code's own:
the record holds the caller's `rbp` and `rbx` and lies above the code's
stack, so the bytes the code leaves in its stack are where they were, and
the granules `ks` cover in the larger stack what they covered (`hm`, which
evaluates for a concrete stack). -/
theorem resOk_framed {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    {c : Prog isa} {stack : Nat} {ks cs cs' : List Nat}
    (hA : FrameAbi A) (hv : Verified target c (sig.contract A pre post wa stack leak))
    (hk : (sig.words A.ptrBits).length ≤ 6) (hc : SpSafe c) (hd : c.x86_64Depth ≤ stack)
    (hr : ResOk c (sig.contract A pre post wa stack leak) stack ks cs)
    (hcs : cs.sum = stack) (hcs' : cs'.sum = stack + 16)
    (hm : ∀ o < stack, cov ks cs o = true → cov ks cs' o = true) (h64 : stack + 24 ≤ 2 ^ 64) :
    ResOk (framed c) (sig.contract A pre post wa (stack + 16) leak) (stack + 16) ks cs' := by
  intro s₁ s₂ t₁ t₂ u₁ u₂ h₁ h₂ hp ho hu hsy e₁ e₂ x hx hnw
  obtain ⟨v₁, w₁, f₁, -, -, hsp₁, x₁⟩ := framed_runs hA hv hk hc hd h64 h₁
  obtain ⟨v₂, w₂, f₂, -, -, hsp₂, x₂⟩ := framed_runs hA hv hk hc hd h64 h₂
  obtain ⟨hsp, hp'⟩ := hA.contractPub hk hp
  obtain ⟨-, hcl, p₁⟩ := hA.contractPre hk h₁
  have p₂ := (hA.contractPre hk h₂).2.2
  have hu' : (inner s₁).unknowns = (inner s₂).unknowns := by rw [inner_unknowns, inner_unknowns, hu]
  have hsy' : ∀ n ∈ UpperLock.inames c, (inner s₁).syms n = (inner s₂).syms n := fun n hn => by
    rw [inner_syms, inner_syms]; exact hsy n hn
  have hR : recRegion s₂ = recRegion s₁ := by simp only [recRegion, hsp]
  rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
  by_cases hin : (recRegion s₁).Contains x 1
  · obtain rfl := hv.2.1 _ _ _ _ _ _ p₁ p₂ hp' f₁ f₂
    have hun := (Exec.unknowns_agree f₁ [] [] f₂ hc hsy' (by rw [inner_gpr, inner_gpr, hsp]) hu' rfl).2
    have hg := ho.2.2.1
    refine framedEnd_mem_eq hsp₁ hsp₂ hsp hun ?_
    simp only [overlay, hR, hin, ite_true]
    have hout : ∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1 := fun r hr hrx =>
      hcl r hr x hrx hin
    rw [recState_mem, recState_mem, hg .rsp (by decide), hg .rbp (by decide), hg .rbx (by decide)]
    simp only [Mem.writeW, Mem.write, ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hout]
  · rw [framedEnd_mem_out _ _ hsp₁ hin, framedEnd_mem_out _ _ hsp₂ (by rwa [hR])]
    have hi : (inner s₁).gpr .rsp = s₁.gpr .rsp - 8 - 8 := by rw [inner_gpr]; rfl
    simp only [recRegion, Region.Contains] at hin hx
    refine hr _ _ _ _ _ _ p₁ p₂ hp' (Outside.inner ho) hu' hsy' f₁ f₂ x ?_ fun hw => hnw ?_
    · simp only [Region.Contains, hi]
      exact framed_below hx hin
    · simp only [WCov, hcs, hcs', hi, Region.Contains] at hw ⊢
      refine ⟨hx, ?_⟩
      rw [← framed_base]
      exact hm _ hw.1 hw.2
end

/-- `SelScrub`, for code that may write `rbp` (`scrubSideF`) and keeps
`Code.fpSafe` instead (`fp`), but for the residue in its stack, which
`SelScrubF.scrubbed` takes as `ResOk` (for code in a frame with a record,
from the code's own: `resOk_framed`). -/
structure SelScrubF (sig : Sig) (stack rb : Nat) (code : Prog isa) where
  level : VecLevel
  runs : List (Nat × Nat)
  side : scrubSideF code stack rb level true (runKs runs) (chunksA stack) (gsAll (runKs runs)) [] = true
  fp : code.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false

/-- `SelScrub.scrubbed` of `SelScrubF`. -/
theorem SelScrubF.scrubbed {lm : Nat} {api : Api} (r : Unscrubbed api target) {n rb : Nat}
    (a : SelScrubF api.sig n rb r.code) (hpost : PostOut r.contract (retBitsOf r))
    (hres : ResOk r.code r.contract r.stack (runKs a.runs) (chunksA r.stack))
    (hn : r.stack = n := by rfl) (hb : retBitsOf r = rb := by rfl) (ht : r.tables = [] := by rfl) :
    VerifiedScrubbed target (scrubSel a.level rb n a.runs r.code (lm := lm)) r.contract rb := by
  subst hn hb
  have hs := a.side
  rw [← ht] at hs
  simp only [scrubSideF, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.ble_eq,
    depthK_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, hst⟩, hcs⟩, hcv⟩, hrb⟩, hgs⟩, hgne⟩, -⟩, hall⟩ := hs
  have hcv' : ∀ b ∈ chunksA r.stack, 0 < b ∧ b < 4096 ∧ b % 8 = 0 :=
    fun b hb => of_decide_eq_true (List.all_eq_true.mp hcv b hb)
  obtain ⟨hmx, hall, hic⟩ := of_sidesB hall
  obtain ⟨htk, hxs, hgk, hlv⟩ := sideI_factsF (retBitsOf r) hall hgs hgne
  have hfs := scrubWith_fpSafe a.level (retBitsOf r) (xsFor true (runKs a.runs)) (psOf (runKs a.runs))
    (gsAll (runKs a.runs)) (runKs a.runs) (chunksA r.stack) (f := .avx) (lm := lm) htk.psOk htk.gsOk a.fp
  have hxe : a.level = .evex → ∀ x, x ∈ xsFor true (runKs a.runs) := fun _ x => by
    unfold xsFor; simp only [↓reduceIte]; exact mem_xregs x
  have hrb' : retBitsOf r ≤ 32 ∨ retBitsOf r = 64 := hrb
  obtain ⟨pre, post, leak, e⟩ := r.ofSig
  have hv := r.verified
  have hp := hpost
  have hr := hres
  unfold retBitsOf at hrb' hp htk hfs ⊢
  rw [e] at hv hp hr ⊢
  have key := Verified.scrubM (f := .avx) (lm := lm) (ScrubAbi.of r.consts api.sig r.tables) hv
    (SpSafe.of_all r.spSafe) hd hcs hst hcv' hlv (fun _ => hmx) hrb' hp hr htk hxs hxe
    (fun _ _ e => absurd e (by decide)) hgk
  exact VerifiedScrubbed.kSeqF key.1 (key.2 (tablesCall_syms hic rfl))
    (fun ty _ h => by cases ty <;> cases h) hp (fpSafe_of_verified key.1 hfs)

end VG.X86_64.Scrub
