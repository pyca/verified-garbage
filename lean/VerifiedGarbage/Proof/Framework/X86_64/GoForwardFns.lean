module

public import VerifiedGarbage.Proof.Framework.X86_64.GoScratch
import VerifiedGarbage.Proof.Framework.WithFns
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-! # Forwarding calls under `Abi.withFns`, in Go's frame record

Code with stack arguments whose contract makes public the addresses of the
functions it calls indirectly (`Abi.withFns`), and reads the memory on entry
only within its buffers and lists of slices (`EntryLocal`), takes a frame
record in Go's shape (`goFramed`) by being called through a forwarding call
(`forwardG`) that copies its stack arguments from above the record, with its
cleanup around that call.
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.Scrub.X86_64 VG.Impl.Frame.X86_64 GoFramed Scrub

section
variable {g : Nat} {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64}
  {wa : Bool} {stack bytes : Nat} {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

/-- `Verified.forwardFnsG` for a contract that reads the memory on entry only
within the function's buffers and lists of slices (`EntryLocal`), its
postcondition given the precondition on both memories. -/
theorem Verified.forwardFnsE {name x : String} {xs : List String} {body : Prog isa}
    (h : Verified target body (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg : g < 4096)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : body.all (fun i => !isa.writesSp i) = true) (hd : body.x86_64Depth ≤ stack)
    (hL : EntryLocal 64 sig pre post leak)
    (hsat : ∃ s, (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) :
    Verified target (Impl.ForwardCall.X86_64.forwardG bytes g (nStack sig) name body)
      (sig.contract ((abiG g).withFns (x :: xs)) pre post wa (stack + bytes + 8) leak) := by
  have hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂ :=
    fun vs m₁ m₂ hl hb hr hp => hL.onPre vs m₁ m₂ hl ⟨hb, hr⟩ hp
  obtain ⟨hcor, hct, -⟩ := h
  have hsafe := SpSafe.of_all hsp
  have hb0 := hb.1
  have hb1 := hb.2.1
  have hrun : ∀ s, (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s → ∃ t s₃,
      Exec isa body (narrowFG g sig bytes s) t s₃ ∧
      (sig.contract abi pre post wa stack leak).post (narrowFG g sig bytes s) s₃ ∧
      Exec isa (Impl.ForwardCall.X86_64.forwardG bytes g (nStack sig) name body) s (fwdTraceG bytes g (nStack sig) (s.gpr .rsp) t)
        (fwdFinal bytes s s₃) ∧
      abiPreserved s (fwdFinal bytes s s₃) ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (fwdFinal bytes s s₃).mem ∧
      (fwdFinal bytes s s₃).gpr .rax = s₃.gpr .rax := by
    intro s hs
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (Abi.pre_withFns (narrowF_preG hk hm hb0 hb1 hg hpre hs))
    obtain ⟨hex, ha', hm', hr⟩ := forward_runG hk hm hb hg hst hsafe hd hs he ha
    exact ⟨t, s₃, he, Abi.post_of_withFns hq, hex, ha', by rw [hm']; exact lose_frame _ _ _ _, hr⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · replace hs := Abi.pre_withFns_iff.mp hs
    obtain ⟨t, s₃, -, hq, hex, ha, hmem, hrax⟩ := hrun s hs
    refine ⟨_, _, hex, ha, ?_⟩
    refine Abi.post_withFns_iff.mpr ?_
    rw [post_argsG hk]
    replace hq := (post_args (pre := pre) (post := post) (leak := leak) hk).mp hq
    obtain ⟨-, -, -, hargs, -⟩ := narrowF_factsG hk hb0 hb1 hg hs
    rw [hargs] at hq
    rw [hrax]
    have hpn := ((pre_args (pre := pre) (post := post) (wa := wa) (stack := stack) (leak := leak) hk).mp
      (narrowF_preG hk hm hb0 hb1 hg hpre hs)).2.2.2.2.2.2
    rw [hargs] at hpn
    have h₄ := hL.onPost _ _ _ _ _ (allArgsG_length g sig s hk) ⟨narrowF_agreeG hk hb0 hb1 hg hs,
      fun r hr x hx => narrowF_agreeListsG hk hb0 hb1 hg hs r ((narrowF_listsG hk hb0 hb1 hg hs) ▸ hr) x hx⟩
      hpn ((pre_argsG hk).mp hs).2.2.2.2.2.2 hq
    have hF : ∀ a ∈ bufRegionsG g sig s, a.1.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :=
      fun a ha => fwd_outG hk hs a ha (by omega_using []) (by omega_using [])
    refine hL.onExit _ _ _ _ _ (allArgsG_length g sig s hk) (fun b hb' a ha' => ?_)
      ((pre_argsG hk).mp hs).2.2.2.2.2.2 h₄
    exact (hmem a fun r' hr' => by
      simp only [List.mem_singleton] at hr'; subst hr'
      exact hF b (List.mem_append_left _ hb') a ha').symm
  · replace h₁ := Abi.pre_withFns_iff.mp h₁
    replace h₂ := Abi.pre_withFns_iff.mp h₂
    obtain ⟨hp, hfn⟩ : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pub s₁ s₂ ∧
        ∀ f ∈ x :: xs, s₁.syms f = s₂.syms f := Abi.pub_withFns_iff.mp hp
    obtain ⟨u₁, r₁, f₁, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, x₂, -⟩ := hrun s₂ h₂
    have hp8 : (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak).pub
        (narrowFG g sig bytes s₁) (narrowFG g sig bytes s₂) := by
      have h0 := narrowF_pubGP hk hb0 hb1 hg h₁ h₂ hp hL.leakP
      have hf : ∀ f ∈ x :: xs, (narrowFG g sig bytes s₁).syms f = (narrowFG g sig bytes s₂).syms f := fun f hf => by
        rw [narrowF_symsG, narrowF_symsG]; exact hfn f hf
      exact Abi.pub_withFns_iff.mpr ⟨h0, hf⟩
    have q₁ : (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak).pre (narrowFG g sig bytes s₁) :=
      Abi.pre_withFns_iff.mpr (narrowF_preG hk hm hb0 hb1 hg hpre h₁)
    have q₂ : (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak).pre (narrowFG g sig bytes s₂) :=
      Abi.pre_withFns_iff.mpr (narrowF_preG hk hm hb0 hb1 hg hpre h₂)
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, ((pubL_argsG hk).mp hp).1.1.1, hct _ _ _ _ _ _ q₁ q₂ hp8 f₁ f₂]

/-- `verifiedScrubbedAllFns` for code with stack arguments called by a
forwarding call inside Go's frame record (`goFramed`), its contract local on
entry. -/
theorem goVerifiedScrubbedForwardFnsE {lm : Nat} {rb : Nat} {body : Prog isa} {x name : String}
    {xs : List String} (v : VecLevel)
    (h : Verified target body (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : body.all (fun i => !isa.writesSp i) = true) (hd : body.x86_64Depth ≤ stack)
    (hins : body.allInstrs (fun i => (decide (i.vecLevelR ≤ v.level) && !loadsMxcsr i) && !Taint.clobbers i .rbp)
      = true)
    (hin : ∀ n ∈ UpperLock.inames body, n ∈ x :: xs)
    (hL : EntryLocal 64 sig pre post leak)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hrb : sig.retBits 64 = rb := by rfl) (hl : litSide (stack + bytes + 8) rb = true := by decide)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name body) (lm := lm)))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8 + 16) leak) rb := by
  subst hrb
  have hsp' := forward_spSafeG (bytes := bytes) (g := 16) (m := nStack sig) (name := name) hsp
  have hIF := forwardG_allInstrs (bytes := bytes) (g := 16) (m := nStack sig) (name := name)
    (fun j => by simp [Impl.ForwardCall.X86_64.copyDown, Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers,
      reduceDstOf])
    (by simp [Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers])
    (by simp [Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers]) hins
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level (Nat.le_refl _) hIF
  have hin' : ∀ n ∈ UpperLock.inames (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name body),
      n ∈ x :: xs := fun n hn => by
    rw [forwardG_inames] at hn
    exact hin n hn
  have hdep := forwardG_depth (bytes := bytes) (g := 16) (m := nStack sig) (name := name) hd
  have hsat' : ∃ s, (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8 + 16) leak).pre s :=
    let ⟨s, hs⟩ := hsat
    ⟨s, Abi.pre_withFns_iff.mpr hs⟩
  have hsatG : ∃ s, (sig.contract (abiG 16) pre post wa (stack + bytes + 8) leak).pre s :=
    let ⟨s, hs⟩ := hsat'
    ⟨goInner s, Abi.pre_withFns_iff.mp ((goPair_fnsG (stack := stack + bytes + 8) hk).pre s hs).2.2⟩
  have hV := Verified.forwardFnsE (name := name) h hk hm hb (by decide) (by omega) hsp hd hL hsatG
  have hpo := postOut_of_local_preC (scrubAbiCore_abiG_fns 16 x xs) (stack := stack + bytes + 8)
    (wa := wa) (leak := leak) fun vs m m₁ m₂ r hl hp hb hq => hL.onExit vs m m₁ m₂ r hl hb hp hq
  have hS := verifiedScrubbedAllA (lm := lm) (scrubAbiCore_abiG_fns 16 x xs) v hV hpo hsp'
    hdep hlv (mxSame_of_noLoad hmx) (fun _ _ hp n hn => (Abi.pub_withFns_iff.mp hp).2 n (hin' n hn)) hfp rfl hl
  exact goFramed_scrubKsSP (goPair_fnsG hk) hS hpo hsp' hdep (Nat.le_refl _)
    (fun _ _ hp n hn => fns_pub hp n (hin' n hn)) hsat' h64

end

end VG.X86_64
