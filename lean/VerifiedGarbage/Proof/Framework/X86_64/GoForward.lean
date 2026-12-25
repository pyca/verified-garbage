module

public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardCallG
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# Go's frame record around a function with stack arguments (x86-64)

`goFramed_scrubbedS` (`GoFramed.lean`) takes code whose arguments are all in
registers. Inside the record, a function's stack arguments sit 16 bytes
higher than its caller left them, as seen from its stack: the code inside
runs under `abiG 16` (`AbiGap.lean`). `GoPair K K' stack` is what the record
needs of the contract `K` it is called with and the contract `K'` the code
inside it meets; `goFramed_scrubbedSP` is `goFramed_scrubbedS` over such a
pair, and `goPair_fnsG` gives the pair of a contract with stack arguments,
under `abi.withFns`, and the same contract under `(abiG 16).withFns`.
`goVerifiedScrubbedForwardG` puts them together for a function that forwards
its stack arguments to a callee (`forwardG`, `Verified.forwardFnsG`).
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.Frame.X86_64 VG.Impl.Scrub.X86_64 VG.X86_64.Scrub VG.X86_64.Framed VG.X86_64.GoFramed

/-- What `goFramed` needs of the contract `K` a function is called with and
the contract `K'` the code inside the record meets, with `stack` bytes of
stack: from a state that meets `K`, room for the record apart from every
region, and the state the code runs from meets `K'`; public data of `K` is
public for `K'`; and `K'`'s postcondition, from that state, is `K`'s. -/
structure GoPair (K K' : Contract isa) (stack : Nat) : Prop where
  pre : ∀ s, K.pre s → stack + 16 ≤ (s.gpr .rsp).toNat ∧ Clear (recRegion s) s ∧ K'.pre (goInner s)
  pub : ∀ s₁ s₂, K.pub s₁ s₂ → s₁.gpr .rsp = s₂.gpr .rsp ∧ K'.pub (goInner s₁) (goInner s₂)
  post : ∀ s u, K'.post (goInner s) u ↔ K.post s u

section
variable {K K' : Contract isa} {stack : Nat}

/-- What `goFramed c` does from a state that meets the contract with the
record's 16 bytes, for code `c` verified without them. -/
theorem go_runsP {c : Prog isa} (hP : GoPair K K' stack) (h : Verified target c K')
    (hc : SpSafe c) (hd : c.x86_64Depth ≤ stack)
    (h64 : stack + 24 ≤ 2 ^ 64) {s : State} (hs : K.pre s) :
    ∃ t u, Exec isa c (goInner s) t u ∧ abiPreserved (goInner s) u ∧
      K'.post (goInner s) u ∧ u.gpr .rsp = s.gpr .rsp - 8 - 8 ∧
      Exec isa (goFramed c) s (goTrace (s.gpr .rsp) t) (goEnd s u) := by
  obtain ⟨hroom, hC, h₃⟩ := hP.pre s hs
  obtain ⟨t, u, he, ha, hq⟩ := h.1 _ h₃
  have hsp : u.gpr .rsp = s.gpr .rsp - 8 - 8 := by
    rw [(show abiPreserved (goInner s) u from ha).1 .rsp (by decide), goInner_gpr]; simp
  have hlt := (s.gpr .rsp).isLt
  refine ⟨t, u, he, ha, hq, hsp, go_run (by omega) hc (by omega) hC ?_ he hsp⟩
  have hR : recRegion s =
      ⟨(s.gpr .rsp - 8 - 8 - BitVec.ofNat 64 c.x86_64Depth) + BitVec.ofNat 64 c.x86_64Depth, 24⟩ := by
    rw [BitVec.sub_add_cancel]; rfl
  rw [hR]; exact Offset.base_disjoint _ (Nat.le_refl _) (by omega)

/-- Code verified for a function whose arguments are all in registers and
whose postcondition reads the memory on return only within its buffers meets
its contract in constant time in a frame that holds its record, with 16 more
bytes of stack. -/
theorem verified_goFramedP {c : Prog isa} (hP : GoPair K K' stack)
    (h : Verified target c K')
    (hc : SpSafe c) (hd : c.x86_64Depth ≤ stack) {rb : Nat}
    (hpost : PostOut K' rb)
    (hsat : ∃ s, K.pre s) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    Verified target (goFramed c) K := by
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, -, ha, hq, hsp, e⟩ := go_runsP hP h hc hd h64 hs
    obtain ⟨-, hC, hs'⟩ := hP.pre s hs
    refine ⟨_, _, e, goFramed_abi s u ha, (hP.post _ _).mp (hpost _ _ _ hs' hq
      (fun x ⟨r, hr, hx⟩ => goEnd_mem_out s u hsp (hC r hr x hx)) ?_)⟩
    rw [goEnd_gpr s u hsp]; simp
  · obtain ⟨u₁, v₁, f₁, -, -, -, x₁⟩ := go_runsP hP h hc hd h64 h₁
    obtain ⟨u₂, v₂, f₂, -, -, -, x₂⟩ := go_runsP hP h hc hd h64 h₂
    obtain ⟨hsp, hp'⟩ := hP.pub _ _ hp
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1,
      h.2.1 _ _ _ _ _ _ (hP.pre _ h₁).2.2 (hP.pre _ h₂).2.2 hp' f₁ f₂, hsp]


/-- `Verified.goFramed` of code with its cleanup, which also returns without
secret residue, and keeps a frame record that a profiler can follow. -/
theorem goFramed_scrubbedSP {c : Prog isa} {rb : Nat} (hP : GoPair K K' stack)
    (h : VerifiedScrubbed target c K' rb)
    (hcs : ∀ s₁ s₂, K.pub s₁ s₂ → ∀ n ∈ UpperLock.inames c, s₁.syms n = s₂.syms n)
    (hc : SpSafe c) (hd : c.x86_64Depth ≤ stack)
    (hpost : PostOut K' rb)
    (hsat : ∃ s, K.pre s) (h64 : stack + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target (goFramed c) K rb := by
  obtain ⟨hv, hres, -, hfp⟩ := h
  have hV := verified_goFramedP hP hv hc hd hpost hsat h64
  refine ⟨hV, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂ => ?_, fun ty _ h => (by cases ty <;> cases h),
    fpSafe_of_verified hV ?_⟩
  · obtain ⟨u₁, v₁, f₁, -, -, hsp₁, x₁⟩ := go_runsP hP hv hc hd h64 h₁
    obtain ⟨u₂, v₂, f₂, -, -, hsp₂, x₂⟩ := go_runsP hP hv hc hd h64 h₂
    obtain ⟨hsp, hp'⟩ := hP.pub _ _ hp
    have p₁ := (hP.pre _ h₁).2.2
    have p₂ := (hP.pre _ h₂).2.2
    have hu' : (goInner s₁).unknowns = (goInner s₂).unknowns := by rw [goInner_unknowns, goInner_unknowns, hu]
    obtain rfl := hv.2.1 _ _ _ _ _ _ p₁ p₂ hp' f₁ f₂
    have hun := (Exec.unknowns_agree f₁ [] [] f₂ hc
      (fun n hn => by rw [goInner_syms, goInner_syms]; exact hcs s₁ s₂ hp n hn)
      (by rw [goInner_gpr, goInner_gpr, hsp]) hu' rfl).2
    obtain ⟨⟨-, -, r₃, r₄, -, -, -, -, r₉, r₁₀, r₁₁, r₁₂, r₁₃, r₁₄, r₁₅, r₁₆⟩, -⟩ :=
      hres _ _ _ _ _ _ p₁ p₂ hp' (Outside.goInner ho) hu' f₁ f₂
    rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
    have hg := ho.2.2.1
    obtain ⟨c₁, z₁, n₁, o₁⟩ := goEnd_flags s₁ v₁
    obtain ⟨c₂, z₂, n₂, o₂⟩ := goEnd_flags s₂ v₂
    obtain ⟨cf, zf, sf, of⟩ := addRspFlags_congr (s := v₁) (t := v₂) (by rw [hsp₁, hsp₂, hsp]) 8
    refine ⟨⟨by rw [goEnd_rd, goEnd_rd]; exact ho.1, by rw [goEnd_wr, goEnd_wr]; exact ho.2.1,
      fun r hr => ?_, ?_, by rw [c₁, c₂, cf], by rw [z₁, z₂, zf], by rw [n₁, n₂, sf], by rw [o₁, o₂, of],
      r₉, r₁₀, r₁₁, r₁₂, r₁₃, by rw [goEnd_mxcsr, goEnd_mxcsr]; exact r₁₄, r₁₅, fun x hx => ?_⟩,
      goEnd_defined _ _⟩
    · rw [goEnd_gpr _ _ hsp₁, goEnd_gpr _ _ hsp₂]
      by_cases h₁ : r = .rsp
      · subst h₁; simp only [ite_true]; exact hg _ (by decide)
      by_cases h₂ : r = .rbp
      · subst h₂; simp only [ite_true, reduceCtorEq, ite_false]; exact hg _ (by decide)
      simp only [h₁, h₂, ite_false]; exact r₃ r hr
    · rw [goEnd_gpr _ _ hsp₁, goEnd_gpr _ _ hsp₂]; simpa using r₄
    · rw [goEnd_rd, goEnd_wr] at hx
      have hR : recRegion s₂ = recRegion s₁ := by simp only [recRegion, hsp]
      by_cases hin : (recRegion s₁).Contains x 1
      · refine goEnd_mem_eq hsp₁ hsp₂ hsp hun ?_
        simp only [overlay, hR, hin, ite_true]
        rw [goState_mem, goState_mem, hg .rsp (by decide), hg .rbp (by decide)]
        simp only [Mem.writeW, Mem.write, ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx]
      · rw [goEnd_mem_out _ _ hsp₁ hin, goEnd_mem_out _ _ hsp₂ (by rwa [hR])]
        refine r₁₆ x fun r hr => hx r ?_
        rw [(Exec.rdwr f₁).1, (Exec.rdwr f₁).2] at hr; exact hr
  · simp only [goFramed, Code.fpSafe]
    exact ⟨trivial, trivial, fun h => absurd h (by decide), ⟨⟨by simp only [ite_true],
      fun _ h => absurd h List.not_mem_nil⟩, trivial, trivial, fun _ => ⟨keepsFp_of rfl, keepsFp_of rfl⟩,
      hfp.sets⟩⟩

end

/-- `goFramed_scrubKsS` over a `GoPair`: code with a cleanup `scrubKs`
(`scrubAll`) in Go's frame record. -/
theorem goFramed_scrubKsSP {K K' : Contract isa} {stack : Nat} {lm : Nat} {v : VecLevel} {rb n : Nat}
    {ks : List Nat} {c C : Prog isa} (hP : GoPair K K' stack)
    (h : VerifiedScrubbed target C K' rb) (hpost : PostOut K' rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ n) (hn : n ≤ stack)
    (hcs : ∀ s₁ s₂, K.pub s₁ s₂ → ∀ f ∈ UpperLock.inames c, s₁.syms f = s₂.syms f)
    (hsat : ∃ s, K.pre s) (h64 : stack + 24 ≤ 2 ^ 64)
    (hC : C = scrubKs v rb n ks c (lm := lm) := by rfl) :
    VerifiedScrubbed target (goFramed C) K rb := by
  subst hC
  obtain ⟨hdep, hin⟩ := scrubKs_depth (v := v) (rb := rb) (ks := ks) (lm := lm) hd
  exact goFramed_scrubbedSP hP h (by rw [hin]; exact hcs) (SpSafe.of_all (scrubKs_spSafe hsp))
    (Nat.le_trans hdep hn) hpost hsat h64

/-! ## A contract with stack arguments in Go's frame -/

theorem stackArgAddrG_goInner (s : State) (i : Nat) : stackArgAddrG 16 (goInner s) i = stackArgAddr s i := by
  simp only [stackArgAddrG, stackArgAddr, goInner_gpr, ite_true]
  rw [← BitVec.ofNat_add_ofNat]
  bv_omega

theorem allArgsG_goInner (sig : Sig) (s : State) : allArgsG 16 sig (goInner s) = allArgs sig s := by
  show argRegs.map _ ++ _ = argRegs.map _ ++ _
  refine (congrArg (· ++ _) ?_).trans (congrArg (List.map s.gpr argRegs ++ ·) ?_)
  · refine List.map_congr_left fun q hq => ?_
    have h₁ : q ≠ .rsp := by rintro rfl; exact absurd hq (by decide)
    have h₂ : q ≠ .rbp := by rintro rfl; exact absurd hq (by decide)
    simp only [goInner_gpr, h₁, h₂, ite_false]
  · refine List.map_congr_left fun i _ => ?_
    simp only [stackArgG, stackArg, stackArgAddrG_goInner, goInner_mem]

theorem argAreaG_goInner (sig : Sig) (s : State) : argAreaG 16 sig (goInner s) = argArea sig s := by
  simp only [argAreaG, argArea, stackArgAddrG_goInner]

theorem bufRegionsG_goInner (sig : Sig) (s : State) : bufRegionsG 16 sig (goInner s) = bufRegions sig s := by
  simp only [bufRegionsG, bufRegions, allArgsG_goInner, goInner_mem]

theorem allRegionsG_goInner (sig : Sig) (s : State) : allRegionsG 16 sig (goInner s) = allRegions sig s := by
  simp only [allRegionsG, allRegions, bufRegionsG_goInner, argAreaG_goInner]

section
variable {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)}
  {post : sig.Post 64} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

/-- A function with at least six argument words, called with `stack + 16`
bytes of stack, runs in Go's frame as the same function with its stack
arguments 16 bytes higher (`abiG 16`) and `stack` bytes. -/
theorem goPair_args (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    GoPair (sig.contract abi pre post wa (stack + 16) leak)
      (sig.contract (abiG 16) pre post wa stack leak) stack where
  pre s hs := by
    obtain ⟨hst, hcl⟩ := contract_pre_scrub ScrubAbi.plain hs
    have hroom : stack + 16 ≤ (s.gpr .rsp).toNat := by
      rcases hst with h | h
      · omega
      · exact h
    refine ⟨hroom, fun r hr => ?_, ?_⟩
    · obtain ⟨h₁, h₂⟩ := hcl r hr
      have h₂ := h₂ (by omega)
      intro a ha hR
      simp only [recRegion, Region.Contains] at hR
      by_cases hlo : (a - (s.gpr .rsp - 8 - 8)).toNat < 16
      · exact h₂ a (by simp only [Region.Contains]; bv_omega) ha
      · exact h₁ a (by simp only [Region.Contains]; bv_omega) ha
    · obtain ⟨⟨_, hfit⟩, hrd, hwr, hpw, hres, hnw, hpr⟩ := (pre_args hk).mp hs
      have hsp : ((goInner s).gpr .rsp).toNat = (s.gpr .rsp).toNat - 16 := by
        rw [goInner_gpr]; simp only [ite_true]; bv_omega
      refine (pre_argsG hk).mpr ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        try simp only [allRegionsG_goInner, bufRegionsG_goInner, allArgsG_goInner, goInner_mem, goInner_rd,
          goInner_wr]
      · rw [hsp]; omega
      · rw [hsp]; omega
      · exact hrd
      · exact hwr
      · exact hpw
      · intro q hq a ha
        exact reserved_goInner (r := a.1) (n := stack) (fun y hy => hres y hy a ha) q hq
      · exact hnw
      · exact hpr
  pub s₁ s₂ hp := by
    refine ⟨contract_pub_rsp ScrubAbi.plain hp, ?_⟩
    obtain ⟨⟨⟨hr, hm⟩, hl⟩, hpu, hd⟩ := (pubL_args hk).mp hp
    refine (pubL_argsG hk).mpr ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩ <;>
      try simp only [allArgsG_goInner, goInner_mem, goInner_mxcsr]
    · rw [goInner_gpr, goInner_gpr]; simp only [ite_true, hr]
    · exact hm
    · exact hl
    · exact hpu
    · exact hd
  post s u := by
    rw [post_argsG hk, post_args (pre := pre) (post := post) (leak := leak) hk, allArgsG_goInner, goInner_mem]
    exact Iff.rfl

/-- `goPair_args` under `Abi.withFns`: the record keeps the addresses of
functions. -/
theorem goPair_fnsG {x : String} {xs : List String} (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    GoPair (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + 16) leak)
      (sig.contract ((abiG 16).withFns (x :: xs)) pre post wa stack leak) stack where
  pre s hs := by
    obtain ⟨h₁, h₂, h₃⟩ := (goPair_args (pre := pre) (post := post) (wa := wa) (stack := stack)
      (leak := leak) hk).pre s (Abi.pre_withFns_iff.mp hs)
    exact ⟨h₁, h₂, Abi.pre_withFns_iff.mpr h₃⟩
  pub s₁ s₂ hp := by
    obtain ⟨hp, hf⟩ := Abi.pub_withFns_iff.mp hp
    obtain ⟨h₁, h₂⟩ := (goPair_args (pre := pre) (post := post) (wa := wa) (stack := stack)
      (leak := leak) hk).pub s₁ s₂ hp
    refine ⟨h₁, Abi.pub_withFns_iff.mpr ⟨h₂, fun f hf' => ?_⟩⟩
    show (goInner s₁).syms f = (goInner s₂).syms f
    rw [goInner_syms, goInner_syms]; exact hf f hf'
  post s u := by
    exact (goPair_args (pre := pre) (post := post) (wa := wa) (stack := stack) (leak := leak) hk).post s u

end

end VG.X86_64
